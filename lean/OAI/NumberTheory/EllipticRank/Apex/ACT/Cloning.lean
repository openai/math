module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Hop

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

variable (R W : Type) [Finite R] [Finite W]

/-- `R` shards of `W` horizontal repeats. Within each shard all repeats
share the Y inputs. -/
def Problem.repeatOn (A : Problem ι) : Problem ι where
  X := R × W × A.X
  Y := R × A.Y
  Z := R × W × A.Z
  sx x := A.sx x.2.2
  sy y := A.sy y.2
  sz z := A.sz z.2.2
  edge x y z := x.1 = z.1 ∧ y.1 = z.1 ∧ x.2.1 = z.2.1 ∧ A.edge x.2.2 y.2 z.2.2

lemma Problem.Range.repeatOn {a b : ℝ} (h : A.Range a b) :
    (A.repeatOn R W).Range a b :=
  fun _ _ _ he => h _ _ _ he.2.2.2

def Grouping.repeatOn (G : Grouping A) : Grouping (A.repeatOn R W) where
  X := R × W × G.X
  Y := R × G.Y
  Z := R × W × G.Z
  gx x := (x.1,x.2.1,G.gx x.2.2)
  gy y := (y.1,G.gy y.2)
  gz z := (z.1,z.2.1,G.gz z.2.2)
  E x y z := x.1 = z.1 ∧ y.1 = z.1 ∧ x.2.1 = z.2.1 ∧ G.E x.2.2 y.2 z.2.2

lemma Grouping.Valid.repeatOn {G : Grouping A} (h : G.Valid) :
    (G.repeatOn R W).Valid :=
  fun _ _ _ => and_congr_right' (and_congr_right' (and_congr_right' (h _ _ _)))

lemma finsum_copied {X Y : Type} [Finite X] [Finite Y] (f : Y → ℝ) :
    (∑ᶠ p : X × Y, f p.2) = Nat.card X * ∑ᶠ y, f y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Nat.card_eq_fintype_card]

namespace Hop

/-- Repetition for Hop. Multiplicity cap was charged in the load inequality. -/
theorem Activates.repeatOn {M claim : ℝ} (count : Nat.card W ≤ M)
    (h : Activates A M claim) :
    Activates (A.repeatOn R W) 1 (Nat.card R * Nat.card W * claim) := by
  obtain ⟨C,g,h⟩ := h
  let D : Cert (A.repeatOn R W) :=
    { q := C.q, δ := C.δ, I := R × W × C.I
      x := fun i => (i.1,i.2.1,C.x i.2.2)
      y := fun i => (i.1,C.y i.2.2)
      z := fun i => (i.1,i.2.1,C.z i.2.2)
      K := fun i => C.K i.2.2 }
  refine ⟨D,⟨g.δ_pos,g.δ_le,g.q_le,g.range.repeatOn R W,
    fun _ => ⟨rfl,rfl,rfl,g.match_edge _⟩,?_,fun _ => g.subset _,fun _ => g.mix _,?_⟩,?_⟩
  · rintro i j y ⟨e,f,e',m⟩
    obtain ⟨r,t⟩ := g.diagonal _ _ _ m
    exact ⟨Prod.ext e (Prod.ext e' r), Prod.ext (e.trans f.symm) t⟩
  · intro y
    let e : W × {i // C.y i = y.2} ≃ {i // D.y i = y} := {
      toFun w := ⟨(y.1,w.1,w.2.1),Prod.ext rfl w.2.2⟩
      invFun i := (i.1.2.1,⟨i.1.2.2, congrArg Prod.snd i.2⟩)
      left_inv _ := rfl
      right_inv i := Subtype.ext (Prod.ext (congrArg (Prod.fst (β := A.Y)) i.2.symm) rfl)
    }
    erw [one_mul, ← finsum_comp_equiv e,
      finsum_copied (X := W) (fun i : {i // C.y i = y.2} => (C.K i.1).mass)]
    exact (mul_le_mul_of_nonneg_right count
      (finsum_nonneg (fun _ => MeasureTheory.measureReal_nonneg))).trans (g.load _)
  · apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    dsimp [Cert.claim,D]
    rw [finsum_copied (fun i : W × C.I => (C.K i.2).mass),
      finsum_copied (fun i => (C.K i).mass)]
    exact le_of_eq (by ring)

end Hop

namespace ACT
variable {G : Grouping A} {s : Spec ι} {M : ℝ}

/-- Horizontally repeat the matrix by expanding its lane index. -/
def Block.repeatOn (B : Block G) (a : R) : Block (G.repeatOn R W) where
  I := B.I
  R := B.R
  J := W × B.J
  x i j := (a,j.1,B.x i j.2)
  y r i := (a,B.y r i)
  z r j := (a,j.1,B.z r j.2)
  C j := B.C j.2
  t := B.t
  D := B.D
  w := B.w
  Rx := B.Rx
  Ry := B.Ry
  χ := B.χ
  fx i j := B.fx i j.2
  fy := B.fy
  fz r j := B.fz r j.2

lemma Block.Valid.repeatOn {B : Block G} (count : Nat.card W ≤ M)
    (g : B.Valid s M) (a : R) :
    (B.repeatOn R W a).Valid s 1 := by
  refine ⟨fun _ _ _ => ⟨rfl,rfl,rfl,g.match_edge ..⟩,g.t_pos,g.t_le,g.w_pos,
    fun _ => g.C_none _,g.D_none,g.w_none,g.Rx_pos,g.Ry_pos,fun _ => g.radius_x _,
    g.radius_y,g.χ_y,g.vert_y,?_,?_,?_,?_,?_,
    fun _ _ => g.fx_cont ..,g.fy_cont,fun _ _ => g.fz_cont ..,
    fun i r j => g.score_eq i r j.2⟩
  · intro i j p hp
    obtain ⟨x,e,h⟩ := g.cover_x i j.2 p hp
    exact ⟨(a,j.1,x),Prod.ext rfl (Prod.ext rfl e),h⟩
  · intro r i p hp
    obtain ⟨y,e,h⟩ := g.cover_y r i p hp
    exact ⟨(a,y),Prod.ext rfl e,h⟩
  · intro r j p hp
    obtain ⟨z,e,h⟩ := g.cover_z r j.2 p hp
    exact ⟨(a,j.1,z),Prod.ext rfl (Prod.ext rfl e),h⟩
  · dsimp [Block.repeatOn]
    rw [Nat.card_prod,Nat.cast_mul,mul_comm (Nat.card W : ℝ),mul_one,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left count (by positivity)).trans g.cols
  · exact fun ⟨j⟩ => g.rows ⟨j.2⟩

lemma Block.claim_repeatOn (B : Block G) (a : R) :
    (B.repeatOn R W a).claim = Nat.card W * B.claim := by
  simp [claim,repeatOn,Nat.card_prod]
  ring

/-- Repetition for ACT. Multiplicity cap was charged in the column requirement. -/
theorem Activates.repeatOn {claim : ℝ} (count : Nat.card W ≤ M)
    (h : Activates A M claim) :
    Activates (A.repeatOn R W) 1 (Nat.card R * Nat.card W * claim) := by
  obtain ⟨C,g,h⟩ := h
  let D : Cert (A.repeatOn R W) :=
    { G := C.G.repeatOn R W
      s := C.s, Key := R × C.Key
      B := fun k => (C.B k.2).repeatOn R W k.1 }
  refine ⟨D,⟨g.range.repeatOn R W,g.spec,g.grouping.repeatOn R W,
    fun k => (g.block _).repeatOn R W count k.1,?_,?_⟩,?_⟩
  · intro a b c i j r i' r' j' he
    exact g.chi a.2 b.2 c.2 i j.2 r i' r' j'.2 he.2.2.2
  · intro a b c i j r i' r' j' he p hp q hq hsum hle
    obtain ⟨ha,hb,hi,hr,hj⟩ := g.select a.2 b.2 c.2 i j.2 r i' r' j'.2
      he.2.2.2 p hp q hq hsum hle
    have : a = c := Prod.ext he.1 ha
    subst a
    exact ⟨rfl,Prod.ext he.2.1 hb,hi,hr,
      heq_of_eq (Prod.ext he.2.2.1 (eq_of_heq hj))⟩
  · apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    dsimp [Cert.claim,D]
    simp_rw [Block.claim_repeatOn]
    rw [← mul_finsum, finsum_copied (fun k => (C.B k).claim)]
    exact le_of_eq (by ring)

end ACT
end OAI.NumberTheory.EllipticRank.Apex
