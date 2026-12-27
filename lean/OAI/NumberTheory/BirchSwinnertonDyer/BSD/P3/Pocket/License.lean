module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Read
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Ramp

/-!
# From finite to full depth

Rules at finite depths (on pools at a fee) imply all the Arena rules,
even at full depth with arbitrary windows. Apply depth limits, using
temporary pools consisting just of the windows at hand.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Pocket
open Stars SharedCat FM

namespace Vox

variable {C : Type*} [Category* C] [Abelian C] [PartialLength C] (A : Vox C)
    (y : Fielding)

/-- Rule set before taking depth limits. -/
structure License : Prop where
  full : A.Full y
  basic : A.Basic y
  cost {T o} {d : ℝ} (h : y.Layer T o d) :
    FinLen (A.K T o d) ∧
    flen (A.K T o d) ≤ A.volume * (d * y.fee) *
      ∏ i ∈ T.leaves, (((T.w i).mass - (o i).mass) / y.b)
  epic {T o u} {d e : ℝ} (h : y.Layer T o d) (k : y.Layer (T.atW u) o e)
    (le : T.Over u) (ed : e ≤ d) :
    Epi (A.rk o T d (T.atW u) e)
  share {T o U} {d e : ℝ} (h : y.Layer T o d) (k : y.Ok U e)
    (p : T.Path U) (cost : y.Guards T d U e)
    (share : T.Share o U) (x : A.E T.face) (hx : A.Clear T o d x) :
    A.read U e (A.via p.sub x) = 0
  pair {T o} {d : ℝ} (h : y.Layer T o d)
    {i j : ℝ} (hi : i ∈ T.leaves) (hj : j ∈ T.leaves) (hne : i ≠ j)
    (oi : o i = 0) (oj : o j = 0)
    (ci : (T.w i).mass = y.b) (cj : (T.w j).mass = y.b) :
    A.Square T o d ((T.face.erase i).erase j) (T.face.erase i) (T.face.erase j) T.face

def Flexible : Prop :=
  ∀ pool : Set Window, pool.Finite → 0 ∈ pool →
    ∃ fee, A.License { y with fee, pool }

end Vox

section

variable {C : Type*} [Category* C] [Abelian C] [PartialLength C] {y : Fielding}
  {T U : Shape} {o u : ℝ → Window} {d e : ℝ}

private theorem floor (h : y.Layer T o d) : y.Layer T o y.fee :=
  ⟨⟨h.toLive, le_rfl, fun _ => h.short WithTop.coe_ne_top,
    fun _ => h.fits WithTop.coe_ne_top⟩, h.over, fun _ => h.fitsO WithTop.coe_ne_top⟩

namespace Pitch

variable (A : Pitch C y) (l : A.toVox.License y)
    [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

include l

private theorem from_top (h : y.Layer T o d) :
    Epi (A.rk o T ⊤ T d) := by
  let j : Index y := .op ⟨d,WithTop.coe_le_coe.mp h.fee⟩
  exact (A.complete_rows (floor h)).epi j fun i f =>
    l.epic ((floor h).grow (ge i)) h T.over_self (WithTop.coe_le_coe.mp (order f))

private theorem across_top (h : y.Layer T o y.fee) (k : y.Layer (T.atW u) o y.fee)
    (le : T.Over u) :
    Epi (A.rk o T ⊤ (T.atW u) ⊤) :=
  (A.tracks h k (by rfl) rfl le (fun _ m n => (n m).elim)).epi
    (A.complete_rows h) (A.complete_rows k)
    fun i => l.epic (h.grow (ge i)) (k.grow (ge i)) le le_rfl

private theorem pair_top (h : y.Layer T o y.fee)
    {i j : ℝ} (hi : i ∈ T.leaves) (hj : j ∈ T.leaves) (hne : i ≠ j)
    (oi : o i = 0) (oj : o j = 0)
    (ci : (T.w i).mass = y.b) (cj : (T.w j).mass = y.b) :
    A.Square T o ⊤ ((T.face.erase i).erase j) (T.face.erase i) (T.face.erase j) T.face := by
  have mi := h.on (Finset.erase_subset i T.face)
    (Finset.mem_erase.mpr ⟨(Shape.leaf_ne hi).symm,h.root⟩)
  have mj := h.on (Finset.erase_subset j T.face)
    (Finset.mem_erase.mpr ⟨(Shape.leaf_ne hj).symm,h.root⟩)
  have m := mi.on (Finset.erase_subset j _)
    (Finset.mem_erase.mpr ⟨(Shape.leaf_ne hj).symm,mi.root⟩)
  have free {s p : Finset ℝ} {x : ℝ} (hp : s.erase x = p) (z : o x = 0) :
      ∀ a ∈ s, a ∉ p → o a = 0 := by
    subst p; intro a ma n
    obtain rfl|ne := eq_or_ne a x
    · exact z
    exact (n (Finset.mem_erase.mpr ⟨ne,ma⟩)).elim
  exact Ramp.square (A.complete_rows m) (A.complete_rows mi)
    (A.complete_rows mj) (A.complete_rows h)
    (A.tracks m mi (Finset.erase_subset ..) rfl (Shape.over_self _) (free rfl oj))
    (A.tracks m mj (Finset.erase_subset_erase _ (Finset.erase_subset ..))
      rfl (Shape.over_self _) (free (Finset.erase_right_comm ..) oi))
    (A.tracks mi h (Finset.erase_subset ..) rfl (Shape.over_self _) (free rfl oi))
    (A.tracks mj h (Finset.erase_subset ..) rfl (Shape.over_self _) (free rfl oj))
    fun x => l.pair (h.grow (ge x)) hi hj hne oi oj ci cj

omit [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C] in
private theorem share_top (h : y.Layer T o y.fee) (k : y.Ok U y.fee)
    (p : T.Path U) (s : T.Share o U)
    (x : A.E T.face) (hx : A.Clear T o ⊤ x) :
    A.read U ⊤ (A.via p.sub x) = 0 := by
  refine A.basic.separate k _ fun e he => ?_
  have z : 0 ≤ e := zero_le_one.trans (A.basic.one_fee.trans he)
  have : ∃ d, y.fee ≤ d ∧ y.Guards T d U e := by
    by_cases eq : T.root = U.root
    · exact ⟨e,he,fun _ => le_rfl,fun n => (n eq).elim⟩
    have m := Shape.mem_leaves.mpr ⟨eq,p.sub h.root⟩
    obtain ⟨a,_,_,ha⟩ := k.short WithTop.coe_ne_top _ m
    refine ⟨Real.exp (-a) * e + y.fee, by simp; positivity, fun g => (eq g).elim, fun _ t ht => ?_⟩
    gcongr
    rw [← neg_sub]
    exact neg_le_neg (ha _ (ht _ m)).1
  obtain ⟨d,hd,c⟩ := this
  have ht := h.grow (WithTop.coe_le_coe.mpr hd)
  exact l.share ht (k.grow (WithTop.coe_le_coe.mpr he)) p c s x
    (fun i hi => A.cut_zero (ht.drop hi) le_top (hx i hi))

end Pitch

omit [PartialLength C] in
private theorem play_fill (A : Pitch C y) {p q : WithTop ℝ}
    (h : A.Plays o T p (T.atW u) q) (e : Epi (A.rk o T p (T.atW u) q))
    (x : A.E T.face) (hx : A.Clear (T.atW u) o q x) :
    ∃ z : A.E T.face,
      A.read (T.atW u) q z = A.read (T.atW u) q x ∧ A.Clear T o p z := by
  obtain ⟨m,hm⟩ := (A.clear_iff h.tgt).mp hx
  obtain ⟨l,rfl⟩ := surjective_ap (A.rk o T p (T.atW u) q) m
  obtain ⟨z,hz⟩ := h.epi (ap (A.inc T o p).arrow l)
  refine ⟨z, ?_, (A.clear_iff h.src).mpr ⟨l,hz.symm⟩⟩
  rw [← ap_comp, h.rk, ap_comp, ← hz, h.toHeard.read] at hm
  exact (congrArg (A.read (T.atW u) q) (A.via_refl z).symm).trans hm

namespace Vox.License

variable {A : Vox C}

abbrev pitch (l : A.License y) : Pitch C y := ⟨A,l.full,l.basic⟩

private theorem flex (f : A.Flexible y)
    (h : y.Live T) (st : T.Short y.L) (ov : T.Over o)
    (k : y.Live U) (su : U.Short y.L) :
    ∃ pool, ∃ fee : ℝ, let z := { y with pool, fee }
      A.License z ∧ z.Layer T o fee ∧ z.Ok U fee := by
  let pool := insert (0 : Window) ((T.w '' T.leaves ∪ o '' T.leaves) ∪ U.w '' U.leaves)
  have fin : pool.Finite := (((T.leaves.finite_toSet.image _).union
    (T.leaves.finite_toSet.image _)).union (U.leaves.finite_toSet.image _)).insert _
  obtain ⟨fee,l⟩ := f pool fin (Set.mem_insert _ _)
  refine ⟨_,_,l,
    ⟨⟨⟨h.sub,h.root⟩,le_rfl,fun _ => st,fun _ i m => ?_⟩,ov,fun _ i m => ?_⟩,
    ⟨⟨k.sub,k.root⟩,le_rfl,fun _ => su,fun _ i m => ?_⟩⟩
  · exact .inr (.inl (.inl ⟨_,m,rfl⟩))
  · exact .inr (.inl (.inr ⟨_,m,rfl⟩))
  · exact .inr (.inr ⟨_,m,rfl⟩)

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

theorem award (l : A.License y) (f : A.Flexible y) :
    ∃ B : Arena C y, B.toVox = A :=
  ⟨{
    toPitch := l.pitch
    lift h := play_fill l.pitch (l.pitch.depth h le_top) (l.pitch.from_top l h)
    cost := l.cost
    fill {T u o} h st ut ou := by
      obtain ⟨_,_,r,h',k⟩ := flex f h st (ut.trans ou) (h.atW u) (st.shrink ut)
      exact play_fill r.pitch
        (r.pitch.plays h'.top (k.toLive.layer ou) (by rfl) rfl ut le_rfl
          (fun _ m n => (n m).elim))
        (r.pitch.across_top r h' ⟨k,ou,h'.fitsO⟩ ut)
    share h k st su e p s := by
      obtain ⟨_,_,r,h',k'⟩ := flex f h st e k su
      exact r.pitch.share_top r h' k' p s
    pair {T o d} h st {i j} hi hj ne oi oj ci cj := by
      cases d
      · obtain ⟨_,_,r,h',_⟩ := flex f h.toLive st h.over h.toLive st
        exact r.pitch.pair_top r h' hi hj ne oi oj ci cj
      exact l.pair h hi hj ne oi oj ci cj
  }, rfl⟩

end Vox.License
end

end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
