module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Deck

/-! # Comparison criterion via double Čech -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

namespace Deck
namespace Comparison

open Function

lemma proj_qi (D : Bix) (h : ∀ i n, Subsingleton ((D.col (i+1)).H n)) : D.proj.QI := by
  intro n
  refine ⟨Bix.proj_injective (fun i j _ => h i j), fun c => ?_⟩
  apply (D.tail_ses.exact_right n c).mp
  apply (Cx.unshiftH_bijective _ n).1
  exact (Bix.vanish (A := D.tail) (fun i j _ => h i j)).allEq ..

@[instance_reducible]
def product {I : Type 1} (C : I → Cx) : Cx where
  X n := .of (∀ i, (C i).X n)
  d n := .piMap (fun i => (C i).d n)
  d_d _ _ := funext fun _ => Cx.d_d ..

lemma zero_product {I} {C : I → Cx} (n) (h : ∀ i, Subsingleton ((C i).H n)) :
    Subsingleton ((product C).H n) := by
  suffices ∀ c : (product C).H n, c = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro c
  induction c using Cx.induction with
  | cls x hx =>
    have hz (i) : (C i).cls (x i) (congrFun hx i) = 0 := Subsingleton.elim _ _
    cases n with
    | zero =>
      obtain rfl : x = 0 := funext fun i => (C i).eq_zero_of_cls (hz i)
      exact Cx.cls_zero _
    | succ n =>
      choose y e using fun i => (C i).exact_of_cls (hz i)
      exact Eq.trans (Cx.cls_congr _ (funext e).symm) ((product C).cls_d y)

variable {L : Type} [Field L] (A B : Deck L) (R : Subring L) {i j : ℕ}

abbrev col (i : ℕ) := product (fun u : W A.I i => B.cech (A.join R u))

def δ : (col A B R i).X j →+ (col A B R (i+1)).X j where
  toFun x u := ⟨fun v => diff (fun w => (x w).val v) u, by
    intro v; dsimp only
    rw [diff_at]
    refine sum_mem fun _ _ => zsmul_mem ?_ _
    exact join_le ((take_le _ _).trans base) (patch_le v) ((x _).property v)⟩
  map_zero' := funext fun u => Subtype.ext (funext fun _ =>
    congrFun (map_zero (diff (n := i) (I := A.I) (L := L))) u)
  map_add' x y := funext fun u => Subtype.ext (funext fun v =>
    congrFun (map_add diff (fun w => (x w).val v) (fun w => (y w).val v)) u)

@[instance_reducible]
def double : Bix where
  col := col A B R
  d _ := {
    f _ := δ A B R
    comm _ x := funext fun u => Subtype.ext (funext fun v =>
      (diff_comm (fun w => (x w).val) u v).symm) }
  d_d _ _ x := funext fun u => Subtype.ext (funext fun v =>
    congrFun (diff_diff (fun w => (x w).val v)) u)

lemma order (u : W A.I i) (v : W B.I j) :
    B.join (A.join R u) v = A.join (B.join R v) u := by
  simp only [join_def]
  rw [sup_right_comm]

def switch : (double A B R).X i j →+ (double B A R).X j i :=
  .mk' (fun x v => ⟨fun u => (x u).val v, fun u => by rw [order]; exact (x u).property v⟩)
    (fun _ _ => rfl)

def turn (j) : ((double A B R).row j).Hom ((double B A R).col j) where
  f _ := switch A B R
  comm _ _ := rfl

def face : ((double A B R).col 0).Hom (B.cech R) where
  f _ := .mk' (fun x => x .nil) (fun _ _ => rfl)
  comm _ _ := rfl

lemma face_qi : (face A B R).QI := by
  refine Cx.Hom.qi_of_bijective _ (fun n => ⟨fun x y h => ?_, fun x => ?_⟩)
  · funext w
    rw [Subsingleton.elim w .nil]
    exact h
  · exact ⟨fun _ => x,rfl⟩

def edge := (face A B R).comp (double A B R).proj

lemma edge_qi (h : ∀ i (u : W A.I (i+1)), B.Disk (A.join R u)) : (edge A B R).QI :=
  (face_qi A B R).comp (proj_qi _ (fun i n => zero_product _ (fun u => h i u n)))

lemma turn_qi (j) : (turn A B R j).QI :=
  Cx.Hom.qi_of_bijective _ fun _ => bijective_iff_has_inverse.mpr
    ⟨switch B A R,fun _ => rfl,fun _ => rfl⟩

def rim := (face B A R).comp (turn A B R 0)

lemma rim_qi : (rim A B R).QI := (face_qi _ _ _).comp (turn_qi _ _ _ _)

variable {A B} {f : B.I → A.I}

lemma row_zero (hf : Sub A B f) (j n) :
    Subsingleton (((double A B R).row (j+1)).H n) := by
  have hz : Subsingleton (((double B A R).col (j+1)).H n) :=
    zero_product _ (fun v => disk_split _ ((hf (v 0)).trans (patch_le v 0)) n)
  exact ⟨fun _ _ => (turn_qi A B R (j+1) n).1 (hz.allEq ..)⟩

variable (hf : Sub A B f)

def map : (double A A R).Hom (double A B R) where
  col _ := {
    f j := .piMap (fun _ => (hf.res _).f j)
    comm j x := funext fun _ => (hf.res _).comm j (x _) }
  comm _ _ _ := rfl

lemma map_qi : (map R hf).total.QI := by
  apply Bix.Hom.total_qi_row
  rintro (_|j)
  · apply (rim_qi A B R).of_comp
    have e : (rim A B R).comp ((map R hf).row 0) = rim A A R := by
      apply Cx.Hom.ext
      funext n
      apply AddMonoidHom.ext
      intro x
      apply Subtype.ext
      funext u
      exact congrArg (x u).val (Subsingleton.elim (W.nil.map f) W.nil)
    rw [e]; apply rim_qi
  · intro n
    exact ⟨fun _ _ _ => (row_zero R (show Sub A A id from fun _ => le_rfl) j n).allEq ..,
      fun _ => ⟨0,(row_zero R hf j n).allEq ..⟩⟩

lemma map_square : (edge A B R).comp (map R hf).total =
    (hf.res R).comp (edge A A R) := rfl

end Comparison

open Comparison

variable {L : Type} [Field L] {A B : Deck L} {R : Subring L}

lemma Sub.qi {f} (hf : Sub A B f)
    (h : ∀ i (u : W A.I (i+1)), B.Disk (A.join R u)) :
    (hf.res R).QI := by
  apply (edge_qi A A R (fun _ u => disk_split _ (patch_le u 0))).of_comp'
  rw [← map_square]
  exact (edge_qi A B R h).comp (map_qi R hf)

end Deck
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

