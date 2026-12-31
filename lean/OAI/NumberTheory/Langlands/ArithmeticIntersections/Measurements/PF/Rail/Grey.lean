module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Leaves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Connection

/-!
# Local colorless prices on literal slits
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open OC _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Clips
open scoped Ac NNReal Classical

variable {s : Scale} {C : Ac.{0}} [Tensor C]
variable {F : Type} [CommRing F] {p : Literal.Budget s F} {I : Incarnation s C F}
variable {g : C → Prop} {N : Type}

section
variable {A B : Ports C} {L J : Type} {T : Tensor.Format (Book N) J} {z : J → ℝ}
  {f : L → J → Mor A.obj B.obj}

lemma legal_recolor (hf : Legal g A B T z f) (c d) :
    Legal g (A.recolor c) (B.recolor d) T z f :=
  { hf with runs := fun _ _ => (hf.runs ..).recolor c d }

lemma recolor [Finite L] [Finite J] (q : Scene C (RayStar N) g)
    (hc : q.toPrice.Colorless g) (hf : Legal g A B T z f) (c d) :
    q.token A B T z f = q.token (A.recolor c) (B.recolor d) T z f := by
  have h := legal_recolor hf c d
  refine q.probe_ext fun a => ?_
  rw [Scene.ofTrial_eq, ← q.token_tensor hf a.legal, ← q.token_tensor h a.legal,
    q.price_token (hf.tensor a.legal), q.price_token (h.tensor a.legal),
    ← hc.eq (hf.tensor a.legal).total, ← hc.eq (h.tensor a.legal).total]

end

variable {q : Price C (RayStar N)} (hc : q.Colorless g) (hk : Literal.Compatible q g p I)

include hc in
lemma size_one {X Y : C} (hx : g X) (hy : g Y) (f : Mor X Y) :
    q.size 1 1 f = q.size 0 0 f := by
  have r : Runs (.leaf X 0 1) (.leaf Y 0 1) f := .forward (fun _ _ => le_rfl)
  exact (hc.eq (.trivial _ (.leaf hx) (.leaf hy) r)).symm

include hc hk

lemma size_bool {X Y : Space s} {M : Mat X Y F} (h : Boolean M) (e : X.grade = Y.grade) :
    q.size 1 1 (leafMap I M) ≤ ↑(0 : ℝ) := by
  rw [size_one hc (hk.good X) (hk.good Y)]
  apply hk.size (.leaf X) (.leaf Y) M (bool_matrix _ e h)
  intro d hd
  refine .of_forall fun k b a => ?_
  rcases h k b a with h|h
  · rw [h]; exact p.le_zero ..
  · rw [h]; exact p.le_mono (p.le_one _) hd.le

lemma Slit.fits {X : Space s} {J : Type} [Finite J] (b : Slit X J) :
    Fits q g (b.sheet hk.incarnation) 0 where
  blocks _ := hk.good _
  obj := hk.good _
  incl j := by
    rw [Pi.zero_apply, neg_zero]
    exact size_bool hc hk (b.in_bool F j) rfl
  proj j := size_bool hc hk (b.out_bool F j) rfl

lemma Leaves.fitting {A : Wire s} (x : Leaves A) :
    Piles.Fitting q g (x.piles hk.incarnation) 0 := by
  intro i
  have (y) (e) : Fits q g (recast ((x.slit i).sheet hk.incarnation) y e) 0 := by
    subst y; exact (x.slit i).fits hc hk
  exact this _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
