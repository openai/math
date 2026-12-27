module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Sand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Carillon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Arrows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Rational and finite transfer

* `liftFi`, `liftF`: evaluate the integral finite arrow on
  the reductions of the grain, then extend rationally.
* `qDust`: given a rational arrow, archimedean transfer and
  finite transfer form a `QMap`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P5.Libra

open Log P3.Vol P4 Spec Landing
open BSDSpec.Libra

section
open BSDSpec Laurent Ports
variable {P : Plaza} {L : Alphabet P} {B : Board L ℝ}
variable {p : Nat.Primes} {X Y Z : Grain B}

open scoped TensorProduct in
private lemma q_comp (f : Tower p X Y) (g : Tower p Y Z) :
    Tower.q (Tower.comp f g) = QTw.comp (Tower.q f) (Tower.q g) := by
  change _ = QTw.comp (1 ⊗ₜ f) (1 ⊗ₜ g)
  rw [QTw.comp, LinearMap.liftBaseChange_one_tmul]
  exact (LinearMap.baseChange_tmul ..).symm

end

private lemma baer (T : Type*) [AddCommGroup T] [Module ℚ T] : Module.Baer ℤ T :=
  letI : DivisibleBy T ℤ := {
    div := fun t n => (n : ℚ)⁻¹ • t
    div_zero := by simp
    div_cancel := fun {n} _ hn => by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀ (Int.cast_ne_zero.mpr hn)] }
  Module.Baer.of_divisible T

variable (C : Context) (p : Nat.Primes) {X Y Z : Raw C.R.A}

@[expose]
def liftFi : (bell p X ⟶ bell p Y) →+ Tower p (sand C X) (sand C Y) :=
  AddMonoidHom.mk'
    (fun f =>
      ⟨fun n => rawFiMap p (Opposite.op n) f,
       fun _ _ h => (rawFiMap_map p (homOfLE h).op f).symm⟩)
    (fun _ _ => Subtype.ext <| funext fun _ => rawFiMap_add ..)

lemma liftFi_comp (f : bell p X ⟶ bell p Y) (g : bell p Y ⟶ bell p Z) :
    liftFi C p (f ≫ g) = Tower.comp (liftFi C p f) (liftFi C p g) :=
  Subtype.ext <| funext fun _ => rawFiMap_comp ..

private lemma exists_liftF :
    ∃ φ : (X.finite p ⟶ Y.finite p) →+ QTw p (sand C X) (sand C Y),
      ∀ f : bell p X ⟶ bell p Y, φ (peal p f) = Tower.q (liftFi C p f) := by
  obtain ⟨φ, h⟩ := (baer _).extension_property_addMonoidHom
    (AddMonoidHom.mk' (peal p) (peal_add p)) (fun _ _ => peal_inj p)
    (Tower.q.comp (liftFi C p (X := X) (Y := Y)))
  exact ⟨φ, DFunLike.congr_fun h⟩

def liftF : (X.finite p ⟶ Y.finite p) →+ QTw p (sand C X) (sand C Y) :=
  (exists_liftF C p).choose

lemma liftF_peal (f : bell p X ⟶ bell p Y) :
    liftF C p (peal p f) = Tower.q (liftFi C p f) :=
  (exists_liftF C p).choose_spec f

lemma liftF_comp (f : X.finite p ⟶ Y.finite p) (g : Y.finite p ⟶ Z.finite p) :
    liftF C p (f ≫ g) = QTw.comp (liftF C p f) (liftF C p g) := by
  obtain ⟨n, hn, f', hf⟩ := peal_clear p f
  obtain ⟨m, hm, g', hg⟩ := peal_clear p g
  apply P2.Realization.ncancel hn
  rw [← map_nsmul, ← Preadditive.nsmul_comp, ← LinearMap.smul_apply,
    ← map_nsmul, ← map_nsmul, ← hf]
  apply P2.Realization.ncancel hm
  rw [← map_nsmul, ← Preadditive.comp_nsmul, ← map_nsmul, ← map_nsmul, ← hg,
    ← peal_comp, liftF_peal, liftF_peal, liftF_peal, liftFi_comp, q_comp]

variable (X) in
lemma liftF_id :
    liftF C p (𝟙 (X.finite p)) = QTw.id p (sand C X) := by
  rw [← Proj.Hom.finite_id, ← peal_floor, liftF_peal]
  unfold QTw.id
  congr 1
  refine Subtype.ext <| funext fun n => ?_
  exact (rawFiMap_floor ..).trans (CategoryTheory.Functor.map_id ..)

private lemma lift_over {f : X.finite p ⟶ Y.finite p} (hf : f.over (C.R.fi p)) :
    ∃ g : bell p X ⟶ bell p Y, peal p g = f :=
  Columns.lift_hom (C.R.fi p).subtype _ (fun i j => ⟨⟨_, hf i j⟩, rfl⟩)

lemma liftF_over (f : X.finite p ⟶ Y.finite p) (hf : f.over (C.R.fi p)) :
    ∃ u, liftF C p f = Tower.q u := by
  obtain ⟨g, rfl⟩ := lift_over C p hf
  exact ⟨_, liftF_peal C p g⟩

lemma liftF_test (f : X.finite p ⟶ Y.finite p)
    (a : ∀ n, (C.R.trialF p n).obj X ⟶ (C.R.trialF p n).obj Y)
    (h : ∀ n, C.R.TestF p n f (a n)) :
    ∃ u : Tower p (sand C X) (sand C Y),
      (∀ n, u.val n = (Raw.evaluate _).map (a n)) ∧ liftF C p f = Tower.q u := by
  have over := (h 0).over
  obtain ⟨g, rfl⟩ := lift_over C p over
  refine ⟨_, fun n => ?_, liftF_peal C p g⟩
  have e : trialFiMap p n g = a n :=
    Proj.Hom.ext_matrix <| funext fun i => funext fun j => (h n).at_entry over i j
  rw [← e]
  rfl

@[expose]
def qDust (f : X.rational ⟶ Y.rational) : QMap (sand C X) (sand C Y) where
  arch := (Ban.evalRaw (RingHom.id _)).map f.toReal
  fin p := liftF C p (f.toFinite p)
  weigh := by
    have h := Lat.isTame_evalRaw C.R.W.isTame_actAQ f
    exact (weigh_iff C).mpr h.weight
  rational := by
    obtain ⟨n, hn, g, e⟩ := f.clear_to_integral
    refine ⟨n, hn, dust C g, ?_, fun p => ?_⟩
    · change n • (Ban.evalRaw C.R.W.archAQ).map f = _
      rw [← Functor.map_nsmul, ← e]
      rfl
    · rw [← map_nsmul, ← Proj.Hom.toFinite_nsmul, ← e]
      exact liftF_test C p _ _ fun k => P2.Realization.TestF.finite C.R p k g

lemma mild_dust (f : X ⟶ Y) : Mild (dust C f).arch :=
  (qDust C f.rational).weigh

variable (X) in
lemma sand_split : (sand C X).Split (sandstone C) := by
  apply sand_layered
  refine ⟨.const .., .const .., ?_⟩
  exact Lat.plotOf_tame_basic_iff.mpr (.of_finite fun _ => C.R.W.isTame_actA _)

end BSD.P5.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
