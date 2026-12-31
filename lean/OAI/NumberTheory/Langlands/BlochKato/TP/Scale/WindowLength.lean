module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Torque

/-!
# Length of a window fed by finite-stage costs
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

open Filter
open scoped ENNReal Topology

theorem Window.length_from {E : Point} {V X : Type} [AddCommGroup V] [Module E.R V]
    [AddCommGroup X] [Module E.R X]
    {B : Ball E.R V} (W : Window B X) (S : Submodule E.R V)
    (hi : B.b topCut ⊔ S = ⊤) (lo : B.b topCut ⊓ S = B.b 1) :
    E.length X = E.h Set.univ (S : Set V) := by
  have k : (LinearMap.ker W.π : Set (B.b topCut)) = (B.b topCut).subtype ⁻¹' (S : Set V) := by
    ext x
    change W.π x = 0 ↔ x.val ∈ S
    rw [W.eq_zero, ← lo, Submodule.mem_inf, and_iff_right x.property]
  have e := E.length_range W.π
  rw [LinearMap.range_eq_top.mpr W.surj,E.length_top,k,
    (E.equivar_linearMap _).h_preimage] at e
  rw [Set.image_univ] at e
  change E.length X = E.h ((B.b topCut).subtype.range : Set V) _ at e
  rw [Submodule.range_subtype] at e
  rw [e, ← E.h_sup_left, hi]
  rfl

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}}
variable (T : Transfer src κ) {V : ℕ → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module (src i).R (V i)]
    {P : ∀ i, ℝ → Set (V i)} {X : Type} [AddCommGroup X] [Module T.target.R X]

theorem Gauge.tendsto_length (h : Gauge src P) (hc : Clean (T.hz V)) (hs : Short (T.hz V))
    {p : ℕ} (hp : 1 < p) (W : Window (h.ball T) X) :
    Tendsto (fun i => weight i * (src i).h Set.univ {x : V i | ∃ y, level p i • y = x})
      uf.f (𝓝 (T.target.length X)) := by
  rw [W.length_from (T.hz V (Level p)).range ((h.ball T).level_cover hs hp)
      ((h.level_ker T hc hp).trans (h.one_eq T hs).symm)]
  rw [Level,T.hz_cls, ← T.submodule_range]
  simp only [natCast_zsmul]
  let A (i) := (level p i • (LinearMap.id : V i →ₗ[(src i).R] V i)).range
  rw [T.coe_submodule]
  have e (i) : {x : V i | ∃ y, level p i • y = x} = (A i : Set (V i)) := by
    ext x; rfl
  have z := T.tendsto_h (Eventually.of_forall fun _ => Point.stable_univ)
    (Point.Transfer.submoduleStable A)
  rw [T.set_univ] at z
  simp_rw [e]
  exact z
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
