module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Travel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Penny
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Dot

/-!
# Linear needles from compatible perch sections
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC Scale Horizontal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {I : Batch}
variable {F : Fabric R (HD I K)} {Z : Type} [AddCommGroup Z] [Module R Z]

/-- Pairwise waiver for every pair of distinct place cuts on the given axis. -/
structure LooseMesh (F : Fabric R (HD I K)) (x : ℕ) (aux : Place ℚ → Place ℚ) : Prop where
  aside (v) : v ≠ aux v
  waive {v w h k} : v ≠ w → 0 ≤ h → 0 ≤ k → F.Waive {pun x v h} (pun x w k)

namespace LooseMesh

variable {x : ℕ} {aux : Place ℚ → Place ℚ} {h k : HB I}
variable (m : F.LooseMesh x aux)
variable (S : Finset (Place ℚ))

include m

lemma waivePerch (v) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    F.Waive {pun x v h} (perch x aux v k) :=
  m.waive (m.aside v) (zero_le_one.trans hh) (sub_nonneg.mpr hk)

lemma net (hh : 1 ≤ h) :
    F.Netpins (badge S x h) (fun v : S => pun x v h) (fun v => perch x aux v h) where
  eq := by rw [← sum_pun, ← S.sum_attach]; simp
  nonneg _ := pun_nonneg (zero_le_one.trans hh)
  waive _ _ ne := m.waive (Subtype.coe_injective.ne ne) (zero_le_one.trans hh)
    (zero_le_one.trans hh)
  raise _ := m.waivePerch _ hh hh

variable (f : ∀ v h, Z →ₗ[R] F.W (perch x aux v h))

open Classical in
def spray (h : HB I) : Z →ₗ[R] (F.slot {badge S x h} 0).cycles 0 :=
  if hh : 1 ≤ h then
    (m.net S hh).weave.comp (LinearMap.pi fun v => f v h)
  else 0

variable (z : Z)

def pin : Needle F S aux x where
  jet h := m.spray S f h z
  pivot v h := f v h z

def fund (h) : Z →ₗ[R] (F.slot ∅ (-badge S x h)).H 1 :=
  (barb F _).comp (m.spray S f h)

lemma fund_pin (h) : m.fund S f h z = (m.pin S f z).tail h := rfl

lemma sight (hh : 1 ≤ h) (v : S) :
    F.Sight (m.spray S f h z) (pun x v h) (f v h z) := by
  rw [spray, dite_eq_left hh]
  exact (m.net S hh).weave_sight _ v

lemma fits
    (gap : ∀ v {h k}, 1 ≤ h → h ≤ k →
      (f v k z).val - (f v h z).val ∈ F.W (perch x aux v k - pun x v h)) :
    (m.pin S f z).Fits where
  match_pivot hh _ hv := m.sight S f z hh ⟨_,hv⟩
  compat hh hk e := by
    have ok := hh.trans hk
    refine (m.net S hh).ext_sight ?_ (m.sight S f z hh)
    intro v
    exact (m.sight S f z ok v).lower ((m.net S hh).nonneg v) (pun_mono hk)
      ((m.net S ok).part_le v) (perch_nonneg hh) (pun_mono (sub_le_sub_right hk _))
      (m.waivePerch v hh ok).monic (gap v hh hk) e

lemma dot (p : F.Spin) (hh : 1 ≤ h)
    (fixed : ∀ v, (p.mix I.e).f (f v h z).val = (f v h z).val) :
    m.fund S f h z ∈ p.dot _ _ _ := by
  rw [Spin.mem_dot]
  have b : 0 ≤ (badge S x h : HD I K) := badge_nonneg (zero_le_one.trans hh)
  change (p.act I.e _ _).H 1 (barb F _ (m.spray S f h z)) = barb F _ _
  rw [← barb_map F b b _ (p.act I.e _ _) (p.act I.e _ _)
    (fun _ => (p.act_up _ .e .e .e _).symm) (fun _ => (p.act_res _ .e .e _).symm)]
  congr 1
  apply (m.net S hh).ext_sight _ (m.sight S f z hh)
  intro v e
  apply Subtype.ext
  change e.map.f ((p.act I.e _ _).f _) = _
  rw [← p.act_to e .e .e .e .e,
    show e.map.f _ = _ from congrArg Subtype.val (m.sight S f z hh v e)]
  change (p.act I.e _ _).f ((F.rf _ _).f _) = (F.rf _ _).f _
  rw [p.act_rf .e .e]
  exact congrArg _ (Subtype.ext (fixed v))

end LooseMesh
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
