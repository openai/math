module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondMount
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPackedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeForgeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds

-- internal

/-!
# Homes and decks

Use remote wedge barriers to fit both a compact box off axis and
the station profile. Gives the deck for launching focused waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
public section
noncomputable section

open Set Filter Topology Wedge
variable {c : Source.Config} [c.Ready]
variable {s : Station c} {box : Set (X 3)} {F : Forge} {u : ℝ}

/-- All sufficiently distant forge widths automatically afford the profiles. -/
theorem Good.homes (hs : s.Good) (hc : IsCompact box)
    (ho : ∀ x ∈ box, X.tail x ≠ 0) :
    ∃ A : ℝ, ∀ F : Forge, s.Engine F → A ≤ F.upper → F.lower ≤ -A → s.Home F box := /-impl-/ by
  let K := box ∪ tsupport s.profile
  have kc : IsCompact K := hc.union hs.profile.compact
  have kn : ∀ x ∈ K, X.tail x ≠ 0 := fun x hx => hx.elim (ho x) (hs.profile.offAxis x)
  have w := hs.source.weights
  have cp := w.rho_reg.continuous.comp X.continuous_tail
  have cr : ContinuousOn (fun x => x 0 / rho s.v (X.tail x)) K :=
    (continuous_apply 0).continuousOn.div cp.continuousOn
      (fun x hx => (w.rho_pos.mpr (kn x hx)).ne')
  obtain ⟨B, hB⟩ := kc.exists_bound_of_continuousOn cr
  refine ⟨B + 2, fun F hF hu hl => ⟨hF, hc, fun x hx => ⟨kn x hx, ?_⟩⟩⟩
  change (F.lower + 1) * rho F.b (X.tail x) ≤ x 0 ∧ x 0 ≤ (F.upper - 2) * rho F.b (X.tail x)
  have pos := w.rho_pos.mpr (kn x hx)
  rw [hF.rates, ← le_div_iff₀ pos, ← div_le_iff₀ pos]
  obtain ⟨l, r⟩ := abs_le.mp (hB x hx)
  constructor <;> linarith only [l, r, hu, hl]

-- begin internal

private lemma Good.exists_home_small (hs : s.Good) (hc : IsCompact box)
    (ho : ∀ x ∈ box, X.tail x ≠ 0) {ε} (hε : 0 < ε) :
    ∃ F : Forge, s.Home F box ∧ F.patch < ε := by
  obtain ⟨A, a⟩ := hs.homes hc ho
  obtain ⟨u, h, hu⟩ := (hs.winds.engine.and (eventually_ge_atTop A)).exists
  have hp : ∀ᶠ p in 𝓝[>] (0 : ℝ), p < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)
  have hl : min (-A) (-2) < -1 := (min_le_right ..).trans_lt (by norm_num)
  obtain ⟨_, hp, F, rfl, l, rfl, g⟩ := (hp.and (h _ hl)).exists
  exact ⟨F, a F g hu (l.trans_le (min_le_left ..)), hp⟩

-- end internal

theorem Good.exists_home (hs : s.Good) (hc : IsCompact box)
    (ho : ∀ x ∈ box, X.tail x ≠ 0) :
    ∃ F : Forge, s.Home F box := /-impl-/ by
  obtain ⟨F, h, -⟩ := hs.exists_home_small hc ho zero_lt_one
  exact ⟨F, h⟩

omit [c.Ready] in
lemma Home.packed_at (h : s.Home F box) (hu : F.upper ≤ u) (δ : ℝ)
    {x} (hx : x ∈ box ∪ tsupport s.profile) : Veil.Packed (F.drum u δ) x := /-impl-/ by
  obtain ⟨p, hl, hr⟩ := h.packed x hx
  have w : Weights F.b := h.engine.standard.sound.weights
  exact ⟨p, hl, hr.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hu _) (w.rho_nonneg _))⟩

set_option linter.unusedSectionVars false in -- preserve [c.Ready] signature
theorem Home.fits (h : s.Home F box) (hu : F.upper ≤ u) (δ : ℝ)
    {E : Type} [Zero E] (φ : X 3 → E) (hφ : tsupport φ ⊆ box ∪ tsupport s.profile) :
    Tail.Fits (F.drum u δ) φ := /-impl-/
  fun _ hx => (h.packed_at hu δ (hφ hx)).2

set_option linter.unusedSectionVars false in -- preserve [c.Ready] signature
theorem Home.deck (h : s.Home F box) (hs : s.Good)
    (hu : u ∈ Ico F.upper (2 * F.upper)) {δ : ℝ} (hd : δ ∈ Ioo 0 F.top) :
    s.Deck (F.drum u δ) := /-impl-/ by
  have n := h.engine.nest u ⟨hu.1, hu.2.le⟩ δ ⟨hd.1, hd.2.le⟩
  have fit := Tail.fitsLow_of_packed (fun _ => h.packed_at hu.1 δ) n.sound subset_union_right
  refine ⟨hs, n, fit, F.drum (2*F.upper) F.top, ?_, h.engine.nest _ ⟨hu.1.trans hu.2.le, le_rfl⟩
    _ ⟨h.engine.top, le_rfl⟩⟩
  exact ⟨⟨rfl, rfl, rfl⟩, hu.2.le, pow_le_pow_left₀ hd.1.le hd.2.le 2,
    (h.engine.shrink hu.1 hu.2 le_rfl hd.1 hd.2 le_rfl).2.2⟩

/-- Get a deck affording prescribed comoving records, even for
an arbitrarily small barrier patch in aligned space. -/
theorem Good.exists_home_deck (hs : s.Good) (hc : IsCompact box)
    (ho : ∀ x ∈ box, X.tail x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ D, s.Deck D ∧ D.patch < ε ∧ ∀ x ∈ box ∪ tsupport s.profile, Veil.Packed D x := /-impl-/ by
  obtain ⟨F, h, hp⟩ := hs.exists_home_small hc ho hε
  obtain ⟨δ, hδ⟩ := nonempty_Ioo.mpr h.engine.top
  exact ⟨_, h.deck hs ⟨le_rfl, by linarith only [h.engine.upper]⟩ hδ, hp,
    fun _ => h.packed_at le_rfl δ⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
