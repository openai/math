module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop.Booking
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTies
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeLockSteps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTropic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Baseline isotropy payoff

Reflecting synthesis. We compare gaps and folded radiation against
repeating data predicted by the frozen prescription. This comparison
lets us average radiation and use cyclic Fourier cancellation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZRead KArith

section
open ZoomCalc Angle Mem Lock WGeo Arithmetic

variable [Request] [Design] [Block] [Loom]

/-! ## Prefix splits -/

section

def lead (f : Site → K) (i : Site) : K :=
  ∫ᶻ k, (if k < i then f k else 0) ∂siteZ

def pile (f : Site → K) (r : K) : K :=
  ∫ᶻ j, f (cell r j) ∂intraZ

def prior (f : Site → K) (r : K) : K :=
  ∫ᶻ s, (if s < r then pile f s else 0) ∂copyZ

def part (f : Site → K) (r j : K) : K :=
  ∫ᶻ k, (if k < j then f (cell r k) else 0) ∂intraZ

theorem lead_patch (i : Site) : Patch Set.univ (fun k => k < i) :=
  Patch.lt Site.lifts_val (.const _) (fun k _ => k.int) (fun _ _ => i.int)

variable {r s j k : K} {f : Site → K}

theorem prior_patch (hr : IntK r) : Patch copyZ.set (fun s => s < r) :=
  Patch.lt .id (.const _) (fun _ h => (mem_copyZ.mp h).1) (fun _ _ => hr)

theorem part_patch (hj : IntK j) : Patch intraZ.set (fun k => k < j) :=
  Patch.lt .id (.const _) (fun _ h => (mem_intraZ.mp h).1) (fun _ _ => hj)

variable [GridLaw]

theorem lifts_inner (l : Lifts f) (hr : r ∈ copyZ.set) :
    LiftsOn (fun j => f (cell r j)) intraZ.set := by
  zread [l, GridLaw.lifts_cell]; exact fun _ h => ⟨hr, h⟩

theorem cell_lt (hr : r ∈ copyZ.set) (hs : s ∈ copyZ.set)
    (hj : j ∈ intraZ.set) (hk : k ∈ intraZ.set) (h : s < r) :
    cell s k < cell r j := by
  have d := (mem_copyZ.mp hs).1.add_one_le (mem_copyZ.mp hr).1 h
  have p := mul_le_mul_of_nonneg_left d intra_pos.le
  rw [mul_add, mul_one] at p
  rw [← Site.coe_lt_coe, GridLaw.cell_val hr hj, GridLaw.cell_val hs hk]
  karith [p, (mem_intraZ.mp hj).2.1, (mem_intraZ.mp hk).2.2]

variable [IntegrationTheory]

theorem lead_split (l : Lifts f) (hr : r ∈ copyZ.set) (hj : j ∈ intraZ.set) :
    lead f (cell r j) = f 0 + (prior f r + part f r j) := by
  have sing : (∫ᶻ s, (if s = r then part f r j else 0) ∂copyZ) = part f r j :=
    (gridBoxZ_eq_single hr (fun _ _ n => ite_eq_right n)).trans (ite_eq_left rfl)
  have p : 0 < cell r j := lt_of_le_of_ne (cell r j).nonneg (GridLaw.cell_ne hr hj).symm
  rw [lead, GridLaw.site_sum ((lead_patch _).ite (LiftsOn.mono l (Set.subset_univ _)) (.const _)), ite_eq_left p, prior,
    ← sing, ← integralZ_add]
  congr 1
  apply integralZ_congr; intro s hs; dsimp only
  rcases lt_trichotomy s r with h|rfl|h
  · rw [ite_eq_left h, ite_eq_right h.ne, add_zero]
    exact integralZ_congr fun _ hk => ite_eq_left (cell_lt hr hs hj hk h)
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add, part]
    apply integralZ_congr; intro k hk
    simp only [← Site.coe_lt_coe, GridLaw.cell_val hs hk, GridLaw.cell_val hr hj,
      add_lt_add_iff_left]
  · rw [ite_eq_right h.not_gt, ite_eq_right h.ne', zero_add]
    exact (integralZ_congr (g := fun _ => 0) fun _ hk =>
      ite_eq_right (cell_lt hs hr hk hj h).not_gt).trans (by simp)

variable [GenericTheory]

theorem lifts_pile (l : Lifts f) : LiftsOn (pile f) copyZ.set := by
  have l' := LiftsOn.comp l GridLaw.lifts_cell (fun _ _ => trivial)
  exact LiftsOn.integralZ_finite l'

theorem lifts_part (l : Lifts f) (hr : r ∈ copyZ.set) :
    LiftsOn (part f r) intraZ.set := by
  unfold part; apply LiftsOn.integralZ_finite
  exact (Patch.lt (.snd .id) (.fst .id) (fun _ h => (mem_intraZ.mp h.2).1)
    (fun _ h => (mem_intraZ.mp h.1).1)).ite
    ((lifts_inner l hr).comp (.snd .id) fun _ h => h.1.2) (.const _)

omit [GridLaw] in
theorem prior_const (hr : r ∈ copyZ.set) (a : K) :
    (∫ᶻ s, (if s < r then a else 0) ∂copyZ) = r * a := by
  obtain ⟨i, p, u⟩ := mem_copyZ.mp hr
  have e := digit_slice (f := fun _ => a) Loom.R_int .zero i le_rfl
    (zero_add r) (by karith [u]) (.const a) fun _ _ _ => rfl
  rw [integralZ_const, grid_mass_zero i p, smul_eq_mul] at e
  refine Eq.trans (integralZ_congr fun s hs => ?_) e
  simp only [(mem_copyZ.mp hs).2.1, true_and]

theorem price_part {p} (l : Lifts f) (hp : Price p f)
    (hr : r ∈ copyZ.set) (i : IntK j) :
    Price ((-Jj + c 65) + p) (part f r j) := by
  unfold part
  apply price_integralZ_finite
  · rw [intraZ_mass]; zprice [half_exact]
  · exact (part_patch i).ite ((lifts_inner l hr).mono fun _ h => h.1) (.const _)
  · intro k _; split; exact hp _; exact .zero

end

/-! ## Radiation helpers -/

attribute [local zread] Reads.ks3_inv Reads.ks2_rotate Reads.ks3_az ZMerge.reads_sum

section

abbrev Signal (f : Site → KS2 → K) := Lifts (fun p : Site × KS2 => f p.1 p.2)

variable {f : Site → KS2 → K} {g : KS2 → K}

theorem Signal.left (h : Signal f) (i : Site) : Lifts (f i) := by zread [h]

theorem Signal.right (h : Signal f) (x : KS2) : Lifts (fun i => f i x) := by zread [h]

variable [GridLaw]

theorem nc_price {p} (l : Lifts g) (h : ∃ b, ∀ x, Price p (g x - b)) :
    Price p (nc g) := by
  obtain ⟨b, hb⟩ := h
  have v := GridLaw.price_nc l (.const 0) (p := p) ⟨b, by simpa using hb⟩
  simpa [show nc (fun _ => 0) = 0 by funext x; simp [nc]] using v

theorem nc_price_basic {p} (l : Lifts g) (h : Price p g) :
    Price p (nc g) :=
  nc_price l ⟨0, fun x => by rw [sub_zero]; exact h x⟩

omit [GridLaw] in
theorem Signal.muted [KBridgeTheory] [GenericTheory] (h : Signal f) :
    Signal (fun i => nc (f i)) := by
  unfold Signal nc; zread [h]

omit [GridLaw] in
theorem Signal.folded [IntegrationTheory] [GenericTheory] (h : Signal f) :
    Signal (fun i => fold (f i)) := by
  unfold Signal fold; zread [h, lifts_spin]

end

variable [Vapor] [Loft] [Through]

theorem mass_angle {e r x} (h : Sh.Ledger e r x) :
    x.Δ * Vapor.mass x.σ = K.pi := by
  have ne := h.Δ_pos.ne'
  unfold Sh.Δ Vapor.spacing at ne ⊢
  exact div_mul_cancel₀ _ (fun z => ne (by rw [z, div_zero]))

theorem gap_angle {e r x} (h : Sh.Ledger e r x) :
    x.Δ * integralZ siteZ x.gap = K.pi :=
  (congrArg (x.Δ * ·) h.output.total).trans (mass_angle h)

variable [HullLaw] [LoftLaws] [RawAD]

theorem base_ledger : Sh.Ledger false baseTier Loft.o :=
  RawAD.ledger (Loft.near base_mem_acres)

theorem lifts_gap : Lifts Loft.o.gap := base_ledger.output.gap_lifts

variable [Script] [ScriptOK] [Palette] [Ice] [IceLaw] [Quality]
  [Book] [Prime] [Foundry] [LoftLinks] [FoundryLaw]
  [GridLaw] [IntegrationTheory] [GenericTheory]

-- Grouped inputs for internal estimates, used only as a whole here.

set_option linter.unusedSectionVars false

/-! ## Frozen gaps -/

theorem visit (i : Site) : Pass (Script.port i) (Script.t i) := by
  refine ⟨ScriptOK.port_admits i, ?_⟩
  by_cases hi : i = 0
  · rw [hi, (ScriptOK.home 0 (.inl (mon_pos _).le)).2]
    exact ⟨by karith, by karith⟩
  · exact (LoftLinks.script hi).2.1

def stride (i : Site) := Ice.mass (Script.port i) (Script.t i)

variable {r j : K}

theorem stride_repeats (hr : r ∈ copyZ.set) (hj : j ∈ intraZ.set) :
    stride (cell r j) = stride (cell 0 j) :=
  congrArg₂ Ice.mass (ScriptOK.repeats _ _ hr hj).1 (ScriptOK.repeats _ _ hr hj).2

theorem lifts_stride : Lifts stride := by
  have h := IceLaw.lifts.comp (LiftsOn.pair ScriptOK.lifts_port ScriptOK.lifts_t)
    (fun i _ => ⟨(visit i).admit, (visit i).time⟩)
  exact h

theorem price_stride : Price 0 stride := by
  intro i
  have h : stride i ∈ pond := (visit i).mass
  exact (show Price 0 (1.2:K) by zprice []).of_abs_le
    (by rw [abs_of_pos (pond_pos h), abs_of_pos (by karith)]; exact h.2)

theorem gap_diff_rough (i : Site) :
    Price (-0.005*Jj) (Loft.o.gap i - stride i) := by
  zprice [base_ledger.gap i, price_stride i]

theorem gap_diff_fine (i : Site) (n : i ≠ 0)
    (far : mon (-0.7*Jj) ≤ Script.inset i) :
    Price (0.02*Jj) (Loft.o.gap i - stride i) := by
  rw [Sh.gap, LoftLinks.σ, LoftLinks.f]
  exact (FoundryLaw.gap i n far).mono (by price [])

theorem gap_pile (hr : r ∈ copyZ.set) :
    Price (-0.981*Jj) (pile Loft.o.gap r - pile stride 0) := by
  have eq : pile stride r = pile stride 0 := integralZ_congr (fun _ h => stride_repeats hr h)
  rw [← eq, pile, pile, ← integralZ_sub]
  exact Quality.edges _ hr _
    ((lifts_inner lifts_gap hr).sub (lifts_inner lifts_stride hr))
    (fun _ _ => gap_diff_rough _)
    fun _ h => gap_diff_fine _ (GridLaw.cell_ne hr h)

theorem gap_part (hr : r ∈ copyZ.set) (i : IntK j) :
    Price (-0.981*Jj) (part Loft.o.gap r j - part stride 0 j) := by
  have eq : part stride r j = part stride 0 j :=
    integralZ_congr (fun _ h => by simp only [stride_repeats hr h])
  rw [← eq, part, part, ← integralZ_sub]
  simp only [ite_sub_ite, sub_self]
  refine Quality.edges _ hr _
    ((part_patch i).ite (((lifts_inner lifts_gap hr).sub (lifts_inner lifts_stride hr)).mono
      (fun _ h => h.1)) (.const _)) ?_ ?_
  · intro k _; split; exact gap_diff_rough _; exact .zero
  · intro k h d; split; exact gap_diff_fine _ (GridLaw.cell_ne hr h) d; exact .zero

theorem copy_price_mass : Price (-(c 65 : ℝ)) copyZ.mass :=
  copyZ_mass ▸ Loom.R_price.price

theorem gap_prior (hr : r ∈ copyZ.set) :
    Price (-(c 65 : ℝ) + -0.981*Jj) (prior Loft.o.gap r - r * pile stride 0) := by
  rw [prior, ← prior_const hr, ← integralZ_sub]
  simp only [ite_sub_ite, sub_self]
  refine price_integralZ_finite copy_price_mass
    ((prior_patch (mem_copyZ.mp hr).1).ite (((lifts_pile lifts_gap).sub (.const _)).mono
      (fun _ h => h.1)) (.const _)) ?_
  intro k h; split; exact gap_pile h; exact .zero

theorem gap_total :
    Price (-(c 65 : ℝ) + -0.981*Jj) (integralZ siteZ Loft.o.gap - Loom.R * pile stride 0) := by
  have eq : (∫ᶻ _, pile stride 0 ∂copyZ) = Loom.R * pile stride 0 := by
    rw [integralZ_const, copyZ_mass, smul_eq_mul]
  rw [GridLaw.site_sum lifts_gap, ← eq, add_sub_assoc, ← integralZ_sub]
  exact Price.add ((base_ledger.gap 0).price.mono (by price []))
    (price_integralZ_finite copy_price_mass ((lifts_pile lifts_gap).sub (.const _))
      fun _ h => gap_pile h)

/-- The repeated intra-motif phase. -/
def phase (j : K) := Loft.o.Δ * part stride 0 j

theorem lifts_phase : LiftsOn phase intraZ.set :=
  LiftsOn.mul (.const _) (lifts_part lifts_stride zero_copyZ)

theorem phase_price (hj : IntK j) : Price (c 65) (phase j) := by
  unfold phase; zprice [base_ledger.Δ, price_part lifts_stride price_stride zero_copyZ hj]

def modelQ (r j : K) := phase j + r*K.pi/Loom.R

theorem q_error (hr : r ∈ copyZ.set) (hj : j ∈ intraZ.set) :
    Price (0.018*Jj) (Loft.o.q (cell r j) - modelQ r j) := by
  have eq : Loft.o.q (cell r j) = Loft.o.Δ * lead Loft.o.gap (cell r j) :=
    base_ledger.output.position _
  rw [eq, lead_split lifts_gap hr hj, modelQ, phase, ← gap_angle base_ledger]
  suffices h : Price (0.018*Jj)
      (Loft.o.Δ * (Loft.o.gap 0 + (prior Loft.o.gap r - r * pile stride 0)
        + (part Loft.o.gap r j - part stride 0 j)
        - (r/Loom.R)*(integralZ siteZ Loft.o.gap - Loom.R * pile stride 0))) by
    rw [mul_sub (r/Loom.R), ← mul_assoc _ Loom.R, div_mul_cancel₀ _ Loom.R_pos.ne'] at h
    convert h using 1; ring
  obtain ⟨_, p, u⟩ := mem_copyZ.mp hr
  have v := Loom.R_price.price.of_abs_le (a := r) (by
    rw [abs_of_nonneg p, abs_of_pos Loom.R_pos]; karith [u])
  zprice [base_ledger.Δ, base_ledger.gap 0, gap_prior hr, gap_part hr (mem_intraZ.mp hj).1,
    v, Loom.R_price, gap_total]

theorem position_cell (hr : r ∈ copyZ.set) (hj : j ∈ intraZ.set) :
    Price (c 65) (Loft.o.q (cell r j) - midpoint r) := by
  rw [← sub_add_sub_cancel (Loft.o.q _) (modelQ r j)]
  refine Price.add ((q_error hr hj).mono (by price [])) ?_
  rw [modelQ, midpoint, mul_add, mul_comm K.pi r, add_div, add_comm (r*K.pi/Loom.R),
    add_sub_add_right_eq_sub]
  zprice [phase_price (mem_intraZ.mp hj).1, Loom.R_price]

theorem position (i : Site) (n : i ≠ 0) :
    Price (c 65) (Loft.o.q i - midpoint (copy i)) := by
  simpa only [GridLaw.cell_local n] using
    position_cell (GridLaw.copy_mem n) (GridLaw.local_mem n)

/-! ## Reflection -/

variable [VaporLaw] [PaletteOK] [FitTheory] [SingleTheory]

def glow (i : Site) := fold (Loft.o.ρ i)

theorem actual_fold (i : Site) (n : i ≠ 0) :
    glow i = fold (torch (Script.port i) (Script.t i) (Foundry.mass i) 0) := by
  rw [glow, LoftLinks.ρ n]
  exact (visit i).folded (LoftLinks.script n).2.2 i.int

theorem mirror (i l : Site) (h : (i : K) + l = Loom.N + 1) :
    Loft.o.q i + Loft.o.q l = K.pi ∧ glow i = glow l := by
  have ni : i ≠ 0 := by
    rintro rfl; rw [Site.coe_zero] at h; karith [h, l.le_N]
  have nl : l ≠ 0 := by
    rintro rfl; rw [Site.coe_zero] at h; karith [h, i.le_N]
  have eq : i.flip = l := by
    rw [Site.flip, ite_eq_right ni, ← h, add_sub_cancel_left, Site.pick_val]
  constructor
  · have e := (VaporLaw.flip base_ledger.input.weights i).2 ni
    have pal : Loft.o.σ ∘ Site.flip = Loft.o.σ := by
      rw [LoftLinks.σ]; exact funext FoundryLaw.palindrome
    rw [pal, eq] at e
    rw [Sh.q, LoftLinks.f, e, sub_add_cancel]
  · have w := FoundryLaw.palindrome i
    rw [eq] at w
    obtain ⟨p, t⟩ := ScriptOK.palindrome i l h
    rw [actual_fold i ni, actual_fold l nl, w, p, t]

/-! ## Lamp and its mold

The folded nonconstant radiation and its repeated model.
-/

variable [KBridgeTheory]

def lamp (i : Site) := nc (glow i)

def mold (i : Site) := nc (fold (share i))

theorem signal_actual : Signal Loft.o.ρ := base_ledger.lifts

theorem signal_share : Signal share := by
  change Signal (fun i => torch (Script.port i) (Script.t i) (stride i) 0)
  unfold Signal
  exact lifts_torch (fun z _ => visit z.1) (fun z _ => (visit z.1).mass)
    (by zread [ScriptOK.lifts_port]) (by zread [ScriptOK.lifts_t]) (by zread [lifts_stride])
    (.const _) (.snd .id)

theorem signal_glow : Signal glow := signal_actual.folded

theorem signal_lamp : Signal lamp := signal_glow.muted

theorem signal_mold : Signal mold := signal_share.folded.muted

theorem price_lamp (i : Site) : Price (-c 41) (lamp i) :=
  nc_price_basic (signal_glow.left i)
    (GridLaw.price_fold (signal_actual.left i) (base_ledger.density i))

theorem price_mold (i : Site) : Price (-c 33) (mold i) :=
  nc_price_basic (signal_share.folded.left i)
    (GridLaw.price_fold (signal_share.left i) ((visit i).price (visit i).mass 0))

theorem mold_repeats (hr : r ∈ copyZ.set) (hj : j ∈ intraZ.set) :
    mold (cell r j) = mold (cell 0 j) := by
  obtain ⟨p, t⟩ := ScriptOK.repeats _ _ hr hj
  unfold mold share
  rw [p, t]

theorem lamp_fine (i : Site) (n : i ≠ 0) (far : mon (-0.7*Jj) ≤ Script.inset i) :
    Price (0.025*Jj) (lamp i - mold i) := by
  have s := (LoftLinks.script n).2.2
  have v := (visit i).lip s (visit i).mass (FoundryLaw.freeze i n far) 0
  have l : Lifts (torch (Script.port i) (Script.t i) (Foundry.mass i) 0) :=
    lifts_torch (fun _ _ => visit i) (fun _ _ => s)
      (.const _) (.const _) (.const _) (.const _) .id
  have w : Price (0.025*Jj) (glow i - fold (share i)) := by
    rw [actual_fold i n, ← fold_sub]
    exact GridLaw.price_fold (LiftsOn.sub l (signal_share.left i)) (v.mono (by price []))
  refine GridLaw.price_nc (signal_glow.left i) (signal_share.folded.left i)
    ⟨0, fun x => ?_⟩
  rw [sub_zero]; exact w x

theorem mold_balance (hr : r ∈ copyZ.set) :
    Price (0.005*Jj) (intraAvg mold r) := by
  change Price _ (intraAvgNC (fun i => fold (share i)) r)
  rw [← GridLaw.nc_intra signal_share.folded hr, ← GridLaw.fold_intra signal_share hr]
  have l : Lifts (intraAvg share r) := by
    zread [GridLaw.lifts_intra signal_share]
    exact fun _ _ => ⟨hr, trivial⟩
  apply nc_price (GridLaw.lifts_fold l)
  obtain ⟨a, w⟩ := Quality.frozenIso _ hr
  refine ⟨a / (2*half), fun x => ?_⟩
  unfold intraAvg copyMean fold
  simp only [div_eq_mul_inv, integralZ_mul_const, ← sub_mul]
  unfold fold at w
  specialize w x
  dsimp only at w
  zprice [w, half_exact]

theorem lamp_cost (hr : r ∈ copyZ.set) (x : KS2) {f : K → K}
    (l : LiftsOn f intraZ.set) (u : ∀ j ∈ intraZ.set, Price 0 (f j)) :
    Price (-0.981*Jj) (∫ᶻ j, f j * (lamp (cell r j) x - mold (cell r j) x) ∂intraZ) := by
  refine Quality.edges _ hr _ (l.mul ((lifts_inner (signal_lamp.right x) hr).sub
    (lifts_inner (signal_mold.right x) hr))) (fun j hj => ?_) (fun j hj far => ?_)
  · zprice [u j hj, price_lamp (cell r j) x, price_mold (cell r j) x]
  · exact ((u j hj).mul (lamp_fine _ (GridLaw.cell_ne hr hj) far x)).mono (by price [])

theorem lamp_balance (hr : r ∈ copyZ.set) :
    Price (0.005*Jj) (intraAvg lamp r) := by
  rw [← sub_add_cancel (intraAvg lamp r) (intraAvg mold r)]
  refine Price.add ?_ (mold_balance hr)
  intro x
  rw [Pi.sub_apply, intraAvg, intraAvg, copyMean, copyMean, ← sub_div, ← integralZ_sub]
  have v := lamp_cost hr x (.const 1) (fun _ _ => .one)
  simp only [one_mul] at v
  rw [div_eq_mul_inv]
  exact (v.mul (show Price (-(-Jj+c 65)) (2*half)⁻¹ by zprice [half_exact])).mono (by price [])

theorem isotropic (hr : r ∈ copyZ.set) :
    Price (0.004*Jj) (fold (intraAvgNC Loft.o.ρ r)) := by
  have l : Lifts (intraAvg Loft.o.ρ r) := by
    zread [GridLaw.lifts_intra signal_actual]
    exact fun _ _ => ⟨hr, trivial⟩
  rw [← GridLaw.nc_intra signal_actual hr, GridLaw.fold_nc l, GridLaw.fold_intra signal_actual hr,
    GridLaw.nc_intra signal_actual.folded hr]
  exact (lamp_balance hr).mono (by price [])

end

section
open ZoomCalc MomentVec
attribute [local zread] Reads.ks3_inv Reads.ks2_rotate Reads.ks3_az ZMerge.reads_sum

/-! ## Moment labels -/

section
variable [Zoom]

abbrev spike : K := cap + 1

structure Mode (k : K) : Prop where
  adm : Allowed k
  ne : k ≠ spike

theorem cap_nonneg : 0 ≤ cap := by
  unfold cap
  by_contra! h
  karith [mon_pos (-3), K.lt_floor_add_one (mon (-3)), (IntK.floor _).add_one_le .zero h]

theorem cap_price : Price (-3) cap :=
  Price.of_mon (by rw [abs_of_nonneg cap_nonneg]; exact K.floor_le _)

theorem cap_int : IntK cap := .floor _

theorem spike_pos : 0 < spike := add_pos_of_nonneg_of_pos cap_nonneg one_pos

theorem spike_allowed : Allowed spike :=
  ⟨cap_int.add .one, (neg_nonpos.mpr cap_nonneg).trans spike_pos.le, le_rfl⟩

theorem spike_weight (x : K) : weight spike x = -K.cos x / K.sin x := by
  rw [weight, ite_eq_right (not_not.mpr spike_allowed), ite_eq_left rfl, K.cos_neg, K.sin_neg, div_neg,
    neg_div]

theorem mode_zero : Mode 0 :=
  ⟨⟨.zero, neg_nonpos.mpr cap_nonneg, spike_pos.le⟩, spike_pos.ne⟩

variable {k : K}

theorem Mode.form (h : Mode k) (x : K) :
    weight k x = if k < 0 then K.sin (2 * -k * x) else K.cos (2 * k * x) := by
  rw [weight, ite_eq_right (not_not.mpr h.adm), ite_eq_right h.ne]

theorem zero_mode (x : K) : weight 0 x = 1 := by simp [mode_zero.form]

theorem Mode.bound (h : Mode k) : |k| ≤ cap :=
  abs_le.mpr ⟨h.adm.2.1, add_le_add_iff_right 1 |>.mp
    (h.adm.1.add_one_le spike_allowed.1 (lt_of_le_of_ne h.adm.2.2 h.ne))⟩

theorem Mode.cost (h : Mode k) : Price (-3) k :=
  cap_price.of_abs_le (by rw [abs_of_nonneg cap_nonneg]; exact h.bound)

theorem Mode.price (h : Mode k) (x : K) : Price 0 (weight k x) := by
  rw [h.form]; split <;> zprice []

theorem Mode.lip (h : Mode k) {x y : K} {p} (v : Price p (x - y)) :
    Price (p - 3) (weight k x - weight k y) := by
  rw [h.form, h.form]
  split
  · apply Price.sin_sub; rw [← mul_sub]; zprice [h.cost, v]
  · apply Price.cos_sub; rw [← mul_sub]; zprice [h.cost, v]

theorem Mode.lifts (h : Mode k) : Lifts (weight k) := by
  change Lifts (fun x => weight k x)
  simp only [h.form]; split <;> zread

end

variable [Request] [Design] [Block] [Loom]
variable {q : Site → K} {k : K}

theorem dial_sin (d : Dial q) (i : Site) :
    i.steps 0 / Loom.N / 20 ≤ |K.sin (q i)| := by
  simpa only [d.zero, sub_zero] using (d.sin i 0).1

theorem dial_ne (d : Dial q) {i : Site} (n : i ≠ 0) : K.sin (q i) ≠ 0 :=
  abs_pos.mp ((div_pos (div_pos (Site.steps_pos n) Loom.N_pos) (by karith)).trans_le
    (dial_sin d i))

theorem ordinary_patch : Angle.Patch Set.univ (fun i : Site => i ≠ 0) := by
  simp only [Ne, ← Site.coe_injective.eq_iff]
  exact (Angle.Patch.eq Site.lifts_val (.const _) (fun i _ => i.int)
    (fun _ _ => Site.int _)).not

theorem lifts_weight_q (h : Allowed k) (d : Dial q) : Lifts (fun i => weight k (q i)) := by
  by_cases n : k = spike
  · subst k
    simp only [spike_weight]
    apply ordinary_patch.glue
    · zread [d.lifts]; exact fun _ u => dial_ne d u.2
    · exact (LiftsOn.const 0).congr (fun i hi => by
        have : i = 0 := not_not.mp hi.2
        simp [this, d.zero])
  · zread [Mode.lifts ⟨h, n⟩, d.lifts]

/-! ## Cyclic cancellation -/

section
variable [IntegrationTheory]

theorem cycle_sin {n : K} (hn : IntK n) (p : Price (-3) n) (ne : n ≠ 0) (t : K) :
    (∫ᶻ r, K.sin (t + 2 * n * (r*K.pi/Loom.R)) ∂copyZ) = 0 := by
  let s := n*K.pi/Loom.R
  have ns : s ≠ 0 := div_ne_zero (mul_ne_zero ne K.pi_ne_zero) Loom.R_pos.ne'
  have small : |s| ≤ K.pi/2 := by
    unfold s
    zprice +sign [p, Loom.R_price, K.pi_pos]
  have sn : K.sin s ≠ 0 := by
    intro z
    have b := K.abs_le_two_abs_sin small
    rw [z, abs_zero, mul_zero] at b
    exact (abs_pos.mpr ns).not_ge b
  let g (r : K) := K.cos (t + 2 * n * (r*K.pi/Loom.R) - s)
  have tel := gridBoxZ_telescope .zero Loom.R_int Loom.R_pos.le
    (show LiftsOn g _ by unfold g; zread; exact Loom.R_pos.ne')
  have endpt : g Loom.R = g 0 := by
    unfold g
    rw [zero_mul, zero_div, mul_zero, add_zero, mul_comm Loom.R,
      mul_div_cancel_right₀ _ Loom.R_pos.ne']
    rw [show t + 2*n*K.pi - s = (t-s) + n*(2*K.pi) by ring,
      K.cos_add_int_mul_two_pi _ hn]
  rw [endpt, sub_self] at tel
  apply mul_left_cancel₀ (mul_ne_zero (show (-2:K) ≠ 0 by karith) sn)
  rw [← integralZ_const_mul, mul_zero]
  refine Eq.trans (integralZ_congr fun r _ => ?_) tel
  dsimp only [g]
  rw [show t + 2*n*((r+1)*K.pi/Loom.R)-s = t + 2*n*(r*K.pi/Loom.R) + s by
        unfold s; ring,
      K.cos_add, K.cos_sub]
  ring

theorem cycle_cos {n : K} (hn : IntK n) (p : Price (-3) n) (ne : n ≠ 0) (t : K) :
    (∫ᶻ r, K.cos (t + 2 * n * (r*K.pi/Loom.R)) ∂copyZ) = 0 := by
  refine Eq.trans (integralZ_congr fun _ _ => ?_) (cycle_sin hn p ne (t + K.pi/2))
  rw [add_right_comm t (K.pi/2), K.sin_add_pi_div_two]

theorem cycle_weight (h : Mode k) (ne : k ≠ 0) (t : K) :
    (∫ᶻ r, weight k (t + r*K.pi/Loom.R) ∂copyZ) = 0 := by
  simp only [h.form, mul_add]
  split
  · exact cycle_sin h.adm.1.neg h.cost.neg (neg_ne_zero.mpr ne) _
  · exact cycle_cos h.adm.1 h.cost ne _

end

/-! ## Odd sums on sites -/

theorem odd_batch [GenericTheory] [SiteTheory] {f : Site → K}
    (l : Lifts f) (z : f 0 = 0)
    (h : ∀ i j : Site, (i:K) + j = Loom.N + 1 → f i = -f j) :
    integralZ siteZ f = 0 := by
  let g (i j : Site) := if (i:K) + j = Loom.N + 1 then f i else 0
  have row (i : Site) : integralZ siteZ (g i) = f i := by
    by_cases n : i = 0
    · simp [g, n, z]
    have u : (0 : K) < i := lt_of_le_of_ne i.nonneg
      (fun e => n (Site.ext e.symm))
    have b := IntK.zero.add_one_le i.int u
    let j : Site := ⟨Loom.N+1-i, (Loom.N_int.add .one).sub i.int, by karith [i.le_N],
      by karith [b]⟩
    have e : (i:K) + j = Loom.N+1 := add_sub_cancel _ _
    refine (siteZ_single j (fun k ne => ite_eq_right fun he => ne (Site.ext
      (add_left_cancel (he.trans e.symm))))).trans (ite_eq_left e)
  have col (j : Site) : (∫ᶻ i, g i j ∂siteZ) = -f j := by
    rw [← row, ← integralZ_neg]
    apply integralZ_congr; intro i _; dsimp only [g]
    rw [add_comm (j:K)]
    split; exact h i j ‹_›; exact (neg_zero).symm
  suffices e : (∫ᶻ i, integralZ siteZ (g i) ∂siteZ) =
      ∫ᶻ j, (∫ᶻ i, g i j ∂siteZ) ∂siteZ by
    simp only [row, col, integralZ_neg] at e; karith [e]
  apply integralZ_swap_finite
  exact (Angle.Patch.eq (by zread [Site.lifts_val]) (.const _)
    (fun p _ => p.1.int.add p.2.int) (fun _ _ => Loom.N_int.add .one)).ite
      (by zread [l]) (.const _)

/-! ## Moment payoff -/

open Mem Lock WGeo

-- Grouped inputs for this stretch, used as a whole.

variable [GenericTheory] [IntegrationTheory] [SiteTheory] [KBridgeTheory]
  [Vapor] [Loft] [Through] [HullLaw] [LoftLaws] [RawAD] [VaporLaw]
  [Script] [ScriptOK] [Palette] [Ice] [IceLaw] [Quality]
  [Book] [Prime] [Foundry] [LoftLinks] [FoundryLaw] [PaletteOK]
  [FitTheory] [SingleTheory] [GridLaw]
set_option linter.unusedSectionVars false

def showRay (k : K) (x : KS2) (i : Site) := weight k (Loft.o.q i) * lamp i x

theorem dial_base : Dial Loft.o.q := base_ledger.output.dial

theorem lifts_showRay (h : Allowed k) (x : KS2) : Lifts (showRay k x) :=
  LiftsOn.mul (lifts_weight_q h dial_base) (signal_lamp.right x)

theorem show_moment (ax : Loft.o.moment.Axial) (h : Allowed k) (x : KS2) :
    Loft.o.moment k x = integralZ siteZ (showRay k x) / Loom.N := by
  let g (i : Site) (x : KS2) := weight k (Loft.o.q i) * nc (Loft.o.ρ i) x
  suffices w : fold (fun y => (∫ᶻ i, g i y ∂siteZ) / Loom.N) x =
      integralZ siteZ (showRay k x) / Loom.N by
    exact (congrFun (GridLaw.unfold_axial (ax k)) x).symm.trans w
  unfold fold
  simp only [div_eq_mul_inv, integralZ_mul_const]
  rw [integralZ_swap_finite]
  · congr 1
    apply integralZ_congr; intro i _
    simp only [g, integralZ_const_mul]
    change _ * fold (nc _) x = _
    rw [GridLaw.fold_nc (signal_actual.left i)]
    rfl
  · unfold Function.uncurry g
    zread [signal_actual.muted, lifts_weight_q h dial_base, Angle.lifts_spin]

theorem spike_zero (x : KS2) : integralZ siteZ (showRay spike x) = 0 := by
  apply odd_batch (lifts_showRay spike_allowed x)
  · simp [showRay, spike_weight, dial_base.zero]
  · intro i l e
    obtain ⟨v, w⟩ := mirror i l e
    unfold showRay lamp
    rw [eq_sub_of_add_eq v, spike_weight, spike_weight, K.cos_pi_sub, K.sin_pi_sub, w]
    ring

def promise (k : K) (x : KS2) (r j : K) :=
  weight k (modelQ r j) * mold (cell 0 j) x

theorem lifts_promise (h : Mode k) (x : KS2) :
    LiftsOn (fun p => promise k x p.1 p.2) (copyZ.set ×ˢ intraZ.set) := by
  unfold promise modelQ
  zread [h.lifts, signal_mold.right x, lifts_phase, GridLaw.lifts_cell]
  · exact fun _ h => h.2
  · exact Loom.R_pos.ne'
  · exact fun _ h => ⟨zero_copyZ, h.2⟩

theorem promise_cost (h : Mode k) (x : KS2) :
    Price (-Jj + 0.005*Jj) (∫ᶻ r, integralZ intraZ (promise k x r) ∂copyZ) := by
  by_cases n : k = 0
  · subst k; unfold promise
    simp only [zero_mode, one_mul, integralZ_const, copyZ_mass, smul_eq_mul]
    have v := mold_balance zero_copyZ x
    unfold intraAvg copyMean at v
    have d := v.mul (show Price (-Jj + c 65) (2 * half) by zprice [half_exact])
    rw [div_mul_cancel₀ _ intra_pos.ne'] at d
    exact (Loom.R_price.price.mul d).mono (by price [])
  rw [integralZ_swap_finite (lifts_promise h x)]
  unfold promise modelQ
  simp only [integralZ_mul_const, cycle_weight h n, zero_mul]
  simp

theorem show_cost (h : Mode k) (x : KS2) {r : K} (hr : r ∈ copyZ.set) :
    Price (-0.99*Jj) (pile (showRay k x) r - integralZ intraZ (promise k x r)) := by
  let cmp (j : K) := weight k (Loft.o.q (cell r j)) * mold (cell r j) x
  have l := lifts_inner (lifts_weight_q h.adm dial_base) hr
  rw [← sub_add_sub_cancel _ (integralZ intraZ cmp)]
  apply Price.add
  · unfold pile showRay cmp
    simp only [← integralZ_sub, ← mul_sub]
    exact (lamp_cost hr x l (fun _ _ => h.price _)).mono (by price [])
  · rw [← integralZ_sub]
    refine (price_integralZ_finite
      (show Price (-Jj+c 65) intraZ.mass by rw [intraZ_mass]; zprice [half_exact]) (q := 0.017*Jj)
      ((l.mul (lifts_inner (signal_mold.right x) hr)).sub
        ((lifts_promise h x).comp (.pair (.const _) .id) (fun _ hj => ⟨hr, hj⟩)))
      (fun j hj => ?_)).mono (by price [])
    change Price _ (cmp j - promise k x r j)
    rw [promise, ← mold_repeats hr hj]
    unfold cmp
    rw [← sub_mul]
    exact ((h.lip (q_error hr hj)).mul (price_mold _ x)).mono (by price [])

theorem trig_cost (h : Mode k) (x : KS2) :
    Price (-Jj + 0.005*Jj) (integralZ siteZ (showRay k x)) := by
  rw [GridLaw.site_sum (lifts_showRay h.adm x)]
  refine Price.add (((h.price _).mul (price_lamp _ x)).mono (by price [])) ?_
  change Price _ (integralZ copyZ (pile (showRay k x)))
  rw [← sub_add_cancel (integralZ _ _) (∫ᶻ r, integralZ intraZ (promise k x r) ∂copyZ)]
  refine Price.add ?_ (promise_cost h x)
  rw [← integralZ_sub]
  exact (price_integralZ_finite copy_price_mass ((lifts_pile (lifts_showRay h.adm x)).sub
    (LiftsOn.integralZ_finite (lifts_promise h x)))
    (fun _ => show_cost h x)).mono (by price [])

theorem moment_payoff (ax : Loft.o.moment.Axial) : Price (0.004*Jj) Loft.o.moment := by
  intro k
  by_cases h : Allowed k
  · intro x
    rw [show_moment ax h x]
    by_cases n : k = spike
    · rw [n, spike_zero, zero_div]; exact .zero
    · zprice [trig_cost ⟨h, n⟩ x, Loom.N_price]
  · rw [base_ledger.moments.supp k h]
    exact .zero

theorem payoff : BaseLaw :=
  ⟨position, mirror, fun _ => isotropic, moment_payoff⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Motif.Workshop.payoff

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop
