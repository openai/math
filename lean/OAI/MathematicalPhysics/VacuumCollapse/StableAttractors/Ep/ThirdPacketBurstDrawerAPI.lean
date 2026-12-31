module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstDrawer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadMailAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelLetters
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds

/-!
# Reserving and splitting the slow packet messages

Reserve longitudinal space before the uncut construction. Split the
messages of the base station and gate column separately using a
common arrangement, then add. This works without needing the tuned
knob at reservation time. Definitions in `Drawer`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open Function Packet Wedge

namespace Drawer
open scoped Dominance Tactic.Generic
section
variable [Epoch]

public theorem cage_region [Cur] (D : Drawer) (i : ℕ) :
    (D.parcel i).cage ⊆ region D.width :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

-- Choose a subpower slope for all points in the envelope.

private theorem space (hr : Weights rates) {w : ℋ ℝ}
    (wb : K.Bd 0 w) (wp : Ev (0 < w)) :
    ∃ s : ℋ ℝ, (K.Bd 0 s ∧ Ev (1 ≤ s)) ∧ Ev (∀ x ∈ region w, Fits s x) := by
  have h (x : ℋ (X 3)) (hx : Ev (x ∈ region w)) :
      K.g.Dom x (rho rates (X.tail x)) := by
    have he : Ev (‖x‖ ≤ w) := by evt [hx]; exact hx.1
    have he' : Ev (w⁻¹ ≤ ‖X.tail x‖) := by evt [hx]; exact hx.2
    have : K.g.Dom (1 : ℋ ℝ) (rho rates (X.tail x)) :=
      hr.one_dom_rho.mpr (by dominance only [wb, wp, he'])
    dominance only [this, he, wb]
  obtain ⟨c, cb, hc⟩ := Gauge.Dom.uniform (p := fun x => x ∈ region w) (x := fun x => x)
    (a := fun x => rho rates (X.tail x)) h
  refine ⟨c + w, ⟨by dominance only [cb, wb], ?_⟩, ?_⟩
  · evt [wp, hc]
    exact le_add_of_le_of_nonneg hc.1 wp.le
  · evt [wp, hc]
    intro x hx
    have cp := zero_le_one.trans hc.1
    have hc' := hc.2 x hx
    rw [abs_of_nonneg (hr.rho_nonneg _)] at hc'
    have wle : w ≤ c + w := le_add_of_nonneg_left cp
    refine ⟨hx.1.trans wle, (inv_anti₀ wp wle).trans hx.2, ?_⟩
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x 0).trans (hc'.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right wp.le) (hr.rho_nonneg _)))

end

private theorem mail_transport {f g : ℋ Source.Profile} (hf : LeanMail f) (he : Ev (g = f)) :
    LeanMail g := by
  intro j
  obtain ⟨m, r, hd, hm⟩ := hf j
  refine ⟨m, r, ?_, hm⟩
  evt [he, hd]
  rw [he, hd]

private theorem sound_exists : Usually (∃ D : ℋ Drawer, Sound D) := by
  generic e =>
    have : Ladder := demand% ladder
    have rd := demand% readMail_rule
    let S : ℋ (Set Source.Profile) :=
      {f | f = station.profile ∨ ∃ k, f = readMail k ∧ ‖k‖ ≤ 1}
    have mail (f : ℋ Source.Profile) (hf : Ev (f ∈ S)) : LeanMail f := by
      change Ev (f = station.profile ∨ ∃ k, f = readMail k ∧ ‖k‖ ≤ 1) at hf
      rcases Ev.or_iff.mp hf with h | h
      · exact mail_transport (demand% station_mail) h
      · obtain ⟨k, hk⟩ := Ev.exists_dep.mp h
        obtain ⟨he, hk⟩ := Ev.and_iff.mp hk
        exact mail_transport (rd.mail k hk) he
    obtain ⟨I, N, w₀, card, b₀, h₀, h⟩ := split_mail (S := S) mail
    -- Reserve enough to accommodate also ribbon cages.
    let w : ℋ ℝ := w₀ + Real.log K.val
    have wb : K.Bd 0 w := by dsimp only [w]; dominance only [b₀, K.log_mag]
    have wl : Ev (Real.log K.val ≤ w) := by
      evt [h₀]
      exact le_add_of_nonneg_left h₀.le
    have wp : Ev (0 < w) := by
      evt [wl]
      exact (Real.log_pos K.one_lt).trans_le wl
    obtain ⟨shape, split⟩ := h w wb (Ev.all (le_add_of_nonneg_right (Real.log_pos K.one_lt).le))
    obtain ⟨s, sb, fit⟩ := space (demand% rates_good).weights wb wp
    let D : ℋ Drawer := ⟨I, N, w, s⟩
    have cut (f : ℋ Source.Profile) (hf : Ev (f ∈ S)) : ∃ g : ℋ Bin, Split D f g := by
      obtain ⟨g, he, hc, hp⟩ := split f hf
      exact ⟨g, he, hc, hp⟩
    exact ⟨D, sb, wl, card, shape, fit, cut _ (Ev.all (Or.inl rfl)),
      fun k hk => cut _ (by evt [hk]; exact Or.inr ⟨k, rfl, hk⟩), rd.linear⟩

end Drawer

public theorem drawer_sound : Usually (Drawer.Sound drawer) :=
  Usually.mono Drawer.sound_exists drawer_ok

namespace Drawer
open scoped Price

variable [Epoch] {D : ℋ Drawer}

omit [Epoch] in
public theorem closed_region (w : ℝ) : IsClosed (region w) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const X.continuous_tail.norm)

public theorem Split.tsupp {f : ℋ Source.Profile} {g : ℋ Bin}
    (hg : Split D f g) : Ev (tsupport f ⊆ region D.width) := by
  evt [hg.eqn, hg.label] with he hl
  refine closure_minimal (support_subset_iff'.mpr ?_) (closed_region _)
  intro x hx
  funext j
  rw [he]
  refine Finset.sum_eq_zero fun i hi => ?_
  have : g i x = 0 :=
    support_subset_iff'.mp ((hl i hi).trans (D.cage_region i)) x hx
  simp [this]

-- Remove the knob bound for the support result.

private theorem Sound.loc (hd : Sound D) :
    Ev (∀ k, tsupport (readMail k) ⊆ region D.width) := by
  apply Ev.forall_dep.mpr
  intro k
  let c : ℋ ℝ := (1 + ‖k‖)⁻¹
  have hk : Ev (‖c • k‖ ≤ 1) := by
    evt []
    rw [norm_smul]
    dsimp only [c]
    price only
  obtain ⟨g, hg⟩ := hd.read (c • k) hk
  evt [hg.tsupp, hd.linear] with hl hm
  rw [hm.map_smul] at hl
  have hc : c ≠ 0 := by dsimp only [c]; price only
  exact (tsupport_subset_comp (g := (c • ·)) (smul_eq_zero_iff_right hc).mp _).trans hl

public theorem Sound.safe (hd : Sound D) : Ev (
    (∀ x ∈ tsupport station.profile, Fits D.buffer x) ∧
    (∀ k, ∀ x ∈ tsupport (readMail k), Fits D.buffer x) ∧
    (∀ k, ∀ x ∈ tsupport (msgOn k), Fits D.buffer x)) := by
  obtain ⟨g, hg⟩ := hd.base
  evt [hg.tsupp, hd.loc, hd.fits] with h k fits
  refine ⟨fun x hx => fits x (h hx), fun i x hx => fits x (k i hx), ?_⟩
  intro i x hx
  have s : tsupport (msgOn i) ⊆ region D.width :=
    (tsupport_binop_subset (fun (a b : Fin 2 → ℝ) => a + readGain • b) (by simp) _ _).trans
      (Set.union_subset h (k i.2))
  exact fits x (s hx)

public theorem Sound.message (hd : Sound D) (k : ℋ Knob) (hk : Ev (‖k‖ ≤ 1)) :
    ∃ g : ℋ Bin, Split D (msgOn k) g := by
  have h : Ev (‖readGain • k.2‖ ≤ 1) := by
    evt [hk]
    have hv := (le_max_right ‖k.1‖ ‖k.2‖).trans hk
    rw [norm_smul]
    unfold readGain
    price +logs only [hv, H.one_lt]
  obtain ⟨f, hf⟩ := hd.base
  obtain ⟨g, hg⟩ := hd.read (readGain • k.2) h
  refine ⟨f + g, ?_, ?_, fun i hi => (hf.packed i hi).add (hg.packed i hi)⟩
  · evt [hf.eqn, hg.eqn, hd.linear] with hx hy hm
    intro x j
    rw [msgOn, ← hm.map_smul, Pi.add_apply, Pi.add_apply, hx, hy, ← Finset.sum_add_distrib]
    simp [mul_add]
  · evt [hf.label, hg.label] with hl hr
    exact fun i hi => (support_add _ _).trans (Set.union_subset (hl i hi) (hr i hi))

end Drawer

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
