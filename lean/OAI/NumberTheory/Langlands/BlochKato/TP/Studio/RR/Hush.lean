module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Grip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Price
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Feasible

/-!
Kernel lower estimate for null seams by compact exhaustion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Filter _root_.Topology

variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
private theorem lower_inf {f : ℝ → L} (anti : Antitone f) {a : ℝ} {b : ℝ → ℝ}
    (lim : Tendsto b atTop (𝓝 a)) (low : ∀ᶠ t in atTop, b t ≤ rk (f t)) :
    a ≤ rk (⨅ t, f t) := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  have stable : ∀ x ∈ Set.range f, ∀ y ∈ Set.range f, x ⊓ y ∈ Set.range f := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rcases le_total x y with l|l
    · rw [inf_eq_right.mpr (anti l)]; exact ⟨_,rfl⟩
    · rw [inf_eq_left.mpr (anti l)]; exact ⟨_,rfl⟩
  obtain ⟨_,⟨t,rfl⟩,near⟩ := Valley.near_inf (Set.range_nonempty f)
    (isGLB_ciInf (OrderBot.bddBelow _)) stable ε he
  refine (le_of_tendsto lim (show ∀ᶠ u in atTop, b u ≤ rk (f t) from
    (low.and (eventually_ge_atTop t)).mono fun _ h => h.1.trans (rk_mono (anti h.2)))).trans ?_
  rw [rdist_comm, rdist_of_le (meet_le f t)] at near
  linarith

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {t : Weight} {W : Box (Pole K) → L} {i j : ℕ} {B C : Box (Pole K)}

private theorem grip_trim {p : Seam K} {x y} (g : p.Grip x y) :
    ∃ t, (p.trim t).Grip x y := by
  obtain ⟨a,b,ha,hb,rfl,rfl,h⟩ := g
  obtain ⟨s,hs⟩ := a.support_time
  obtain ⟨t,ht⟩ := b.support_time
  refine ⟨s+t, a,b,ha,hb,rfl,rfl,fun z w hz hw => ?_⟩
  rw [p.trim_eq]
  · exact h _ _ hz hw
  · change |z.1.toAdd + -w.1.toAdd| ≤ _
    exact (abs_add_le ..).trans (add_le_add (hs _ hz.ne') (by rw [abs_neg]; exact ht _ hw.ne'))

omit [Ranked L] [Valley L] in
theorem soak_trim {p : Seam K} (hp : 0 ≤ p) :
    soak W i j p B = ⨅ t, soak W i j (p.trim t) B := by
  refine le_antisymm (le_ciInf (fun t => soak_anti (Seam.trim_le hp t)))
    (le_sieve.mpr ⟨(meet_le _ 0).trans sieve_le, fun x y g => ?_⟩)
  obtain ⟨t,gt⟩ := grip_trim g
  exact (meet_le _ t).trans (sieve_hit gt)

/-- A nonnegative null seam with packets and energy witness. -/
def Hush (R : Rates K) (p : Seam K) : Prop :=
  0 ≤ p ∧ ∃ P : Packets K, P.Feasible R ∧ p ∈ P.null


theorem Hush.flip {R : Rates K} {p} (h : Hush R p) : Hush R p.flip := by
  obtain ⟨hp,P,hP,c⟩ := h
  exact ⟨Seam.flip_nonneg.mpr hp, P,hP,P.flip c⟩

open _root_.MeasureTheory in
theorem dual_mass (F : Profile K) : F.dual.mass = F.moment := by
  unfold Profile.mass Profile.moment
  rw [← integral_inv_eq_self]
  simp only [Profile.dual_apply_inv, TimeGroup.scale]

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {t : Weight} {W : Box (Pole K) → L} {i j : ℕ} {B C : Box (Pole K)}

abbrev coin (R : Rates K) := R.catalog.pulse

variable [Fine K] [HaveEdgeGeometry] {p : Seam K} {R : Rates K}

omit [Fine K] [HaveEdgeGeometry] in
theorem coin_rate {F} {r} (rate : R.Rated F r) :
    (coin R).Rate F F.mass F.dual.mass (R.energy F) r :=
  ⟨rate,rfl, dual_mass F,rfl⟩

private theorem compact_low (h : Price (coin R) t W) (ne : i ≠ j)
    (hp : 0 ≤ p) (hb : ∃ T, p.InBox T)
    (wi : p.mass < (t.atBox B).w i) (wj : p.flip.mass < (t.atBox B).w j) :
    (((t.atBox B).w i - p.mass) * ((t.atBox B).w j - p.flip.mass) -
      R.energy (p.profile hp hb)) * (t.atBox B).coeff {i,j} ≤ rk (soak W i j p B) := by
  obtain ⟨r, hr⟩ := (Fine.gentle p hp hb).exists_rated R
  rw [← h.toRect.sieve_profile ne p hp hb, ← p.profile_mass hp hb,
    ← p.profile_dual_mass hp hb]
  exact h.lower ne hr.gentle (coin_rate hr) wi (by simpa)

theorem Price.soak_lower (h : Price (coin R) t W) (ne : i ≠ j) (hush : Hush R p) :
    max ((t.atBox B).w i - p.mass) 0 * max ((t.atBox B).w j - p.flip.mass) 0 *
      (t.atBox B).coeff {i,j} ≤ rk (soak W i j p B) := by
  rcases le_or_gt ((t.atBox B).w i) p.mass with l|l
  · rw [max_eq_right (sub_nonpos.mpr l), zero_mul, zero_mul]; exact rk_nn _
  rcases le_or_gt ((t.atBox B).w j) p.flip.mass with r|r
  · rw [max_eq_right (sub_nonpos.mpr r), mul_zero, zero_mul]; exact rk_nn _
  obtain ⟨hp,P,⟨e,he,eq⟩,pn⟩ := hush
  rw [max_eq_left (sub_nonneg.mpr l.le), max_eq_left (sub_nonneg.mpr r.le), soak_trim hp,
    ← sub_zero ((_ - p.mass) * _)]
  refine lower_inf (fun _ _ l => soak_anti (Seam.trim_mono hp l))
    ((((tendsto_const_nhds.sub p.mass_trim_tendsto).mul
      (tendsto_const_nhds.sub p.flip.mass_trim_tendsto)).sub (he.trim_null pn)).mul
        tendsto_const_nhds) ?_
  refine (eventually_ge_atTop (0:ℝ)).mono (fun s hs => ?_)
  rw [← Seam.flip_trim, eq _ (Seam.trim_nonneg hp hs) ⟨_, p.trim_box hs⟩]
  exact compact_low h ne _ _ ((Seam.mass_mono (Seam.trim_le hp s)).trans_lt l)
    ((Seam.mass_mono (Seam.flip_mono (Seam.trim_le hp s))).trans_lt r)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
