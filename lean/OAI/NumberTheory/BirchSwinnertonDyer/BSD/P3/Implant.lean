module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tracks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.Fold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Implanting approximants at late times

Translate on the right by a lift of a chosen phase. Timing can be made arbitrarily
late by choice of lift. The footprint and reader costs at this phase are exact;
by continuity and compactness they obey the needed bounds on a neighborhood.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BSD.P3
open P2 WeilGroup

variable {p : Nat.Primes}
open Phase

variable {s t E : Seam} {f g : Duration p} {b ε : ℝ}

namespace Implant

def shift (s : Seam) (y : TimeAxis) : Seam := s.right y⁻¹

theorem shift_apply (s : Seam) (y x : TimeAxis) : shift s y x = s (x * y) := by simp [shift]

theorem shift_thick (s : Seam) (y u v) :
    (shift s y).thick u v = s.thick u (y⁻¹ * v) := by
  rw [Profile.thick, shift_apply, Profile.thick]
  simp [div_eq_mul_inv, mul_assoc]

theorem shift_nonneg (hs : 0 ≤ s) (y) : 0 ≤ shift s y := by
  rw [Seam.nonneg_def]; intro x; rw [shift_apply]; exact hs _

theorem shift_mu (s : Seam) (y) : (shift s y).mu = s.mu :=
  Profile.mu_right ..

theorem shift_fold (s : Seam) (y) (q : Phase p) :
    foldAt (shift s y) (of p y) q = fold s q := by
  rw [foldAt_of]; simp_rw [shift_apply, div_mul_cancel]

theorem shift_compact (hc : s.Compact) (y) : (shift s y).Compact := hc.right _

theorem late (hc : s.Compact) (b) (hε : 0 < ε) :
    ∃ a, ∀ y : TimeAxis, y.t ≤ a → Late b (shift s y) ε := by
  obtain ⟨M,hM⟩ := hc
  refine ⟨-M - b/ε, fun y hy x hx => ?_⟩
  rw [shift_apply] at hx
  have h := (abs_le.mp (hM _ hx)).1
  rw [TimeType.mul_t] at h
  rw [div_le_iff₀ x.R_pos, mul_comm, ← div_le_iff₀ hε]
  exact le_trans (by linarith) (Real.add_one_le_exp x.t)

/-- A property of the simultaneous shift succeeds if all sufficiently late lifts
allow the property on a neighborhood of their phase. -/
def Works (P : TimeAxis → (n : ℕ) → PhaseBlock p n → Prop) : Prop :=
  ∃ a, ∀ y : TimeAxis, y.t ≤ a → ∃ V ∈ 𝓝 (of p y),
    ∀ n (B : PhaseBlock p n), B.phases ⊆ V → P y n B

variable {P Q : TimeAxis → (n : ℕ) → PhaseBlock p n → Prop}

theorem Works.and (h : Works P) (k : Works Q) : Works fun y n B => P y n B ∧ Q y n B := by
  obtain ⟨a,h⟩ := h; obtain ⟨c,k⟩ := k
  refine ⟨min a c, fun y hy => ?_⟩
  obtain ⟨_,hu,i⟩ := h y (le_min_iff.mp hy).1; obtain ⟨_,hv,j⟩ := k y (le_min_iff.mp hy).2
  exact ⟨_, inter_mem hu hv, fun n B hb =>
    ⟨i n B (hb.trans inter_subset_left), j n B (hb.trans inter_subset_right)⟩⟩

theorem Works.small (h : Works P) :
    ∀ᶠ n in atTop, ∀ B : PhaseBlock p n, ∃ y, P y n B := by
  obtain ⟨a,h⟩ := h
  have k (r : Phase p) : ∃ V ∈ 𝓝 r,
      ∀ n (B : PhaseBlock p n), B.phases ⊆ V → ∃ y, P y n B := by
    obtain ⟨y, ⟨_,hy⟩, rfl⟩ := exists_of_mem r (a - period p)
    obtain ⟨_, hv, i⟩ := h y (by linarith)
    exact ⟨_,hv,fun n B hb => ⟨y,i _ _ hb⟩⟩
  choose V hV i using k
  filter_upwards [PhaseBlock.eventually_small V hV] with n hn
  intro B; obtain ⟨r, hr⟩ := hn B; exact i r n B hr

theorem close (hc : s.Compact) (b) (hε : 0 < ε) :
    Works (p := p) fun y _ B =>
      Late b (shift s y) ε ∧
      ∀ r ∈ B.phases, ∀ q, foldAt (shift s y) r q ≤ fold s q + ε := by
  obtain ⟨a,h⟩ := late hc b hε
  refine ⟨a, fun y hy => ?_⟩
  have k := fold_perturb (shift s y).smooth.continuous
    (shift_compact hc y).hasCompactSupport (of p y) hε
  simp_rw [shift_fold] at k
  exact ⟨_, k, fun _ _ hb => ⟨h y hy, fun _ hr => hb hr⟩⟩

theorem stamp (h : Packet f s ε) (b) :
    Works fun y _ B => Tracks b B f 0 (shift s y) ε := by
  let err := ∫ q, |fold s q - f q|
  let δ := ε - err
  have hd : 0 < δ := sub_pos.mpr h.approx
  have k : 0 ≤ err := integral_nonneg fun _ => abs_nonneg _
  have hde : δ ≤ ε := sub_le_self _ k
  obtain ⟨a,ha⟩ := close (p := p) h.compact b hd
  refine ⟨a, fun y hy => ?_⟩
  obtain ⟨_,hv,i⟩ := ha y hy
  refine ⟨_, hv, fun n B hb => ?_⟩
  obtain ⟨hl,hr⟩ := i n B hb
  have hc := continuous_fold (p := p) s.smooth.continuous h.compact.hasCompactSupport
  refine {
    pin := map_zero _
    pin_nonneg := le_rfl
    compact := shift_compact h.compact y
    nonneg := shift_nonneg h.nonneg y
    mass_eq := by rw [Pole.width_zero, zero_add, shift_mu, h.mass_eq]
    tol := hd.le.trans hde
    late := hl.mono hde
    cap := ⟨fun q => fold s q + δ, hc.add continuous_const, ?_, ?_⟩ }
  · calc
      _ ≤ ∫ q, |fold s q - f q| + δ := by
        apply integral_mono (cap_integrable _ (hc.add continuous_const))
          ((cap_integrable _ hc).add (integrable_const _))
        intro q
        simpa only [abs_of_pos hd, sub_add_eq_add_sub] using! abs_add_le (fold s q - f q) δ
      _ = ε := by
        rw [integral_add (cap_integrable _ hc) (integrable_const _)]
        simp [δ,err]
  · simpa using hr

theorem footprint {U : Set (Phase p)} (hc : s.Compact) (hu : IsOpen U)
    (hs : ∀ x ∈ tsupport s, of p x ∈ U) :
    Works (p := p) fun y _ B =>
      ∀ x ∈ tsupport (shift s y), ∀ r ∈ B.phases, x • r ∈ U := by
  refine ⟨0, fun y _ => ?_⟩
  have h (x) (hx : x ∈ tsupport (shift s y)) : of p (x*y) ∈ U := by
    apply hs
    have : (shift s y).toProfile.toFun = s ∘ (· * y) := funext (shift_apply s y)
    rw [this] at hx
    exact tsupport_comp_subset_preimage s (continuous_id.mul continuous_const) hx
  have ho := hu.preimage
    (show Continuous (fun z : TimeAxis × Phase p => z.1 • z.2) by fun_prop)
  obtain ⟨A,V,-,hv,ha,hy,hsub⟩ := generalized_tube_lemma (shift_compact hc y).hasCompactSupport
    (isCompact_singleton (x := of p y)) ho (by
      rintro ⟨x,r⟩ ⟨hx,hr⟩
      have : r = of p y := hr
      subst r; exact h x hx)
  exact ⟨V, hv.mem_nhds (hy rfl),
    fun _ _ hb x hx r hr => hsub (a := (x,r)) ⟨ha hx,hb hr⟩⟩

theorem triangle_shift (h : Profile.Triangle s.transpose t.transpose E) (y) :
    Profile.Triangle (shift s y).transpose (shift t y).transpose E := by
  intro x z w
  simpa only [Seam.toProfile_transpose, Profile.thick_transpose, shift_thick]
    using h (y⁻¹ * x) z w

theorem side_shift (h : Profile.Triangle E.transpose s t) (y) :
    Profile.Triangle E.transpose (shift s y) (shift t y) := by
  intro x z w
  simpa only [shift_thick] using h x z (y⁻¹ * w)

end Implant

open Implant

theorem triangleF_of_packet
    (h : ∀ ε, 0 < ε → ∃ s t : Seam, Packet f s ε ∧ Packet g t ε ∧
      Profile.Triangle s.transpose t.transpose E) : TriangleF f g E := by
  intro b _ ε hε
  obtain ⟨s,t,hs,ht,h⟩ := h ε hε
  filter_upwards [((stamp hs b).and (stamp ht b)).small] with n hn
  intro B; obtain ⟨y,hy,hy'⟩ := hn B
  exact ⟨_,_,hy,hy',triangle_shift h y⟩

theorem sideF_of_packet
    (h : ∀ ε, 0 < ε → ∃ s t : Seam, Packet f s ε ∧ Packet g t ε ∧
      Profile.Triangle E.transpose s t) : SideF E f g := by
  intro b _ ε hε
  obtain ⟨s,t,hs,ht,h⟩ := h ε hε
  filter_upwards [((stamp hs b).and (stamp ht b)).small] with n hn
  intro B; obtain ⟨y,hy,hy'⟩ := hn B
  exact ⟨_,_,hy,hy',side_shift h y⟩

lemma thick_shift (P : Profile) (x y z : TimeAxis) :
    P.thick (x / z) (y / z) = P.thick x y / z.R := by
  simp [Profile.thick]
  ring

theorem triangle_of_base
    (h : ∀ x y : TimeAxis, 0 < s x → 0 < t y →
      x.R * s x + y.R * t y ≤ E.thick x y) :
    Profile.Triangle s.transpose t.transpose E := by
  intro z x y
  simp only [Seam.toProfile_transpose, Profile.thick_transpose, Profile.thick_pos]
  intro hs ht
  have k := h _ _ hs ht
  rw [thick_shift, TimeType.div_R, TimeType.div_R, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div, div_le_div_iff_of_pos_right z.R_pos] at k
  exact k

theorem side_of_base
    (h : ∀ x y : TimeAxis, 0 < E (x/y) → 0 < s y →
      E.thick x y + y.R * s y ≤ x.R * t x) :
    Profile.Triangle E.transpose s t := by
  intro y x z
  simp only [Seam.toProfile_transpose, Profile.thick_transpose, Profile.thick_pos]
  intro he hs
  have k := h (x/z) _ (by simpa) hs
  rw [thick_shift, TimeType.div_R, TimeType.div_R, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div, div_le_div_iff_of_pos_right z.R_pos] at k
  exact k

end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
