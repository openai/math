module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Rates
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Probe.ProbeIntegral
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Stairs
import OAI.NumberTheory.Langlands.LieInstance
import OAI.LieTheory.Langlands.SmoothBasic

/-!
# Lower rate estimate

Subtract the triangle-volume penalty and add the finite-difference bill
on the part accumulated so far. The passive potential with this correction
has controlled increases on localized thin steps, by the tilt estimate
(`Room.pot_step`), the active spectral lower bound and rectangle coverage.
Climb to a passive profile majorizing the ceiling.
-/



noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open LieTheory.Langlands

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open scoped unitInterval

variable {F : Frame G} {E : Profile G → ℝ≥0∞} {c : Profile G} {w : ℝ}
variable (S : Stairs F E c) (R : Room E w)

/-- Lower wave bound, with some slack. -/
private structure Active (F : Frame G) (E : Profile G → ℝ≥0∞) (c : Profile G) (D : ℝ) :
    Prop where
  nonneg : 0 ≤ D
  strict (T : Probe F c) (y t) :
    0 ≤ T.rate y t - D → ENNReal.ofReal (T.rate y t - D) < E (T.profile y t)

private theorem active_exists (S : Stairs F E c) : ∃ D, Active F E c D := by
  obtain ⟨C,hC⟩ := S.wave.lower c
  let D := max (C+1) 0
  refine ⟨D,le_max_right ..,fun T y t h => ?_⟩
  have k : ENNReal.ofReal (T.rate y t - C) ≤ E (T.profile y t) :=
    hC T.i T.s T.pos y _ (T.continuous_profile_apply continuous_const continuous_const continuous_id)
      (T.profile_le y t)
  have l : C < D := lt_of_lt_of_le (lt_add_one C) (le_max_left ..)
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h).mpr (by linarith)) k

private def Good (T : Probe F c) (D : ℝ) (n : ℕ) : Prop :=
  ∀ y ∈ tsupport c, ∀ r : I,
    T.rate y (r.val*S.f 0 y) - D < R.reg n (T.profile y (r.val*S.f 0 y))

private theorem compact_gt {X : Type*} [TopologicalSpace X] {K : Set X} (k : IsCompact K)
    (f : X → ℝ) (g : ℕ → X → ℝ) (cf : Continuous f) (cg : ∀ n, Continuous (g n))
    (mono : Monotone g) (all : ∀ x, ∃ n, f x < g n x) :
    ∀ᶠ n in atTop, ∀ x ∈ K, f x < g n x := by
  have m : Monotone (fun n => {x | f x < g n x}) :=
    fun _ _ e x h => lt_of_lt_of_le h (mono e x)
  obtain ⟨n,hn⟩ := k.elim_directed_cover (fun n => {x | f x < g n x})
    (fun n => isOpen_lt cf (cg n)) (fun x _ => mem_iUnion.mpr (all x)) m.directed_le
  exact (eventually_ge_atTop n).mono fun _ e _ hx => m e (hn hx)

private theorem eventually_good (T : Probe F c) {D} (A : Active F E c D)
    (hc : c.mass < w) :
    ∀ᶠ n in atTop, Good S R T D n := by
  let v (p : TimeGroup G × I) := p.2.val*S.f 0 p.1
  have cv : Continuous v :=
    (continuous_subtype_val.comp continuous_snd).mul ((S.smooth 0).continuous.comp continuous_fst)
  let f (p : TimeGroup G × I) := T.rate p.1 (v p) - D
  let g (n : ℕ) (p : TimeGroup G × I) := R.reg n (T.profile p.1 (v p))
  have all p : ∃ n, f p < g n p := by
    rcases lt_or_ge (T.rate p.1 (v p)-D) 0 with l|h
    · exact ⟨0,l.trans_le (R.reg_nonneg 0 _)⟩
    · exact R.reg_dense ((Profile.mass_le_mass (T.profile_le p.1 (v p))).trans_lt hc)
        _ (A.strict T _ _ h)
  have evt := compact_gt (c.hasCompactSupport.isCompact.prod isCompact_univ) f g
    ((T.continuous_rate continuous_fst cv).sub continuous_const)
    (fun n => (R.reg_cont n).comp (T.continuous_profile continuous_fst cv))
    (fun _ _ e _ => R.reg_mono e _) all
  exact evt.mono fun _ k y hy r => k (y,r) ⟨hy,trivial⟩

private def residual (T : Probe F c) (D : ℝ) (n : ℕ) (X : R.Cut) (u : Profile G) : ℝ :=
  R.pot T.i n X u + T.total n u - D * u.mass

private theorem fits (hw : S.C < w) {u : Profile G} (hu : Smooth u) {m} (bu : u ≤ S.f m) :
    Fits w u :=
  ⟨hu,(Profile.mass_le_mass bu).trans_lt ((S.mass m).trans_lt hw)⟩

private theorem permits (hw : S.C < w) (T : Probe F c) (D : ℝ) (n : ℕ) (X : R.Cut)
    {N} {a b}
    (rect : R.rect T.i a b X) (ac : a ≤ c) (bc : b ≤ c)
    (ok : ∀ y u z, (y,u,z) ∈ N → 0 ≤ u → u < z →
      b y ≤ u ∧ T.one n y z - T.one n y u ≤ (z-u)*(R.reg n a - n*a.mass + D)) :
    S.Permits w (residual R T D n X) N := by
  rintro u z hu hz uz ⟨m,bz⟩ loc
  have h y l := ok y _ _ (loc y l) (u.nonneg y) l
  have lt {g} (bg : g ≤ S.f m) := (Profile.mass_le_mass bg).trans_lt ((S.mass m).trans_lt hw)
  have p := R.pot_step (fits S hw hu (uz.trans bz)) (fits S hw hz bz) uz rect
    (lt (ac.trans (S.dom m))) (lt (sup_le (bc.trans (S.dom m)) bz))
    (fun y l => (h y l).1) n
  have v := T.total_step n hu.continuous hz.continuous uz (fun y l => (h y l).2)
  unfold residual
  linarith only [p,v]

private theorem can_climb (hw : S.C < w) (T : Probe F c) {D : ℝ} (hd : 0 ≤ D)
    {n} (gn : Good S R T D n) {X} (cover : R.Covers c T.h X) :
    S.CanClimb w (residual R T D n X) where
  outside := by
    apply permits S R hw T D n X (cover.high T.i) bot_le le_rfl
    intro y u z (e : c y = 0) hu l
    rw [e,T.one_off n y (hu.trans l.le) e,T.one_off n y hu e,
      sub_self,Profile.mass_zero, mul_zero, sub_zero]
    exact ⟨hu,mul_nonneg (sub_nonneg.mpr l.le) (add_nonneg (R.reg_nonneg n 0) hd)⟩
  here y hy r := by
    let t := r.val*S.f 0 y
    have t0 : 0 ≤ t := mul_nonneg r.property.1 ((S.f 0).nonneg y)
    let a (d) := slice c T.h T.i y t d
    let gain d := R.reg n (a d) - n*(a d).mass + D
    let need (p : TimeGroup G × ℝ × ℝ) := T.rate p.1 p.2.1 - n*(T.profile p.1 p.2.2).mass
    have ca : Continuous a := T.continuous_slice continuous_const continuous_const continuous_id
    have cg : Continuous gain :=
      (((R.reg_cont n).comp ca).sub
        (continuous_const.mul (Profile.continuous_mass.comp ca))).add continuous_const
    have cn : Continuous need := by unfold need; fun_prop
    have strict : need (y,t,t) < gain 0 := by
      have h : T.rate y t - D < R.reg n (a 0) := gn y hy r
      change T.rate y t - n*(a 0).mass < R.reg n (a 0) - n*(a 0).mass + D
      linarith
    obtain ⟨d,d0,ld⟩ : ∃ d, 0 < d ∧ need (y,t,t) < gain d :=
      ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and ((cg.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually
        (lt_mem_nhds strict)) : ∀ᶠ d in 𝓝[>] (0:ℝ), _).exists
    obtain ⟨b,bc,rect,hit⟩ := cover.at_slice T.i y t0 d0
    have event : ∀ᶠ p in 𝓝 (y,t,t), b p.1 ≤ max p.2.1 0 ∧ need p < gain d :=
      (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto (y,t,t)).eventually hit)
        |>.and ((cn.tendsto _).eventually (gt_mem_nhds ld))
    refine ⟨_,event,permits S R hw T D n X rect (slice_le T.bound.cont _ _ _ _) bc ?_⟩
    rintro y' u z ⟨h,k⟩ hu l
    change b y' ≤ max u 0 at h
    rw [max_eq_left hu] at h
    exact ⟨h,(T.one_step n y' hu l.le).trans
      (mul_le_mul_of_nonneg_left k.le (sub_nonneg.mpr l.le))⟩

private theorem lower_room (cc : Continuous c) (hw : S.C < w) :
    ∃ C, R.Lower F c C := by
  have hc := (Profile.mass_le_mass (S.dom 0)).trans_lt ((S.mass 0).trans_lt hw)
  have pos := (c.mass_nonneg.trans_lt hc).le
  obtain ⟨D,A⟩ := active_exists S
  refine ⟨1 + D*S.C + w^2*S.C,hc,?_⟩
  intro h hh i s hs
  let T : Probe F c := ⟨h,cc,hh,i,s,hs⟩
  filter_upwards [eventually_good S R T A hc] with n gn X cover
  have climb := can_climb S R hw T A.nonneg gn cover
  obtain ⟨m,k⟩ := (climb.climb pos 1 zero_lt_one).exists
  have bound : -(w^2 * (S.f m).moment) ≤ R.pot T.i n X (S.f m) :=
    R.pot_bound (fits S hw (S.smooth m) (m := m) le_rfl)
      (R.mono (cover.high T.i) le_rfl (S.dom m) le_rfl) n
  refine (T.total_end n (S.smooth m).continuous (S.dom m)).mono ?_ (fun _ => le_rfl)
  unfold residual at k
  rw [T.total_start, R.pot_zero, Profile.mass_zero] at k
  linarith only [k,bound,mul_le_mul_of_nonneg_left (S.mass m) A.nonneg,
    mul_le_mul_of_nonneg_left (S.moment m) (sq_nonneg w)]

public theorem hasLower (h : WaveBounds F E) : HasLower F E := by
  intro c cc
  obtain ⟨S⟩ := h.stairs c
  filter_upwards [eventually_gt_atTop S.C] with w hw R
  exact lower_room S R cc hw

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
