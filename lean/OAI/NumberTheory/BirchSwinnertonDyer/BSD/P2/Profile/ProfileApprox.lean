module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Close
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth compact approximation on the time axis

Construct bumps from the basis of time-colour neighbourhoods.
Then approximate a compactly supported nonnegative continuous function
from below, by layers.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile
open scoped ContDiff
open Set Topology Filter Real

private lemma local_bump (F : Level) (x : TimeAxis) {δ : ℝ} (hd : 0 < δ) :
    ∃ p : Profile, 0 ≤ p ∧ p.Smooth ∧ p.Compact ∧ p.AtLevel F ∧
      tsupport (p : TimeAxis → ℝ) ⊆ {y | CloseTime F δ x y} ∧
        ∀ᶠ y in 𝓝 x, 1 ≤ p y := by
  classical
  let f (t : ℝ) := 2 * smoothTransition (1 - ((x.t - t)/δ)^2)

  let g (y : TimeAxis) := if F.res x.g = F.res y.g then f y.t else 0
  have hl : Function.FactorsThrough g F.resTime := by
    intro a b h
    have ht : a.t = b.t := by simpa using congrArg TimeType.t h
    have hc : F.res a.g = F.res b.g := congrArg TimeType.g h
    unfold g
    rw [hc,ht]
  have hs (c) : ContDiff ℝ ∞ (fun t => g ⟨t,c⟩) := by
    by_cases hc : F.res x.g = F.res c
    · simp only [g, hc,_root_.ite_true]
      unfold f
      exact contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))
    · simp only [g,hc,_root_.ite_false]
      exact contDiff_const
  have hg (y) (hy : g y ≠ 0) : CloseTime F δ x y := by
    dsimp [g] at hy
    split at hy
    next h =>
      refine ⟨?_,h⟩
      by_contra! ht
      have h' : 1 ≤ |(x.t-y.t)/δ| := by
        rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]
        exact ht.le
      have h'' : 1 ≤ ((x.t-y.t)/δ)^2 := by
        rw [← sq_abs]
        simpa using pow_le_pow_left₀ zero_le_one h' 2
      apply hy
      unfold f
      rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr h''),mul_zero]
    · contradiction
  have hc : ∃ L, ∀ z, g z ≠ 0 → |z.t| ≤ L := by
    refine ⟨|x.t| + δ, fun z hz => ?_⟩
    rw [← add_sub_cancel x.t z.t]
    exact (abs_add_le ..).trans (add_le_add le_rfl (hg z hz).symm.time)
  let p := Seam.ofCompact g ⟨F,hl⟩ hs hc
  refine ⟨p.toProfile, ?_, p.smooth,hc,hl,?_,?_⟩
  · intro y
    change 0 ≤ g y
    unfold g
    split
    · exact mul_nonneg (by norm_num) (smoothTransition.nonneg _)
    · exact le_rfl
  · refine closure_minimal (fun y hy => hg y hy) ?_
    have e : {y | CloseTime F δ x y} =
        {y : TimeAxis | |x.t - y.t| ≤ δ} ∩ {y : TimeAxis | F.res x.g = F.res y.g} :=
      Set.ext (fun _ => ⟨fun h => ⟨h.time,h.color⟩, fun h => ⟨h.1,h.2⟩⟩)
    rw [e]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_eq continuous_const (F.continuous_res.comp TimeType.continuous_g))
  · have hx : 1 < p x := by
      change 1 < g x
      norm_num [g,f]
    exact p.continuous.continuousAt (le_mem_nhds hx)

private lemma bump_unclipped (F : Level) {K U : Set TimeAxis} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ δ > 0, ∀ y, CloseTime F δ x y → y ∈ U) :
    ∃ p : Profile, 0 ≤ p ∧ p.Smooth ∧ p.Compact ∧ p.AtLevel F ∧
      tsupport (p : TimeAxis → ℝ) ⊆ U ∧ ∀ y ∈ K, 1 ≤ p y := by
  apply hK.induction_on (p := fun s => ∃ p : Profile, 0 ≤ p ∧ p.Smooth ∧ p.Compact ∧
    p.AtLevel F ∧ tsupport (p : TimeAxis → ℝ) ⊆ U ∧ ∀ y ∈ s, 1 ≤ p y)
  · exact ⟨0,le_rfl,.zero,.zero,.zero,by change tsupport 0 ⊆ U; simp, by simp⟩
  · rintro _ _ hs ⟨p,a,b,c,d,e,h⟩
    exact ⟨p,a,b,c,d,e,fun y hy => h y (hs hy)⟩
  · rintro _ _ ⟨p,a,b,c,d,e,h⟩ ⟨q,a',b',c',d',e',h'⟩
    refine ⟨p+q,add_nonneg a a',b.add b', c.add c',d.add d',
      (tsupport_add p q).trans (union_subset e e'), ?_⟩
    rintro y (hy|hy)
    · exact (h y hy).trans (le_add_of_nonneg_right (a' y))
    · exact (h' y hy).trans (le_add_of_nonneg_left (a y))
  · intro x hx
    obtain ⟨_,hd,h⟩ := h x hx
    obtain ⟨p,a,b,c,d,e,hp⟩ := local_bump F x hd
    exact ⟨{y | 1 ≤ p y}, mem_nhdsWithin_of_mem_nhds hp,
      p,a,b,c,d,fun y hy => h y (e hy), fun _ hy => hy⟩

private lemma bump (F : Level) {K U : Set TimeAxis} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ δ > 0, ∀ y, CloseTime F δ x y → y ∈ U) :
    ∃ p : Profile, 0 ≤ p ∧ p.Smooth ∧ p.Compact ∧ p.AtLevel F ∧
      tsupport (p : TimeAxis → ℝ) ⊆ U ∧ (∀ y ∈ K, p y = 1) ∧ ∀ y, p y ≤ 1 := by
  obtain ⟨q,_,hq,⟨L,hL⟩,hl,hu,hk⟩ := bump_unclipped F hK h
  let f (x : TimeAxis) := smoothTransition (q x)
  have hf : Function.FactorsThrough f F.resTime := fun _ _ e =>
    congrArg smoothTransition (hl e)
  have hc : ∃ L, ∀ z, f z ≠ 0 → |z.t| ≤ L := by
    refine ⟨L,fun z hz => hL z (fun e => hz ?_)⟩
    simp [f,e]
  let p := Seam.ofCompact f ⟨F,hf⟩
    (fun g => smoothTransition.contDiff.comp (hq.contDiff g)) hc
  exact ⟨p.toProfile, fun _ => smoothTransition.nonneg _, p.smooth,hc,hf,
    (tsupport_comp_subset smoothTransition.zero q).trans hu,
    fun y hy => smoothTransition.one_of_one_le (hk y hy),
    fun _ => smoothTransition.le_one _⟩

lemma exists_bump_level (F : Level) {K U : Set TimeAxis}
    (hK : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U)
    (hl : ∀ x ∈ U, ∀ y, F.resTime x = F.resTime y → y ∈ U) :
    ∃ p : Profile, 0 ≤ p ∧ p.Smooth ∧ p.Compact ∧ p.AtLevel F ∧
      tsupport (p : TimeAxis → ℝ) ⊆ U ∧ (∀ y ∈ K, p y = 1) ∧ ∀ y, p y ≤ 1 := by
  apply bump F hK
  intro x hx
  obtain ⟨E,δ,hd,h⟩ := CloseTime.exists_subset (hu.mem_nhds (hs hx))
  exact ⟨δ,hd,fun y hy => hl ⟨y.t,x.g⟩ (h ⟨hy.time,rfl⟩) y (TimeType.ext rfl hy.color)⟩

lemma exists_bump_one {K U : Set TimeAxis}
    (hK : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ p : Profile, 0 ≤ p ∧ p.Smooth ∧ p.Compact ∧
      tsupport (p : TimeAxis → ℝ) ⊆ U ∧ (∀ y ∈ K, p y = 1) ∧ ∀ y, p y ≤ 1 := by
  obtain ⟨F,δ,hd,h⟩ := CloseTime.compact_witness hK (P := fun (_ : Unit) y => y ∈ U)
    (fun _ hx => ⟨(),hu.mem_nhds (hs hx)⟩)
  obtain ⟨p,a,b,c,_,rest⟩ := bump F hK (fun x hx => ⟨δ,hd,(h x hx).choose_spec⟩)
  exact ⟨p,a,b,c,rest⟩

lemma exists_bump {K U : Set TimeAxis}
    (hK : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ p : Profile, 0 ≤ p ∧ p.Smooth ∧ p.Compact ∧
      tsupport (p : TimeAxis → ℝ) ⊆ U ∧ ∀ y ∈ K, 1 ≤ p y := by
  obtain ⟨p,a,b,c,d,e,_⟩ := exists_bump_one hK hu hs
  exact ⟨p,a,b,c,d,fun _ hy => (e _ hy).ge⟩

variable {F : Level} {f : TimeAxis → ℝ}

private lemma approx_layer (hf : Continuous f) (hk : HasCompactSupport f) (hn : 0 ≤ f)
    {δ : ℝ} (hd : 0 < δ)
    (h : ∀ x, ∃ η > 0, ∀ y, CloseTime F η x y → f x ≤ f y + δ)
    (n : ℕ) (hb : ∀ x, f x ≤ n * δ) :
    ∃ p : Profile, 0 ≤ p ∧ p.Smooth ∧ p.Compact ∧ p.AtLevel F ∧
      tsupport (p : TimeAxis → ℝ) ⊆ {x | 0 < f x} ∧
      ∀ x, p x ≤ f x ∧ f x - p x ≤ 2*δ := by
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hb
    refine ⟨0,le_rfl,.zero,.zero,.zero,by change tsupport 0 ⊆ _; simp,
      fun x => ⟨hn x,?_⟩⟩
    rw [zero_apply, sub_zero]
    exact (hb _).trans (by positivity)

  | succ n ih =>
    let K := {x | 2*δ ≤ f x}
    let U := {x | δ ≤ f x}
    have hK : IsCompact K :=
      hk.of_isClosed_subset (isClosed_le continuous_const hf)
        (fun x hx => subset_tsupport _ ((show 0 < 2*δ by positivity).trans_le hx).ne')
    obtain ⟨r,rn,rs,rc,rl,ru,rk,r1⟩ := bump F hK (U := U) (by
      rintro x (hx : 2*δ ≤ f x)
      obtain ⟨η,he,h⟩ := h x
      exact ⟨η,he,fun y hy => show δ ≤ f y by linarith only [hx,h y hy]⟩)
    let g (x : TimeAxis) := max (f x - δ) 0
    have hg : Continuous g := (hf.sub continuous_const).max continuous_const
    have gn : 0 ≤ g := fun _ => le_max_right _ _
    have gle (x) : g x ≤ f x :=
      max_le (sub_le_self _ hd.le) (hn x)
    have gk : HasCompactSupport g := by
      apply hk.of_isClosed_subset (isClosed_tsupport _)
      apply closure_mono
      intro x hx
      exact ((gn x).lt_of_ne (Ne.symm hx)).trans_le (gle x) |>.ne'

    have gl (x) : f x - δ ≤ g x := le_max_left _ _
    have gb (x) : g x ≤ n * δ :=
      max_le (sub_le_iff_le_add.mpr (by simpa [add_mul] using hb x)) (by positivity)
    obtain ⟨q,qn,qs,qc,ql,qu,qg⟩ := ih hg gk gn (by
      intro x
      obtain ⟨η,he,h⟩ := h x
      exact ⟨η,he,fun y hy => max_le (by linarith only [h y hy,gl y])
        (add_nonneg (gn y) hd.le)⟩) gb
    have pos : 0 ≤ q + δ • r := add_nonneg qn (smul_nonneg hd.le rn)
    refine ⟨q + δ • r,pos,qs.add (rs.smul _), qc.add (rc.smul _), ql.add (rl.smul _),?_,?_⟩
    · refine (tsupport_add q (fun x => δ • r x)).trans (union_subset ?_ ?_)
      · exact fun x hx => lt_of_lt_of_le (qu hx) (gle x)
      · exact (tsupport_smul_subset_right (fun _ => δ) r).trans
          (ru.trans (fun _ hx => hd.trans_le hx))
    · intro x
      obtain ⟨hq,hq'⟩ := qg x
      constructor
      · rw [add_apply,smul_apply]
        by_cases e : r x = 0
        · simpa [e] using hq.trans (gle x)
        · have hx : δ ≤ f x := ru (subset_tsupport _ e)
          have gg : g x = f x - δ := max_eq_left (sub_nonneg.mpr hx)
          linarith only [gg,hq,mul_le_mul_of_nonneg_left (r1 x) hd.le]

      · by_cases e : 2*δ ≤ f x
        · rw [add_apply,smul_apply,rk x e,mul_one]
          linarith only [hq',gl x]
        · exact (sub_le_self _ (pos x)).trans (le_of_not_ge e)

private lemma approx_aux (hf : Continuous f) (hk : HasCompactSupport f) (hn : 0 ≤ f)
    {ε : ℝ} (he : 0 < ε)
    (h : ∀ x, ∃ η > 0, ∀ y, CloseTime F η x y → f x ≤ f y + ε/2) :
    ∃ p : Profile, 0 ≤ p ∧ p.Smooth ∧ p.Compact ∧ p.AtLevel F ∧
      tsupport (p : TimeAxis → ℝ) ⊆ {x | 0 < f x} ∧
      ∀ x, p x ≤ f x ∧ f x - p x ≤ ε := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hf
  obtain ⟨n,hn'⟩ := exists_nat_gt (C / (ε/2))
  rw [div_lt_iff₀ (half_pos he)] at hn'
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    approx_layer hf hk hn (half_pos he) h n
      (fun x => ((le_abs_self _).trans (hC x)).trans hn'.le)

/-- Inner smooth approximation at fixed level. -/
lemma exists_inner_approx_level (hn : 0 ≤ f) (hf : Continuous f)
    (hk : HasCompactSupport f) (hl : Function.FactorsThrough f F.resTime)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : Profile, 0 ≤ p ∧ p.Smooth ∧ p.Compact ∧ p.AtLevel F ∧
      tsupport (p : TimeAxis → ℝ) ⊆ {x | 0 < f x} ∧
      ∀ x, p x ≤ f x ∧ f x - p x ≤ ε := by
  apply approx_aux hf hk hn he

  intro x
  have hu : {y | f x - ε/2 ≤ f y} ∈ 𝓝 x :=
    hf.continuousAt (le_mem_nhds (sub_lt_self _ (half_pos he)))
  obtain ⟨_,δ,hd,h⟩ := CloseTime.exists_subset hu
  refine ⟨δ,hd,fun y hy => ?_⟩
  have heq : f ⟨y.t,x.g⟩ = f y := hl (TimeType.ext rfl hy.color)
  exact sub_le_iff_le_add.mp ((show _ ≤ f ⟨y.t,x.g⟩ from h ⟨hy.time,rfl⟩).trans_eq heq)

/-- Inner smooth approximation, even if the continuous function has no level. -/
lemma exists_inner_approx (hn : 0 ≤ f) (hf : Continuous f) (hk : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : Profile, 0 ≤ p ∧ p.Smooth ∧ p.Compact ∧
      tsupport (p : TimeAxis → ℝ) ⊆ {x | 0 < f x} ∧
      ∀ x, p x ≤ f x ∧ f x - p x ≤ ε := by
  obtain ⟨F,δ,hd,h⟩ := CloseTime.compact_continuous hk hf (half_pos he)
  obtain ⟨p,a,b,c,_,rest⟩ := approx_aux (F := F) hf hk hn he (by
    intro x
    refine ⟨δ,hd,fun y hy => ?_⟩
    by_cases e : f x = 0
    · exact e.trans_le (add_nonneg (hn y) (half_pos he).le)
    · have hh := h x (subset_tsupport _ e) y hy
      rw [Real.dist_eq, abs_lt] at hh
      exact sub_le_iff_le_add'.mp hh.2.le)
  exact ⟨p,a,b,c,rest⟩

lemma exists_approx (hn : 0 ≤ f) (hf : Continuous f) (hk : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) {U : Set TimeAxis} (_hU : IsOpen U)
    (h : tsupport f ⊆ U) :
    ∃ p : Profile, 0 ≤ p ∧ p.Smooth ∧ p.Compact ∧
      tsupport (p : TimeAxis → ℝ) ⊆ U ∧ ∀ x, |f x - p x| ≤ ε := by
  obtain ⟨p,a,b,c,d,e⟩ := exists_inner_approx hn hf hk he
  refine ⟨p,a,b,c,fun x hx => h (subset_tsupport _ (show 0 < f x from d hx).ne'),fun x => ?_⟩
  simpa only [abs_of_nonneg (sub_nonneg.mpr (e x).1)] using (e x).2


lemma exists_approx_signed (hf : Continuous f) (hk : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : Profile, p.Smooth ∧ p.Compact ∧
      tsupport (p : TimeAxis → ℝ) ⊆ {x | f x ≠ 0} ∧ ∀ x, |f x - p x| ≤ ε := by
  obtain ⟨p,_,hp,hpc,hpd,hpe⟩ := exists_inner_approx (f := fun x => (f x)⁺)
    (fun _ => posPart_nonneg _) (hf.max continuous_const)
    (hk.comp_left (g := fun x => x⁺) (by simp)) he
  obtain ⟨q,_,hq,hqc,hqd,hqe⟩ := exists_inner_approx (f := fun x => (f x)⁻)
    (fun _ => negPart_nonneg _) (hf.neg.max continuous_const)
    (hk.comp_left (g := fun x => x⁻) (by simp)) he
  refine ⟨p-q,hp.sub hq,hpc.sub hqc, (tsupport_sub p q).trans (union_subset ?_ ?_),?_⟩
  · intro x hx e
    simpa [e] using (show 0 < (f x)⁺ from hpd hx)
  · intro x hx e
    simpa [e] using (show 0 < (f x)⁻ from hqd hx)
  · intro x
    rw [sub_apply,abs_le]
    constructor <;> linarith only [hpe x,hqe x,posPart_sub_negPart (f x)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile
