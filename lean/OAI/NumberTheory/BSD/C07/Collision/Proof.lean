module

public import OAI.NumberTheory.BSD.C07.Collision.Rule
public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.C08.Diag.API
public import OAI.NumberTheory.BSD.C08.Induce.Stable
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C04.LocalEval.Invariant
import OAI.NumberTheory.BSD.C07.Profile.Price
import OAI.NumberTheory.BSD.C07.Cross.EvalLoss
import OAI.NumberTheory.BSD.C07.Collision.Pair
import OAI.NumberTheory.BSD.C07.Collision.Row
import OAI.NumberTheory.BSD.Cat.Slice
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
namespace OAI.NumberTheory.BSD.Collision
open AC ShaFiniteness Stage Obj

variable {G : PhaseGroup} {p : Nat.Primes} {α : Z G} {D : ℝ}
variable {A : AC}

section

/-- Hypotheses on wide local kernels for row r. -/
private structure Local (r : Row p α D) (ρ : ℝ) (B : A.Bundle)
    (v : A.BarePlace) (s : Slice A.C) where
  ker (t : ℝ) (P : Profile G) : (v.R t B).Cut
  rho_pos : 0 < ρ
  ok (t : ℝ) : s.ok (v.R t B)
  shift (t d : ℝ) : s.ok ((v.SH d).obj (v.R t B))
  shift_gap (t d : ℝ) (X Y : (v.R t B).Cut) :
    s.gap ((v.SH d).cut X) ((v.SH d).cut Y) = s.gap X Y
  sup (t : ℝ) (P Q : Profile G) : ker t (P ⊔ Q) = ker t P ⊓ ker t Q
  wide {P : Profile G} {t : ℝ} (ht : 0 ≤ t) (hP : Short (cap r.P r.Q) P) :
    s.gap ⊤ (ker t P) = t * (ρ * P.mass)
  shorter {d t : ℝ} (hd : 0 ≤ d) (h : d ≤ t) (P : Profile G) :
    (v.shorter h B.obj).map (ker t P) ≤ ker d P
  earlier {d b t : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (h : t = d + b) (P : Profile G) :
    (v.earlier hd hb h B.obj).comap (ker t P) = (v.SH (-d)).cut (ker b P)
  cross {d t : ℝ} (hd : 0 ≤ d) (h : d ≤ t) (P Q S : Profile G)
    (hS : ∀ z, 0 < S z →
      primeMass p * z.freq * (P z + Q.tr α z) ≤ t ∧
      d ≤ primeMass p * z.freq * (P z + Q.tr α z - S z)) :
    s.gap ((v.shorter h B.obj).map (ker t (P ⊔ Q))) (ker d S) = 0

end

namespace Local

variable {r : Row p α D} {ρ : ℝ} {B : A.Bundle} {v : A.BarePlace} {s : Slice A.C}
variable (k : Local r ρ B v s)
variable {d e b t : ℝ}

private lemma anti (t : ℝ) : Antitone (k.ker t) := by
  intro P Q h
  simpa only [sup_eq_right.mpr h] using (k.sup t P Q).le.trans inf_le_left

/-! ## Prefix and suffix -/

variable [s.Law]

private lemma gap_earlier (hd : 0 ≤ d) (hb : 0 ≤ b) (h : t = d + b)
    (X : (v.R b B).Cut) (P : Profile G) :
    s.gap ((v.earlier hd hb h B.obj).map ((v.SH (-d)).cut X)) (k.ker t P)
    = s.gap X (k.ker b P) := by
  rw [s.gap_map (k.shift b _), k.earlier, k.shift_gap]

private lemma gap_prefix (hd : 0 ≤ d) (h : d ≤ t) {P : Profile G}
    (hP : Short (cap r.P r.Q) P) :
    s.gap (v.ideal d _) (k.ker t P) = (t - d) * (ρ * P.mass) := by
  have hb := sub_nonneg.mpr h
  have hb' : t = d + (t - d) := (add_sub_cancel d t).symm
  simpa only [AddFun.cut_top, Hom.map_top, v.range_earlier] using
    (k.gap_earlier hd hb hb' ⊤ P).trans (k.wide hb hP)

private def suffix (d : ℝ) (P : Profile G) : (v.R D B).Cut :=
  if h : d ≤ D then (v.shorter h B.obj).comap (k.ker d P) else ⊤

private lemma gap_suffix (X : (v.R D B).Cut) (h : d ≤ D) (P : Profile G) :
    s.gap X (k.suffix d P) = s.gap ((v.shorter h B.obj).map X) (k.ker d P) := by
  rw [suffix, dite_eq_left h, s.gap_map (k.ok D)]

private lemma gap_suffix_prefix (hd : 0 ≤ d) (he : d ≤ e) (h : e ≤ D)
    {P : Profile G} (hP : Short (cap r.P r.Q) P) :
    s.gap (v.ideal d _) (k.suffix e P) = (e - d) * (ρ * P.mass) := by
  rw [k.gap_suffix _ h, v.map_ideal d (v.shorter_surjective _ _), k.gap_prefix hd he hP]

private lemma gap_mixed (hd : 0 ≤ d) (he : d ≤ e) (h : e ≤ D) (P Q : Profile G) :
    s.gap (v.ideal d _ ⊓ k.ker D P) (k.suffix e Q)
    = s.gap ((v.shorter (sub_le_sub_right h d) B.obj).map (k.ker (D - d) P))
        (k.ker (e - d) Q) := by
  have hb := sub_nonneg.mpr (he.trans h)
  have hb' := (add_sub_cancel d D).symm
  rw [k.gap_suffix _ h, ← v.range_earlier hd hb hb', ← Hom.map_comap,
    k.earlier, ← Hom.comp_map,
    v.shorter_earlier hd hb hb' (sub_nonneg.mpr he) (add_sub_cancel d e).symm (sub_le_sub_right h d),
    Hom.comp_map, ← AddFun.cut_map, k.gap_earlier]

/-! ## Inclusions at evaluation -/

include k in
private lemma extend {X Y : (v.R D B).Cut} (h : s.gap X Y = 0)
    (Z : (v.R D B).Cut) :
    s.gap X (Y ⊔ Z) = 0 :=
  le_antisymm ((s.gap_anti_right (k.ok D) X le_sup_left).trans h.le)
    (s.gap_nonneg (k.ok D) ..)

private lemma reach_U (hd : 0 ≤ d) (h : d ≤ D) :
    s.gap (k.ker D r.Q) (k.suffix d (r.U d)) = 0 := by
  rw [k.gap_suffix _ h]
  exact s.gap_of_le ((k.shorter hd h r.Q).trans (k.anti d (r.U_le d)))

private lemma reach_V (hd : 0 ≤ d) (h : d ≤ D) :
    s.gap (k.ker D r.P) (k.suffix d (r.V d)) = 0 := by
  obtain ⟨S, hV, hS⟩ := r.hermite hd
  rw [k.gap_suffix _ h]
  refine le_antisymm ((s.gap_anti_right (k.ok d) _ (k.anti d hV)).trans ?_)
    (s.gap_nonneg (k.ok d) ..)
  rw [k.sup]
  have step := k.cross hd h r.P r.P S hS
  rw [sup_idem] at step
  let X := (v.shorter h B.obj).map (k.ker D r.P)
  have hstep := s.gap_inf_le (k.ok d) X X (k.ker d r.P) (k.ker d S)
  rwa [inf_idem, s.gap_of_le (k.shorter hd h r.P), zero_add, step] at hstep

private lemma bound_U (hd : 0 ≤ d) (he : d ≤ e) (h : e ≤ D) :
    s.gap (v.ideal d _ ⊓ k.ker D (r.W d)) (k.suffix e (r.U e)) = 0 := by
  rw [k.gap_mixed hd he h]
  have step := k.cross (sub_nonneg.mpr he) (sub_le_sub_right h d) 0 (r.W d) (r.U e) (by
    intro z hz
    rw [Profile.zero_apply, zero_add]
    exact r.cross_U hd he z hz)
  rwa [sup_eq_right.mpr (show (0 : Profile G) ≤ r.W d from (r.W d).nonneg)] at step

private lemma bound_V (hd : 0 ≤ d) (he : d ≤ e) (h : e ≤ D) :
    s.gap (v.ideal d _ ⊓ k.ker D (r.W d)) (k.suffix e (r.V e)) = 0 := by
  rw [k.gap_mixed hd he h]
  exact s.gap_of_le ((k.shorter (sub_nonneg.mpr he) _ (r.W d)).trans
    (k.anti _ (r.V_le hd he)))

/-! ## Savings -/

private lemma savings :
    ρ * gain p α r.P r.Q ≤
      s.len (⊤ : (v.R D B).Cut) - s.len (k.ker D r.Q ⊔ k.ker D r.P) := by
  rw [mul_comm, ← le_div_iff₀ k.rho_pos]
  apply r.gain_le
  intro n d zero finish mono
  have lo (i) : 0 ≤ d i := zero ▸ mono (Nat.zero_le i)
  have hi {i} (h : i ≤ n) : d i ≤ D := finish ▸ mono h
  rw [le_div_iff₀ k.rho_pos, Finset.sum_mul]
  refine pair_le (s.val (k.ok D)) n (fun i => v.ideal (d i) _)
    (fun i => k.suffix (d i) (r.U (d i)))
    (fun i => k.suffix (d i) (r.V (d i)))
    (fun i => k.ker D (r.W (d i))) _ _ ?_ ?_ ?_ ?_ ?_ ?_ _ ?_
  · rw [zero, v.ideal_zero]
  · exact fun _ _ h _ => v.ideal_anti _ (mono h)
  · exact fun i h => k.extend (k.reach_U (lo i) (hi h)) _
  · exact fun i h => k.extend (k.reach_V (lo i) (hi h)) _
  · exact fun i _ h h' => k.extend (k.bound_U (lo i) (mono h.le) (hi h')) _
  · exact fun i _ h h' => k.extend (k.bound_V (lo i) (mono h.le) (hi h')) _
  · intro i hi'
    have step := mono (Nat.le_succ i)
    have hd := lo i
    have he := lo (i+1)
    have h := hi (show i + 1 ≤ n from hi')
    have hu := r.short_U (d (i+1))
    have hv := r.short_V he
    have hw := r.short_W hd
    have eq : (s.val (k.ok D)).gap = s.gap := rfl
    rw [eq, k.gap_suffix_prefix hd step h hu, k.gap_suffix_prefix he le_rfl h hu,
      k.gap_suffix_prefix hd step h hv, k.gap_suffix_prefix he le_rfl h hv,
      k.gap_prefix hd (step.trans h) hw, k.gap_prefix he h hw]
    exact le_of_eq (by ring)

/-- Wide local savings at this evaluation. -/
private theorem gain_le :
    ρ * gain p α r.P r.Q ≤ D * (ρ * r.Q.mass) - s.gap (k.ker D r.P) (k.ker D r.Q) := by
  rw [s.gap_eq_sup (k.ok D), ← k.wide r.duration_pos.le r.short_Q,
    s.gap_of_ge le_top, sub_sub_sub_cancel_right, sup_comm]
  exact k.savings

end Local
end OAI.NumberTheory.BSD.Collision

namespace OAI.NumberTheory.BSD.Collision
open Finset

private def F (i : ℕ) : ℝ := (Real.log (i+1) + 2) / (i+1)

private lemma diff (i : ℕ) :
    Real.log (i+2) / (i+2) / (i+2) ≤ F i - F (i+1) := by
  have step := Real.log_le_sub_one_of_pos (x := ((i:ℝ)+2)/(i+1)) (by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at step
  unfold F
  rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  have b : ((i:ℝ)+2) * (Real.log (i+2) - Real.log (i+1)) ≤ 2 := by cash
  clear step
  field_simp
  cash [Real.log_nonneg (x := (i:ℝ)+2) (by cash)]

private lemma err_le (s : Finset Nat.Primes) :
    ∑ p ∈ s, primeMass p / p.val / 2 ≤ 1 := by
  let f (p : Nat.Primes) := p.val - 2
  have hf (p) : f p + 2 = p.val := Nat.sub_add_cancel p.property.two_le
  let N := (s.sup f) + 1
  have hin (p) (hp : p ∈ s) : f p ∈ range N :=
    mem_range.mpr (Nat.lt_succ_iff.mpr (le_sup hp))
  rw [← sum_div, div_le_iff₀ zero_lt_two, one_mul]
  calc
    _ ≤ ∑ i ∈ range N, Real.log (i+2) / (i+2) / (i+2) := by
      have sub : s.image f ⊆ range N := image_subset_iff.mpr hin
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub ?_)
      · rw [sum_image]
        · apply sum_le_sum
          intro p _
          rw [show (f p:ℝ) + 2 = p.val by exact_mod_cast hf p]
          exact le_rfl
        · intro p _ q _ h
          exact Subtype.ext (by rw [← hf p, ← hf q, h])
      · intro i _ _
        exact div_nonneg (div_nonneg (Real.log_nonneg (by cash only)) (by cash only)) (by cash only)
    _ ≤ ∑ i ∈ range N, (F i - F (i+1)) := sum_le_sum fun i _ => diff i
    _ ≤ 2 := by
      rw [sum_range_sub']
      have : 0 ≤ F N := by cash only [Real.log_nonneg (x := (N:ℝ)+1) (by cash only)] unfold [F]
      exact (sub_le_self _ this).trans (by simp [F])

open AC ShaFiniteness Stage Obj MeasureTheory HeckeWeil.AR
open scoped Quaternion

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr} {x : RDiag A pr}
  {G : PhaseGroup} {R : Rot V G} {M : Masks x G}

private lemma fits {I : Band} {Q : Profile G} {T : ℝ} (ht : 0 < T)
    (hq : Q.height ≤ T) (hl : ∀ z, Q z ≠ 0 → z.t ∈ I.Ioo) :
    Q ≤ (Box.mk I T ht).profile G := by
  intro z
  by_cases he : Q z = 0
  · exact he.trans_le (Profile.nonneg ..)
  refine ((Q.le_height z).trans hq).trans ?_
  rw [Box.profile_apply, Set.indicator_of_mem (show z ∈ I.zone G from hl z he)]

section Local
variable [A.Ambient] [Masks.ActualAPI] [Masks.InterpolationAPI] [BarePlace.EvalGap] [ActualCrossing]

variable (h : M.Good R) (hr : 0 < x.rho)
  (p : pr) (e : (V.place p).Eval) {D : ℝ}
include h hr

private def wideRow (r : Row p.val (R.α p e) D) (w : ℝ)
    (hw : cap r.P r.Q * logp p ≤ w) :
    Local r x.rho (x.tape w) (V.place p).toBarePlace e.slice where
  ker t := M.actualKer (V.place p) t w
  rho_pos := hr
  ok t := (V.place p).isLocal_R ..
  shift t d := ((V.place p).isLocal_SH_iff ..).mpr ((V.place p).isLocal_R ..)
  shift_gap t d := e.gap_SH_cut ((V.place p).isLocal_R ..) d
  sup t := (h.actual p).actualKer_sup t w
  wide {P t} ht hP := by
    obtain ⟨hp, I, hl⟩ := hP
    have eq := (h.actual p).colen_actualKer e t hw (fits (cap_pos ..) hp hl)
    rw [max_eq_left ht, h.rho_mul_mass] at eq
    rw [e.slice.gap_of_ge le_top, e.slice.len_top ((V.place p).isLocal_R ..), eq]
  shorter _ hd := (h.actual p).map_shorter_le hd w
  earlier hd hb ht := (h.actual p).comap_earlier hd hb ht w
  cross {d t} hd ht P Q S hs := by
    have step := h.actual_cross p e w P (Q.tr (R.α p e)) S hd ht hs
    rw [Profile.tr_tr, mul_inv_cancel, Profile.tr_one, ← (h.actual p).actualKer_sup] at step
    have ok := (V.place p).isLocal_R d (x.tape w)
    exact le_antisymm ((e.slice.gap_anti_right ok _ inf_le_left).trans step.le)
      (e.slice.gap_nonneg ok ..)

private lemma narrow (r : Row p.val (R.α p e) D) (w : ℝ) :
    x.rho * gain p (R.α p e) r.P r.Q ≤ D * (x.rho * r.Q.mass) -
      e.slice.gap (M.actualKer (V.place p) D w r.P) (M.actualKer (V.place p) D w r.Q) := by
  let w' := max w (cap r.P r.Q * logp p)
  refine (wideRow h hr p e r w' (le_max_right ..)).gain_le.trans
    (sub_le_sub_left ?_ _)
  obtain ⟨q, hq⟩ := V.exists_ne p
  have eq := (h.actual p).comap_trad hq (show w ≤ w' from le_max_left ..) D
  rw [← eq, ← eq]
  exact e.slice.gap_comap_le ((V.place p).isLocal_R ..) ((V.place p).isLocal_R ..) ..

end Local

section Generic
variable [A.Ambient] [Masks.InterpolationAPI] [Masks.GenericAPI]
variable (h : M.Good R) {P Q : Profile G} {B : Box} {w : ℝ}
  (hd : ∀ z, P z * Q z = 0) (hq : Q ≤ B.profile G) (hw : (P ⊔ Q).mass < w)

include h hq
omit [A.Ambient] [Masks.InterpolationAPI] in
private lemma joint :
    M.tapeKer w P ⊓ (x.eval B w).fiber.comap (M.slotKer B w Q)
      = M.tapeKer w (P ⊔ Q) := by
  rw [← h.tape.tapeKer_one_box w hq, h.tape.tapeKer_sup]

include hd hw

private lemma occupied :
    gap ((x.eval B w).fiber.map (M.tapeKer w P)) (M.slotKer B w Q) =
      x.rho * Q.mass := by
  have add : P ⊔ Q = P + Q := by
    ext z
    rw [Profile.sup_apply, Profile.add_apply]
    rcases mul_eq_zero.mp (hd z) with e | e
    · rw [e, max_eq_right (Q.nonneg _), zero_add]
    · rw [e, max_eq_left (P.nonneg _), add_zero]
  have hp : P.mass < w := (Profile.mass_mono le_sup_left).trans_lt hw
  rw [Hom.gap_map, gap, joint h hq, h.len_tapeKer, h.len_tapeKer,
    max_eq_left (sub_nonneg.mpr hp.le), max_eq_left (sub_nonneg.mpr hw.le),
    add, Profile.mass_add]
  ring

private lemma occupied_top :
    M.slotKer B w Q ⊔ (x.eval B w).fiber.map (M.tapeKer w P) = ⊤ := by
  have eq := occupied h hd hq hw
  have size := h.slot.colen_slotKer w hq
  rw [h.rho_mul_mass] at size
  rw [gap_eq_sup, ← size, sup_comm] at eq
  apply eq_of_len_eq le_top
  rw [len_top]
  exact sub_left_injective eq

end Generic

section Average

private def corrFn (p : Nat.Primes) (P Q : Profile G) (j : ℕ) (g : G) : ℝ :=
  P.corr Q ((Z.mk (logp p) g) ^ j)

private def gainFn (p : Nat.Primes) (P Q : Profile G) (g : G) : ℝ :=
  gain p (Z.mk (logp p) g) P Q

private def averaged (R : Rot V G) (P Q : Profile G) (p : pr) : ℝ :=
  ∫ e, gain p (R.α p e) P Q ∂(V.place p).prob

private lemma gainFn_eq (p : Nat.Primes) (P Q : Profile G) :
    gainFn p P Q = fun g =>
      logp p * (corrFn p P Q 1 g + corrFn p P Q 2 g) -
        (primeMass p / p.val / 2) * (Q * Q).comass := by
  funext g
  simp only [gainFn, gain, corrFn, pow_one]

private lemma integrable_corrFn (R : Rot V G) (p : pr) (P Q : Profile G) (j : ℕ) :
    Integrable (corrFn p P Q j) (R.mu p) := by
  have hc : Continuous (corrFn p P Q j) := (P.continuous_corr Q).comp
    ((Z.continuous_mk continuous_const continuous_id').pow j)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_gainFn (R : Rot V G) (p : pr) (P Q : Profile G) :
    Integrable (gainFn p P Q) (R.mu p) := by
  rw [gainFn_eq]
  exact (((integrable_corrFn R p P Q 1).add (integrable_corrFn R p P Q 2)).const_mul _).sub
    (integrable_const _)

private lemma integrable_gain (R : Rot V G) (p : pr) (P Q : Profile G) :
    Integrable (fun e => gain p (R.α p e) P Q) (V.place p).prob :=
  (integrable_gainFn R p P Q).comp_measurable (R.meas p)

private lemma sum_corrFn (R : Rot V G) (P Q : Profile G) (p : pr) :
    logp p * ∑ j ∈ ({1,2} : Finset ℕ), (∫ g, corrFn p P Q j g ∂R.mu p)
    = averaged R P Q p + (primeMass p / p.val.val / 2) * (Q * Q).comass := by
  have eq : (∫ g, gainFn p P Q g ∂R.mu p) = averaged R P Q p :=
    integral_map (R.meas p).aemeasurable (integrable_gainFn R p P Q).aestronglyMeasurable
  have h₁ := integrable_corrFn R p P Q 1
  have h₂ := integrable_corrFn R p P Q 2
  have hs : Integrable (fun g => corrFn p P Q 1 g + corrFn p P Q 2 g) (R.mu p) := h₁.add h₂
  rw [← eq, gainFn_eq, integral_sub (hs.const_mul _) (integrable_const _),
    integral_const_mul, integral_add h₁ h₂]
  simp

private lemma trace_ae (R : Rot V G) (p : pr) (t : ℝ)
    (ht : ∀ e, 2 * Real.sqrt p.val.val * (R.h p e : ℍ).re = t) :
    ∀ᵐ (g : G) ∂R.mu p, 2 * Real.sqrt p.val.val * (g : ℍ).re = t := by
  apply (ae_map_iff (R.meas p).aemeasurable ?_).mpr (Filter.Eventually.of_forall ht)
  have hc : Continuous (fun g : G => (g : ℍ).re) :=
    Quaternion.continuous_re.comp (by fun_prop)
  exact measurableSet_eq_fun (measurable_const.mul hc.measurable) measurable_const

private lemma criterion (C : Cost G) (R : Rot V G) (tr : Nat.Primes → ℝ)
    (trace : ∀ (p : pr) e, 2 * Real.sqrt p.val.val * (R.h p e : ℍ).re = tr p)
    (main : ∀ {P Q}, C.Regular P → C.Regular Q → (∀ z, P z * Q z = 0) →
      ∀ {I : Band}, (∀ z, Q z ≠ 0 → z.t ∈ I.Ioo) →
      ∀ {w}, (P ⊔ Q).mass < w → ∀ s : Finset pr,
        C.h (P ⊔ Q) w + ∑ p ∈ s, averaged R P Q p ≤
          C.h P w + w * Q.comass + C.price Q) :
    C.Collision tr := by
  classical
  obtain ⟨q⟩ := V.exists_prime
  let π (p : Nat.Primes) : pr := if hp : p ∈ pr then ⟨p,hp⟩ else q
  have hπ (p : Nat.Primes) (hp : p ∈ pr) : (π p).val = p := by simp only [π, dite_eq_left hp]
  refine ⟨pr, V.cofinite, fun p => R.mu (π p), fun p => inferInstance, ?_, ?_⟩
  · intro p hp
    simpa only [hπ p hp] using trace_ae R (π p) _ (trace (π p))
  · rintro P Q hg hg' hd ⟨I, hl⟩ w hw s hs
    have inj : Set.InjOn π s := Set.LeftInvOn.injOn (f₁' := Subtype.val)
      (fun p hp => hπ p (hs hp))
    have hb := main hg hg' hd hl hw (s.image π)
    rw [sum_image inj] at hb
    calc
      _ = C.h (P ⊔ Q) w + ∑ p ∈ s, (averaged R P Q (π p) +
          (primeMass p / p.val / 2) * (Q * Q).comass) := by
        refine congrArg (C.h (P ⊔ Q) w + ·) (sum_congr rfl fun p hp => ?_)
        have eq := sum_corrFn R P Q (π p)
        rw [hπ p (hs hp)] at eq
        exact eq
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ← add_assoc]
        exact add_le_add hb (mul_le_of_le_one_left (Q * Q).comass_nonneg (err_le s))

end Average

section Loss
variable [A.Ambient] [Masks.InterpolationAPI] [Masks.GenericAPI] [Masks.ActualAPI]
  [BarePlace.EvalGap] [ActualCrossing]

private lemma pointwise
    (h : M.Good R) (hr : 0 < x.rho)
    {P Q : Profile G} {B : Box} {I : Band} {w : ℝ}
    (hd : ∀ z, P z * Q z = 0) (hq : Q ≤ B.profile G) (hw : (P ⊔ Q).mass < w)
    (hl : ∀ z, Q z ≠ 0 → z.t ∈ I.Ioo)
    (p : pr) (e : (V.place p).Eval) {D : ℝ} (ht : threshold p P Q I ≤ D) :
    x.rho * gain p (R.α p e) P Q ≤ (V.place p).evalLoss e D (x.eval B w)
      (M.tapeKer w P) (M.slotKer B w Q) := by
  unfold Place.evalLoss
  let r : Row p.val (R.α p e) D := ⟨P, Q, I, exp_logp p, hl, ht⟩
  have hx := (V.place p).isLocal_R D (x.tape w)
  rw [occupied h hd hq hw, max_eq_left r.duration_pos.le, e.slice.gap_map hx,
    ← (h.actual p).actualKer_one_box D w hq]
  exact (narrow h hr p e r w).trans
    (sub_le_sub_left (e.slice.gap_mono_left hx ((h.actual p).spec_le_actualKer ..) _) _)

end Loss
variable [_root_.OAI.NumberTheory.BSD.Masks.InterpolationAPI]
  [_root_.OAI.NumberTheory.BSD.Masks.GenericAPI] [_root_.OAI.NumberTheory.BSD.Masks.ActualAPI]
  [_root_.OAI.NumberTheory.BSD.AC.BarePlace.EvalGap] [_root_.OAI.NumberTheory.BSD.ActualCrossing]
  [_root_.OAI.NumberTheory.BSD.StableAPI] [_root_.OAI.NumberTheory.BSD.DiagTheory]
  [_root_.OAI.NumberTheory.BSD.MasksKernel]

public theorem rule : CollisionRule where
  collision {A} _ _ {pr} {V} {x} {G} {R} {M} h full hr tr trace := by
    refine criterion _ _ _ trace ?_
    intro P Q hp hq hd I hl w hw s
    let B : Box := ⟨I, max 1 Q.height, lt_max_of_lt_left zero_lt_one⟩
    have hb : Q ≤ B.profile G := fits _ (le_max_right ..) hl
    have price := h.price hr
    have hpq := (h.kernel hr).cost_good.regular_sup hp hq
    let D (p : pr) := threshold p P Q I
    have step := V.sum_evalLoss_le s D (x.eval B w) (price.good_tapeKer w hp)
      (price.slotGood B hq w)
    have eq := price.slotCost full w hb hq
    unfold Masks.slotCost at eq
    rw [occupied_top h hd hb hw, Bundle.price_top, eq,
      joint h hb, price.price_tapeKer w hp, price.price_tapeKer w hpq] at step
    apply (mul_le_mul_iff_right₀ hr).mp
    rw [mul_add, mul_sum]
    refine (add_le_add (le_refl _) ((sum_le_sum ?_).trans step)).trans (le_of_eq (by ring))
    intro p _
    rw [averaged, ← integral_const_mul]
    exact integral_mono ((integrable_gain R p P Q).const_mul _)
      ((V.place p).integrable_evalLoss ..)
      (fun e => pointwise h hr hd hb hw hl p e le_rfl)

end OAI.NumberTheory.BSD.Collision
