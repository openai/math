module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.CovStateMarch
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Integral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatToneAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.ToneBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight

/-!
# Bandlimited states

The packet calculus for state coefficients viewed as functions of time,
and for the associated evolutions and emitters. `StateAPI` packages
estimates for [V] D1; `Bill` uses these and augments for D2 etc.

Through line:

* `Score`: each slot coefficient of a track is a spacetime packet
  (just depending on time). Under `Room`, equivalent to packet for
  the chorus (`Score.band`, `score_of_band`); in particular follows
  from `SPrice`. `Pulse`: likewise for matrices.
* `Score.bd_pds`, `Pulse.bd_pds`: if under control in ℓ², resp.
  operator norm, then all derivatives too at expected rates. By
  duality against the unit ball; in particular no dimension loss.
* `score_driven` gives frequency cap for evolution; `rss_march`
  the slab→slice bound. Combine for `Score.driven`, the cap
  for Duhamel solutions.
* To transfer prices under Duhamel, remaining issue is tones (white
  and slice). See `tone_duh`.
* `cast_listen` handles prices under analysis and synthesis using
  spatial L².
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam

set_option autoImplicit false
open scoped Accelerate

open Extensions
open scoped Dominance Est StableAttractors.Price
open Torus Stat _root_.Filter MeasureTheory
open scoped ComplexConjugate

attribute [local instance] slot_nonempty

open Gauge Scale

variable {K : Scale} {d : ℝ} {M : ℋ ℕ}

/-- Frequency box within power `d`. -/
structure Room (K : Scale) (d : ℝ) (M : ℋ ℕ) : Prop where
  pos : 0 ≤ d
  bd : K.Bd d (Nat.cast (R := ℝ) M)

lemma Room.card (h : Room K d M) :
    K.Bd (3*d) (Nat.cast (R := ℝ) (Fintype.card (Slot M))) := by
  have : K.Bd (3*d) ((2 * Nat.cast (R := ℝ) M + 1)^3 * Fintype.card Polar) := by
    est [h.bd]
    price only [h.pos]
  apply this.mono_left
  evt []
  rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right (card_lat (by positivity) 0 _ fun l hl => ?_) (by positivity)
  rw [sub_zero, norm_lat]
  exact (memCube ..).mp hl

lemma Room.few (h : Room K d M) : Few K (Slot M) := h.card.modt

lemma Room.lat (h : Room K d M) (i : ℋ (Slot M)) : K.Bd d (lat (k i)) := by
  apply h.bd.mono_left
  evt []
  rw [norm_lat, Real.norm_of_nonneg (by positivity)]
  exact (memCube ..).mp i.1.property

lemma Room.phase_band (h : Room K d M) (i : ℋ (Slot M)) :
    K.BandT 0 d (phase i) := by
  refine BandT.of_sym (Ev.all (phase_cper i).2) 0 h.pos fun z => ?_
  simp only [Real.rpow_zero]
  have hf := sym_wave K.g (X.cons 0 (Torus.lat (k i))) z
  refine (hf.cost fun j => (h.lat i).dom.mono_left ?_).congr ?_
  · refine Ev.all ?_
    intro _
    exact (norm_le_pi_norm _ _).trans (by simp [X.norm_cons])
  · exact Ev.all (Eventually.of_forall fun x => by
      simp [phase, wave, X.dot_tail])

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma band_sum {a b : ℝ} {ι : ℋ Type} [∀ [Cur], Fintype ι] [∀ [Cur], Nonempty ι]
    {f : ℋ (ι → X 4 → E)}
    (hn : Few K ι) (hf : ∀ i : ℋ ι, K.BandT a b (f i)) :
    K.BandT a b (fun z => ∑ i, f i z) := BandT.finsetSum' hn (fun i _ => hf i)

lemma band_cper {a : ℝ} {f : ℋ (X 4 → E)} (hf : K.BandT a d f) : Ev (CPer f) := by
  simp only [CPer, Ev.and_iff, continuous_iff_continuousAt, Ev.forall_iff]
  exact ⟨fun z => (hf.reg.uc z).continuous, hf.reg.per⟩

lemma band_bound {f : ℋ (X 4 → E)} (hf : K.BandT 0 d f) :
    ∃ e : ℝ, Ev (∀ z, ‖f z‖ ≤ K.val ^ e) := by
  obtain ⟨e, h⟩ := Modt.uniform (f := f) (Sat.const True) (fun z _ => hf.reg.modt [] z)
  exact ⟨e, Ev.forall_iff.mpr fun z => h z trivial⟩

end

/-! ## The temporal band -/

section

/-- A state component (or similar) living within the temporal band. -/
def Pace (K : Scale) (d : ℝ) (q : ℋ (ℝ → ℂ)) : Prop :=
  K.BandT 0 d (fun z : X 4 => q (z 0))

variable {q : ℋ (ℝ → ℂ)}

lemma Pace.band (h : Pace K d q) : K.BandT 0 d (fun z : X 4 => q (z 0)) := h

lemma Pace.congr (h : Pace K d q) {f : ℋ (ℝ → ℂ)} (he : Ev (q = f)) : Pace K d f :=
  h.band.congr (he.mono fun e => funext fun _ => congrFun e _)

lemma Pace.sum {ι : ℋ Type} [∀ [Cur], Fintype ι] [∀ [Cur], Nonempty ι]
    {f : ℋ (ι → ℝ → ℂ)} (hn : Few K ι) (hf : ∀ i : ℋ ι, Pace K d (f i)) :
    Pace K d (fun t => ∑ i, f i t) :=
  band_sum hn (fun i => (hf i).band)

lemma Pace.const (hd : 0 ≤ d) {u : ℋ ℂ} (hu : K.Modt u) :
    Pace K d (fun _ => u) := (BandT.const hu).mono le_rfl hd

lemma Pace.mul {p q : ℋ (ℝ → ℂ)} (hp : Pace K d p) (hq : Pace K d q) :
    Pace K d (fun t => p t * q t) :=
  (hp.band.mul hq.band).mono le_rfl (max_le le_rfl le_rfl)

private def axisL : ℝ →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp (.inl ℝ ℝ (X 3))

lemma Pace.uc (h : Pace K d q) (n : ℕ) : Ev (ContDiff ℝ n q) := by
  simp only [contDiff_iff_contDiffAt]
  exact Ev.forall_iff.mpr fun t =>
    (UCAt.comp (f := axisL) (h.band.reg.uc (axisL t))
      (UCAt.of_ev (Ev.all axisL.contDiff.contDiffAt))) n le_top

private lemma axis_sym {f : ℋ (X 4 → ℂ)} (h : K.BandT 0 d f) {e : ℝ}
    (hb : ∀ z : ℋ (X 4), K.Bd e (f z)) (t : ℋ ℝ) :
    K.g.Sym ⊤ (fun r => f (X.cons r 0)) t (fun _ => K.val ^ d) (K.val ^ e) :=
  (h.sym hb (axisL t)).comp (Fits.of_linear axisL fun _ _ =>
    (Dom.refl.const_mul _).congr (Ev.all (mul_comm ..)))

lemma Pace.of_sym (hd : 0 ≤ d) (hp : Ev (Function.Periodic q (2 * Real.pi)))
    (e : ℝ) (hs : ∀ t : ℋ ℝ, K.g.Sym ⊤ q t (fun _ => K.val ^ d) (K.val ^ e)) :
    Pace K d q := by
  refine BandT.of_sym ?_ e hd fun z => ?_
  · evt [hp] with hp
    intro z k
    simpa [Torus.step, lat, mul_comm] using hp.zsmul (k 0) (z 0)
  · let L : X 4 →L[ℝ] ℝ := .proj 0
    have hf : K.g.Fits ⊤ L z (fun _ => K.val ^ d) (fun _ => K.val ^ d) :=
      Fits.of_linear L fun _ _ => (Dom.refl.const_mul _).congr (Ev.all (mul_comm ..))
    exact Sym.comp (f := L) (hs (z 0)) hf

lemma Pace.modt (h : Pace K d q) (t : ℋ ℝ) : K.Modt (q t) :=
  h.band.reg.modt [] (axisL t)

end

lemma Pace.axis {f : ℋ (X 4 → ℂ)} (h : K.BandT 0 d f) (hd : 0 ≤ d) :
    Pace K d (fun t => f (X.cons t 0)) := by
  obtain ⟨e, hb⟩ := band_bound h
  refine Pace.of_sym hd ?_ e (axis_sym h fun z => Bd.of_le (hb.mono fun h => h z))
  evt [h.reg.per] with hp
  intro t
  refine Eq.trans (congrArg f ?_) (hp (X.cons t 0) (Pi.single 0 1))
  funext i
  cases i using Fin.cases <;> simp [Torus.step, lat]

lemma Pace.fc {f : ℋ (X 4 → ℂ)} (h : K.BandT 0 d f)
    (hd : 0 ≤ d) (i : ℋ (Slot M)) :
    Pace K d (fun t => Torus.fc (fun y => f (X.cons t y)) (k i)) := by
  have h1 : K.Bd 0 (1 : ℋ ℂ) := by est
  simpa only [Finset.sum_singleton, X.tail_cons, X.cons_zero, wave_zero, one_mul] using
    Pace.axis (h.spatial {k i} (fun _ => 1) fun _ _ => h1.modt) hd

/-! ## Frequencies on analysis and synthesis -/

/-- Regular slot dependence via temporal band. -/
def Score (K : Scale) (d : ℝ) (f : ℋ (Track M)) : Prop :=
  ∀ i : ℋ (Slot M), Pace K d (fun t => f t i)

lemma score_listen {u : ℋ (X 4 → Audio)} (h : K.BandT 0 d u)
    (hd : 0 ≤ d) : Score K d (listen M u) := by
  intro i
  obtain ⟨j, e⟩ := Ev.exists_const i.2
  refine (Pace.fc (BandT.pi_iff.mp h j) hd i).congr ?_
  evt [band_cper h, e] with hu e
  funext t
  rw [listen_apply M hu, ← e]
  rfl

variable {f : ℋ (Track M)}

lemma Score.congr (h : Score K d f) {g : ℋ (Track M)} (e : Ev (f = g)) :
    Score K d g := fun i => (h i).congr (e.mono fun e => funext fun t => congrFun (congrFun e t) _)

lemma Score.uc (h : Score K d f) (n : ℕ) : Ev (ContDiff ℝ n f) := by
  simp only [contDiff_pi, Ev.forall_dep]
  exact fun i => (h i).uc n

lemma Score.cont (h : Score K d f) : Ev (Continuous f) :=
  (h.uc 0).mono (fun h => h.continuous)

lemma score_of_band (h : K.BandT 0 d (chorus f)) (hd : 0 ≤ d) :
    Score K d f :=
  (score_listen h hd).congr ((band_cper h).mono fun hc => listen_chorus _ hc)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  {b : ℋ (Slot M → X 4 → E)}

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
lemma Voiced.thin {l : ℝ} (hb : Voiced K b l) (i : ℋ (Slot M)) :
    K.BandT 0 0 (fun z => conj (phase i z) • b i z) := by
  refine BandT.of_sym ?_ l le_rfl (by simpa only [Real.rpow_zero] using hb.sym i)
  evt [hb.per] with hp
  intro z m
  dsimp only
  rw [(phase_cper i).2, hp i]

lemma Voiced.slot_band {e : ℝ} (hb : Voiced K b e) (r : Room K d M) (i : ℋ (Slot M)) :
    K.BandT 0 d (b i) :=
  (((r.phase_band i).bilin (hb.thin i) (.lsmul ℝ ℂ)).mono le_rfl
    (max_le le_rfl r.pos)).congr (Ev.all (funext fun _ => remod ..))

private lemma fc_tail {m : ℕ} (i : Slot m) (q : ℝ → ℂ) :
    let f := fun z : X 4 => phase i z * q (z 0)
    Per f → ∀ l : Z 4, fc f l ≠ 0 → wt (k i) ≤ wt l := by
  intro f hp l hl
  let r : Z 3 := fun a => l a.succ
  have e : wave (lat (k i)) = wave (lat r) := by
    funext x
    -- Compare the spatial translation characters at a nonzero Fourier coefficient.
    apply mul_right_cancel₀ hl
    have e : (fun z => f (z + X.cons 0 x)) = (fun z => wave (lat (k i)) x * f z) := by
      funext z
      simp only [f, phase, X.tail_add, X.tail_cons, wave_add, Pi.add_apply, X.cons_zero, add_zero]
      rw [mul_comm _ (wave _ x), mul_assoc]
    have h := fc_translate hp (X.cons 0 x)
    rw [e, fc_const_mul] at h
    have he : wave (lat l) (X.cons 0 x) = wave (lat r) x := by
      simp only [wave, X.dot_tail, X.cons_zero, mul_zero, zero_add, X.tail_cons]
      rfl
    rw [← he]
    exact congrFun h l
  have hk : k i = r := by
    by_contra hn
    have h := congrFun (congrArg fc e) (k i)
    simp [fc_wave, hn] at h
  rw [hk]
  change brR 1 (lat l).tail ≤ brR 1 (lat l)
  rw [brR_eq, brR_eq]
  exact Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ (len_nonneg _) (X.len_tail_le _) 2))

lemma Pace.emit_high {q : ℋ (ℝ → ℂ)} (hq : Pace K d q)
    (r : Room K d M) {i : ℋ (Slot M)} (hi : K.Lo d (wt (k i))) :
    K.BandT d d (fun z => phase i z * q (z 0)) := by
  let f : ℋ (X 4 → ℂ) := fun z => phase i z * q (z 0)
  have h : K.BandT 0 d f :=
    ((r.phase_band i).mul hq.band).mono le_rfl (max_le le_rfl le_rfl)
  refine BandT.of_freq h.reg fun l hl => ⟨hi.mono_left ?_, (h.freq hl).2⟩
  have he : Ev (Torus.fc f l ≠ 0) := Ev.not_iff.mpr fun e =>
    hl (Negl.zero.congr (e.mono Eq.symm))
  evt [h.reg.per, he] with hp he
  simpa only [Real.norm_of_nonneg (wt_nonneg _)] using fc_tail i q hp l he

/-- Synthesis at frequency cap. To get a lower frequency fence, use
the spatial frequency of each emitting slot (negligible contribution
or `emit_high`); the demodulated symbol can't undo this, by strict
frequency separation in that case. -/
lemma Score.cast (hf : Score K d f) (r : Room K d M) {a l : ℝ}
    (hb : Voiced K b a) (hl : l = 0 ∨ (l = d ∧ High K d b)) :
    K.BandT l d (castRow b f) := by
  simp only [castRow_run]
  refine band_sum r.few fun i => ?_
  have h : K.BandT 0 d (fun z => f (z 0) i • b i z) :=
    ((hf i).band.bilin (hb.slot_band r i) (.lsmul ℝ ℂ)).mono le_rfl (max_le le_rfl le_rfl)
  rcases hl with h' | ⟨h', high⟩
  · rw [h']; exact h
  subst l
  rcases r.pos.eq_or_lt with hd | hd
  · exact h.mono hd.symm.le le_rfl
  by_cases hi : K.Lo d (wt (k i))
  · refine (((hf i).emit_high r hi).bilin_low (hb.thin i) hd (.lsmul ℝ ℂ)).congr
      (Ev.all (funext fun z => ?_))
    rw [mul_comm]
    exact (mul_smul ..).trans (congrArg (_ • ·) (remod ..))
  refine BandT.zero.congr_negl h.reg fun z => ?_
  simp only [zero_sub]
  apply Negl.neg
  obtain ⟨p, hp⟩ := (hf i).modt (z 0)
  intro e
  est [high i hi z (e-p)]
  price

lemma Score.band (hf : Score K d f) (r : Room K d M) :
    K.BandT 0 d (chorus f) := hf.cast r (voiced_plain K M) (.inl rfl)

end

section

/-! ## Matrix norms by duality -/

section
variable {I J : Type} [Fintype I] [Fintype J]

def dotL (x : I → ℂ) : (I → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun v => ∑ i, v i * x i
    map_add' _ _ := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' _ _ := by simp only [Pi.smul_apply, RingHom.id_apply, smul_mul_assoc, Finset.smul_sum] }

lemma dotL_apply (x v : I → ℂ) : dotL x v = ∑ i, v i * x i := rfl

lemma rss_le_unit {x : I → ℂ} {c : ℝ}
    (h : ∀ y, rss y ≤ 1 → ‖∑ i, x i * y i‖ ≤ c) : rss x ≤ c := by
  rw [← op_unique' (fun i (_ : Unit) => x i)]
  apply op_le_ball
  intro y hy
  rw [rss_unique]
  simpa only [act, mul_comm] using h y hy

end

variable {I J : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Fintype J] {e : ℝ}

lemma fit_cost {u v : ℋ ℝ} (hv : K.Bd e v) (hu : Ev (0 ≤ u ∧ u ≤ v)) : K.Bd e u := by
  apply hv.mono_left
  evt [hu] with h
  rw [Real.norm_of_nonneg h.1]
  exact h.2.trans (le_abs_self _)

/-- State-vector cost at an instant. -/
def Soft (K : Scale) (e : ℝ) (x : ℋ (I → ℂ)) := K.Bd e (rss x)

variable {x y : ℋ (I → ℂ)}

lemma Soft.bd (h : Soft K e x) : K.Bd e (rss x) := h

lemma Soft.congr (h : Soft K e x) (he : Ev (x = y)) : Soft K e y :=
  h.bd.congr (he.mono (congrArg rss))

lemma Soft.slot (h : Soft K e x) (i : ℋ I) : K.Bd e (x i) :=
  h.bd.mono_left (Ev.all ((le_rss _ _).trans (le_abs_self _)))

lemma Soft.mono (h : Soft K e x) (he : e ≤ d) : Soft K d x := h.bd.mono he

lemma Soft.add (h : Soft K e x) (hy : Soft K e y) : Soft K e (x+y) :=
  fit_cost (h.bd.add hy.bd) (Ev.all ⟨rss_nonneg _, rss_add ..⟩)

lemma Soft.zero : Soft (I := I) K e 0 := by simp only [Soft, rss_zero]; exact Bd.zero

lemma Soft.list {α : Type} {z : ℋ (α → I → ℂ)} {l : List α}
    (h : ∀ a ∈ l, Soft K e (z a)) : Soft K e (l.map z).sum := by
  induction l with
  | nil => exact Soft.zero
  | cons a l ih =>
    exact (h a List.mem_cons_self).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

lemma Soft.act {g : ℋ (I → J → ℂ)} (h : Soft K e x) (hg : K.Bd d (op g)) :
    Soft K (d + e) (act g x) :=
  fit_cost (hg.mul h.bd) (Ev.all ⟨rss_nonneg _, rss_act ..⟩)

lemma Soft.unit (hx : Ev (rss x ≤ 1)) : Soft K 0 x :=
  fit_cost (K.const_bd 1) (hx.mono fun h => ⟨rss_nonneg _, h⟩)

lemma bd_rss {v : ℋ (I → ℂ)}
    (h : ∀ y : ℋ (I → ℂ), Ev (rss y ≤ 1) → K.Bd e (∑ i, v i * y i)) : Soft K e v := by
  intro c hc
  have he : Ev (∀ y : I → ℂ, rss y ≤ 1 → ‖∑ i, v i * y i‖ ≤ K.val ^ c) :=
    Ev.forall_dep.mpr fun y => Ev.imp_iff.mpr (fun hy => h y hy c hc)
  evt [he] with he
  rw [Real.norm_of_nonneg (rss_nonneg _)]
  exact rss_le_unit he

lemma bd_op {g : ℋ (I → J → ℂ)}
    (h : ∀ x : ℋ (I → ℂ), Soft K 0 x → Soft K e (act g x)) : K.Bd e (op g) := by
  intro c hc
  have he : Ev (∀ x, rss x ≤ 1 → rss (act g x) ≤ K.val ^ c) :=
    Ev.forall_dep.mpr fun x => Ev.imp_iff.mpr (fun hx =>
      (h x (Soft.unit hx) c hc).mono fun h' => (le_abs_self _).trans h')
  evt [he] with he
  rw [Real.norm_of_nonneg (op_nonneg _)]
  exact op_le_ball he

end

lemma Pace.bd_pds {q : ℋ (ℝ → ℂ)} (h : Pace K d q) {e : ℝ}
    (hb : ∀ t : ℋ ℝ, K.Bd e (q t)) (w : List Unit) (t : ℋ ℝ) :
    K.Bd (e + w.length * d) (pds w q t) := by
  have h := (axis_sym h.band (fun z => hb (z 0)) t).bound w le_top
  apply Bd.of_dom
  refine h.congr_right (Ev.all ?_)
  intro _
  simp [Real.rpow_add K.pos, mul_comm (w.length : ℝ) d, Real.rpow_mul_natCast K.pos.le]

lemma Soft.score {x : ℋ (Voice M)} {e : ℝ} (hx : Soft K e x) (hd : 0 ≤ d) :
    Score K d (fun _ => x) := fun i => Pace.const hd (hx.slot i).modt

lemma Score.bd_pds (h : Score K d f) (r : Room K d M) {e : ℝ}
    (hb : ∀ t : ℋ ℝ, Soft K e (f t)) (w : List Unit) (t : ℋ ℝ) :
    Soft K (e + w.length * d) (pds w f t) := by
  apply bd_rss
  intro y hy
  have hp : Pace K d (fun s => ∑ i, f s i * y i) :=
    Pace.sum r.few fun i => (h i).mul (Pace.const r.pos ((Soft.unit (K := K) hy).slot i).modt)
  have hb' (s : ℋ ℝ) : K.Bd e (∑ i, f s i * y i) := by
    apply (hb s).bd.mono_left
    evt [hy] with hy
    rw [Real.norm_of_nonneg (rss_nonneg _)]
    exact (norm_sum_mul_le ..).trans (mul_le_of_le_one_right (rss_nonneg _) hy)
  refine (hp.bd_pds hb' w t).congr ?_
  evt [h.uc w.length] with hu
  have he := pds_clm (dotL y) w (x := t) hu.contDiffAt
  simp only [dotL_apply] at he
  exact he

/-- Matrix entries also in the temporal band. -/
def Pulse (K : Scale) (d : ℝ) (g : ℋ (Gen M)) : Prop :=
  ∀ i j : ℋ (Slot M), Pace K d (fun t => g t i j)

variable {g : ℋ (Gen M)}

lemma Pulse.uc (h : Pulse K d g) (n : ℕ) : Ev (ContDiff ℝ n g) := by
  simp only [contDiff_pi]
  exact Ev.forall_dep.mpr fun i => Ev.forall_dep.mpr fun j => (h i j).uc n

lemma Pulse.act (hg : Pulse K d g) (r : Room K d M) (h : Score K d f) :
    Score K d (fun t => act (g t) (f t)) := fun j =>
  Pace.sum r.few (fun i => (h i).mul (hg i j))

lemma Pulse.bd_pds (hg : Pulse K d g) (r : Room K d M) {e : ℝ}
    (hb : ∀ t : ℋ ℝ, K.Bd e (op (g t))) (w : List Unit) (t : ℋ ℝ) :
    K.Bd (e + w.length * d) (op (pds w g t)) := by
  apply bd_op
  intro x hx
  have h := hg.act r (hx.score r.pos)
  refine (h.bd_pds r (e := e) (fun s => (hx.act (hb s)).mono (by price)) w t).congr ?_
  evt [hg.uc w.length] with hu
  have he := pds_clm ((actL (I := Slot M) (J := Slot M)).flip x) w (x := t) hu.contDiffAt
  simp only [ContinuousLinearMap.flip_apply, actL_apply] at he
  exact he

lemma Pulse.skew (hg : Pulse K d g) : Pulse K d (skew g) := by
  intro i j
  have h := ((hg i j).band.sub
    ((hg j i).band.clm Complex.conjCLE.toContinuousLinearMap)).clm
      ((ContinuousLinearMap.mul ℝ ℂ).flip (2⁻¹ : ℂ))
  refine h.congr (Ev.all (funext fun z => ?_))
  exact (div_eq_mul_inv _ _).symm

lemma Pulse.powered (hg : Pulse K d g) (r : Room K d M)
    (hs : Ev (∀ t i j, conj (g t i j) = -g t j i))
    (hb : ∀ t : ℋ ℝ, K.Bd d (op (g t))) :
    Powered K d g :=
  ⟨hs, hg.uc, fun w t => (hg.bd_pds r hb w t).mono (by price)⟩

lemma op_skew {M : ℕ} (g : Gen M) (t : ℝ) : op (skew g t) ≤ op (g t) := by
  have e : skew g t =
      (1 / 2 : ℂ) • g t + (- (1 / 2 : ℂ)) • (fun i j => conj (g t j i)) := by
    funext i j
    simp only [skew, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine (op_add ..).trans ?_
  rw [op_smul, op_smul, norm_neg, op_conj (fun i j => g t j i), op_swap]
  norm_num
  price

lemma skew_id {M : ℕ} (g : Gen M) (t : ℝ) (i j : Slot M) :
    conj (skew g t i j) = -skew g t j i := by
  simp [skew, ← neg_div, map_ofNat]

lemma Voiced.carrier {b : ℋ (Slot M → X 4 → Audio)} {e : ℝ}
    (hb : Voiced K b e) (r : Room K d M) :
    Pulse K d (skew (spatial b)) ∧ ∀ t : ℋ ℝ, K.Bd e (Stat.op (skew (spatial b) t)) := by
  constructor
  · apply Pulse.skew
    intro i
    refine (score_listen (hb.slot_band r i) r.pos).congr ?_
    evt [hb.cper] with hp
    rw [listen_apply M (hp i)]
    rfl
  · intro t
    have h : K.Bd e (Stat.op (spatial b t)) := Bd.of_dom (hb.op M t)
    exact fit_cost h (Ev.all ⟨op_nonneg _, op_skew ..⟩)

/-! ## Evolution -/

open scoped _root_.ContDiff Real
open Propagator (duh evolve)
variable {e : ℝ}

private lemma reel_fits (K : Scale) (hd : 0 ≤ d) (t : ℋ ℝ) :
    K.g.Fits ⊤ reel t (fun _ => K.val ^ d) (fun _ => K.val ^ d) := by
  refine ⟨UCAt.of_ev (Ev.all reel_spec.1.contDiffAt), fun w _ hw _ _ => ?_⟩
  have h : Continuous (pds w reel) := continuous_iff_continuousAt.mpr fun _ =>
    (CAt.pds (k := ⊤) (l := 0) reel_spec.1.contDiffAt w le_top).continuousAt
  obtain ⟨C, hC⟩ :=
    ((reel_spec.2.1.pds w).isBounded_of_continuous (by positivity) h).exists_norm_le
  have hb : K.Bd 0 (pds w reel t) :=
    (K.const_bd C).mono_left
      (Ev.all ((hC _ ⟨t, rfl⟩).trans (le_abs_self _)))
  have h : K.Bd (d + 0) (K.val ^ d * pds w reel t) := by est
  refine (h.mono (show d + 0 ≤ d * w.length from ?_)).dom.congr_right ?_
  · rw [add_zero]
    exact le_mul_of_one_le_right hd (by exact_mod_cast List.length_pos_iff.mpr hw)
  · exact Ev.all (by intro _; simp [Real.rpow_mul_natCast K.pos.le])

lemma Powered.cont (h : Powered K d g) : Ev (Continuous g) :=
  (h.uc 0).mono (fun h => h.continuous)

lemma contDiff_driven {I : Type} [Fintype I] {g : ℝ → I → I → ℂ} {y f : ℝ → I → ℂ}
    {n : ℕ} (hg : ContDiff ℝ n g) (hf : ContDiff ℝ n f)
    (hd : ∀ t, HasDerivAt y (act (g t) (y t) + f t) t) :
    ContDiff ℝ n y := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    have hle : (n : ℕ∞ω) ≤ (↑(n+1 : ℕ)) := by exact_mod_cast Nat.le_succ _
    have hg' := hg.of_le hle
    have hf' := hf.of_le hle
    rw [show deriv y = _ from funext fun t => (hd t).deriv]
    simp only [← actL_apply]
    exact (((actL.contDiff.fun_comp hg').clm_apply (ih hg' hf')).add hf' :)

/-- Frequency control for solutions (with some polynomial cost
on solution, on the image of the time fold, and forcing). Induct
for the ℓ² estimate of all derivatives; restrict to one component
only at the very end. -/
lemma score_driven {y : ℋ (Track M)} (r : Room K d M) (hg : Powered K d g)
    (hf : Score K d f) (e : ℝ) (hb : ∀ t : ℋ ℝ, Soft K e (f t))
    (hd : Ev (∀ t, HasDerivAt y (act (g t) (y t) + f t) t))
    (hy : ∀ t : ℋ ℝ, Soft K e (y (reel t))) :
    Score K d (y ∘ reel) := by
  have hu (n : ℕ) : Ev (ContDiff ℝ n y) := by
    evt [hd, hg.uc n, hf.uc n] with hd hg hf
    exact contDiff_driven hg hf hd
  intro j
  refine Pace.of_sym r.pos (Ev.all (fun t => by simp [reel_spec.2.1 t])) e fun t => ?_
  let x : ℋ ℝ := reel t
  have bd (w : List Unit) : Soft K (e + w.length * d) (pds w y x) := by
    induction w using (measure List.length).wf.induction
    rename_i w ih
    have hw := w.eq_nil_or_concat
    simp only [List.concat_eq_append] at hw
    rcases hw with rfl | ⟨w, i, rfl⟩
    · simpa using hy t
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    -- Leibniz costs: for g*y, every split has total exponent
    -- `(1+|p₁|)*d + (e + |p₂|*d) = e + (|w|+1)*d`.
    let z : ℋ ((List Unit × List Unit) → Voice M) :=
      fun p => act (pds p.1 g x) (pds p.2 y x)
    have ha : Soft K (e + (w.length + 1) * d) ((splits w).map z).sum := by
      refine Soft.list fun p hp => ?_
      have h := (splits_perm hp).length_eq
      rw [List.length_append] at h
      refine ((ih p.2 ?_).act (hg.bd p.1 x)).mono ?_
      · change p.2.length < (w ++ [i]).length
        rw [List.length_append, List.length_singleton]; omega
      · rw [← h, Nat.cast_add]; exact le_of_eq (by ring)
    refine (ha.add ((hf.bd_pds r hb w x).mono (by price only [r.pos]))).congr ?_
    -- Identify with the actual derivative.
    evt [hd, hu w.length, hg.uc w.length, hf.uc w.length] with hd hu hg hf
    have dy : pd i y = fun t => actL (g t) (y t) + f t := by
      funext t; rw [actL_apply]; exact (hd t).deriv
    have h := (actL.contDiff.fun_comp hg).clm_apply hu
    rw [pds_snoc, dy, pds_add w h.contDiffAt hf.contDiffAt,
      pds_bilinear actL w hg.contDiffAt hu.contDiffAt]
    simp only [actL_apply, z]
  -- Transfer to component j under time fold.
  apply Sym.comp (f := reel) (g := fun t => y t j) _ (reel_fits K r.pos t)
  refine ⟨fun n _ => (hu n).mono fun h => (contDiff_pi.mp h j).contDiffAt,
    fun w _ _ => ((bd w).slot j).dom.congr ?_ |>.congr_right ?_⟩
  · evt [hu w.length] with h
    exact (pds_apply w h.contDiffAt j).symm
  · exact Ev.all (by intro _; simp [Real.rpow_add K.pos, mul_comm _ d, Real.rpow_mul_natCast K.pos.le])

/-- Folded evolution, for modulation. -/
def rotate {M : ℕ} (g : Gen M) (s : ℝ) : Gen M := evolve g s ∘ reel

lemma Powered.op_evolve (hg : Powered K d g) (s t : ℋ ℝ) :
    K.Bd 0 (op (evolve g s t)) := by
  refine Bd.of_le ?_
  evt [hg.cont, hg.skew] with hg sk
  rw [Real.norm_of_nonneg (op_nonneg _), Real.rpow_zero]
  exact Propagator.op_le_one hg sk s _

lemma Powered.rotate (hg : Powered K d g) (r : Room K d M) (s : ℋ ℝ) :
    Pulse K d (Beam.rotate g s) := by
  intro i
  have h : Soft K 0 (0 : ℋ (Voice M)) := Soft.zero
  refine score_driven (y := fun t => evolve g s t i) r hg (h.score r.pos) 0 (fun _ => h) ?_ ?_
  · evt [hg.cont] with hg
    intro t
    simp only [add_zero]
    exact hasDerivAt_pi.mp (Propagator.deriv hg s t) i
  · exact fun t => fit_cost (hg.op_evolve s (reel t)) (Ev.all ⟨rss_nonneg _, rss_row ..⟩)

/-! ## Duhamel from slab to slice -/

open Set

private lemma time_map (n : ℕ) :
    volume.restrict (Ioc (-π) π) =
      ENNReal.ofReal (2 * π) • (μ (n+1)).map (Function.eval 0) := by
  obtain ⟨c, hc⟩ : ∃ c : ENNReal, (μ (n+1)).map (Function.eval 0) =
      c • volume.restrict (Ioc (-π) π) := by
    rw [μ, Measure.map_smul _ (measurable_pi_apply _).aemeasurable,
      show Torus.cube (n+1) = univ.pi fun _ => Ioc (-π) π by ext; simp [Torus.cube],
      show (volume : Measure (X (n+1))) = Measure.pi (fun _ => volume) from rfl,
      Measure.restrict_pi_pi, Measure.pi_map_eval, smul_smul]
    exact ⟨_, rfl⟩
  have h : 1 = c * ENNReal.ofReal (π + π) := by
    simpa [Measure.map_apply (measurable_pi_apply _)]
      using congrArg (fun m : Measure ℝ => m univ) hc
  rw [hc, smul_smul, two_mul, mul_comm _ c, ← h, one_smul]

lemma mean_le_mass {n : ℕ} {f : X n → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂μ n ≤ mass f := by
  refine le_of_sq_le_sq ?_ (mass_nonneg f)
  simp only [mass_sq, Real.norm_eq_abs, sq_abs]
  exact Even.convexOn_pow even_two |>.map_integral_le
    (continuous_pow 2).continuousOn isClosed_univ (.of_forall fun _ => trivial)
    (integrable_μ hf) (integrable_μ (hf.pow 2))

section
variable {M : ℕ}

lemma rss_slice {f : Track M} (hc : CPer (chorus f)) (t : ℝ) :
    rss (f t) ≤ ports * mass (fun x => chorus f (X.cons t x)) := by
  have h := rss_hear (M := M) (hc.slice t).1
  simpa only [chorus_cons, hear_sing] using h

/-- Estimate on a time slice from the slab norm. ℓ² through duality
and unitarity; the last step is Cauchy-Schwarz in time. -/
lemma rss_march {g : Gen M} {f : Track M} (hg : Continuous g) (hf : Continuous f)
    (sk : ∀ t i j, conj (g t i j) = -g t j i) (hc : CPer (chorus f))
    {s : ℝ} (hs : |s| ≤ π) (t : ℝ) :
    rss (march g s f t) ≤ (ports * (2 * π)) * mass (chorus f) := by
  have hp := ports_nonneg
  rw [march_eq hg hf, mul_assoc]
  dsimp only
  refine rss_le_unit fun y hy => ?_
  have ha := continuous_act (cont_back hg (reel t)) hf
  rw [← dotL_apply, duh, ← ContinuousLinearMap.intervalIntegral_comp_comm _
    (ha.intervalIntegrable _ _)]
  let φ (u : ℝ) := dotL y (act (evolve g u (reel t)) (f u))
  have hφ : Continuous φ := (dotL y).continuous.comp ha
  have hb (u : ℝ) : ‖φ u‖ ≤ rss (f u) := by
    simp only [φ, dotL_apply]
    refine (norm_sum_mul_le ..).trans ((mul_le_of_le_one_right (rss_nonneg _) hy).trans ?_)
    exact (rss_act ..).trans
      (mul_le_of_le_one_left (rss_nonneg _) (Propagator.op_le_one hg sk _ _))
  let b u := mass (fun x => chorus f (X.cons u x))
  have h : Continuous b := hc.continuous_mass_slice
  calc
    _ ≤ ∫ u in uIoc s (reel t), ‖φ u‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ u in Ioc (-π) π, ‖φ u‖ := by
      apply setIntegral_mono_set (hφ.norm.integrableOn_Ioc) (.of_forall (fun _ => norm_nonneg _))
      exact ae_of_all _ (Ioc_subset_Ioc
        (le_min (abs_le.mp hs).1 (abs_le.mp (reel_spec.2.2.2 t)).1)
        (max_le (abs_le.mp hs).2 (abs_le.mp (reel_spec.2.2.2 t)).2))
    _ ≤ ∫ u in Ioc (-π) π, ports * b u :=
      integral_mono hφ.norm.integrableOn_Ioc (continuous_const.mul h).integrableOn_Ioc
        fun u => (hb u).trans (rss_slice hc u)
    _ ≤ _ := by
      rw [integral_const_mul, time_map 3, integral_smul_measure,
        integral_map (measurable_pi_apply _).aemeasurable h.aestronglyMeasurable,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      have ha := mean_le_mass (h.comp (continuous_apply (0 : Fin 4)))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ha.trans (hc.mass_slice.le)) (by positivity)) hp

end

lemma Score.driven (hf : Score K d f) (r : Room K d M) (hg : Powered K d g)
    {s : ℋ ℝ} (hs : Ev (|s| ≤ π)) : Score K d (march g s f) := by
  have hm := hf.band r
  obtain ⟨e, hb⟩ := band_bound hm
  have hp := ports_nonneg
  have Kc (c : ℝ) : K.Bd e (c * K.val ^ e) := by dominance only
  refine (score_driven (y := duh g s f) r hg hf e ?_ ?_ ?_).congr ?_
  · intro t
    refine fit_cost (Kc ports) ?_
    evt [band_cper hm, hb] with hc hb
    exact ⟨rss_nonneg _, (rss_slice hc t).trans (mul_le_mul_of_nonneg_left
      (mass_le (hc.slice t).1 (fun _ => hb _)) hp)⟩
  · evt [hg.cont, hf.cont] with hg hf
    exact fun t => Propagator.duh_deriv hg s t hf
  · intro t
    refine fit_cost (Kc (ports * (2 * π))) ?_
    evt [hg.cont, hf.cont, hg.skew, band_cper hm, hs, hb] with hg hf sk hc hs hb
    have h := rss_march hg hf sk hc hs t
    rw [march_eq hg hf] at h
    exact ⟨rss_nonneg _, h.trans (mul_le_mul_of_nonneg_left (mass_le hc.1 hb) (by positivity))⟩
  · evt [hg.cont, hf.cont] with hg hf
    exact (march_eq hg hf s).symm

/-! ## Tone transfers -/

variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
variable {l : ℝ} {m : Mode}

section

private lemma hear_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {M : ℕ} (hm : m ≠ .sup)
    (L : Voice M →ₗ[ℂ] X 3 → E) {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ v, CPer (L v)) (hb : ∀ v, mass (L v) ≤ C * rss v) :
    ToneMap m (C * ports) (fun f => L (hear M f)) where
  nonneg := mul_nonneg hc ports_nonneg
  cper _ := hp _
  add hf hg := by rw [hear_add hf.1 hg.1, map_add]
  smul a _ := by rw [hear_smul, L.map_smul_of_tower]
  mass _ hf := by
    rw [mul_assoc]
    exact (hb _).trans (mul_le_mul_of_nonneg_left (rss_hear hf.1) hc)
  sup h := False.elim (hm h)

lemma tone_sing_act
    {u : ℋ (P → A → B → Voice M)}
    (hu : ToneS K m e (fun p i j => sing (u p i j))) (hm : m ≠ .sup)
    {g : ℋ (Slot M → Slot M → ℂ)} (hg : K.Bd l (op g)) :
    ToneS K m (l + e) (fun p i j => sing (act g (u p i j))) := by
  have hl : Ev (ToneMap m (op g * ports) (fun v => sing (act g (hear M v)))) := by
    evt []
    let L := sing.comp (actC g).toLinearMap
    have hL v : L v = sing (act g v) := by
      simp only [L, LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply, actC_apply]
    simp only [← hL]
    apply hear_map hm _ (op_nonneg _)
    · intro v; rw [hL]; exact sing_cper _
    · intro v; rw [hL]; exact (mass_sing _).trans (rss_act ..)
  have hd : K.Bd l (op g * ports) := by dominance only [hg]
  simpa only [hear_sing] using hu.map hl hd

variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

variable {u : ℋ (P → A → B → X 4 → Audio)}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma uniform_map (hm : m ≠ .sup)
    (L : ℋ (ℝ → Voice M →ₗ[ℂ] X 3 → E))
    (hb : ∀ (t : ℋ ℝ) (w : ℋ (Voice M)), K.g.Dom (mass (L t w)) (K.val ^ l * rss w))
    (hp : Ev (∀ t w, CPer (L t w))) :
    ∃ c : ℋ ℝ, K.Bd l c ∧ Ev (∀ t, ToneMap m c (fun v => L t (hear M v))) := by
  obtain ⟨c, hc, h⟩ := Dom.uniform (x := fun p => mass (L p.1 p.2))
    (a := fun p => K.val ^ l * rss p.2)
    (p := fun _ : ℝ × Voice M => True) (fun p _ => hb p.1 p.2)
  refine ⟨c * K.val ^ l * ports, by dominance only [hc], ?_⟩
  evt [hp, h] with hp h
  have hc₀ := zero_le_one.trans h.1
  have hk := K.pos.le
  refine fun t => hear_map hm (L t) (by positivity) (hp t) fun w => ?_
  have hw : ‖mass (L t w)‖ ≤ c * |K.val ^ l * rss w| := h.2 (t, w) trivial
  rw [mul_assoc, ← abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hk _) (rss_nonneg w))]
  exact (le_abs_self _).trans hw

/-- Spatial analysis and synthesis, for packet prices including slab. -/
lemma cast_listen (h : PriceT K 0 d m e u) (rm : Room K d M) (hm : m ≠ .sup)
    {b : ℋ (Slot M → X 4 → E)} (hb : Voiced K b l)
    {a : ℝ} (ha : a = 0 ∨ (a = d ∧ High K d b)) :
    PriceT K a d m (e + l) (fun p i j => castRow b (listen M (u p i j))) := by
  rw [add_comm]
  have hv p i j := (score_listen (h.band p i j) rm.pos).cast rm hb ha
  obtain ⟨_, hc, ht⟩ := uniform_map hm (play b) hb.mass_play
    (hb.cper.mono (fun hp => play_cper hp))
  refine ⟨hv, h.tone.map ht hc ?_ ?_⟩
  · exact Ev.forall_dep.mpr fun p => Ev.forall_dep.mpr fun i => Ev.forall_dep.mpr fun j =>
      band_cper (hv p i j)
  · evt [h.tone.cper] with hp
    intro p i j t x
    rw [castRow_cons, listen_apply M (hp ..)]
    rfl

end

variable {f : ℋ (P → A → B → Track M)}

lemma SPrice.sing (h : SPrice K d m e f) (hm : m ≠ .slab) (t : ℋ ℝ) :
    ToneS K m e (fun p i j => Beam.sing (f p i j t)) :=
  (h.tone.slice hm t).congr (Ev.all (by intros; simp only [chorus_cons]))

section
variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

lemma sPrice_of_sing (r : Room K d M) (hm : m ≠ .slab)
    (hc : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), Score K d (f p i j))
    (ht : ∀ t : ℋ ℝ, ToneS K m e (fun p i j => sing (f p i j t))) :
    SPrice K d m e f := by
  refine ⟨fun p i j => (hc p i j).band r, ⟨?_, ?_, fun h => (hm h).elim⟩⟩
  · simp only [Ev.forall_dep]
    exact fun p i j => band_cper ((hc p i j).band r)
  · exact fun _ t => (ht t).congr (Ev.all (by intros; simp only [chorus_cons]))

end

private def mic {M : ℕ} (x : X 3) : Voice M →L[ℂ] Audio :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj x).comp sing)

private lemma mic_apply {M : ℕ} (x : X 3) (v : Voice M) :
    mic x v = sing v x := by simp [mic]

lemma norm_sing {M : ℕ} (x : X 3) (v : Voice M) :
    ‖sing v x‖ ≤ Fintype.card (box M) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))]
  intro j
  rw [sing_apply]
  refine (norm_sum_le ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ‖v‖ (fun m _ => ?_)).trans ?_
  · rw [norm_mul, norm_wave, mul_one]
    exact norm_le_pi_norm ..
  · simp only [Finset.card_univ, nsmul_eq_mul, le_refl]

private lemma tone_seg
    (hc : Ev (∀ p i j, Continuous (f p i j)))
    (h : ∀ t : ℋ ℝ, ToneS K m e (fun p i j => sing (f p i j t)))
    {s t : ℋ ℝ} (hl : K.Bd l (t - s)) :
    ToneS K m (l + e) (fun p i j x => ∫ u in Ioc s t, sing (f p i j u) x) := by
  refine (ToneS.integral (μ := volume.restrict (Ioc s t)) (s := univ) (w := fun _ => 1)
    (u := fun u p i j => sing (f p i j u)) (Ev.all (Eventually.of_forall (fun _ => trivial)))
    (Ev.all (integrable_const _)) (l := l) ?_ ?_ ?_ (fun u _ => h u)).congr ?_
  · simp only [abs_one, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc]
    exact hl.mono_left (Ev.all (by
      intro _; rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (norm_nonneg _)))
  · evt [hc] with hc
    intro p i j x
    simp only [one_smul]
    simp only [← mic_apply]
    exact ((mic x).continuous.comp (hc p i j)).aestronglyMeasurable
  · evt [hc] with hc
    intro p i j
    simp only [one_smul]
    exact ⟨_, (continuous_const.mul (hc p i j).norm).integrableOn_Ioc,
      Eventually.of_forall (fun u x => norm_sing x _)⟩
  · simp only [one_smul]
    exact Ev.all trivial

lemma tone_integral
    (hc : Ev (∀ p i j, Continuous (f p i j)))
    (h : ∀ t : ℋ ℝ, ToneS K m e (fun p i j => sing (f p i j t)))
    {s t : ℋ ℝ} (hl : K.Bd l (t - s)) :
    ToneS K m (l + e) (fun p i j => sing (∫ u in s..t, f p i j u)) := by
  have hl' : K.Bd l (s - t) := hl.neg.congr (Ev.all (neg_sub ..))
  refine ((tone_seg hc h hl).sub (tone_seg hc h hl')).congr ?_
  evt [hc] with hc
  funext p i j x
  simp only [← mic_apply]
  exact (mic x).intervalIntegral_comp_comm ((hc p i j).intervalIntegrable _ _)

variable {s t : ℋ ℝ}

/-- Slicewise tones under Duhamel with unitary evolution. The price loss
is the cost of the integration length. Includes adaptive white estimates. -/
lemma tone_duh (hm : m ≠ .sup) (hg : Powered K d g)
    (hc : Ev (∀ p i j, Continuous (f p i j)))
    (h : ∀ t : ℋ ℝ, ToneS K m e (fun p i j => sing (f p i j t)))
    (hl : K.Bd l (t - s)) :
    ToneS K m (l + e) (fun p i j => sing (duh g s (f p i j) t)) := by
  refine tone_integral (f := fun p i j u => act (evolve g u t) (f p i j u)) ?_ ?_ hl
  · evt [hc, hg.cont] with hc hg
    exact fun p i j => continuous_act (cont_back hg t) (hc p i j)
  · exact fun u => (tone_sing_act (h u) hm (hg.op_evolve u t)).mono (by price)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam
