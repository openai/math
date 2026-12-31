module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.Symbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Frequency band estimates and TorAPI

Bernstein, off-diagonal rapid decay of products, wave commutator with annular
multipliers. The commutator argument on comparable frequencies uses just
the spatial localization of the convolution kernel. On non-comparable
frequencies it is simpler, as all nonzero contributions are rapid.

After this come basic Y and H properties and the X packet equivalence.
`XB` is a convenient form of X-cost on a frequency band:
L² plus wave against tests of comparable frequency.
It is stable under annular multipliers and is exactly what the
normal-equations atom decomposition needs. In addition to these band
facts, general X-cost is equivalent to uniform packet cost on weighted
dyad pieces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix Ultra.Auction Ultra.Grow

open MeasureTheory Set Micro Cyl Gauge Ultra Zoom
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

local notation "Fld(" E ")" => Hy (V 4 → E)

/-! ## Products of frequency bands -/

namespace Band

variable {C k l : ℝ}

/-- Lifting a real scalar band product to the complex convolution formula. -/
lemma mul_hi (hC : 1 ≤ C) (hl : 1 ≤ l) (hk : 2 * C^2 * l ≤ k)
    {z : V 4 → ℝ} {v : V 4 → E} (hz : Band C k z) (hv : Band C l v) :
    Band (2*C) k (z • v) := by
  have r := hz.reg.smul hv.reg
  refine ⟨r.p, r.d, fun L j h => ?_⟩
  let I := ContinuousLinearMap.id ℝ ℝ
  have eq : rayAnalyze L (z • v) =
      analyze ((complexRay I ∘ z) * (complexRay L ∘ v)) := by
    rw [ray_eq]; congr 1; funext x
    change complexRay L (z x • v x) = (z x : ℂ) * complexRay L (v x)
    rw [map_smul, Complex.real_smul]
  by_contra hn
  apply h
  rw [eq, ← (hasSum_analyze_mul ?_ ?_ j).tsum_eq, ← ray_eq, ← ray_eq]
  · refine (tsum_congr (g:=fun _ => 0) ?_).trans tsum_zero
    intro i
    by_contra p
    exact hn (sub_add_cancel j i ▸ add_freq hC hl hk (hz.band I (left_ne_zero_of_mul p))
      (hv.band L (right_ne_zero_of_mul p)))
  · exact memLp_tvol (hz.reg.clm _).c _
  · exact memLp_tvol (hv.reg.clm _).c _

lemma bil_hi [FiniteDimensional ℝ E] (hC : 1 ≤ C) (hl : 1 ≤ l) (hk : 2*C^2*l ≤ k)
    {u : V 4 → E} {v : V 4 → F} (hu : Band C k u) (hv : Band C l v)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Band (2*C) k (fun x => L (u x) (v x)) := by
  have eq : (fun x => L (u x) (v x)) = ∑ i : Dim E, (coord i ∘ u) • (L (dir i 1) ∘ v) := by
    funext x
    conv_lhs => rw [← reassemble (u x), map_sum, sum_apply]
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change L (dir i _) _ = coord i (u x) • L (dir i 1) _
    rw [← smul_apply, ← map_smul, ← map_smul]
    simp
  rw [eq]
  exact Band.sum fun _ _ => mul_hi hC hl hk (hu.clm _) (hv.clm _)

lemma bernstein (hC : 1 ≤ C) (hk : 1 ≤ k) {z : V 4 → ℝ} (hz : Band C k z)
    {r} (hr : L2 tvol z r) (x : V 4) : ‖z x‖ ≤ (2 * (C*k)) ^ 2 * r := by
  let f := Complex.ofRealCLM ∘ z
  have hf : Reg ∞ f := hz.reg.clm _
  have a : Function.support (analyze f) ⊆ freqSet C k := by
    have h := hz.band (.id ℝ ℝ)
    rw [ray_eq] at h
    exact h
  have b : Ball 1 (analyze f) r :=
    (ball_analyze_iff (memLp_tvol hf.c _)).mpr
      ⟨hr.lnonneg, by simpa [f] using hr.lintegral_sq⟩
  have t := b.synth_band (one_le_mul_of_one_le_of_one_le hC hk)
    (fun _ h => (norm_le_brk _).trans (a h).2) x
  rw [synth_analyze hf.p hf.c
    (FinSupp.summable ((finite_freqSet C k).subset a))] at t
  norm_num [f] at t
  exact t

end Band

/-! ## Oscillatory fields -/

structure OnBand (k : Hy ℝ) (u : Fld(E)) : Prop where
  one : Ev (1 ≤ k)
  band : ∃ C : ℝ, 1 ≤ C ∧ Ev (Band C k u)

variable {C D : ℝ} {k l m A U Z : Hy ℝ} {s : Hy MSym}
  {a b : Hy Coeff} {c z : Fld(ℝ)} {u : Fld(E)} {v : Fld(F)} {w : Hy (ℝ → ℝ)}

lemma widen (hk : Ev (1 ≤ k)) (hC : 1 ≤ C) (hd : C ≤ D) (hu : Ev (Band C k u)) :
    Ev (Band D k u) :=
  (hk.and hu).mono fun g => g.2.mono (zero_le_one.trans g.1) (zero_lt_one.trans_le hC) hd

lemma onb (hk : Ev (1 ≤ k)) (hC : 1 ≤ C) (hu : Ev (Band C k u)) :
    OnBand k u := ⟨hk, C, hC, hu⟩

namespace OnBand

lemma tr (hu : OnBand k u) : TR ∞ u := by
  obtain ⟨_, _, b⟩ := hu.band
  exact TR.of_band b

lemma base (hu : OnBand k u) : TR 0 u := hu.tr.base

lemma two (hu : OnBand k u) : TR 2 u := hu.tr.two

lemma clm (hu : OnBand k u) (L : Hy (E →L[ℝ] F)) : OnBand k (L ∘ u) := by
  obtain ⟨_, hC, b⟩ := hu.band
  exact onb hu.one hC (b.mono fun g => g.clm L)

lemma pds (hu : OnBand k u) (ds : List (Fin 4)) : OnBand k (pds ds u) := by
  obtain ⟨_, hC, b⟩ := hu.band
  exact onb hu.one hC (b.mono fun g => g.pds ds)

lemma pd (hu : OnBand k u) (i : Fin 4) : OnBand k (pd i u) :=
  hu.pds [i]

lemma both (hu : OnBand k u) (hv : OnBand l v) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (Band C k u) ∧ Ev (Band C l v) := by
  obtain ⟨C, hC, p⟩ := hu.band
  obtain ⟨D, hD, q⟩ := hv.band
  exact ⟨max C D, le_max_of_le_left hC, widen hu.one hC (le_max_left ..) p,
    widen hv.one hD (le_max_right ..) q⟩

end OnBand

lemma AtomBd.onb [Zoom] (hu : AtomBd a C k m u A) (hC : 1 ≤ C) :
    OnBand k u := Spaces.onb hu.k1 hC hu.band

variable [FiniteDimensional ℝ E]

lemma AnnOp.onb (g : AnnOp C k s) (u : Fld(E)) : OnBand k (mult s u) :=
  Spaces.onb g.one g.width (g.band u)

lemma dyad_onb (hk : Ev (1 ≤ k)) (u : Fld(E)) : OnBand k (dyad k u) :=
  (dyad_ann hk).onb u

lemma OnBand.mult (hu : OnBand k u) (g : Scaled l s) : OnBand k (mult s u) := by
  obtain ⟨_, hC, b⟩ := hu.band
  exact onb hu.one hC (g.keep b)

lemma OnBand.sup {B : Budget} (hu : OnBand k u) (h : u ≲g[B, L2 tvol] A)
    (x : Hy (V 4)) :
    ‖u x‖ ≲[B] k^2 * A := by
  refine norm_dual fun L => ?_
  obtain ⟨C, hC, b⟩ := hu.band
  obtain ⟨r, p, q⟩ := h.l_clm L
  have i : Ev (‖L (u x)‖ ≤ (2 * (C*k)) ^ 2 * r) := by
    filter_upwards [hu.one, b, p] with _ hk bu g
    exact Band.bernstein hC hk (bu.clm L) g x
  ugrow [q, i]

variable [KernelAPI]

lemma win_fix (hk : Ev (1 ≤ k)) (hC : 1 ≤ C) (hu : Ev (Band C k u)) :
    Ev (mult (win C k) u = u) := by
  filter_upwards [hk, hu, (win_ann hC hk).fin] with _ p q g
  exact g.fix_band (fun _ => win_one hC p) q

lemma AnnOp.zero (g : AnnOp C k s) (hu : OnBand l u) (ne : ¬ k ≐ l) :
    Ev (mult s u = 0) := by
  obtain ⟨_, hD, b⟩ := hu.band
  filter_upwards [freq_disjoint g.width hD g.one hu.one ne, g.support, g.fin, b]
    with _ h p q r
  exact q.zero_band (fun _ m => by_contra fun hz => disjoint_left.mp h (p hz) m) r

lemma low_keeps (hk : Ev (1 ≤ k)) (hu : OnBand l u) (hl : l ≺ k) :
    Ev (low k u = u) := by
  obtain ⟨C, _, b⟩ := hu.band
  filter_upwards [low_fix_band hk hl C, (low_scaled hk).fin, b] with _ h g r
  exact g.fix_band h r

lemma low_zero (hk : Ev (1 ≤ k)) (hu : OnBand l u) (hl : k ≺ l) :
    Ev (low k u = 0) := by
  obtain ⟨_, hC, b⟩ := hu.band
  filter_upwards [low_zero_band hC hk hu.one hl, (low_scaled hk).fin, b] with _ h g r
  exact g.zero_band h r

lemma test_zero_off (hz : OnBand k z) (hu : OnBand l u) (ne : ¬ k ≐ l) :
    Ev (test z u = 0) := by
  obtain ⟨_, hC, b⟩ := hz.band
  have g := win_ann hC hz.one
  filter_upwards [g.adj hz.base hu.base, g.zero hu ne, win_fix hz.one hC b]
    with _ p q r
  rwa [r, q, test_zero, eq_comm] at p

lemma OnBand.pd_size (hu : OnBand k u) {B : Budget} (h : u ≲g[B, L2 tvol] A)
    (i : Fin 4) :
    SmoothBranching.pd i u ≲g[B, L2 tvol] k * A := by
  obtain ⟨_, hC, b⟩ := hu.band
  have p := (dScaled hC hu.one i).l2 hu.base h
  exact (L_ev.smul (.refl k) p).congr ((hu.one.and b).mono fun g => d_formula hC g.1 g.2 i)

section

variable [Zoom]

lemma OnBand.osc (hu : OnBand k u) (h : u ≲g[subp, L2 tvol] A) :
    Osc k u A :=
  ⟨hu.one, hu.two, h, hu.pd_size h,
   fun i j => ((hu.pd j).pd_size (hu.pd_size h j) i).trans (by ugrow [])⟩

lemma crude_atom (ha : MacField a) (hk : Ev (1 ≤ k)) (hC : 1 ≤ C)
    (hu : Ev (Band C k u)) (h : u ≲g[subp, L2 tvol] U) :
    AtomBd a C k k u (k * U) :=
  ⟨hk, .of_forall le_rfl, hu, h.trans (by ugrow [hk]),
   (((onb hk hC hu).osc h).rough ha).trans (by ugrow [hk])⟩

namespace AtomBd

omit [FiniteDimensional ℝ E] [KernelAPI] in
lemma congr {w : Fld(E)} (hu : AtomBd a C k m u A) (e : Ev (u = w)) :
    AtomBd a C k m w A :=
  ⟨hu.m1, hu.mle, (hu.band.and e).mono fun g => g.2 ▸ g.1, hu.size.congr e,
   hu.waveSize.congr (e.mono fun p => congrArg _ p)⟩

omit [FiniteDimensional ℝ E] [KernelAPI] in
lemma widen (hu : AtomBd a C k m u A) (hC : 1 ≤ C) (le : C ≤ D) :
    AtomBd a D k m u A :=
  { hu with band := Spaces.widen hu.k1 hC le hu.band }

lemma shift (hu : AtomBd a C k m u A) (hC : 1 ≤ C) (ha : MacField a) (y : Hy (V 4)) :
    AtomBd a C k m (sh y u) ((1+k*‖y‖) * A) := by
  have p := hu.onb hC
  exact ⟨hu.m1, hu.mle, hu.band.mono (fun g => g.shift y),
    (l2_shift p.base hu.size y).trans (by ugrow [p.one]),
    ((p.osc hu.size).wave_shift ha (by ugrow [p.one, hu.m1]) hu.waveSize y).trans (by ugrow [])⟩

lemma scale_op (hu : AtomBd a C k m u A) (hC : 1 ≤ C) (ha : Macro a)
    (g : Scaled l s) (price : k ≲[subp] l) :
    AtomBd a C k m (mult s u) A := by
  have p := hu.onb hC
  refine ⟨hu.m1, hu.mle, g.keep hu.band, g.l2 p.base hu.size, ?_⟩
  have t := g.l2 (ha.tr_wave p.two) hu.waveSize
  exact (L_ev.sub t
    (((p.osc hu.size).comm ha g price).trans (by ugrow [p.one, hu.m1]))).congr
      (.of_forall (sub_sub_cancel ..))

lemma pd (hu : AtomBd a C k m u A) (hC : 1 ≤ C) (ha : Macro a) (i : Fin 4) :
    AtomBd a C k m (pd i u) (k*A) :=
  ((hu.scale_op hC ha (dScaled hC hu.k1 i) (.refl _)).smul k).congr
    ((hu.k1.and hu.band).mono fun g => d_formula hC g.1 g.2 i)

lemma primitive (hu : AtomBd a C k m u A) (hC : 1 ≤ C) (ha : Macro a) (hk : Ev (C < k)) :
    ∃ v : Hy (Fin 4 → V 4 → E), Ev (k • u = ∑ i, SmoothBranching.pd i (v i)) ∧
      ∀ i : Fin 4, AtomBd a C k m (v i) A :=
  ⟨fun i => mult (pSym C k i) u, (hk.and hu.band).mono (fun g => p_formula hC g.1 g.2),
   fun i => hu.scale_op hC ha (pScaled hC hu.k1 i) (.refl _)⟩

end AtomBd

end

/-! ## Off-diagonal estimates, via antiderivatives -/

lemma anti_band (hC : 1 ≤ C) (hk : Ev (C < k)) (hu : Ev (Band C k u)) :
    Anti k u (fun i => kern (pSym C k i)) := by
  have g := pScaled hC (hk.mono fun p => hC.trans p.le)
  have r := (TR.of_band hu).base
  have e : Ev (∀ i, mult (pSym C k i) u = avg (kern (pSym C k i)) u) :=
    Filter.eventually_all.mpr fun i => (g i).kernel r
  refine ⟨fun i => (g i).loc, ?_, ?_⟩
  · filter_upwards [hk, hu, e] with _ p q f
    simpa only [f] using p_formula hC p q
  · exact Filter.eventually_all.mpr fun i =>
      (((g i).reg u).lower (by decide)).congr ((g i).kernel r)

lemma offdiag_one [FiniteDimensional ℝ G] {b : Fld(F)} {B : Budget} (n d : ℕ)
    (L : Hy (F →L[ℝ] E →L[ℝ] G)) (hC : 1 ≤ C) (hk : Ev (C < k))
    (hu : Ev (Band C k u)) (hb : TR n b)
    (h : ∀ ds : List (Fin 4), ds.length = n → ∀ y : Hy (V 4),
      ‖∫ x, L (pds ds b x) (u (x+y)) ∂tvol‖ ≲[B] (1+k*‖y‖)^d * A) :
    k^n * ‖∫ x, L (b x) (u x) ∂tvol‖ ≲[B] A :=
  (anti_band hC hk hu).offdiag (hk.mono fun p => hC.trans p.le) (TR.of_band hu).base hb
    (d:=d) h

def flipCL :
    (E →L[ℝ] F →L[ℝ] G) →L[ℝ] F →L[ℝ] E →L[ℝ] G :=
  (ContinuousLinearMap.flipₗᵢ ℝ E F G).toLinearIsometry.toContinuousLinearMap

def rotateCL {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : H →L[ℝ] E →L[ℝ] F →L[ℝ] G) :
    E →L[ℝ] F →L[ℝ] H →L[ℝ] G :=
  flipCL.comp (flipCL T)

lemma offdiag_bil {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ G]
    {b : Fld(H)} {B : Budget} (n d : ℕ)
    (T : H →L[ℝ] E →L[ℝ] F →L[ℝ] G)
    (hl : Ev (1 ≤ l)) (hk : Ev ((8*C)^2 * l ≤ k)) (hC : 1 ≤ C)
    (hu : Ev (Band C k u)) (hv : Ev (Band C l v)) (hb : TR n b)
    (h : ∀ ds : List (Fin 4), ds.length = n → ∀ y : Hy (V 4),
      ‖∫ x, T (pds ds b x) (u (x+y)) (v (x+y)) ∂tvol‖ ≲[B] (1+k*‖y‖)^d * A) :
    k^n * ‖∫ x, T (b x) (u x) (v x) ∂tvol‖ ≲[B] A := by
  have p : Ev (Band (2*C) k (fun x => rotateCL T (u x) (v x))) := by
    have sep : Ev (2*C^2*l ≤ k) := by aprice [hl,hk,hC]
    filter_upwards [hl, sep, hu, hv] with _ p q r t
    exact Band.bil_hi hC p q r t _
  have t := offdiag_one (A:=A) (B:=B) n d (.apply ℝ G)
    (by aprice [hC]) (by aprice [hl,hk,hC]) p hb
  have e (x y z) : rotateCL T x y z = T z x y := rfl
  simp only [ContinuousLinearMap.apply_apply, e] at t
  exact t h

lemma offdiag_two [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {c : Fld(E →L[ℝ] F →L[ℝ] G)} {B : Budget} (n d : ℕ)
    (hl : Ev (1 ≤ l)) (hk : Ev ((8*C)^2 * l ≤ k)) (hC : 1 ≤ C)
    (hu : Ev (Band C k u)) (hv : Ev (Band C l v))
    (hc : TR n c)
    (h : ∀ ds : List (Fin 4), ds.length = n → ∀ y : Hy (V 4),
         ‖∫ x, pds ds c x (u (x+y)) (v (x+y)) ∂tvol‖ ≲[B] (1+k*‖y‖)^d * A) :
    k^n * ‖∫ x, c x (u x) (v x) ∂tvol‖ ≲[B] A :=
  offdiag_bil n d (.id ℝ _) hl hk hC hu hv hc h

lemma packetKit [Zoom] : PacketKit E where
  pd_l2 hk hC hu := (onb hk hC hu).pd_size
  sup hk hC hu := (onb hk hC hu).sup
  pdAtom ha hC hu := hu.pd hC ha
  primitive ha hC hu hk := hu.primitive hC ha (by aprice [hC,hk])
  shiftAtom ha hC hu y := hu.shift hC ha.toMacField y
  offdiag n d hl hk hC hu hv hp hc := offdiag_two n d hl hk hC hu hv (TR.mk hp hc)

/-! Enough rapid decay to absorb weight ratios and a dyad selection cost. -/

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [KernelAPI] in
lemma norm_congr {x y : Hy E} {B : Budget} (e : Ev (x = y))
    (h : ‖y‖ ≲[B] A) :
    ‖x‖ ≲[B] A := by
  have p : Ev (‖x‖ = ‖y‖) := e.mono fun g => congrArg _ g
  ugrow [p,h]

omit [KernelAPI] in
private lemma separated_product (hz : OnBand k z) (hu : OnBand l u) (ne : ¬ k ≐ l) :
    ∃ (K : Hy ℝ) (C : ℝ), k+l ≲ K ∧ 1 ≤ C ∧ Ev (C < K) ∧ Ev (Band C K (z • u)) := by
  obtain ⟨C, hC, p, q⟩ := hz.both hu
  have hc : 1 ≤ 2*C := by aprice [hC]
  rcases show l ≺ k ∨ k ≺ l by ugrow [ne] with h|h
  · refine ⟨k, 2*C, by ugrow [h], hc, ?_, ?_⟩
    · aprice [hz.one,hu.one,h]
    · filter_upwards [p,q,hu.one,sep_large hz.one h (2*C^2)] with _ a b c d
      exact Band.mul_hi hC c d.le a b
  · refine ⟨l, 2*C, by ugrow [h], hc, ?_, ?_⟩
    · aprice [hz.one,hu.one,h]
    · filter_upwards [p,q,hz.one,sep_large hu.one h (2*C^2)] with _ a b c d
      exact Band.bil_hi hC c d.le b a (ContinuousLinearMap.lsmul ℝ ℝ).flip

omit [FiniteDimensional ℝ E] [KernelAPI] in
lemma test_slide2 (c z : V 4 → ℝ) (u : V 4 → E) :
    test c (z • u) = test z (c • u) := by
  rw [test_slide, test_slide, show z • c = c • z from mul_comm ..]

variable [Zoom]

omit [KernelAPI] in
private lemma order_gain (hw : Moderate w) (hk : Ev (1 ≤ k)) (hl : Ev (1 ≤ l))
    {K : Hy ℝ} (hK : Ev (1 ≤ K)) (big : k+l ≲ K) :
    ∃ n : ℕ, l^2 * (k+l)^4 * w k ≲[subp] K^n * w l := by
  obtain ⟨r, hr, g⟩ := hw.order
  obtain ⟨n, hn⟩ := exists_nat_gt (6+r)
  have p : k/l+l/k ≲ K := by ugrow [big,hk,hl]
  have q : (k/l+l/k)^r ≲ K^r := by aprice [p,hk,hl,hK,hr]
  have v : K^6*K^r ≲ K^n := by aprice [hK,hn]
  exact ⟨n, by ugrow [hk,hl,big,g hk hl,q,v]⟩

lemma rapid_mac (hw : Moderate w) (hz : OnBand k z) (hu : OnBand l u)
    (ne : ¬ k ≐ l) (hc : MacField c)
    (small : z ≲g[subp, L2 tvol] 1)
    (b : u ≲g[subp, L2 tvol] l^2 * (A / w l)) :
    ‖test z (c • u)‖ ≲[subp] A / w k / (k+l)^4 := by
  obtain ⟨K, C, big, hC, hK, band⟩ := separated_product hz hu ne
  obtain ⟨n, gain⟩ := order_gain hw hz.one hu.one (hK.mono fun h => hC.trans h.le) big
  apply norm_congr (.of_forall (test_slide2 z c u))
  have h : K^n * ‖test c (z • u)‖ ≲[subp] l^2 * (A / w l) := by
    simp only [test_def]
    refine offdiag_one n 0 (.lsmul ℝ ℝ) hC hK band (hc.tr n) ?_
    intro ds _ y
    simp only [pow_zero]
    change ‖∫ x, pds ds c x • ((sh y z • sh y u) x) ∂tvol‖ ≲[subp] _
    simp only [← test_def]
    apply norm_congr (.of_forall (test_slide2 ..))
    exact test_bound (l2_shift hz.base small y)
      ((hc.pds ds).mul_l2 (l2_shift hu.base b y))
  ugrow [hz.one, hu.one, hw.pos hz.one, hw.pos hu.one, gain, h]

lemma rapid_wave (ha : MacField a) (hw : Moderate w)
    (hz : OnBand k z) (hu : OnBand l u)
    (ne : ¬ k ≐ l) (small : z ≲g[subp, L2 tvol] 1)
    (b : u ≲g[subp, L2 tvol] A / w l) :
    ‖test z (wave a u)‖ ≲[subp] A / w k / (k+l)^4 := by
  have e : Ev (test z (wave a u) = ∑ t : WTerm, test z (t.coef a • pds t.dirs u)) := by
    filter_upwards [ha.tr 1, hz.base, hu.two] with _ p q h
    rw [wave_terms, test_sum q.c]
    exact fun t _ => ((t.coef_reg (n:=0) p).smul (t.dirs_reg h)).c
  apply norm_congr e
  exact norm_sum fun t _ =>
    rapid_mac hw hz (hu.pds _) ne (ha.coef t) small ((hu.osc b).dirs t)

/-! ## Annular wave commutator -/

def err (s : MSym) (a : Coeff) (u : V 4 → E) :=
  mult s (wave a u) - wave a (mult s u)

namespace AnnOp

omit [KernelAPI] in
lemma err_tr (g : AnnOp C k s) (ha : MacField a) (u : Fld(E)) :
    TR 2 (err s a u) := by
  apply (g.reg _).two.sub
  filter_upwards [ha.tr 3, g.reg u] with _ p q
  exact Reg.wave p (q.mono (by decide))

omit [KernelAPI] in
lemma err_adj (g : AnnOp C k s) (ha : Macro a) (hz : TR 2 z) (hu : TR 2 u) :
    Ev (‖test z (err s a u)‖ = ‖test (err s a z) u‖) := by
  filter_upwards [g.fin, g.sa, ha.tr 1, ha.symm, hz, hu] with _ gs sa p q r t
  have gz := (gs.reg z).mono (show (2 : ℕ∞ω) ≤ ∞ by decide)
  have gu := (gs.reg u).mono (show (2 : ℕ∞ω) ≤ ∞ by decide)
  have sub {x y : V 4 → ℝ} (cx : Continuous x) (cy : Continuous y) :
      test (x-y) u = test x u - test y u := by
    simp only [test_def, Pi.sub_apply, sub_smul]
    exact integral_sub (tor_int (cx.smul t.c)) (tor_int (cy.smul t.c))
  rw [err, err, test_sub r.c (gs.reg _).c (Reg.wave (n:=0) p gu).c,
    sub (gs.reg _).c (Reg.wave (n:=0) p gz).c,
    gs.adj sa r.base (Reg.wave p t), test_wave p q r gu,
    test_wave p q gz t, gs.adj sa (Reg.wave p r) t.base, norm_sub_rev]

lemma l2_test (g : AnnOp C k s) (hu : TR 0 u)
    (h : ∀ z : Fld(ℝ), OnBand k z → z ≲g[subp, L2 tvol] 1 → ‖test z u‖ ≲[subp] A) :
    mult s u ≲g[subp, L2 tvol] A :=
  l2_test_reg (g.reg u).base fun z hz b =>
    norm_congr (g.adj hz hu) (h _ (g.onb z) (g.l2 hz b))

lemma err_sep (g : AnnOp C k s) (ha : Macro a) (hw : Moderate w) (hu : OnBand l u)
    (b : u ≲g[subp, L2 tvol] A / w l) (ne : ¬ k ≐ l) :
    err s a u ≲g[subp, L2 tvol] A / w k / (k+l)^4 := by
  refine (g.l2_test (ha.tr_wave hu.two)
    (fun z hz sz => rapid_wave ha.toMacField hw hz hu ne sz b)).congr ?_
  filter_upwards [g.zero hu ne] with _ e
  rw [err, e, wave_zero, sub_zero]

omit [KernelAPI] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.Moderate.comp (h : Moderate w)
    (hk : Ev (1 ≤ k)) (hl : Ev (1 ≤ l)) (e : k ≐ l) :
    w k ≐[subp] w l := h.same hk hl (by ugrow [e])

omit [KernelAPI] [Zoom] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.dy_one (h : Ev (Dyadic l)) : Ev (1 ≤ l) :=
  h.mono Dyadic.one_le

lemma comm (g : AnnOp C k s) (ha : Macro a) (hw : Moderate w) (hu : TR 2 u)
    (b : ∀ l : Hy ℝ, Ev (Dyadic l) → dyad l u ≲g[subp, L2 tvol] A / w l) :
    err s a u ≲g[subp, L2 tvol] k * (A / w k) := by
  apply l2_test_reg (g.err_tr ha.toMacField u)
  intro z hz sz
  obtain ⟨l, dl, p⟩ := hu.base.select_test (g.err_tr ha.toMacField z).base g.one
  have hl := dy_one dl
  have m := dyad_onb hl u
  have bd : err s a (dyad l u) ≲g[subp, L2 tvol] k * (A / w k) / (l/k+k/l) := by
    by_cases e : k ≐ l
    · exact ((m.osc (b l dl)).comm ha g.toScaled (by ugrow [e])).trans
        (by ugrow [e,g.one,hl,hw.comp g.one hl e])
    · exact (g.err_sep ha hw m (b l dl) e).trans (by ugrow [g.one,hl])
  ugrow [p,g.err_adj ha hz hu,g.err_adj ha hz m.two,test_bound sz bd]

lemma comm_plain (g : AnnOp C k s) (ha : Macro a) (hu : TR 2 u)
    (b : u ≲g[subp, L2 tvol] A) :
    err s a u ≲g[subp, L2 tvol] k * A := by
  have h := g.comm (A:=A) ha Moderate.one hu
  simp only [Pi.one_apply, div_one] at h
  exact h fun l dl => (dyad_ann (dy_one dl)).l2 hu.base b

lemma projector (g : AnnOp C k s) (ha : Macro a) :
    Normal.Projector a C k (fun u => mult s u) where
  band _ := g.band _
  adj hz hu := (g.adj hz hu).mono Eq.symm
  l2 hz := g.l2 hz
  comm := g.comm_plain ha

lemma wave (g : AnnOp C k s) (ha : Macro a) (hu : TR 2 u)
    (b : u ≲g[subp, L2 tvol] U)
    (price : k * U ≲[subp] A)
    (cost : wave a u ≲g[subp, L2 tvol] A) :
    wave a (mult s u) ≲g[subp, L2 tvol] A :=
  (L_ev.sub (g.l2 (ha.tr_wave hu) cost) ((g.comm_plain ha hu b).trans price)).congr
    (.of_forall (sub_sub_cancel ..))

end AnnOp

/-! ## Y test transport

To paint a Y-field by a macroscopic cutoff, paint the testing atom instead,
then resolve that in dyadic frequencies. Compatible with changing the wave
coefficients off the support.
-/

namespace AtomBd

omit [KernelAPI] [FiniteDimensional ℝ E] in
lemma l2 (hu : AtomBd a C k m u A) :
    u ≲g[subp, L2 tvol] A :=
  hu.size.trans (by ugrow [hu.k1,hu.m1])

lemma cut_near (hz : AtomBd b C k m u 1) (hC : 1 ≤ C)
    (ha : Macro a) (hc : MacField c) (hab : Agree a b c)
    (g : AnnOp D l s) (e : k ≐ l) :
    AtomBd a D l (min m l) (mult s (c • u)) 1 := by
  have hk := hz.k1
  have hm := hz.m1
  have hl := g.one
  have p := hz.onb hC
  have tr : TR 2 (c • u) := (hc.tr 2).smul p.two
  have sz := hc.mul_l2 hz.size
  have wv := ((p.osc hz.size).cut ha.toMacField hc hab (by ugrow [hm,hk]) hz.waveSize)
  have w := g.wave ha tr sz (by ugrow [hk,hm,e]) wv
  have h : m ≐ min m l := by aprice [hm,hz.mle,e,hl]
  have pos : Ev (1 ≤ min m l) := (hm.and hl).mono fun t => le_min t.1 t.2
  exact ⟨pos, .of_forall (min_le_right ..), g.band _,
    (g.l2 tr.base sz).trans (by ugrow [hk,hl,hm,e,h,pos]),
    w.trans (by ugrow [hk,hl,hm,e,h,pos])⟩

lemma cut_far (hz : AtomBd b C k m u 1) (hC : 1 ≤ C)
    (ha : Macro a) (hc : MacField c) (hw : Moderate w)
    (g : AnnOp D l s) (e : ¬ k ≐ l) :
    AtomBd a D l l (mult s (c • u)) (w l / w k / (l/k + k/l)) := by
  have p := hz.onb hC
  have tr := (hc.tr 0).smul p.base
  have hk := p.one
  have hl := g.one
  have sz : mult s (c • u) ≲g[subp, L2 tvol] (w k)⁻¹ / (w l)⁻¹ / (l+k)^4 := by
    apply g.l2_test tr
    intro z nz small
    have t := rapid_mac (A:=(w k)⁻¹) hw.inv nz p (fun h => e h.symm) hc small
      (hz.l2.trans (by simp only [Pi.inv_apply]; ugrow [hk,hw.pos hk]))
    simp only [Pi.inv_apply] at t
    exact t
  exact (crude_atom ha.toMacField hl g.width (g.band _) sz).trans
    (by ugrow [hk,hl])

lemma cut (hz : AtomBd b C k m u 1) (hC : 1 ≤ C)
    (ha : Macro a) (hc : MacField c) (hab : Agree a b c)
    (hw : Moderate w) (g : AnnOp D l s) :
    ∃ m' : Hy ℝ, AtomBd a D l m' (mult s (c • u)) (w l / w k / (l/k + k/l)) := by
  by_cases e : k ≐ l
  · exact ⟨_, (hz.cut_near hC ha hc hab g e).trans
      (by ugrow [hz.k1,g.one,e,hw.comp hz.k1 g.one e,hw.pos hz.k1])⟩
  · exact ⟨_, hz.cut_far hC ha hc hw g e⟩

end AtomBd

abbrev YCost (a : Hy Coeff) (w : Hy (ℝ → ℝ)) (u : Fld(E)) (A : Hy ℝ) :=
  u ≲g[subp, Yt a w] A

namespace YCost

omit [FiniteDimensional ℝ E]

section
omit [KernelAPI]

lemma tr (h : YCost a w u A) : TR 0 u :=
  TR.mk0 (yt_iff.mp h).1 (yt_iff.mp h).2.1

lemma mk (hu : TR 0 u)
    (h : ∀ ⦃k m : Hy ℝ⦄ ⦃z : Fld(ℝ)⦄, Ev (Atom a 4 k m z) →
      ‖test z u‖ ≲[subp] A / w k) :
    YCost a w u A :=
  yt_iff.mpr ⟨hu.p, hu.c, fun _ _ _ hz => by ugrow [h hz]⟩

lemma unit (h : YCost a w u A) (hw : Moderate w) (hz : Ev (Atom a 4 k m z)) :
    ‖test z u‖ ≲[subp] A / w k := by
  ugrow [h.ytTest hz, hw.pos (hz.mono Atom.k1)]

lemma upgrade (hz : AtomBd a C k m z Z)
    (h : ∀ z : Fld(ℝ), Ev (Atom a C k m z) → ‖test z u‖ ≲[subp] U) :
    ‖test z u‖ ≲[subp] Z * U := by
  obtain ⟨c,y,p,q,e⟩ := hz.normalize
  apply norm_congr (e.mono fun f => congrArg (fun x => test x u) f)
  simp only [smul_test, norm_smul]
  ugrow [p,h y q]

lemma tests (h : YCost a w u A) (hw : Moderate w) (hz : AtomBd a 4 k m z Z) :
    ‖test z u‖ ≲[subp] Z * (A / w k) :=
  upgrade hz fun _ => h.unit hw

end

lemma cut_test (h : YCost a w u A) (ha : Macro a)
    (hc : MacField c) (hab : Agree a b c) (hw : Moderate w)
    (hC : 1 ≤ C) (hz : AtomBd b C k m z 1) :
    ‖test z (c • u)‖ ≲[subp] A / w k := by
  have hk := hz.k1
  obtain ⟨l, dl, p⟩ := h.tr.select_left ((hc.tr 0).smul (hz.onb hC).base) hk
  obtain ⟨m',t⟩ := hz.cut hC ha hc hab hw (dyad_ann (dy_one dl))
  have g : ‖test (dyad l (c • z)) u‖ ≲[subp] _ :=
    h.tests hw (t.widen (by norm_num) (by norm_num))
  simp only [test_slide]
  ugrow [p, g]

lemma paint (h : YCost a w u A) (ha : Macro a) (hw : Moderate w)
    (hc : MacField c) (hab : Agree a b c) :
    YCost b w (c • u) A :=
  mk ((hc.tr 0).smul h.tr) fun _ _ _ hz =>
    h.cut_test ha hc hab hw (by norm_num) (.ofAtom hz)

lemma wide_unit (h : YCost a w u A) (ha : Macro a) (hw : Moderate w)
    (hC : 1 ≤ C) (hz : Ev (Atom a C k m z)) :
    ‖test z u‖ ≲[subp] A / w k := by
  have c1 : MacField (E:=ℝ) 1 := .const (1:ℝ)
  have t := h.cut_test ha c1 .refl hw hC (.ofAtom hz)
  simp only [one_smul] at t
  exact t

lemma wide (h : YCost a w u A) (ha : Macro a) (hw : Moderate w)
    (hC : 1 ≤ C) (hz : AtomBd a C k m z Z) :
    ‖test z u‖ ≲[subp] Z * (A / w k) :=
  upgrade hz fun _ => h.wide_unit ha hw hC

end YCost

/-! ## H cost by pieces -/

abbrev ramp (t : ℝ) (w : ℝ → ℝ) (k : ℝ) := k^t * w k

variable {t : ℝ}

omit [KernelAPI] in
lemma Moderate.ramp (h : Moderate w) (t : ℝ) : Moderate (ramp t w) :=
  (Moderate.id.rpow t).mul h

abbrev HCost (t : ℝ) (w : Hy (ℝ → ℝ)) (u : Fld(E)) (A : Hy ℝ) :=
  u ≲g[subp, Ht t w] A

omit [KernelAPI] [FiniteDimensional ℝ E] in
lemma AtomBd.size0 (hu : AtomBd a C k m u A) :
    u ≲g[subp, L2 tvol] A / √k :=
  hu.size.trans (by ugrow [hu.k1,hu.m1])

namespace HCost

omit [KernelAPI] [FiniteDimensional ℝ E] in
lemma y0 (h : HCost t w u A) : YCost 0 (ramp (t+1/2) w) u A := h

omit [KernelAPI] [FiniteDimensional ℝ E] in
lemma tr (h : HCost t w u A) : TR 0 u := h.y0.tr

lemma ann (h : HCost t w u A) (hw : Moderate w) (g : AnnOp C k s) :
    mult s u ≲g[subp, L2 tvol] A / (k^t * w k) := by
  apply g.l2_test h.tr
  intro z hz small
  have hk := hz.one
  obtain ⟨D,hD,b⟩ := hz.band
  have atom : AtomBd 0 D k 1 z √k := by
    refine ⟨.of_forall le_rfl, hk, b, small.trans (by ugrow [hk]), ?_⟩
    simp only [zero_wave]
    exact .lzero
  have p := h.y0.wide Macro.zero (hw.ramp _) hD atom
  apply p.trans
  unfold ramp
  aprice [hk]

lemma piece (h : HCost t w u A) (hw : Moderate w) (hk : Ev (1 ≤ k)) :
    dyad k u ≲g[subp, L2 tvol] A / (k^t * w k) :=
  h.ann hw (dyad_ann hk)

lemma mk (hw : Moderate w) (hu : TR 0 u)
    (h : ∀ l : Hy ℝ, Ev (Dyadic l) → dyad l u ≲g[subp, L2 tvol] A / (l^t * w l)) :
    HCost t w u A := by
  apply YCost.mk (w:=ramp (t+1/2) w) (a:=0) hu
  intro k m z hz
  have b := AtomBd.ofAtom hz
  have p := b.onb (by norm_num)
  have hk := p.one
  obtain ⟨l,dl,q⟩ := hu.select_test p.base hk
  have hl := dy_one dl
  refine ((subp).of_bound q).trans ?_
  by_cases e : k ≐ l
  · have ke := (hw.ramp t).comp hk hl e
    unfold ramp at ke ⊢
    have m' : l/k+k/l ≲[subp] 1 := by ugrow [hk,hl,e]
    apply (m'.mul (test_bound b.size0 (h l dl))).trans
    aprice [ke,hk]
  · have v : Ev (‖test z (dyad l u)‖ = 0) :=
      (test_zero_off p (dyad_onb hl u) e).mono fun t => norm_eq_zero.mpr t
    ugrow [v]

lemma band (h : HCost t w u A) (hw : Moderate w) (hu : OnBand k u) :
    u ≲g[subp, L2 tvol] A / (k^t * w k) := by
  obtain ⟨_,hC,b⟩ := hu.band
  exact (h.ann hw (win_ann hC hu.one)).congr (win_fix hu.one hC b)

lemma on_band (hw : Moderate w) (hu : OnBand k u)
    (h : u ≲g[subp, L2 tvol] A / (k^t * w k)) :
    HCost t w u A := by
  apply mk hw hu.base
  intro l dl
  have hl := dy_one dl
  have g := dyad_ann hl
  by_cases e : l ≐ k
  · have r := (hw.ramp t).comp hl hu.one e
    unfold ramp at r
    exact (g.l2 hu.base h).trans (by ugrow [r])
  · exact GBound.lzero.congr ((g.zero hu e).mono Eq.symm)

lemma ht_iff {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R B]
    (hb : subp ≤ B) (hw : Moderate w) :
    GBound R (Ht t w) u A ↔ Ev (TPer u) ∧ Ev (Continuous u) ∧
      ∀ k : Hy ℝ, Ev (Dyadic k) → GBound R (L2 tvol) (dyad k u) (A / (k^t * w k)) := by
  constructor
  · intro h
    have y : GBound R (Yt 0 (ramp (t+1/2) w)) u A := h
    exact ⟨(yt_iff.mp y).1,(yt_iff.mp y).2.1,fun _ dk =>
      h.via hb fun _ g => (piece g hw (dy_one dk)).trans (by ugrow [])⟩
  · rintro ⟨hp,hc,h⟩
    obtain ⟨c,p,_,g⟩ := L_ev.uniform Dyadic
      (fun k => dyad k u) (fun k => A / (k^t * w k)) h
    have m : HCost t w u (c*A) := by
      apply mk hw (TR.mk0 hp hc)
      intro l dl
      exact ⟨_, (g.and dl).mono (fun z => z.1 l z.2), by ugrow []⟩
    apply (m.mono hb).trans_rel
    simpa only [one_mul] using GRel.mul_left p (Budget.Bound.refl A)

end HCost

lemma htKit : HtKit E where
  select_near hp hc _ hn _ hl _ he := by
    obtain ⟨_,g,p,q⟩ := (TR.mk0 hp hc).select_near hn hl he
    exact ⟨_,g,subp.of_bound p,subp.of_bound q⟩
  ht_iff hb _ _ _ _ hw := HCost.ht_iff hb hw
  ht_psi h hw hk := HCost.ann h hw (psi_ann hk)
  ht_band_iff hk hC hu hw :=
    ⟨fun h => HCost.band h hw (onb hk hC hu), HCost.on_band hw (onb hk hC hu)⟩

/-! ## Graph cost of a frequency band -/

abbrev XCost (a : Hy Coeff) (w : Hy (ℝ → ℝ)) (u : Fld(E)) (A : Hy ℝ) :=
  u ≲g[subp, Xt a w] A

namespace XCost

omit [FiniteDimensional ℝ E] [KernelAPI]

lemma mk (hu : TR 2 u) (h : HCost (1/2) w u A) (g : YCost a w (wave a u) A) :
    XCost a w u A :=
  xt_iff.mpr ⟨h,hu.d,g⟩

lemma y (h : XCost a w u A) : YCost a w (wave a u) A :=
  h.xtYt

lemma h (b : XCost a w u A) : HCost (1/2) w u A :=
  b.xtHt

lemma tr (b : XCost a w u A) : TR 2 u :=
  TR.mk b.h.tr.p (xt_iff.mp b).2.1

end XCost

structure XB (a : Hy Coeff) (k : Hy ℝ) (u : Fld(E)) (A : Hy ℝ) : Prop where
  onb : OnBand k u
  size : u ≲g[subp, L2 tvol] A / √k
  tests {l m : Hy ℝ} {z : Fld(ℝ)} : Ev (Atom a 4 l m z) → l ≐ k →
    ‖test z (wave a u)‖ ≲[subp] A

lemma XB.test_fee (ha : Macro a) (hw : Moderate w) (h : XB a l u (A / w l))
    (hz : Ev (Atom a 4 k m z)) :
    (l/k + k/l) * ‖test z (wave a u)‖ ≲[subp] A / w k := by
  have b := AtomBd.ofAtom hz
  have hk := b.k1
  have hl := h.onb.one
  by_cases e : k ≐ l
  · ugrow [h.tests hz e, hk,hl,e, hw.comp hk hl e]
  · have r := rapid_wave ha.toMacField hw (b.onb (by norm_num)) h.onb e b.l2
      (h.size.trans (by ugrow [hl])) (A:=A)
    ugrow [r,hk,hl]

lemma XB.x (h : XB a l u (A / w l)) (ha : Macro a) (hw : Moderate w) :
    XCost a w u A := by
  have hl := h.onb.one
  refine XCost.mk h.onb.two (HCost.on_band hw h.onb (h.size.trans ?_))
    (YCost.mk (ha.tr_wave h.onb.two) ?_)
  · simp only [Real.sqrt_eq_rpow]
    ugrow []
  · intro k m z hz
    ugrow [h.test_fee ha hw hz,hl,hz.mono Atom.k1]

lemma XCost.xb (h : XCost a w u A) (hw : Moderate w) (hu : OnBand l u) :
    XB a l u (A / w l) := by
  refine ⟨hu,(h.h.band hw hu).trans ?_,?_⟩
  · simp only [Real.sqrt_eq_rpow]
    ugrow []
  · intro k m z hz e
    exact (h.y.unit hw hz).trans (by ugrow [hw.comp (hz.mono Atom.k1) hu.one e])

lemma XB.one (h : XB a l u A) (ha : Macro a) : XCost a 1 u A :=
  XB.x (by simpa only [Pi.one_apply, div_one]) ha Moderate.one

lemma XCost.xb1 (h : XCost a 1 u A) (hu : OnBand l u) : XB a l u A := by
  simpa only [Pi.one_apply, div_one] using h.xb Moderate.one hu

omit [KernelAPI] [FiniteDimensional ℝ E] in
lemma AtomBd.xb (hu : AtomBd a C k m u A) (ha : Macro a) (hC : 1 ≤ C) :
    XB a k u A := by
  refine ⟨hu.onb hC,hu.size0,?_⟩
  intro l n z hz _
  have b := AtomBd.ofAtom hz
  have i := test_bound b.size hu.waveSize
  have j : ‖test z (wave a u)‖ ≲[subp] (1*√(l*n)) * (A/√(k*m)) :=
    norm_congr (ha.test_wave_ev (b.onb (by norm_num)).two (hu.onb hC).two)
      (test_bound b.waveSize hu.size)
  ugrow [i,j]

lemma XB.crude (ha : Macro a) (hu : OnBand k u) (b : u ≲g[subp, L2 tvol] A) :
    XB a k u (k*A) := by
  obtain ⟨_,hC,q⟩ := hu.band
  exact (crude_atom ha.toMacField hu.one hC q b).xb ha hC

lemma XCost.synth (ha : Macro a) (hw : Moderate w) (hu : TR 2 u)
    (h : ∀ l : Hy ℝ, Ev (Dyadic l) → XB a l (dyad l u) (A / w l)) :
    XCost a w u A := by
  apply XCost.mk hu
  · apply HCost.mk hw hu.base
    intro l dl
    apply (h l dl).size.trans
    simp only [Real.sqrt_eq_rpow]
    ugrow []
  · apply YCost.mk (ha.tr_wave hu)
    intro k m z hz
    have b := (AtomBd.ofAtom hz).onb (by norm_num)
    apply norm_congr (ha.test_wave_ev b.two hu)
    obtain ⟨l,dl,p⟩ := hu.base.select_test (ha.tr_wave b.two) b.one
    have e := (ha.test_wave_ev b.two (h l dl).onb.two).mono (congrArg (‖·‖))
    ugrow [p,e,(h l dl).test_fee ha hw hz]

omit [KernelAPI] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma norm_split {x y : Hy E}
    (h : ‖y‖ ≲[subp] A) (g : ‖y-x‖ ≲[subp] A) : ‖x‖ ≲[subp] A := by
  have p : Ev (‖x‖ ≤ ‖y‖ + ‖y-x‖) := .of_forall (by intro; simpa using norm_sub_le y (y-x))
  ugrow [p,h,g]

lemma XCost.project (b : XCost a w u A) (ha : Macro a) (hw : Moderate w)
    (g : Scaled l s) (sa : Ev (SA s)) (price : k ≲[subp] l)
    (out : OnBand k (mult s u))
    (size : mult s u ≲g[subp, L2 tvol] A / w k / √k)
    (comm : err s a u ≲g[subp, L2 tvol] A / w k * √k) :
    XB a k (mult s u) (A / w k) := by
  refine ⟨out,size,?_⟩
  intro j m z hz e
  have p := AtomBd.ofAtom hz
  have hj := p.k1
  have nz := (p.onb (by norm_num)).base
  have hk := out.one
  apply norm_split (y:=test z (mult s (wave a u)))
  · apply norm_congr (g.adj sa nz (ha.tr_wave b.tr))
    apply (b.y.tests hw (p.scale_op (by norm_num) ha g (by ugrow [e,price]))).trans
    ugrow [hw.comp hj hk e]
  · have h := (test_bound p.size0 comm).trans
      (show _ ≲[subp] A/w k from by ugrow [hj,e,hk])
    refine norm_congr ?_ h
    filter_upwards [nz,g.reg (wave a u),ha.tr_wave out.two] with _ t r v
    exact (test_sub t.c r.c v.c).symm

lemma XCost.ann (b : XCost a w u A) (ha : Macro a) (hw : Moderate w)
    (g : AnnOp C k s) :
    XB a k (mult s u) (A / w k) := by
  refine b.project ha hw g.toScaled g.sa (.refl _) (g.onb u) ((b.h.ann hw g).trans ?_) ?_
  · simp only [Real.sqrt_eq_rpow]
    ugrow []
  · apply (g.comm ha (hw.ramp (1/2)) b.tr (fun _ d => b.h.piece hw (dy_one d))).trans
    simp only [ramp, ← Real.sqrt_eq_rpow]
    ugrow [g.one]

lemma XCost.piece (b : XCost a w u A) (ha : Macro a) (hw : Moderate w) (hk : Ev (1 ≤ k)) :
    XB a k (dyad k u) (A / w k) :=
  b.ann ha hw (dyad_ann hk)

omit [FiniteDimensional ℝ E] [KernelAPI] in
lemma XB.trans (b : XB a k u A) (h : A ≲[subp] U) :
    XB a k u U :=
  ⟨b.onb, b.size.trans (by ugrow [h]), fun p e => (b.tests p e).trans h⟩

lemma XB.scale_op (b : XB a k u A) (ha : Macro a)
    (g : Scaled l s) (sa : Ev (SA s)) (price : k ≲[subp] l) :
    XB a k (mult s u) A := by
  have p := (b.one ha).project ha Moderate.one g sa price (b.onb.mult g)
  simp only [Pi.one_apply, div_one] at p
  exact p (g.l2 b.onb.base b.size)
    (((b.onb.osc b.size).comm ha g price).trans (by ugrow [b.onb.one]))

/-- The normal-equations argument now has its projector. -/
lemma XCost.select (b : XCost a 1 u A) (ha : Macro a)
    (hk : Ev (1 ≤ k)) (hC : 1 ≤ C) (hu : Ev (Band C k u)) :
    Selected a (2*C) k u A := by
  apply Selected.dual (TR.of_band hu)
  intro L
  have h : XCost a 1 (L ∘ u) A := b.xtClm L
  have band := hu.mono fun t => t.clm L
  have g := win_ann hC hk
  apply Normal.selected ha.toMacField (fun _ _ => ha.test_wave_ev) (g.projector ha)
    (.of_forall (scalar_band_finite ..)) _ hk
    (widen hk hC (by aprice [hC]) band) (win_fix hk hC band) (h.xb1 (onb hk hC band)).size
  · intro _ _ _ hz
    have p := h.y.wide ha Moderate.one g.width hz
    simp only [Pi.one_apply] at p
    ugrow [p]
  · intro _ v sz
    exact (((onb hk g.width v).osc sz).rough ha.toMacField).trans (by ugrow [])

lemma graphKit : GraphKit E where
  test_wide h ha hw _ _ hC hz := by ugrow [YCost.wide_unit h ha hw hC hz]
  atom_xt ha _ _ _ _ _ hC hz := (hz.xb ha hC).one ha
  packet ha hk _ hC hu h ht := XB.one ⟨onb hk hC hu, h, @ht⟩ ha
  xt_band_iff ha hk hC hu hw :=
    ⟨fun h => (XCost.xb h hw (onb hk hC hu)).one ha,
     fun h => (XCost.xb1 h (onb hk hC hu)).x ha hw⟩
  psi_xt h ha hw hk := (XCost.ann h ha hw (psi_ann hk)).one ha
  packet_select ha hk hC hu h _ hn := XCost.select h ha hk hC hu hn

omit [Zoom] in
lemma torAPI : TorAPI where
  bands := bandKit
  tor := ⟨packetKit, htKit, graphKit⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Spaces.torAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces
