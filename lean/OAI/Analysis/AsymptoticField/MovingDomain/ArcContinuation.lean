module

public import OAI.Analysis.AsymptoticField.MovingDomain.HolomorphicCalculus
public import OAI.Analysis.NormEstimates.Absorption
public import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Scalar
import OAI.Analysis.AsymptoticField.MovingDomain.ArcProof.ChebyshevReconstruction
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Regular


open OAI.Analysis.NormEstimates

namespace OAI.Analysis

noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set ArcProof
open scoped FastCol

variable [Scale]

section Vector

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-! ## Coordinate probes -/

/-- Complexified coordinate. -/
def readout (L : Y →L[𝓡] 𝓡) : Y × Y →L[𝓡] 𝓒 :=
  let M := cOfRealCLM.comp L
  pairFold.comp (M.prodMap M)

variable {L : Y →L[𝓡] 𝓡} {A : ℝ}

section
omit [Model Y Y₀]

lemma readout_re (L : Y →L[𝓡] 𝓡) (p : Y × Y) : cre (readout L p) = L p.1 := cre_zz ..

lemma readout_im (L : Y →L[𝓡] 𝓡) (p : Y × Y) : cim (readout L p) = L p.2 := cim_zz ..

lemma contract (hL : ‖L‖ ≤ 1) (y : Y) : ‖L y‖ ≤ ‖y‖ :=
  (L.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hL)

lemma readout_norm (hL : ‖L‖ ≤ 1) (p : Y × Y) : ‖readout L p‖ ≤ ‖p‖ := by
  rw [norm_eq_max, readout_re, readout_im, Prod.norm_def]
  exact max_le_max (contract hL _) (contract hL _)

end

variable [ModelVectorSpace Y Y₀]

section
include Y₀

lemma test_le (y : Y) (h : ∀ L : Y →L[𝓡] 𝓡, ‖L‖ ≤ 1 → ‖L y‖ ≤ A) :
    ‖y‖ ≤ A := by
  obtain ⟨L, -, hl, e⟩ := ModelVectorSpace.dc_norming y
  exact e.symm.trans_le (h L hl)

lemma pair_le (p : Y × Y)
    (h : ∀ L : Y →L[𝓡] 𝓡, ‖L‖ ≤ 1 → ‖readout L p‖ ≤ A) :
    ‖p‖ ≤ A := by
  simp only [norm_eq_max, readout_re, readout_im, max_le_iff] at h
  exact max_le (test_le _ (fun L hl => (h L hl).1)) (test_le _ (fun L hl => (h L hl).2))

end

variable {F G : 𝓒 → Y × Y} {a r : ℝ} {f g : 𝓡 → Y}

omit [ModelVectorSpace Y Y₀] in
lemma readout_real (hf : Arc f F) (L : Y →L[𝓡] 𝓡) (x : 𝓡) (hx : x ∈ slit) :
    readout L (F x) = L (f x) := by
  rw [hf.real _ hx]
  change zz (L (f x)) (L 0) = _
  rw [map_zero, zz_zero]

omit [Model Y Y₀] [ModelVectorSpace Y Y₀] in
lemma readout_bound (hL : ‖L‖ ≤ 1) (hb : ∀ z ∈ disk, ‖F z‖ ≤ A) :
    ∀ z ∈ disk, ‖readout L (F z)‖ ≤ A :=
  fun z hz => (readout_norm hL _).trans (hb z hz)

omit [Scale] in
lemma ellipse_half : ∃ r, Ellipse (1 / 2) r := ell_segment (by norm_num) (by norm_num)

variable [FiniteDimensional 𝓡 Y]

lemma readout_hol (hf : HolPair F disk) (L : Y →L[𝓡] 𝓡) :
    Hol (fun z => readout L (F z)) disk :=
  (hf.clm isOpen_disk L).hol isOpen_disk

lemma stencil_vector (ha : Ellipse a r) (hf : Fare f A) :
    dirDerivWithin univ 1 f 0 = intervalIntegral 0 1 (fun t => weight a t • f (arg a t)) := by
  obtain ⟨F, af, hb⟩ := hf.extends
  have hn : NearlyInternalOn (fun t => weight a t • f (arg a t)) (uIcc 0 1) :=
    ((regular_weight a).ni.smul (hf.ni.comp (regular_arg a).ni
      (fun _ _ => probe_mem ha _))).mono (subset_univ _)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine test_le _ (fun L hL => ?_)
  have d := af.reg.regAt (isOpen_slit.mem_nhds zero_mem_slit)
  rw [norm_le_zero_iff, map_sub, sub_eq_zero, ← intervalIntegral_clm hn, ← d.cdr.dirDerivWithin_clm,
    stencil_scalar (readout_hol af.hol L) (readout_real af L)
      (readout_bound hL hb) ha]
  exact intervalIntegral_congr fun t _ => (L.map_smul ..).symm

lemma necessity (hf : Fare f A) : Cheb f A := by
  obtain ⟨F, af, hb⟩ := hf.extends
  intro a r ha k hk
  refine test_le _ (fun L hL => ?_)
  rw [← ha.cheb_clm hf.ni]
  exact cheb_necessary (readout_hol af.hol L) (readout_real af L)
    (readout_bound hL hb) ha hk

lemma coord (ha : 0 ≤ A) (hf : NearlyInternalOn f slit) (hc : Cheb f A) (hL : ‖L‖ ≤ 1) :
    Ready (fun t => L (f t)) A := by
  refine ⟨ha, hf.clm _, ?_⟩
  intro a r he k hk
  rw [he.cheb_clm hf]
  exact (contract hL _).trans (hc he hk)

lemma readout_stitch (hf : Arc f F)
    (L : Y →L[𝓡] 𝓡) (hp : Ready (fun t => L (f t)) A)
    {z : 𝓒} (hz : z ∈ disk) :
    readout L (F z) = stitch (fun t => L (f t)) z :=
  unique_disk (readout_hol hf.hol L) hp.stitch_hol zero_lt_one
    (fun x hx _ => (readout_real hf L x hx).trans (hp.stitch_real hx).symm) hz

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}

lemma ni_of_proj {g : X → Y} (h : ∀ L : Y →L[𝓡] 𝓡, ‖L‖ ≤ 1 → NearlyInternalOn (fun x => L (g x)) S) :
    NearlyInternalOn g S :=
  resolve_id (fun B : Y →L[𝓡] Y => NearlyInternalOn (fun x => B (g x)) S)
    (fun _ _ L hL => (h L hL).smul (.const _)) (fun _ _ u v => u.add v)

lemma ni_of_readout {g : X → Y × Y} (h : ∀ L : Y →L[𝓡] 𝓡,
    ‖L‖ ≤ 1 → NearlyInternalOn (fun x => readout L (g x)) S) : NearlyInternalOn g S :=
  have h1 : NearlyInternalOn (fun x => (g x).1) S := ni_of_proj (fun L hL =>
    (h L hL).cre.congr (fun x _ => (readout_re L (g x)).symm))
  have h2 : NearlyInternalOn (fun x => (g x).2) S := ni_of_proj (fun L hL =>
    (h L hL).cim.congr (fun x _ => (readout_im L (g x)).symm))
  h1.prod h2

end

/-! ## Main results -/

@[expose] public section

/-- Equality on a real neighborhood suffices for equality on the standard disk.
Here neighborhood means containing a real-width interval. -/
theorem HolPair.unique_disk (hf : HolPair F disk) (hg : HolPair G disk) (ha : 0 < a)
    (he : ∀ x ∈ slit, |x| ≤ fixed a → F x = G x) : EqOn F G disk := by
  intro z hz
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine pair_le _ (fun L _ => ?_)
  rw [map_sub, norm_le_zero_iff, sub_eq_zero]
  exact ArcProof.unique_disk (readout_hol hf L) (readout_hol hg L) ha
    (fun x hx h => congrArg _ (he x hx h)) hz

theorem Hol.cz_bound {F : 𝓒 → 𝓒} (hf : Hol F disk)
    (hb : ∀ z ∈ disk, ‖F z‖ ≤ A) {z : 𝓒} (hz : z ∈ disk) :
    ‖cz F z‖ ≤ A :=
  let ⟨_, ha⟩ := ellipse_half
  ArcProof.cz_bound hf hb ha hz

/-- Sharp Cauchy estimate (throughout this disk the derivative costs no more). -/
theorem HolPair.norm_dirDerivWithin_disk (hf : HolPair F disk) (hb : ∀ z ∈ disk, ‖F z‖ ≤ A)
    {z : 𝓒} (hz : z ∈ disk) :
    ‖dirDerivWithin univ 1 F z‖ ≤ A := by
  refine pair_le _ (fun L hL => ?_)
  rw [← (hf.regAt isOpen_disk hz).cdr.dirDerivWithin_clm]
  exact (readout_hol hf L).cz_bound (readout_bound hL hb) hz

/-- Fare on the real slit iff near-internality and the Chebyshev estimates
hold (for nonnegative cost). -/
theorem fare_iff : Fare f A ↔ 0 ≤ A ∧ NearlyInternalOn f slit ∧ Cheb f A := by
  refine ⟨fun h => ⟨h.nonneg, h.ni, necessity h⟩, ?_⟩
  rintro ⟨ha, hf, hc⟩
  refine resolve_id (fun B : Y →L[𝓡] Y => Fare (fun t => B (f t)) A)
    ?_ (fun _ _ u v => u.add_same v)
  intro y hy L hL
  exact ((coord ha hf hc hL).fare.smul (.const _ y)).mono
    (mul_le_of_le_one_right ha hy)

/-- Extension works parametrically on uniformly priced families. -/
theorem niOn_arc {P : Type} {P₀ : ℕ → Type} [Model P P₀] {S : Set P} {f : P × 𝓡 → Y}
    (hf : NearlyInternalOn f (S ×ˢ slit)) (hb : ∀ p ∈ S, Fare (fun t => f (p, t)) A) :
    NearlyInternalOn (fun p => arc (fun t => f (p.1, t)) p.2) (S ×ˢ disk) := by
  refine ni_of_readout (fun L hL => ?_)
  have hp p (h : p ∈ S) := coord (hb p h).nonneg (hb p h).ni (necessity (hb p h)) hL
  exact (stitch_ni (g := fun p t => L (f (p, t))) (hf.clm L) hp).congr
    (fun _ h => readout_stitch (hb _ h.1).arc L (hp _ h.1) h.2)

theorem exists_stencil : Nonempty Stencil := by
  obtain ⟨_, ha⟩ := ellipse_half
  exact ⟨{
    weight := weight (1 / 2)
    arg := arg (1 / 2)
    weight_regular := regular_weight _
    arg_regular := regular_arg _
    weight_norm := norm_weight ha
    arg_mem := fun _ => probe_mem ha _
    derivative := stencil_vector ha
  }⟩

/-- Universal stencil. -/
def stencil : Stencil := Classical.choice exists_stencil

/-! ## Consequences -/

variable {z : 𝓒}

theorem LineExtensionBound.cheb (hf : Fare f A) : Cheb f A := (fare_iff.mp hf).2.2

theorem Arc.unique (hf : Arc f F) (hg : Arc f G) : EqOn F G disk :=
  hf.hol.unique_disk hg.hol zero_lt_one (fun x hx _ => by rw [hf.real _ hx, hg.real _ hx])

theorem Arc.arc_eq (hf : Arc f F) (hz : z ∈ disk) : MovingDomain.arc f z = F z :=
  hf.arc.unique hf hz

theorem LineExtensionBound.norm_arc (hf : Fare f A) (hz : z ∈ disk) : ‖MovingDomain.arc f z‖ ≤ A := by
  obtain ⟨_, ha, hb⟩ := hf.extends
  rw [ha.arc_eq hz]
  exact hb z hz

theorem LineExtensionBound.eq_arc_of_eqOn (hf : Fare f A) (e : EqOn g f slit) :
    EqOn (MovingDomain.arc g) (MovingDomain.arc f) disk :=
  fun _ hz => (hf.arc.congr e).arc_eq hz

theorem arc_const (a : Y) (hz : z ∈ disk) : arc (fun _ => a) z = (a, 0) :=
  (Arc.const _).arc_eq hz

namespace HolPair

theorem norm_deriv_disk (h : HolPair F disk) (hb : ∀ z ∈ disk, ‖F z‖ ≤ A)
    {v} (hv : ‖v‖ ≤ 1) (hz : z ∈ disk) : ‖dirDerivWithin univ v F z‖ ≤ A :=
  (h.norm_dirDerivWithin_le hz v).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (h.norm_dirDerivWithin_disk hb hz))

theorem cjet_disk (h : HolPair F disk) (hb : ∀ z ∈ disk, ‖F z‖ ≤ A)
    (hz : z ∈ disk) : JetBound (Metric.closedBall 0 1) F z A := by
  refine ⟨h.regAt isOpen_disk hz, fun vs hvs => ?_⟩
  induction vs using List.reverseRecOn generalizing F with
  | nil => exact hb _ hz
  | append_singleton vs v ih =>
    rw [cds_append]
    have hv := mem_closedBall_zero_iff.mp (hvs v (by simp))
    exact ih (h.deriv isOpen_disk v) (fun _ => h.norm_deriv_disk hb hv)
      (fun u hu => hvs u (List.mem_append_left _ hu))

end HolPair

section

theorem LineExtensionBound.fare_deriv (hf : Fare f A) : Fare (dirDerivWithin univ 1 f) A := by
  obtain ⟨_, ha, hb⟩ := hf.extends
  exact ha.deriv.fare (fun _ hz => ha.hol.norm_dirDerivWithin_disk hb hz)

/-! ## Interval integrals -/

variable {a b : 𝓡}

/-- Holomorphic integration of arcs. -/
theorem Arc.ci {f : 𝓡 → 𝓡 → Y} {F : 𝓒 → 𝓡 → Y × Y}
    (hn : NearlyInternalOn (fun p => F p.1 p.2) (disk ×ˢ uIcc a b))
    (hf : ∀ t ∈ uIcc a b, Arc (fun x => f x t) (fun z => F z t))
    (hb : ∀ t ∈ uIcc a b, ∀ z ∈ disk, ‖F z t‖ ≤ A) :
    Arc (fun x => intervalIntegral a b (f x)) (fun z => intervalIntegral a b (F z)) := by
  have hr := fun t ht => (hf t ht).hol.reg
  have hj := fun t ht z (hz : z ∈ disk) => (hf t ht).hol.cjet_disk (hb t ht) hz
  have hp := Metric.closedBall_mem_nhds (0 : 𝓒) zero_lt_one
  obtain ⟨hr', -, he⟩ := regularOn_intervalIntegral_cjet hn hr hp jetThick_disk hj
  have hn' := hn.cds_cjet hr isOpen_disk hp jetThick_disk hj [1]
  refine ⟨⟨hr', fun z hz => ?_⟩, fun x hx => ?_⟩
  · have ec (v : 𝓒) : dirDerivWithin univ v (fun y => AsymptoticField.intervalIntegral a b (F y)) z =
        AsymptoticField.intervalIntegral a b
          (fun t => dirDerivWithin univ v (fun y => F y t) z) := he z hz [v]
    rw [ec, ec]
    rw [intervalIntegral_congr (fun t ht => (hf t ht).hol.cr z hz)]
    let h : NearlyInternalOn (fun t => dirDerivWithin univ 1 (fun y => F y t) z) (uIcc a b) :=
      hn'.holdLeft hz
    rw [intervalIntegral_prod h.snd.neg h.fst, intervalIntegral_neg h.snd]
    exact congrArg (fun p => (-p.2, p.1)) (intervalIntegral_prod h.fst h.snd).symm
  · have hn0 : NearlyInternalOn (f x) (uIcc a b) :=
      (hn.holdLeft (ofReal_mem_disk.mpr hx)).fst.congr
        (fun t ht => (congrArg Prod.fst ((hf t ht).real x hx)).symm)
    rw [intervalIntegral_congr (fun t ht => (hf t ht).real x hx),
      intervalIntegral_prod hn0 (.const _), intervalIntegral_const, smul_zero]

section
variable {f : 𝓡 → 𝓡 → Y}

theorem niOn_arc' (hn : NearlyInternalOn (fun p => f p.1 p.2) (slit ×ˢ uIcc a b))
    (hf : ∀ t ∈ uIcc a b, Fare (fun x => f x t) A) :
    NearlyInternalOn (fun p => arc (fun x => f x p.2) p.1) (disk ×ˢ uIcc a b) :=
  (niOn_arc (f := fun p => f p.2 p.1) hn.swapPair hf).swapPair

theorem arc_intervalIntegral (hn : NearlyInternalOn (fun p => f p.1 p.2) (slit ×ˢ uIcc a b))
    (hf : ∀ t ∈ uIcc a b, Fare (fun x => f x t) A) :
    Arc (fun x => intervalIntegral a b (f x))
      (fun z => intervalIntegral a b (fun t => arc (fun x => f x t) z)) :=
  Arc.ci (niOn_arc' hn hf) (fun t ht => (hf t ht).arc) (fun t ht _ => (hf t ht).norm_arc)

end

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [ModelVectorSpace X X₀]

theorem LineExtensionBound.ci {S : Sheet X} {f : X → 𝓡 → Y}
    (hn : NearlyInternalOn (fun p => f p.1 p.2) (S.dom ×ˢ uIcc a b))
    (hf : ∀ t ∈ uIcc a b, LineExtensionBound S (fun x => f x t) A) :
    LineExtensionBound S (fun x => intervalIntegral a b (f x)) (‖b - a‖ * A) := by
  refine ⟨mul_nonneg (norm_nonneg _) (hf a left_mem_uIcc).nonneg,
    NearlyInternalOn.intervalIntegral_const hn, fun x v hr => ?_⟩
  have hn' : NearlyInternalOn (fun p => f (x + p.1 • v) p.2) (slit ×ˢ uIcc a b) :=
    hn.compLeft ((NearlyInternalOn.const x).add (NearlyInternalOn.id.smul (.const v)))
      (fun _ ht => hr.stays _ ht)
  have hf' := fun t ht => (hf t ht).fare hr
  refine ⟨_, arc_intervalIntegral hn' hf', fun z hz => ?_⟩
  exact norm_intervalIntegral_le ((niOn_arc' hn' hf').holdLeft hz)
    (fun t ht => (hf' t ht).norm_arc hz)

theorem LineExtensionBound.avg {S : Sheet X} {f : X → 𝓡 → Y}
    (hn : NearlyInternalOn (fun p => f p.1 p.2) (S.dom ×ˢ uIcc 0 1))
    (hf : ∀ t ∈ uIcc 0 1, LineExtensionBound S (fun x => f x t) A) :
    LineExtensionBound S (fun x => AsymptoticField.intervalIntegral 0 1
      (f x)) A := by simpa using LineExtensionBound.ci hn hf

end

/-! ## Primitive -/

section

theorem LineExtensionBound.fare_primitive (hf : Fare f A) :
    Fare (fun x => AsymptoticField.intervalIntegral 0 x f) A := by
  have hn : NearlyInternalOn f slit := hf.ni
  have hb : ∀ t ∈ uIcc (0 : 𝓡) 1, |t| ≤ 1 := by
    rw [uIcc_of_le zero_le_one]; exact fun t ht => (abs_of_nonneg ht.1).trans_le ht.2
  have hg : Fare (fun x => AsymptoticField.intervalIntegral 0 1 (fun t => f (x * t))) A :=
    LineExtensionBound.avg (hn.comp (NearlyInternalOn.id.fst.mul NearlyInternalOn.id.snd)
      (fun _ h => slit_mul h.1 (hb _ h.2))) (fun _ ht => hf.fare_scale (hb _ ht))
  refine ((LineExtensionBound.fare_id.smul hg).mono (one_mul A).le).congr (fun x hx => ?_)
  have hn' := hn.mono (ordConnected_slit.uIcc_subset zero_mem_slit hx)
  simpa [mul_comm _ x] using intervalIntegral_unit hn'

theorem LineExtensionBound.fare_of_deriv {g : 𝓡 → Y} (hf : Fare f A)
    (hg : NearlyInternalOn g slit) (hd : ∀ x ∈ slit, HasDerivAt g (f x) x) :
    Fare g (max ‖g 0‖ A) := by
  refine ((LineExtensionBound.const _ (g 0)).add hf.fare_primitive).congr (fun x hx => ?_)
  have hs := ordConnected_slit.uIcc_subset zero_mem_slit hx
  have he : AsymptoticField.intervalIntegral 0 x f = g x - g 0 :=
    intervalIntegral_eq_sub (hg.mono hs) (fun t ht => (hd t (hs ht)).hasDerivWithinAt)
  simp [he]

end

/-! ## Closedness -/

open Filter
open scoped Topology

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {S : Sheet X} {g : X → Y}

theorem LineExtensionBound.uniform_seq {u : ℕ → X → Y} {b : ℕ → ℝ}
    (h : ∀ n, LineExtensionBound S (u n) (b n))
    (ht : TendstoUniformlyOn u g atTop S.dom) (hb : Tendsto b atTop (𝓝 A)) :
    LineExtensionBound S g A := by
  have ha := le_of_tendsto_of_tendsto' tendsto_const_nhds hb (fun n => (h n).nonneg)
  refine .mk' ha (niOn_of_tendstoUniformlyOn (fun n => (h n).ni) ht) (fun x v hr => ?_)
  let w (n) (t : 𝓡) := u n (x + t • v)
  let f (t : 𝓡) := g (x + t • v)
  have hw : TendstoUniformlyOn w f atTop slit :=
    (ht.comp (fun t => x + t • v)).mono fun _ => hr.stays _
  have hn (n) := (h n).fare hr
  have hf : NearlyInternalOn f slit := niOn_of_tendstoUniformlyOn (fun n => (hn n).ni) hw
  refine fare_iff.mpr ⟨ha, hf, fun a _ he k hk => ?_⟩
  have hl := he.cheb_limit hf (g := w) (Eventually.of_forall fun n => (hn n).ni)
    (hw.mono he.sub) k
  exact le_of_tendsto_of_tendsto' hl.norm (hb.mul tendsto_const_nhds)
    (fun n => (hn n).cheb he hk)

theorem LineExtensionBound.of_approx (h : ∀ ε > 0, ∃ f, LineExtensionBound S f (A + ε) ∧
    ∀ x ∈ S.dom, ‖g x - f x‖ ≤ ε) : LineExtensionBound S g A := by
  obtain ⟨e, -, he, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f hf hc using fun n => h _ (he n)
  refine uniform_seq hf ?_ (by simpa using ht.const_add A)
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    (ht.eventually (gt_mem_nhds hε)).mono fun n hn x hx => by
      rw [dist_eq_norm]; exact lt_of_le_of_lt (hc n x hx) hn

theorem LineExtensionBound.of_gt (h : ∀ B, A < B → LineExtensionBound S g B) :
    LineExtensionBound S g A :=
  .of_approx (fun _ hε => ⟨_, h _ (lt_add_of_pos_right _ hε), fun _ _ => by simpa using hε.le⟩)

theorem LineExtensionBound.close {ι : Type*} {u : ι → X → Y} {b : ι → ℝ} {l : Filter ι} [l.NeBot]
    (h : ∀ᶠ i in l, LineExtensionBound S (u i) (b i))
    (ht : TendstoUniformlyOn u g l S.dom) (hb : Tendsto b l (𝓝 A)) :
    LineExtensionBound S g A := by
  apply of_approx
  intro ε hε
  have hlt := hb.eventually (gt_mem_nhds (lt_add_of_pos_right A hε))
  obtain ⟨i, hi, hb', hc⟩ := (h.and (hlt.and (Metric.tendstoUniformlyOn_iff.mp ht ε hε))).exists
  exact ⟨_, hi.mono (le_of_lt hb'), fun x hx => by simpa [dist_eq_norm] using (hc x hx).le⟩

theorem LineExtensionBound.priceTest : AbsorptionTest (LineExtensionBound S g) :=
  ⟨LineExtensionBound.mono, LineExtensionBound.of_gt⟩

end
end Vector

@[expose] public section

variable {F G : 𝓒 → 𝓒} {z : 𝓒} {x : 𝓡}

/-! ## Disk continuation of real-valued functions

On the slit, evaluate as the original function composed with the inclusion
of reals into complex numbers (`LineExtensionBound.rarc_real`). By uniqueness, can identify
the continuation with any holomorphic function satisfying these equations
(`Hol.rarc_eq`).
-/

section

variable {f : 𝓡 → 𝓡} {A : ℝ}

theorem LineExtensionBound.hol (hf : Fare f A) : Hol (rarc f) disk :=
  hf.arc.hol.hol isOpen_disk

theorem LineExtensionBound.rarc_real (hf : Fare f A) (hx : x ∈ slit) : rarc f x = f x := by
  rw [rarc, hf.arc.real _ hx]
  simp

/-- Invert with a lower bound at nonzero price. -/
theorem LineExtensionBound.fare_inv (hf : Fare f A) {B : ℝ} (hb : 0 < B)
    (h : ∀ z ∈ disk, B ≤ ‖rarc f z‖) : Fare (fun x => (f x)⁻¹) B⁻¹ := by
  refine (hf.hol.inv isOpen_disk (fun z hz =>
    norm_pos_iff.mp (hb.trans_le (h z hz)))).fare ?_ ?_
  · intro x hx
    rw [hf.rarc_real hx, map_inv₀]
  · intro z hz
    rw [norm_inv]
    exact inv_anti₀ hb (h _ hz)

theorem LineExtensionBound.norm_rarc (hf : Fare f A) (hz : z ∈ disk) : ‖rarc f z‖ ≤ A := by
  rw [norm_eq_max, rarc]
  simpa [cre_mul, cim_mul, Prod.norm_def] using hf.norm_arc hz

theorem Hol.rarc_eq (h : Hol F disk) (he : ∀ x ∈ slit, F x = f x) (hz : z ∈ disk) :
    rarc f z = F z := by
  rw [rarc, (h.arc he).arc_eq hz]
  rw [mul_comm]
  exact cre_add_cim _

theorem Hol.unique_disk (hf : Hol F disk) (hg : Hol G disk)
    (he : ∀ x ∈ slit, F x = G x) : EqOn F G disk :=
  ArcProof.unique_disk hf hg zero_lt_one (fun x hx _ => he x hx)

theorem LineExtensionBound.fare_inv_const {a : 𝓡} (h : Fare (fun t => f t - a) A) (hlt : A < ‖a‖) :
    Fare (fun t => (f t)⁻¹) ‖a‖⁻¹ := by
  have hf : Fare f _ := (h.add (.const _ a)).congr (fun _ _ => by simp)
  refine hf.fare_inv (h.nonneg.trans_lt hlt) (fun z hz => ?_)
  have e := (hf.hol.sub (.const (a : 𝓒) _) isOpen_disk).rarc_eq
    (f := fun t => f t - a) (fun t ht => by rw [hf.rarc_real ht, map_sub]) hz
  have w := h.norm_rarc hz
  rw [e] at w
  simpa using (um_eq_of_near (w.trans_lt (by simpa using hlt))).ge

end

/-! ## Disk continuation of complex-valued functions

The natural holomorphic extension `carc` takes values in 𝓒, not
its complexification. This is convenient for multiplicative
evaluation on the disk (e.g. invertibility, sup norm). It loses
no information: one can also test prices this way; `Hol.cfare`
uses conjugate reflection.
-/

variable {f g : 𝓡 → 𝓒} {A : ℝ}

theorem LineExtensionBound.chol (hf : Fare f A) : Hol (carc f) disk :=
  hf.arc.hol.fold isOpen_disk

theorem LineExtensionBound.carc_real (hf : Fare f A) (hx : x ∈ slit) : carc f x = f x := by
  rw [carc, hf.arc.real x hx, mul_zero, add_zero]

lemma conjugateHol {D D'} (h : Hol F D) (ho : IsOpen D) (hs : MapsTo star D' D) :
    Hol (fun z => star (F (star z))) D' := by
  refine ⟨(h.reg.comp RegularOn.id.star hs).star, fun z hz => ?_⟩
  let d v := ((h.cdat ho (hs hz) (star v)).comp (f := star) HasRegularDerivAlongAt.id.star).star
  rw [(d _).eqn, (d _).eqn, star_mul', star_star, star_mul', star_star]
  ring

lemma fareRe (h : Hol F disk) (hb : ∀ z ∈ disk, ‖F z‖ ≤ A) :
    Fare (fun x : 𝓡 => cre (F x)) A := by
  have hs : MapsTo star disk disk := fun z hz => by
    change cabs (star z) ∈ slit
    rwa [cabs_star]
  have ho := isOpen_disk
  refine ((h.add (conjugateHol h ho hs) ho).divide (.const 2 _) ho
    (fun _ _ => two_ne_zero)).fare ?_ ?_
  · intro x _
    rw [star_ofReal, cre_eq_half]
  · intro z hz
    rw [col_norm_half]
    exact um_add (hb _ hz) (by rw [norm_star]; exact hb _ (hs hz))

theorem Hol.cfare (h : Hol F disk) (he : ∀ x ∈ slit, F x = f x)
    (hb : ∀ z ∈ disk, ‖F z‖ ≤ A) : Fare f A := by
  have hr := (fareRe h hb).smul (.const solo (1 : 𝓒))
  have hi := (fareRe ((Hol.const (-cI) _).mul h isOpen_disk) (A := A)
    (fun z hz => by simpa only [norm_mul, norm_neg, norm_cI, one_mul] using hb z hz)).smul
    (.const solo cI)
  rw [norm_one, mul_one] at hr
  rw [norm_cI, mul_one] at hi
  refine (hr.add_same hi).congr fun x hx => ?_
  dsimp only
  rw [← he x hx, Algebra.smul_def, Algebra.smul_def, mul_one]
  simp [cre_mul, cre_add_cim]

variable {B : ℝ}

theorem LineExtensionBound.norm_carc (hf : Fare f A) (hz : z ∈ disk) : ‖carc f z‖ ≤ A := by
  apply le_trans _ (hf.norm_arc hz)
  rw [carc, Prod.norm_def]
  refine um_add (le_max_left ..) ?_
  rw [norm_mul, norm_cI, one_mul]; exact le_max_right ..

theorem LineExtensionBound.carc_eq (hf : Fare f A) (h : Hol F disk)
    (he : ∀ x ∈ slit, F x = f x) : EqOn (carc f) F disk :=
  hf.chol.unique_disk h (fun x hx => (hf.carc_real hx).trans (he x hx).symm)

theorem LineExtensionBound.carc_congr (hf : Fare f A) (e : EqOn g f slit) :
    EqOn (carc g) (carc f) disk := by
  intro z hz; simp only [carc, hf.eq_arc_of_eqOn e hz]

theorem carc_const (c : 𝓒) (hz : z ∈ disk) : carc (fun _ => c) z = c := by
  simp only [carc, arc_const c hz, mul_zero, add_zero]

theorem LineExtensionBound.carc_add (hf : Fare f A) (hg : Fare g B) (hz : z ∈ disk) :
    carc (fun t => f t + g t) z = carc f z + carc g z :=
  (hf.add hg).carc_eq (hf.chol.add hg.chol isOpen_disk)
    (fun _ h => by rw [hf.carc_real h, hg.carc_real h]) hz

theorem LineExtensionBound.carc_mul (hf : Fare f A) (hg : Fare g B) (hz : z ∈ disk) :
    carc (fun t => f t * g t) z = carc f z * carc g z :=
  (hf.mul hg).carc_eq (hf.chol.mul hg.chol isOpen_disk)
    (fun _ h => by rw [hf.carc_real h, hg.carc_real h]) hz

theorem LineExtensionBound.carc_deriv (hf : Fare f A) (hz : z ∈ disk) :
    cz (carc f) z = carc (AsymptoticField.dirDerivWithin univ 1 f) z := by
  change AsymptoticField.dirDerivWithin univ 1 (fun z => pairFold (MovingDomain.arc f z)) z = _
  rw [((hf.arc.hol.regAt isOpen_disk hz).cdr.dirDerivWithin_clm pairFold),
    carc, hf.arc.deriv.arc_eq hz]
  rfl

theorem niOn_carc {P : Type} {P₀ : ℕ → Type} [Model P P₀] {S : Set P}
    {f : P × 𝓡 → 𝓒} (hn : NearlyInternalOn f (S ×ˢ slit))
    (hf : ∀ p ∈ S, Fare (fun t => f (p, t)) A) :
    NearlyInternalOn (fun p => carc (fun t => f (p.1, t)) p.2) (S ×ˢ disk) :=
  (niOn_arc hn hf).clm pairFold

theorem carc_intervalIntegral {a b : 𝓡} {f : 𝓡 → 𝓡 → 𝓒}
    (hn : NearlyInternalOn (fun p => f p.1 p.2) (slit ×ˢ uIcc a b))
    (hf : ∀ t ∈ uIcc a b, Fare (fun x => f x t) A) (hz : z ∈ disk) :
    carc (fun x => intervalIntegral a b (f x)) z =
      intervalIntegral a b (fun t => carc (fun x => f x t) z) := by
  rw [carc, (arc_intervalIntegral hn hf).arc_eq hz]
  exact (intervalIntegral_clm ((niOn_arc' hn hf).holdLeft hz) pairFold).symm

end

end AsymptoticField.MovingDomain

end

end OAI.Analysis
