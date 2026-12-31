module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability.Acoustic

/-!
# Transferring symbol constraints to the coframe

For stability test II. Compare ADS (atube), trilinear estimates, in
particular the lower-frequency analysis.

This file proves the constraints `Transfer` on the normalized variation
coframe in a chamber. Of interest are frequencies above w⁻¹ (`High`,
including the endpoint modulo subpower factors). Besides the resonant
property above w⁻², we have in this whole regime:

* a corresponding potential satisfying the kinetic symbol equation
  with a source of aligned type;
* coframe determined up to gauge from that potential by torsion.

In physical space we work with the potential as-is, using negative norm
estimates on it and on its kinetic residual divided out from the aligned
type source, via `NegativeAPI.peeled`. To obtain the potential mode
corresponding to a normalized coframe mode we have to rescale by the
ratio of w⁻² to the frequency, so we must account for this scaling
especially in freezing coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix Toll.Ring Toll.Tactic FilterAll PolyFamily

section
open scoped Stability.Gather Ultra.Grow

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open CEFE.FormCalc

variable [Setup]

/-- Sampling discounted by a derivative. -/
def Sample.reply (s : Sample Axis) [UIdx] (t : Bool) : Receiver (V 4) :=
  (s.coeff (!t)).gain (s.backspin t)

section General
open scoped RealArith

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

lemma Sample.reply_eq (s : Sample Axis) [UIdx] (t : Bool) (f : Fld E) :
    s.reply t f = s.backspin t • s.coeff (!t) f :=
  rfl

lemma Sample.reply_hit (s : Sample Axis) [UIdx] (hs : Span) {f : Fld E} (hf : Hush f)
    (d : Frm E →ₗ[ℝ] F) (t : Bool) :
    s.reply t (extD d f) = d (long4 s.ray (s.coeff t f)) :=
  (s.hit' hs hf d t).symm

lemma Sample.reply_hit₂ (s : Sample Axis) [UIdx] (hs : Span) {f : Fld E} (hf : Hush f)
    (d : Frm E →ₗ[ℝ] F) (t : Bool) :
    s.backspin t • s.reply (!t) (extD d f) =
      d (long4 s.ray (s.reply t f)) := by
  rw [s.reply_hit hs hf,s.reply_eq,Rules.bi.long4.smul_right,map_smul]

variable {r a b : ℝ} {f g : HF E} {c : Chamber}

/-- Terms giving errors gained at level r (r=2 for torsion and r=1
for kinetic). -/
def Mute (r : ℝ) (f : HF E) : Prop :=
  ∀ᶠ s in ear, High s.idx → ∀ t, Gain Size r (s.reply t f)

lemma Mute.congr (hf : Mute r @f) (e : Ev (f = g)) : Mute r @g :=
  hf.mono fun _ h hh t => gain_congr (h hh t) (e.mono fun e => by rw [e])

lemma Mute.add (hf : Mute r f) (hg : Mute r g) : Mute r (f+g) := by
  filter_upwards [hf,hg] with _ hf hg hh t
  simp only [Receiver.add]
  toll [hf hh t,hg hh t]

lemma Mute.sub (hf : Mute r f) (hg : Mute r g) : Mute r (f-g) := by
  filter_upwards [hf,hg] with _ hf hg hh t
  simp only [Receiver.sub]
  exact gain_sub (hf hh t) (hg hh t)

lemma mute_echo (h : ∀ᶠ s in ear, ∀ t, Echo s a b (s.coeff t f))
    (ha : r < a) (hb : r < 1+b) :
    Mute r f :=
  h.mono fun _ he hh t =>
    ⟨_,lt_min ha hb,(he (!t)).discount hh (min_le_left ..) (min_le_right ..) t⟩

variable [Ready]

lemma mute_sea (h : Sea a f) (ha : r < 1+a) :
    Mute r f := by
  filter_upwards [coeff_size h] with s h hh t
  change Gain Size r (s.reply t f)
  simp only [Sample.reply_eq]
  toll [s.high_back hh t, h (!t), ha]

lemma mute_small (h : Gain Sea 0 f) :
    Mute 1 f :=
  let ⟨_,ha,h⟩ := h
  mute_sea h (by rarith [ha])

variable {m : HF ℝ}

/-- Price of a freezing error in a product with the potential. -/
lemma Rooted.waive (hf : Rooted c 2 f)
    (hm : Mask c 0.8 m)
    {δ : HF F} (hd : Amp 0.8 δ) (h : Peak c.region c.d δ)
    {L : E → F → G} (hL : IsBilinearMap ℝ L) :
    Mute 2 (fun x => L (c.patch m f x) (δ x)) := by
  have hp : Amp 0.8 (damp m δ) :=
    hm.toAmp.bi (L := fun (z : ℝ) (x : F) => z • x) (by poly_fam) hd
  have hi : Peak c.region c.d (damp m δ) := by
    unfold damp
    toll [hm.peak.shrink c.inside, h]
  refine (mute_echo (hf.echo hL
    (filter_all _ => (¡hm.hush).smul ¡hd.peak.fine) hp.peak hi hp.grad (by norm_num)) ?_ (by norm_num)).congr ?_
  · exact lt_add_of_pos_right _ c.width.pos
  · exact .of_forall (funext fun _ => by unfold Chamber.patch damp; tollring [hL])

omit [Ready] [FiniteDimensional ℝ E] in
lemma Hush.parts [UIdx] {m : Fld E} (hm : Hush m) :
    Hush (parts m) :=
  ⟨hm.toQuiet.parts,fun _ hx => funext fun i => (hm.diffuse i).endcap _ hx⟩

omit [Ready] in
lemma blanket_mask (c : Chamber) (hm : Spot slab 0.8 0 m) :
    Spot slab 0.8 (-0.01) (damp c.m m) := by
  unfold damp
  toll [c.spot.rate (by norm_num : (0.01:ℝ) ≤ 0.8), hm]

/-- Price of commutator with cutoff. -/
lemma mute_cross (hf : Cash 1 2 f)
    (hm : Mask c 0.8 m) (h : Spot slab 0.8 0 m) (d : Frm E →ₗ[ℝ] F) :
    Mute 1 (fun x => d (long4 (parts (damp c.m m) x) (f x))) := by
  have hs := (blanket_mask c h).parts
  apply mute_echo (echo_global (L := fun x p => d (long4 p x)) ?_ hf
    (hm.total.mono (fun h => h.parts)) hs.peak (fun i => (hs.pd i).peak))
    (by norm_num) (by norm_num)
  constructor <;> intros <;> tollring [d.isLinear]

/-- Price of kinetic peeling error. -/
lemma mute_peel (hf : Cash 1 1.8 f)
    (hm : Mask c 0.8 m) (h : Spot slab 0.8 0 m) :
    Mute 1 (c.patch m f) := by
  have hs := blanket_mask c h
  exact mute_echo
    (echo_global (L := fun x (r : ℝ) => r • x) (by poly_fam) hf
      hm.total hs.peak (fun i => (hs.pd i).peak))
    (by norm_num) (by norm_num)

/-- Price of torsion residual. -/
lemma mute_patch (hf : Sea 1.8 f)
    (hm : Mask c 0.8 m) :
    Mute 2 (c.patch m f) := by
  apply mute_sea _ (by norm_num : (2:ℝ) < 1+1.7)
  unfold Chamber.patch damp
  toll [hf, hm.peak, c.spot.peak]

lemma Rooted.hear (hf : Rooted c 2 f) (hm : Mask c 0.8 m) :
    ∀ᶠ s in ear, High s.idx → ∀ t, Size 2 (s.reply t (c.patch m f)) :=
  (hf.patch hm).mono fun _ h hh t =>
    (h (!t)).discount hh le_rfl (by norm_num) t

omit [Ready] [FiniteDimensional ℝ E] in
lemma fadeAmp (hs : Spot slab 0.001 0 f) (x : Hy (V 4)) (hx : Ev (x ∈ slab)) :
    Amp 0.8 (fun z => f z - f x) :=
  Amp.spot ((hs.rate (by norm_num)).sub (.const (hs.peak.val hx)))

end General

/-! ## Fast frequencies: gauge from gradients

There is a longitudinal exclusion also for gradients of the coframe
components. We transfer it to the coframe at fast frequencies.
-/

lemma gain_pi' {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] {x : Hy (ι → E)}
    {a : ℝ} (h : ∀ i : ι, Gain Size a (x i)) :
    Gain Size a @x :=
  let ⟨_,hp,h⟩ := gainAt h
  ⟨_,hp,.pi h⟩

lemma Sample.loudRay (s : Sample Axis) (h : High s.idx) :
    ∃ i : Fin 4, 1 ≲[loss] s.ray i := by
  by_contra! hn
  have hi : Gain Size 0 s.ray :=
    gain_pi' fun i => not_not.mp fun hh => hn i (by simpa only [Real.rpow_zero] using val_not_gain.mp hh)
  have hu : Ev (‖s.ray‖ = 1) := h.unit
  exact (gain_iff_strict.mp hi) (by simp only [Real.rpow_zero]; ugrow [hu])

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma power_pitch {x : Hy E} {p : Hy ℝ} (hx : ¬ Gain Size 2 x) (hp : Size 0 (p • x)) :
    Size (-2) p := by
  rw [gain_iff_strict] at hx
  simp only [Size, norm_smul, Real.norm_eq_abs, Real.rpow_zero] at hp
  have he : Ev (w^(-2:ℝ) * w^(2:ℝ) = 1) := .of_forall (by intro; rw [← wp_add, neg_add_cancel, Real.rpow_zero])
  refine Size.real.mpr ?_
  ugrow [hp,hx,he]

lemma Sample.gradient_pitch (s : Sample Axis) (hs : Ev Span) {f : HF E} (hf : Ev (Hush f))
    (h : ∀ i t, Size 0 (s.coeff t (pd i f)))
    (hh : High s.idx)
    {t : Bool} (ht : ¬Gain Size 2 (s.coeff t f)) :
    Size (-2) s.rate := by
  obtain ⟨i,hi⟩ := s.loudRay hh
  have hp : Size (-2) ((twist (!t) * s.rate) * s.ray i) :=
    power_pitch ht ((h i (!t)).congr (filter_all _ => by
      rw [s.hit_pd ¡hs ¡hf,Bool.not_not,smul_smul]))
  refine Size.real.mpr ?_
  cases t <;> simp only [Bool.not_false,Bool.not_true,twist,one_mul,neg_mul] at hp <;>
    ugrow [Size.real.mp hp,hi]

lemma Sample.from_gradient (s : Sample Axis) (hs : Ev Span) {f : HF E} (hf : Ev (Hush f))
    (h : ∀ i t, Gain Size 0 (s.coeff t (pd i f)))
    (hh : Fast s.idx) (t : Bool) :
    Gain Size 2 (s.coeff t f) := by
  obtain ⟨i,hi⟩ := s.loudRay hh.high
  have hw : w^(-0:ℝ) ≲[loss] s.ray i := by simpa only [neg_zero,Real.rpow_zero]
  have h₁ : Gain Size 2 ((s.ray i)⁻¹ • (s.backspin t • s.coeff (!t) (pd i f))) := by
    toll [s.fast_back hh t,h i (!t),inv_size hw]
  refine gain_congr h₁ ?_
  filter_upwards [hs,hf,inv_nonzero hw] with _ hs hf hn
  exact (congrArg _ (s.hit' hs hf (LinearMap.proj i) t).symm).trans (inv_smul_smul₀ hn _)

/-- Longitudinal exclusion for a packet. -/
structure Bounder (s : Sample Axis) (f : HF (Frm E)) : Prop where
  size (t : Bool) : Size 0 (s.coeff t f)
  drop : (∀ t, Gain Size 0 (wedgeK s.ray (s.coeff t f))) →
    ∀ t, Gain Size 0 (s.coeff t f)

lemma Bounder.small {s : Sample Axis} {f g : HF (Frm E)} (hf : Bounder s f)
    (he : ∀ t, Gain Size 0 (s.coeff t (g-f))) :
    Bounder s g := by
  simp only [Receiver.sub] at he
  refine ⟨fun t => Size.congr ?_ (.of_forall (add_sub_cancel (s.coeff t f) (s.coeff t g))), ?_⟩
  · toll [he t,hf.size t]
  intro h
  have h₁ (t) : Gain Size 0 (wedgeK s.ray (s.coeff t f)) := by
    have hw : Gain Size 0 (wedgeK s.ray (s.coeff t g - s.coeff t f)) := by toll [s.ray_size,he t]
    exact gain_congr (gain_sub (h t) hw) (.of_forall (by intro; tollring))
  intro t
  refine gain_congr ?_ (.of_forall (add_sub_cancel (s.coeff t f) (s.coeff t g)))
  toll [he t,hf.drop h₁ t]

/-- Longitudinal exclusion, conditionally at a surviving coefficient. -/
structure FastGauge (s : Sample Axis) (f : HF (Frm E)) : Prop where
  rate (h : High s.idx) (t : Bool) (ht : ¬Gain Size 2 (s.coeff t f)) :
    Size (-2) s.rate
  drop (h : Fast s.idx) : (∀ t, Gain Size 2 (wedgeK s.ray (s.coeff t f))) →
    ∀ t, Gain Size 2 (s.coeff t f)

lemma gradient_gauge {s : Sample Axis} (hs : Ev Span) {f : HF (Frm E)}
    (hf : Ev (Hush f)) (hg : ∀ i, Bounder s (pd i f)) :
    FastGauge s f := by
  have hr := s.gradient_pitch hs hf (fun i => (hg i).size)
  refine ⟨fun h _ => hr h, fun h hw t => ?_⟩
  by_contra hn
  refine hn (s.from_gradient hs hf (fun i => (hg i).drop (fun t => ?_)) h t)
  have hd : Gain Size 0
      ((twist t * s.rate) • s.ray i • wedgeK s.ray (s.coeff (!t) f)) := by
    toll [hr h.high hn,s.ray_size,hw (!t)]
  refine gain_congr hd ?_
  filter_upwards [hs,hf] with _ hs hf
  rw [s.hit_pd hs hf, Rules.bi.wedgeK.smul_right, Rules.bi.wedgeK.smul_right]

variable [Ready] [SlabAPI]

lemma patched_gauge {f : HF (Frm E)} {c : Chamber} (hf : Boxed c 2 f)
    (hg : ∀ i, Circuit c (pd i f)) {a : HF ℝ} (ha : Mask c 0.8 a) :
    ∀ᶠ s in ear, FastGauge s (c.patch a f) := by
  suffices ∀ᶠ s in ear, ∀ i, Bounder s (pd i (c.patch a f)) from
    this.mono fun _ => gradient_gauge span (ha.patch hf.sea.fine)
  refine eventually_all.mpr fun i => ?_
  have h : Gain Sea 0 (pd i (c.patch a f) - c.patch a (pd i f)) :=
    ⟨_,by norm_num,(hf.patch_grad ha i).congr (filter_all _ =>
      (sub_eq_of_eq_add (damp_pd (¡ha.total).toFine ¡hf.sea.fine i)).symm)⟩
  filter_upwards [(hg i).fence ha, coeff_size ((hg i).boxed.patch ha.peak).1, coeff_gain h]
    with _ h₁ h₂ h₃
  exact Bounder.small ⟨h₂, h₁.collapse⟩ h₃

end

/-! ## Reading Transfer -/

def liftScale [UIdx] := w^(-2:ℝ)

lemma liftScale_size : Size (-2) liftScale := Size.wp _

lemma stretch_shrink [UIdx] : liftScale * barLen = 1 := by
  rw [liftScale, barLen, ← wp_add, neg_add_cancel, Real.rpow_zero]

omit [Setup] in
@[toll_rule] lemma torsionSrc_bi :
    IsBilinearMap ℝ Sym.torsionSrc := by
  unfold Sym.torsionSrc
  constructor <;> intros <;> tollring

/-- Symbol statements before scaling the coframe. -/
def Linkage (s : Sample Axis) (m : Hy Mtx) (p : Hy (V 4)) (f : HF Pot)
    (e : HF Legs) (Ω : Hy ℝ) : Prop :=
  ∀ t, Size 2 (s.reply t f) ∧
    Gain Size 2 (wedgeK s.ray (s.coeff t e) + Ω • Sym.torsionSrc m (s.reply t f)) ∧
    ∃ r : Hy ℝ, Size 2 @r ∧
      Gain Size 2 (Wave.kin m s.ray (s.reply t f) - r • Sym.ppH m p)

section
variable {s : Sample Axis} {m : Hy Mtx} {p : Hy (V 4)} {Ω : Hy ℝ}
  {e : HF Legs} {f : HF Pot}

lemma Linkage.invisible (h : Linkage s m p f e Ω)
    (hm : Size 0 m) (ho : Size 0 Ω) (hs : Fast s.idx)
    (hf : ∀ t, Gain Size 0 (s.coeff t f)) (hg : FastGauge s e) :
    ∀ t, Gain Size 2 (s.coeff t e) := by
  refine hg.drop hs fun t => ?_
  have hx : Gain Size 2 (Ω • Sym.torsionSrc m (s.reply t f)) := by
    simp only [Sample.reply_eq]
    toll [hm,ho,s.fast_back hs t,hf (!t)]
  exact gain_congr (gain_sub (h t).2.1 hx) (.of_forall (add_sub_cancel_right ..))

lemma inflate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x : Hy E} (h : Gain Size 2 x) :
    Gain Size 0 (liftScale • x) := by toll [h,liftScale_size]

lemma into_transfer (h : High s.idx → Linkage s m p f e Ω)
    (hm : Size 0 m) (ho : Size 0 Ω) (hg : FastGauge s e)
    (hf : ∀ t, ¬Gain Size 0 (s.coeff t f) → Resonant m s.idx)
    (t : Bool) (he : Size 2 (s.coeff t e)) :
    Transfer m p s.idx (s.coeff t (liftScale • e)) := by
  simp only [Receiver.smul]
  refine ⟨by toll [he,liftScale_size], fun hs ne => ?_⟩
  have hn : ¬Gain Size 2 (s.coeff t e) := fun hx => ne (by toll [hx,liftScale_size])
  have hz (hh : Fast s.idx) : Resonant m s.idx := by
    by_contra hz
    exact hn ((h hs).invisible hm ho hh (fun t => not_not.mp (hz ∘ hf t)) hg t)
  obtain ⟨ha,ht,r,hr,hk⟩ := h hs t
  refine ⟨⟨liftScale • s.reply t f, liftScale * r, -Ω, by toll [ha,liftScale_size],
    by toll [hr,liftScale_size], by toll [ho], ?_, ?_⟩,hg.rate hs t hn,hz⟩
  · refine gain_congr (inflate hk) (.of_forall ?_)
    intro
    simp only [kin_edge,Sample.ray]
    tollring
  · refine gain_congr (inflate ht) (.of_forall ?_)
    intro
    simp only [Sample.ray]
    tollring

end

/-! ## Torsion -/

def peg (u : Split) : Mtx := u.I.Ω • u.cof

def tooth (f : Pot) (m : Mtx) : Two (V 4) := Sym.torsionSrc m f

omit [Setup] in
@[toll_rule] lemma tooth_bi : IsBilinearMap ℝ tooth := by
  unfold tooth
  constructor <;> intros <;> tollring

section
omit [Setup]

lemma legs_edge {U : Fld (Frm TAlg)} (h : Fine U) (x : V 4) :
    edge₁ (legs ∘ U) x = de (edge₁ U x) := by
  have e : parts (legs ∘ U) x = fun i => legs (parts U x i) :=
    funext fun i => congrFun (h.pdMap Rules.linear.legs i) x
  rw [edge₁,e]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> rfl

def drag (u v : Split) :=
  de (Fc v.U u.U + Fc u.U v.U + Fℓ v.I u.ell + Fℓ u.I (kinetic v.e u.a))

lemma low₁_leg [EngineAPI] (u v : Split) :
    de (low₁ u v).F = drag u v + tooth v.a (peg u) := by
  change de ((Fc _ _ + Fb _ _ + Fℓ _ _) + (Fc _ _ + Fb _ _ + Fℓ _ _)) = _
  rw [tooth,peg,torsionSrc_bi.smul_left]
  change _ = drag u v + u.I.Ω • CEFE.map₂ Prod.fst (kinetic u.e v.a)
  rw [← EngineAPI.Fℓ_de]
  simp only [Rules.linear.de.map_add, EngineAPI.Fb_de, add_zero]
  unfold drag ell₁
  tollring

end

variable [Ready] [Pick] {u v : HF Split}

lemma spot_peg : Spot slab 0.001 0 (peg ∘ refSol) := by
  unfold Function.comp peg
  toll [spotRef.rate (show q₀ ≤ 0.001 by unfold q₀; norm_num)]

lemma spot_colegs : Spot slab 0.001 0 (Split.e ∘ refSol) :=
  (spotRef.map Rules.linear.Split.e).rate (by unfold q₀; norm_num)

lemma Backdrop.peg_off (h : Backdrop u) :
    Peak slab 1.9 (peg ∘ u - peg ∘ refSol) := by
  have hd : Peak slab 1.9 (fun x =>
      ((Split.I ∘ u - Split.I ∘ refSol) x).Ω • (u x).cof +
        (refSol x).I.Ω • legsMat ((Split.e ∘ u - Split.e ∘ refSol) x)) := by
    toll [h.tractor,h.peak,h.near,spotRef.peak]
  refine peak_congr hd (.of_forall (funext fun x => ?_))
  simp only [Pi.sub_apply,Function.comp_apply,peg,Split.cof]
  tollring

def clicks [Load] (g : Fld Legs) (f : Fld Pot) := edge₁ g + (fun x => tooth (f x) (peg (refSol x)))

lemma Trial.follows [EngineAPI] (t : Trial u v) (h : Backdrop u) :
    Sea 1.8 (clicks (Split.e ∘ v) (Split.a ∘ v)) := by
  have he : Sea 1.8 (fun x =>
      de (Res.F (linT u v x)) - drag (u x) (v x) - tooth (v x).a ((peg ∘ u - peg ∘ refSol) x)) := by
    unfold drag Split.ell
    toll [t.cleanF,t.connection,t.tractor,t.coframe,t.pot,h.peak,h.peg_off]
  refine he.congr ?_
  filter_upwards [t.connection.fine] with _ hv
  funext x
  change _ = edge₁ (legs ∘ Split.U ∘ v) x + tooth (v x).a (peg (refSol x))
  rw [legs_edge hv,lawU u,Pi.sub_apply (Res.F ∘ _), Rules.linear.de.map_sub, low₁_leg]
  simp only [Pi.sub_apply, Function.comp_apply]
  tollring

variable {c : Chamber} {a : HF ℝ} {f : HF Pot} {g : HF Legs} {z : Hy (V 4)}

lemma reply_torsion (hf : Rooted c 2 f) (hg : Boxed c 2 g)
    (h : Sea 1.8 (clicks g f)) (hp : c.Flat (peg ∘ refSol))
    (hz : Ev (z ∈ c.region)) (ha : Mask c 0.8 a) :
    ∀ᶠ s in ear, High s.idx → ∀ t,
      Gain Size 2 (wedgeK s.ray (s.coeff t (c.patch a g)) +
        (refSol z).I.Ω • Sym.torsionSrc (frame z) (s.reply t (c.patch a f))) := by
  have hw : Mute 2 (edge₁ (c.patch a g) +
      fun x => tooth (c.patch a f x) (peg (refSol z))) := by
    refine (((mute_patch h ha).add (mute_sea (hg.cross ha alt₁) (by norm_num))).sub
      (hf.waive ha (fadeAmp spot_peg _ (Chamber.point hz)) (hp.peak spot_peg.fine hz) tooth_bi)).congr ?_
    filter_upwards [ha.total,hg.sea.fine] with _ ht hg
    rw [show edge₁ _ = _ from patch_ext_eq alt₁ ht.toFine hg]
    funext
    simp only [Pi.add_apply,Pi.sub_apply,Chamber.patch,damp,clicks,Function.comp_apply]
    change _ = (_ + _ • edge₁ g _) + _
    tollring
  filter_upwards [hw] with s hw hh t
  refine gain_congr (hw hh t) ?_
  filter_upwards [span,ha.patch hg.sea.fine] with _ hs hg
  rw [Receiver.add, show s.reply t (edge₁ _) = _ from s.reply_hit hs hg alt₁ t]
  exact congrArg (_ + ·) (by
    rw [← torsionSrc_bi.smul_left]
    gather_into
    intros
    rfl)

/-! ## Kinetic -/

/-- Kinetic up to the aligned term, at discount. -/
lemma reply_kinetic [SlabAPI] (hf : Rooted c 2 f) (hc : Cash 1 2 f)
    (hp : c.Flat (Split.e ∘ refSol))
    (hz : Ev (z ∈ c.region)) (ha : Mask c 0.8 a) (ham : Spot slab 0.8 0 a)
    {q : HF ℝ} (hq : Sea 0 q) {P : Hy (Tri HP)}
    (h : Mute 1 (c.patch a (drum (Split.e ∘ refSol) f) - (fun x => q x • P))) :
    ∀ᶠ s in ear, High s.idx → ∀ t, ∃ r : Hy ℝ, Size 2 @r ∧
      Gain Size 2 (Wave.kin (frame z) s.ray (s.reply t (c.patch a f)) - r • P) := by
  let u : HF (Two HP) := kineticPair (Split.e ∘ refSol) (c.patch a f)
  let δ : HF (Two HP) := kineticPair (fun x => (refSol x).e - (refSol z).e) (c.patch a f)
  have hw : Cash 1 2 (kineticPair (Split.e ∘ refSol) f) := by
    unfold kineticPair
    toll [crisp_coframe.even,hc]
  have hu : Ev (Hush u) :=
    filter_all _ => (¡(ha.patch hc.fine)).bi Rules.bi.kinetic ¡spot_colegs.fine
  have h₁ : Mute 1 (edge₂ u - (fun x => q x • P)) := by
    refine ((mute_cross hw ha ham alt₂).add h).congr ?_
    filter_upwards [ha.total,hw.fine] with _ ha hw
    unfold u
    rw [kineticPair_patch,show edge₂ _ = _ from patch_ext_eq alt₂ ha.toFine hw,add_sub_assoc]
    rfl
  have h₂ : Mute 2 δ :=
    hf.waive ha (fadeAmp spot_colegs _ (Chamber.point hz)) (hp.peak spot_colegs.fine hz)
      (L := fun x e => kinetic e x) (by poly_fam)
  filter_upwards [h₁,h₂,coeff_size hq] with s h₁ h₂ hb hh t
  refine ⟨s.backspin t * s.reply (!t) q, ?_, ?_⟩
  · simp only [Sample.reply_eq,Bool.not_not]
    toll [s.high_back hh t,s.high_back hh (!t),hb t]
  have h₃ : Gain Size 2 (s.backspin t • s.reply (!t) (edge₂ u - (fun x => q x • P)) -
      d₂ (long4 s.ray (s.reply t δ))) := by
    toll [h₁ hh (!t),h₂ hh t,s.high_back hh t,s.ray_size]
  refine gain_congr h₃ ?_
  filter_upwards [span,hu] with _ hs hu
  have he : s.reply (!t) (fun x => q x • P) = (s.reply (!t) q) • P := by
    gather_into; intros; rfl
  rw [Receiver.sub,smul_sub,he,smul_smul,
    show s.backspin t • s.reply (!t) (edge₂ u) = d₂ _ from s.reply_hit₂ hs hu alt₂ t,
    sub_right_comm,kin_edge]
  congr 1
  gather_into
  intro x _
  unfold u δ kineticPair
  show _ = d₂ (long4 _ (kinetic (refSol z).e _))
  simp only [Function.comp_apply]
  tollring

/-! ## The peeled kinetic term -/

/-- Cutoff isolating one of the late sheets. -/
structure Drape (s : Bool) (a : HF ℝ) : Prop where
  hush : Ev (Hush a)
  spot : Spot slab 0.8 0 a
  avoids : Pinned (outskirts (!s) 0.8) a
  active : Pinned active a

variable {s : Bool}

omit [Ready] in
lemma Drape.mask (ha : Drape s a) :
    Mask c 0.8 a :=
  spot_mask ha.hush ha.spot (by norm_num) (by norm_num)

section
omit [Setup] [Ready] [Pick]

def subRow (j : Current) : Tri HP := fun i => (0,j i)

@[toll_rule] lemma subRow_linear : IsLinearMap ℝ subRow := by
  unfold subRow
  poly_fam

lemma sum_pair {E : Type} [AddCommMonoid E] (f : Bool → E) (s : Bool) :
    ∑ t, f t = f s + f (!s) := by
  cases s <;> simp [add_comm]

end

/-- Shape of an aligned kinetic source. -/
def rayH [Load] (s : Bool) : Fld (Tri HP) :=
  subRow ∘ Lines.whole s

omit [Ready] [Pick] in
lemma hank_eq [Load] (s : Bool) (q : Fld ℝ) :
    hank s q = damp q (rayH s) :=
  funext fun _ => funext fun _ => Prod.ext (smul_zero ..).symm rfl

omit [Ready] in
lemma outskirts_sub (s : Bool) (d : ℝ) : Ev (outskirts s d ⊆ slab) :=
  .of_forall fun hx => hx.1

omit [Ready] [Pick] in
lemma pin_patch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Zone} (ha : Pinned S a) (c : Chamber) (f : HF E) :
    Pinned S (c.patch a f) :=
  ha.mono fun h x hx he => by beta_reduce at *; rw [Chamber.patch,damp,damp,h x hx he,smul_zero,zero_smul]

variable [SymAPI]

lemma rayH_spot (s : Bool) : Spot slab 0.001 0 (rayH s) :=
  ((SymAPI.whole s).spot.map subRow_linear).rate (by unfold q₀; norm_num)

lemma rayH_point (hz : Ev (z ∈ slab)) (hz' : Ev (z ∈ Lines.collar s)) :
    Ev (rayH s z = Sym.ppH (frame z) (optic s z)) :=
  filter_all _ => congrArg subRow ((¡SymAPI.illuminates) s _ ⟨¡hz,¡hz'⟩).whole_eq

lemma Drape.stray (ha : Drape s a)
    {q : HF ℝ} (hq : Surf (outskirts (!s) 0.8) 1 q) :
    Mute 1 (c.patch a (hank (!s) q)) := by
  apply mute_sea _ (by norm_num : (1:ℝ) < 1 + 0.9)
  refine (toHeld ?_ (pin_patch ha.avoids ..)).1
  have h := outskirts_sub (!s) 0.8
  simp only [hank_eq,Chamber.patch]
  unfold damp
  toll [hq, ha.spot.peak.shrink h, c.spot.peak.shrink h,(rayH_spot (!s)).peak.shrink h]

lemma Drape.get_pp (ha : Drape s a) (hz : Ev (z ∈ c.region)) (hz' : Ev (z ∈ Lines.collar s))
    (hp : c.Flat (rayH s))
    {q : Hy (Bool → Fld ℝ)} (hq : Boxed c 0 (q s))
    (hg : Surf (outskirts (!s) 0.8) 1 (q (!s)))
    {f : HF (Tri HP)} (hf : Cash 1 1.8 (f - ∑ t, hank t (q t))) :
    Mute 1 (c.patch a f - damp (c.patch a (q s)) (fun _ => Sym.ppH (frame z) (optic s z))) := by
  have hd := hp.peak (rayH_spot s).fine hz
  have hw : Sea c.d (damp (c.patch a (q s)) (fun x => rayH s x - rayH s z)) := by
    unfold damp
    toll [hq.patch ha.spot.peak, hd]
  refine (((mute_peel (c:=c) hf ha.mask ha.spot).add (ha.stray (c:=c) hg)).add
    (mute_small ⟨_,c.width.pos,hw⟩)).congr ?_
  filter_upwards [rayH_point (Chamber.point hz) hz'] with _ he
  rw [← he,sum_pair _ s,hank_eq s]
  funext
  simp only [Pi.add_apply,Pi.sub_apply,Chamber.patch,damp]
  tollring

/-! ## Conclusion -/

/-- Patch of the coframe variation, scaled up. -/
def Chamber.jar (c : Chamber) [UIdx] (a : Fld ℝ) (v : Fld Split) :=
  liftScale • c.patch a (Split.e ∘ v)

omit [SymAPI] [Ready] in
lemma jar_held (hv : Boxed c 2 (Split.e ∘ v)) (ha : Drape s a) :
    Held c.region 0 (c.jar a v) := by
  unfold Chamber.jar
  toll [hv.patch ha.spot.peak, peak_const slab liftScale_size]

/-- Symbol control of the coframe in sheet s. -/
def JarLaw (s : Bool) (c : Chamber) (z : Hy (V 4)) (v : HF Split) :=
  ∀ a : HF ℝ, Drape s a →
    ∀ᶠ r in ear, ∀ t,
      Transfer (frame z) (optic s z) r.idx (r.coeff t (c.jar a v))

variable [SlabAPI] [EngineAPI] [TriAPI] [NegativeAPI]

lemma Trial.jar (t : Trial u v) (h : Backdrop u) (ex : ExactTest u v) (s : Bool) :
    ∀ᶠ c in chambers, ∀ z : Hy (V 4), Ev (z ∈ c.region) → Ev (z ∈ Lines.collar s) →
      JarLaw s c z v := by
  obtain ⟨q,peel,budget,clips⟩ := NegativeAPI.peeled h t ex
  filter_upwards [t.player h,h.setting,boxed t.coframe,
    eventually_all.mpr (fun i => (t.co_cable h i).circuit),
    chamber_flat spot_peg,chamber_flat spot_colegs,
    chamber_flat (rayH_spot s),boxed (budget s)]
    with c player stage box bounds hp he whole price z hz hz' a ha
  have scene := stage z hz
  have mask : Mask c 0.8 a := ha.mask
  have root := player.circuit.root
  have kinetic := reply_kinetic root t.negA he hz mask ha.spot
    (price.patch mask.peak).1
    (ha.get_pp (q := q) hz hz' whole price (clips _ _ (by norm_num) _) peel)
  have torsion := reply_torsion root box (t.follows h) hp hz mask
  have ho : Size 0 (refSol z).I.Ω := by toll [spotRef.peak.val (Chamber.point hz)]
  filter_upwards [root.hear mask,torsion,kinetic,player.resonant scene mask,
    patched_gauge box bounds mask,coeff_size (box.patch mask.peak).1]
    with r hsize ht hk hf hg he k
  exact into_transfer (fun hh b => ⟨hsize hh b,ht hh b,hk hh b⟩) scene.frame ho hg hf k (he k)

end

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open CEFE.FormCalc

variable [Setup]

/-!
# The beat current

This is the interaction between variation potential and the trill
(leading background wave amplitude in its scaled gradient).
We need two things simultaneously: Fourier coefficients negligible
below w⁻¹, and good control of divergence for higher frequencies.

For the former, one derivative of negative norm is enough. For the
latter, we compare with the current of the actual background gradient.
-/

variable [Ready] [Pick]

/-! ## The actual gradient -/

/-- Actual scaled potential gradient. -/
def peal [UIdx] (i : Fin 4) (u : Fld Split) :=
  barLen • pd i (Split.a ∘ u)

variable {u v : HF Split}

omit [Ready] in
lemma Backdrop.peal (h : Backdrop u) (i : Fin 4) :
    Peak slab 0 (peal i u) := by
  unfold Stability.peal
  toll [len_peak,h.pot_pd i]

section
omit [Ready] [Pick]
open Toll
variable {p : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Amp.add {f g : HF E} (hf : Amp p f) (hg : Amp p g) :
    Amp p (f+g) :=
  ⟨hf.peak.add hg.peak,fun i => peak_congr ((hf.grad i).add (hg.grad i))
    (filter_all _ => funext fun _ =>
      (pd_add ((¡hf.peak.fine).diff _) ((¡hg.peak.fine).diff _)).symm)⟩

variable [FiniteDimensional ℝ E]

lemma Amp.map {L : E → F} (h : IsLinearMap ℝ L) {f : HF E} (hf : Amp p f) :
    Amp p (L ∘ f) :=
  ⟨hf.peak.map h,fun i => peak_congr ((hf.grad i).map h)
    (filter_all _ => ((¡hf.peak.fine).pdMap h i).symm)⟩

def amplitude (p : ℝ) : Basket Site where
  test _ x := Amp p (fun t => x (inferInstance,t))
  mono _ hx := hx
  zero _ := Amp.const Size.zero
  add := Amp.add
  map h hx := Amp.map h hx

@[toll_rule]
lemma ampRule :
    SyntaxFor (FreeRate (Amp (E := E) p)) (amplitude p) (fiber E)
      (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
lemma ampTimes : Times (amplitude p) (amplitude p) (amplitude p) :=
  fun h hf hg => Amp.bi h hf hg

end

omit [Ready] [Pick] in
lemma amp_parts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : HF E} {p : ℝ} (h : Peak slab 0 f) (hp : Peak slab (-p) (parts f)) :
    Amp p f :=
  ⟨h,fun i => hp.map (LinearMap.proj i).isLinear⟩

omit [Ready] in
lemma Backdrop.amp (h : Backdrop u) : Amp 2 u :=
  amp_parts h.peak h.grad

lemma Backdrop.e_amp (h : Backdrop u) (i : Fin 4) :
    Amp 2 (pd i (Split.e ∘ u)) :=
  (amp_parts (Evenly.peak (mint_parts Nat.zero_lt_one h.coframe_even))
    h.second).map (L := fun x : Frm Legs => x i) (LinearMap.proj i).isLinear

omit [Ready] in
lemma Backdrop.low_amp (h : Backdrop u) :
    Amp 2 (low₀ ∘ u) := by
  change Amp 2 (fun x => rumble (u x) (delay (u x)))
  simp only [delay, Split.J, Split.ell, current_eq, JC]
  tollq [h.amp]

omit [Ready] [Pick] in
lemma Amp.edge {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : HF E} {p : ℝ}
    (h : Amp p f) (d : Frm E →ₗ[ℝ] F) :
    Peak slab (-p) (extD d f) := by
  have hp : Peak slab (-p) (parts f) :=
    ⟨filter_all _ => (¡h.peak.fine).parts,fun hx => Size.pi fun i => (h.grad i).val hx⟩
  exact hp.map d.isLinear

omit [Setup] [Ready] [Pick] in
lemma drum_pd_eq [EngineAPI] {u : Fld Split} (hu : Fine u)
    (ht : Fine (T u)) (hl : Fine (low₀ ∘ u)) (i : Fin 4) :
    extD alt₂ (pd i (kineticPair (Split.e ∘ u) (Split.a ∘ u))) =
      Res.H ∘ (pd i (T u) - pd i (low₀ ∘ u)) := by
  have ha : Fine (kineticPair (Split.e ∘ u) (Split.a ∘ u)) := by unfold kineticPair; tollq [hu]
  have e : extD alt₂ (kineticPair (Split.e ∘ u) (Split.a ∘ u)) =
      Res.H ∘ (T u - low₀ ∘ u) :=
    funext fun x => by rw [Function.comp_apply,Pi.sub_apply,Function.comp_apply,EngineAPI.form (hu.diff _),add_sub_cancel_right]; rfl
  refine (extD_pds alt₂ ha [i]).trans ?_
  rw [e,pds_comp Rules.linear.Res.H (ht.sub hl)]
  exact funext fun _ => congrArg Res.H (pd_sub (ht.diff _) (hl.diff _))

omit [Setup] [Ready] [Pick] in
lemma drum_legs {e : Fld Legs} {a : Fld Pot} (he : Fine e) (ha : Fine a)
    (i : Fin 4) (c : ℝ) :
    drum e (c • pd i a) = c • (edge₂ (pd i (kineticPair e a)) - drum (pd i e) a) := by
  have e₁ : kineticPair e (c • pd i a) = c • kineticPair e (pd i a) :=
    funext fun _ => Rules.bi.kinetic.smul_right ..
  have e₂ : pd i (kineticPair e a) = kineticPair (pd i e) a + kineticPair e (pd i a) :=
    he.pdBi ha Rules.bi.kinetic i
  unfold drum
  rw [e₁,e₂]
  refine (extD_smul alt₂ (he.bi Rules.bi.kinetic (ha.pd i)) _).trans (congrArg (c • ·)
    (eq_sub_of_add_eq' (extD_add alt₂ ((he.pd i).bi Rules.bi.kinetic ha)
      (he.bi Rules.bi.kinetic (ha.pd i))).symm))

omit [Ready] in
lemma active_sub : Ev (active ⊆ slab) := .of_forall fun h => h.1

lemma Backdrop.peal_drum [EngineAPI] (h : Backdrop u) (i : Fin 4) :
    Peak active 0 (drum (Split.e ∘ u) (Stability.peal i u)) := by
  have h₁ : Peak active (-2) (edge₂ (pd i (kineticPair (Split.e ∘ u) (Split.a ∘ u)))) := by
    refine peak_congr ?_ (filter_all _ => (drum_pd_eq ¡h.peak.fine ¡(h.residual 0).fine
      ¡h.low_amp.peak.fine i).symm)
    change Peak active _ (Res.H ∘ ((fun x => parts (T u) x i) - pd i (low₀ ∘ u)))
    toll [h.residualGrad, (h.low_amp.grad i).shrink active_sub]
  have h₂ : Peak active (-2) (drum (pd i (Split.e ∘ u)) (Split.a ∘ u)) :=
    (((h.e_amp i).bi Rules.bi.kinetic (h.amp.map Rules.linear.Split.a)).edge alt₂).shrink active_sub
  refine peak_congr ?_ (filter_all _ =>
    (drum_legs ¡h.coframe_even.fine ¡h.pot_peak.fine i barLen).symm)
  toll [len_peak.shrink active_sub,h₁,h₂]

/-! ## Criteria -/

variable {j : HF Current}

def InBeat (j : HF Current) :=
  ∀ᶠ s in ear, ∀ t, Beat s.idx (s.coeff t j)

def OffLow (j : HF Current) :=
  ∀ᶠ s in ear, ¬High s.idx → ∀ t, Gain Size 0 (s.coeff t j)

omit [Pick] in
lemma OffLow.hazy (h : OffLow j)
    (hj : Sea 0 j)
    {z : Hy ℝ} (hz : ¬Gain Size 0 z)
    {k : HF Current} (hk : Ev (Hush k)) (hd : Sea (-0.8) (edge₃ k))
    (he : Gain Sea 0 (z • j - k)) :
    InBeat j := by
  filter_upwards [h,coeff_size hj,coeff_size hd,coeff_gain he] with s hl hj hd he t
  refine ⟨hj t,fun hn => not_not.mp fun h => hn (hl h t), ?_⟩
  change Gain Size 0 (contract4 s.ray (s.coeff t j))
  by_cases hh : High s.idx
  · have hv : Gain Size 0 (contract4 s.ray (s.coeff t k)) := by
      refine gain_congr ?_ (filter_all _ => s.reply_hit ¡span ¡hk alt₃ t)
      change Gain Size 0 (s.backspin t • s.coeff (!t) (edge₃ k))
      toll [s.high_back hh t,hd (!t)]
    have hw : w^(-0:ℝ) ≲[loss] z := by rw [neg_zero]; exact val_not_gain.mp hz
    have hn : Gain Size 0 (z⁻¹ • (contract4 s.ray (s.coeff t (z • j - k)) +
        contract4 s.ray (s.coeff t k))) := by toll [hv,s.ray_size,he t,inv_size hw]
    exact gain_congr hn ((inv_nonzero hw).mono fun h => by
      rw [← Rules.bi.contract4.add_right,Receiver.sub,sub_add_cancel,Receiver.smul,
        Rules.bi.contract4.smul_right,inv_smul_smul₀ h])
  · toll [s.ray_size, hl hh t]

lemma cash_local [LocAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d r : ℝ} {f : HF E} (hd : 0 < d)
    (hq : Ev (Quiet f)) (hf : Sea r f)
    (h : ∀ c, 0 < c → c < d → Surf (outskirt c) (c+r) f) :
    Cash 1 (d+r) f :=
  Bond.step hq fun i => Cash.of_sea (hf.send_local' (brick i) hd hq h)
    (hq.mono fun h => (brick i).quiet_send h)

omit [Pick] in
lemma off_low (hj : Cash 1 1 j)
    {k : HF Current} (he : Gain Sea 0 (k - damp gate j)) :
    OffLow k := by
  have hw := echo_global (L := fun x (r : ℝ) => r • x) (by poly_fam) hj hush_gate
    spot_gate.peak (fun i => (spot_gate.pd i).peak)
  rw [add_zero] at hw
  filter_upwards [hw,coeff_gain he] with s hw he hh t
  have hd : Gain Size 0 (s.coeff t (damp gate j)) := (hw t).soft (by norm_num) (not_high hh)
  simp only [Receiver.sub] at he
  refine gain_congr ?_ (.of_forall (add_sub_cancel (s.coeff t (damp gate j)) (s.coeff t k)))
  toll [hd,he t]

lemma arch_cash [LocAPI] {e : HF Legs} {f g : HF Pot}
    (he : Peak slab 0 e) (hf : Sea 0 f) (hq : Ev (Quiet f)) (hg : Thin 1 0 g) :
    Cash 1 1 (arch e f g) := by
  apply (cash_local (r := 0) (d := 1) (by norm_num) ?_ ?_ ?_).mono (by norm_num)
  · unfold arch JC
    filter_upwards [he.fine,hq,hg.peak.fine] with _ h q p
    tollq [h,q,p]
  · unfold arch JC
    toll [he,hf,hg.peak]
  · intro c _ hc
    unfold arch JC
    toll [he.shrink (out_sub c), hf.shrink (out_sub c), hg.out c hc,hc]

variable {c : Chamber} {e : HF Legs} {m : Hy Mtx} {f g v : HF Pot} {s : Bool} {b : HF ℝ}

def frozen (m : Mtx) (f g : Fld Pot) :=
  arch (fun _ => colegs m) f g

lemma beat_off [LocAPI] (hf : Player c e f) (hm : Size 0 m)
    (hb : Peak slab 0 b) (ha : Drape s (gate*b))
    (hg : Thin 1 0 g) (hv : Gain (Peak c.region) 0 (v - g)) :
    OffLow (frozen m (c.patch (gate*b) f) v) := by
  let x : HF Pot := c.patch b f
  have h₁ := (hf.circuit.boxed.patch hb).1
  have q : Ev (Quiet x) :=
    filter_all _ => damp_quiet (damp_fine ¡c.spot.fine ¡hb.fine) ¡hf.circuit.root.quiet
  have he : Peak slab 0 (fun _ => colegs m) := by toll [peak_const slab hm]
  refine off_low (arch_cash he h₁ q hg) ?_
  obtain ⟨_,hp,h⟩ : Gain Sea 0 (frozen m (c.patch (gate*b) f) (v-g)) := by
    unfold frozen arch JC
    toll [he.shrink c.inside,hf.plays ha.mask,hv]
  refine ⟨_,hp,h.congr (.of_forall (funext fun _ => ?_))⟩
  simp only [frozen,arch,JC,damp,Pi.sub_apply,Chamber.patch,Pi.mul_apply]
  tollring

variable [EngineAPI]

lemma Drape.edge_peal (ha : Drape s b)
    (h : Backdrop u) (hf : Player c (Split.e ∘ u) f)
    (he : SetPiece c (Split.e ∘ u) m) (i : Fin 4) :
    Sea (-0.8) (edge₃ (arch (Split.e ∘ u) (c.patch b f) (peal i u))) := by
  have hx : Held Tube.active 0 (c.patch b f) :=
    ⟨(hf.plays ha.mask).1,pin_patch ha.active ..⟩
  refine Surf.congr ?_ (filter_all _ =>
    (arch_eq ¡he.even.fine ¡hx.1.fine ¡(h.peal i).fine).symm)
  toll [hx,hf.drum_bound he ha.mask,he.edge,h.peal i,h.peal_drum i]

section
omit [EngineAPI] [Ready] [Pick]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℝ} {S U : Zone} {f g : HF E}

lemma cheaper (hg : Peak S r g) (hf : Gain (Peak S) r (f - g)) :
    Peak S r f :=
  let ⟨_,hh,h⟩ := hf
  peak_congr (hg.add (h.mono hh.le)) (.of_forall (add_sub_cancel ..))

lemma peak_drop (hf : Gain (Peak S) r f) (h : Ev (U ⊆ S)) :
    Gain (Peak U) r f :=
  let ⟨_,hh,hf⟩ := hf
  ⟨_,hh,hf.shrink h⟩

lemma peak_change (hf : Gain (Peak S) r f) (h : Ev (f = g)) :
    Gain (Peak S) r g :=
  let ⟨_,hh,hf⟩ := hf
  ⟨_,hh,peak_congr hf h⟩

lemma pin_clearing (hf : Held S r f) (hu : Pinned U f) :
    Held (S ∩ U) r f :=
  ⟨hf.1,filter_all _ => fun x hx he =>
    (em (x ∈ S)).elim (fun h => (¡hu) x hx fun h' => he ⟨h,h'⟩) ((¡hf.2) x hx)⟩

end

def Verse.crash [UIdx] (v : Verse) := trill v.l v.a

end

omit [EngineAPI] [Ready] in
lemma Sung.crash {v : Hy Verse} (h : Sung s v) :
    Shrill s 0 v.crash :=
  h.potential.trilled h.score

variable {l : Hy (Bool → Verse)} {p : Hy (V 4)}

omit [EngineAPI] [Ready] in
lemma Played.peal_lead (h : Played u l) (optics : ∀ s, Peak slab 0 (optic s))
    (hp : Size 0 p) (ho : Peak c.region c.d (fun x => optic s x - p))
    (hv : Gain (Peak c.region) 0 (v - (l s).crash))
    (i : Fin 4) :
    Gain (Peak (c.region ∩ outskirts (!s) 0.8)) 0 (p i • v - peal i u) := by
  let S : Zone := c.region ∩ outskirts (!s) 0.8
  have hc : Ev (S ⊆ c.region) := .of_forall fun hx => hx.1
  have hb : Ev (S ⊆ outskirts (!s) 0.8) := .of_forall fun hx => hx.2
  have hi : Ev (S ⊆ slab) := .of_forall fun hx => hx.1.1
  let j : Hy (Bool → Fld Pot) := fun t x => optic t x i • (l t).crash x
  have hs : Gain (Peak S) 0 (peal i u - ∑ t, j t) := peak_drop (h.da i) hi
  have hm := (h.sung (!s)).crash
  have hg : Gain (Peak S) 0 (j (!s)) := by
    unfold j
    toll [(hm.rapid 0.8 (by norm_num) 1).shrink hb,(optics (!s)).shrink hi]
  have he : Gain (Peak S) 0 (fun x => (optic s x - p) i • (l s).crash x) := by
    toll [ho.shrink hc,(h.sung s).crash.peak.shrink hi,show 0 < c.d from c.width.pos]
  have ht : Gain (Peak S) 0
      (p i • (v - (l s).crash) - (fun x => (optic s x - p) i • (l s).crash x) -
        j (!s) - (peal i u - ∑ t, j t)) := by
    toll [peak_const S hp,peak_drop hv hc,he,hg,hs]
  refine peak_change ht (.of_forall ?_)
  intro
  rw [sum_pair _ s]
  funext
  simp only [j,Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
  tollring

lemma Player.beat [LocAPI] (h : Backdrop u) (hl : Played u l)
    (hf : Player c (Split.e ∘ u) f) (he : SetPiece c (Split.e ∘ u) m)
    (hb : Peak slab 0 b) (ha : Drape s (gate*b))
    (optics : ∀ s, Peak slab 0 (optic s))
    (hp : Size 0 p) (hne : ¬Gain Size 0 p)
    (ho : Peak c.region c.d (fun x => optic s x - p))
    (hv : Gain (Peak c.region) 0 (v - (l s).crash)) :
    InBeat (frozen m (c.patch (gate*b) f) v) := by
  obtain ⟨i,hi⟩ : ∃ i, ¬ Gain Size 0 (p i) := by
    by_contra! hn; exact hne (gain_pi' hn)
  let x : HF Pot := c.patch (gate*b) f
  let S : Zone := c.region ∩ outskirts (!s) 0.8
  have hc : Ev (S ⊆ c.region) := .of_forall fun hx => hx.1
  have hs : Ev (S ⊆ slab) := .of_forall fun hx => hx.1.1
  have hx : Held S 0 x := pin_clearing (hf.plays ha.mask) (pin_patch ha.avoids ..)
  have hg := (hl.sung s).crash
  have vv := (cheaper (hg.peak.shrink c.inside) hv).shrink hc
  have hi' : Gain (Peak S) 0 (p i • v - peal i u) := hl.peal_lead optics hp ho hv i
  have hm : Peak S 0 (fun _ => colegs m) := by toll [peak_const S he.frame]
  have hsize : Sea 0 (frozen m x v) := by
    unfold frozen arch JC
    toll [hx,vv,hm]
  refine (beat_off hf he.frame hb ha hg.thin hv).hazy hsize hi
    (filter_all _ => arch_hush ¡he.even.fine ¡(hf.hush ha.mask) ¡(h.peal i).fine)
    (ha.edge_peal h hf he i) ?_
  obtain ⟨_,hp,hw⟩ : Gain Sea 0
      (frozen m x (p i • v - peal i u) -
        arch (fun z => (u z).e - colegs m) x (peal i u)) := by
    unfold frozen arch JC
    have hδ : Peak S c.d (fun z => (u z).e - colegs m) := he.diff.shrink hc
    toll [hm,hx,hi',(h.peal i).shrink hs,hδ,show 0 < c.d from c.width.pos]
  refine ⟨_,hp,hw.congr (.of_forall (funext fun _ => ?_))⟩
  simp only [arch,frozen,JC,x,Pi.sub_apply,Pi.smul_apply,Function.comp_apply]
  tollring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability
