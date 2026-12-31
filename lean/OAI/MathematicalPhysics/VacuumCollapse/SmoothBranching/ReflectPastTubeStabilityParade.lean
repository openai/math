module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability.Transfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Describing waves in a chamber

Within an experimental chamber, after freezing the optical covector,
the leading waves have an alternative description.

* They are sums of real tones with an amplitude of controlled
  derivative cost, times constant vectors.
* For kinetic waves those vectors are exactly polarized.
* For the coframe wave we get no optical speed shift.

We only need an approximation with some power gain. The number
of tones used costs subpower.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix ADS.Tube.Stability.Gather ADS.Tube.Toll.Ring ADS.Tube.Toll.Tactic
  DecArith FilterAll PolyFamily RealArith

section
namespace ADS.Tube.Stability
open scoped Ultra.Grow

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open CEFE.FormCalc

variable [Setup]

open CEFE.Wave (kin)
open Lines

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def struck (k : Axis) (t : Bool) (a : Fld ℝ) (h : E) :=
  modulate k t (fun x => a x • h)

/-- Waves on this chamber with constant-vector criterion R. -/
def Flute (c : Chamber) (p : Hy (V 4)) (R : Hy E → Prop) (v : HF E) : Prop :=
  ∃ (k : Hy Axis) (t : Bool) (a : HF ℝ) (h : Hy E), Carrier p k ∧
    Amp c.tilt a ∧ Size 0 h ∧ R @h ∧ Ev (v = struck k t a h)

abbrev Melody (c : Chamber) (p : Hy (V 4)) (R : Hy E → Prop) :=
  Blend (Flute c p R)

abbrev TuneUp (c : Chamber) (p : Hy (V 4)) :=
  Melody (E := E) c p (fun _ => True)

variable {c : Chamber} {p : Hy (V 4)} {R : Hy E → Prop} {S : Hy F → Prop}

lemma melody_map {L : Hy (E → F)} (h : Ev (IsLinearMap ℝ L))
    (hl : ∀ x : Hy E, Size 0 x → R @x → Size 0 (L x) ∧ S (L x))
    {v : HF E} (hv : Melody c p R @v) :
    Melody c p S (L ∘ v) := by
  refine hv.map (h.mono fun h => ⟨fun _ _ => funext fun _ => h.map_add ..,
    fun _ _ => funext fun _ => h.map_smul ..⟩) ?_
  rintro v ⟨k,t,a,x,hk,ha,hx,hr,e⟩
  exact Blend.atom ⟨k,t,a,_,hk,ha,(hl x hx hr).1,(hl x hx hr).2, by
    filter_upwards [h,e] with _ h e
    funext z
    simp only [e, Function.comp_apply, struck, modulate, h.map_smul]⟩

variable [FiniteDimensional ℝ E]
lemma melody_vector {k : Hy Axis} (hk : Carrier p k) (t : Bool) {v : HF E}
    (hv : Amp c.tilt v) :
    TuneUp c p (modulate k t v) := by
  let b := Module.finBasis ℝ E
  refine (Blend.sum_fin (f := fun i => struck k t (b.coord i ∘ v) (b i))
    (fun i => Blend.atom ⟨k, t, _, _, hk, hv.map (b.coord i).isLinear,
      Size.const (b i), trivial, .of_forall rfl⟩)).congr (.of_forall ?_)
  intro
  funext x
  simp only [Finset.sum_apply, struck, modulate, Function.comp_apply, ← Finset.smul_sum]
  exact congrArg (_ • ·) (b.sum_repr _)

end

/-! ## Band limiter

A cutoff supported where the optical covector is indeed close to p.
Needed to control amplitude derivatives on the entire slab. -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a b : ℝ} {x : Hy E}

def clamp [UIdx] (b : ℝ) (x : E) : ℝ := key (w ^ (-(b*2)) * solid x x)

lemma clamp_on (hx : Size a x) (ha : b < a) : Ev (clamp b x = 1) := by
  have h : Size ((a-b)*2) (w ^ (-(b*2)) * solid x x) := by toll [hx, Size.wp (-(b*2))]
  exact (h.test (c := 0) (by rarith [ha])).mono fun h => key_on (h.trans_eq (Real.rpow_zero _))

lemma of_clamp (h : Ev (clamp b x ≠ 0)) : Size b x := by
  refine Size.real.mp ((size_sq_iff (.of_forall (norm_nonneg _))).mp ?_)
  have h₂ : Size (b*2) (w ^ (b*2) * 2) := by toll [Size.wp (b*2), Size.const (2:ℝ)]
  refine size_shorter h₂ (h.mono fun hn => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (le_solid _).trans ?_
  have hk := (le_abs_self _).trans (key_ne hn).le
  rw [Real.rpow_neg wpos.le, inv_mul_le_iff₀ (wppos _)] at hk
  exact hk
end

structure Padlock (c : Chamber) (q : HF (V 4)) (p : Hy (V 4)) (g : HF ℝ) : Prop where
  wave : Peak slab 0 q
  spot : Spot slab 0.02 0 g
  onKey : Ev (∀ x ∈ c.region, g x = 1)
  focus : Peak slab (c.d / 2) (fun x => g x • (q x - p))

variable {c : Chamber} {z : Hy (V 4)}

lemma padlock {q : HF (V 4)} (hq : Spot slab 0.001 0 q) (hf : c.Flat q)
    (hz : Ev (z ∈ c.region)) :
    ∃ g : HF ℝ, Padlock c q (q z) @g := by
  let f : HF (V 4) := fun x => q x - q z
  have hp := hq.val (Chamber.point hz)
  have hd : 0 < c.d := c.width.pos
  have hu : c.d ≤ 0.001 := c.width.small
  have he : Spot slab 0.001 0 f := hq.sub (.const hp)
  let g : HF ℝ := clamp (c.d / 2) ∘ f
  have hg : Spot slab 0.02 0 g :=
    (key_latch.mask (p := 0.001) (by toll [he]) (by rarith [hd])).rate (by darith [hu])
  refine ⟨g, hq.peak, hg, ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    clamp_on ((hf.peak hq.fine hz).val hx) (by rarith [hd]), ⟨?_, fun {x} hx => ?_⟩⟩
  · have hp : Peak slab 0 (fun x => g x • f x) := by toll [hg.peak,he]
    exact hp.fine
  · by_cases e : Ev (g x = 0)
    · exact Size.zero.congr (e.mono fun e => by rw [e, zero_smul])
    · change Size _ (g x • f x)
      have hu := of_clamp (ev_not.mpr e)
      toll [hu, hg.val hx]

/-! ## Demodulation -/

open Micro (freq)

def snap (p : V 4) : Axis :=
  fun i => round (p i / (2 * Real.pi))

lemma snap_bound (p : Hy (V 4)) : Size 0 (p - freq (snap p)) := by
  refine Size.pi fun i => size_shorter (Size.const Real.pi) (.of_forall ?_)
  intro
  have hp : 0 < 2*Real.pi := by positivity
  have h := abs_sub_round (p i / (2 * Real.pi))
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
  exact h.trans (by linarith)

lemma snap_carrier (p : Hy (V 4)) {m : Hy ℝ} (hm : m ≐[loss] w^(-2:ℝ)) :
    Carrier p (snap (m • p)) := by
  have e : Ev (w^(2:ℝ) * w^(-2:ℝ) = 1) := .of_forall (by
    intro; rw [← wp_add, add_neg_cancel, Real.rpow_zero])
  refine ⟨w^(2:ℝ) * m, by ugrow [hm,e], ?_⟩
  have h : Size 2 (-(w^(2:ℝ) • (m • p - freq (snap (m • p))))) := by
    toll [Size.wp 2, snap_bound (m • p)]
  exact ⟨2, by norm_num, h.congr (.of_forall (by intro; tollring))⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def uncoil (k : Axis) (v : Fld (CX E)) : Fld (CX E) :=
  fun x => tone k false x • v x - tone k true x • rotC (v x)

variable [FiniteDimensional ℝ E]

omit [Setup] in
lemma pd_uncoil (i : Fin 4) (k : Axis) {v : Fld (CX E)} (hv : Fine v)
    (q : Fld (V 4)) (m : ℝ) (x : V 4) :
    pd i (uncoil k v) x = uncoil k (slide q m i v) x +
      (m • q x - freq k) i • rotC (uncoil k v x) := by
  have hr := hv.map rotC_lin
  have hc := fine_tone k false
  have hs := fine_tone k true
  refine (congrFun ((hc.bi biSMul hv).pdsSub (hs.bi biSMul hr) [i]) x).trans ?_
  change ((pd i _ x - pd i _ x) : CX E) = _
  rw [hc.pdBi hv biSMul, hs.pdBi hr biSMul, hv.pdMap rotC_lin]
  have e : slide q m i v x = pd i v x - m • q x i • rotC (v x) := rfl
  simp only [Pi.add_apply, pd_tone, twist, Bool.not_false, Bool.not_true, Pi.sub_apply, Pi.smul_apply,
    uncoil, e, rotC_lin.map_sub, rotC_lin.map_smul, rotC_rot]
  tollring

lemma uncoil_peak {v : HF (CX E)} {a : ℝ} (hv : Peak slab a v) (k : Hy Axis) :
    Peak slab a (uncoil k v) := by
  unfold uncoil
  toll [peak_tone slab k false, peak_tone slab k true, hv]

omit [Setup] [FiniteDimensional ℝ E] in
lemma recoil (k : Axis) (v : Fld (CX E)) (x : V 4) :
    tone k false x • uncoil k v x + tone k true x • rotC (uncoil k v x) = v x := by
  simp only [uncoil, rotC_lin.map_sub, rotC_lin.map_smul, rotC_rot]
  trans ((tone k true x * tone k true x + tone k false x * tone k false x) • v x)
  · tollring
  · simp [← pow_two,tone]

def felt (g : Fld ℝ) (v : Fld E) :=
  fun x => g x • v x

variable {q : HF (V 4)} {p : Hy (V 4)} {g : HF ℝ}

lemma Padlock.center (h : Padlock c q p g) {m : Hy ℝ} (hm : Size (-2) m) :
    Peak slab (-c.tilt) (fun x => g x • (m • q x - freq (snap (m • p)))) := by
  unfold Chamber.tilt
  have ha : Peak slab _ _ := h.spot.peak
  have hb := peak_const slab (snap_bound (m • p))
  have hd : c.d ≤ 0.001 := c.width.small
  refine peak_congr (f := fun x =>
    m • (g x • (q x - p)) + g x • (m • p - freq (snap (m • p)))) ?_
    (.of_forall (by intro; funext; tollring))
  toll [peak_const slab hm, h.focus, ha, hb, hd]

lemma Padlock.tune (h : Padlock c q p g) {m : Hy ℝ} (hm : m ≐[loss] w^(-2:ℝ))
    {v : HF (CX E)} (hv : Peak slab 0 v)
    (hs : ∀ i, Peak slab (-1) (slide q m i v)) :
    TuneUp c p (felt g v) := by
  let k : Hy Axis := snap (m • p)
  have hk : Carrier p k := snap_carrier p hm
  have hu := uncoil_peak hv k
  have he := h.spot.peak
  have hc := h.center (Size.real.mpr hm.1)
  have ha : Amp c.tilt (felt g (uncoil k v)) := by
    refine ⟨by unfold felt; toll [he,hu], fun i => ?_⟩
    refine peak_congr (f := fun x =>
      pd i g x • uncoil k v x + g x • uncoil k (slide q m i v) x +
        (g x • (m • q x - freq k)) i • rotC (uncoil k v x)) ?_ ?_
    · change Peak slab _ _
      toll [he,(h.spot.pd i).peak,hu,uncoil_peak (hs i) k,hc,c.tilt_lo]
    filter_upwards [he.fine, hu.fine,hv.fine] with _ he hu hv
    unfold felt
    funext x
    rw [he.pdBi hu biSMul, Pi.add_apply, pd_uncoil i k hv q m, Pi.smul_apply]
    tollring
  refine ((melody_vector hk false ha).add (melody_vector hk true (ha.map rotC_lin))).congr ?_
  refine .of_forall ?_
  intro
  funext x
  refine Eq.trans ?_ (congrArg (g x • ·) (recoil k v x))
  simp only [Pi.add_apply,modulate,Function.comp_apply,felt,rotC_lin.map_smul]
  tollring

/-! ## Either wave or trilled wave -/

def swipe [UIdx] (m : ℝ) : Bool → CX E → E
  | false => Prod.fst
  | true => fun x => -(barLen • m • x.2)

def riff [UIdx] (l : Score) (X : Hard E) (t : Bool) :=
  ∑ k ∈ l.keys, swipe (l.freq k) t ∘ X k

omit [FiniteDimensional ℝ E] in
lemma swipe_linear [UIdx] (m : ℝ) (t : Bool) : IsLinearMap ℝ (swipe (E := E) m t) := by
  cases t with
  | false => exact linFst
  | true =>
    constructor <;> intro a b <;> simp only [swipe, Prod.snd_add, Prod.smul_snd] <;> tollring

lemma swipe_size {m : Hy ℝ} (hm : m ≐[loss] w^(-2:ℝ)) {x : Hy (CX E)}
    (hx : Size 0 x) (t : Bool) :
    Size 0 (swipe m t x) := by
  cases t <;> unfold swipe
  · toll [hx]
  · unfold barLen; toll [hx, Size.real.mpr hm.1, Size.wp 2]

omit [FiniteDimensional ℝ E] in
lemma swipe_map [UIdx] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E → F} (h : IsLinearMap ℝ L) (m : ℝ) (x : CX E) (t : Bool) :
    swipe m t (mapC L x) = L (swipe m t x) := by
  cases t
  · rfl
  · simp [swipe,mapC,h.map_smul,h.map_neg]
variable [Pick] {s : Bool} {l : Hy Score} {X : Hy (Hard E)}

lemma Scored.riff (hl : Scored l) {a : ℝ}
    (hf : ∀ k : Hy Charge, Ev (k ∈ l.keys) → Shrill s a (X k)) (t : Bool) :
    Shrill s a (riff l X t) := by
  refine .hsum hl.card fun k hk => ?_
  cases t
  · exact (hf k hk).map linFst
  · unfold Function.comp swipe
    toll [hf k hk,len_peak,hl.volume k hk]

lemma Singing.riff (hf : Singing s q l X) (hl : Scored l) (t : Bool) :
    Shrill s 0 (riff l X t) :=
  hl.riff hf.note t

lemma Singing.tune (hf : Singing s q l X) (hl : Scored l) (h : Padlock c q p g)
    (t : Bool) :
    TuneUp c p (felt g (Stability.riff l X t)) := by
  refine (Blend.sum (a := fun k => swipe (l.freq k) t ∘ (felt g (X k)))
    hl.card (fun k hk => ?_)).congr (.of_forall ?_)
  · have h₁ := h.tune (hl.freq k hk) (hf.note k hk).peak (fun i => (hf.slide k hk i).peak)
    exact melody_map (.of_forall (swipe_linear _ _))
      (fun _ hx _ => ⟨swipe_size (hl.freq k hk) hx _, trivial⟩) h₁
  · intro
    funext x
    simp only [felt, Stability.riff, Finset.sum_apply, Finset.smul_sum, Function.comp_apply,
      (swipe_linear _ _).map_smul]

omit [Pick] [FiniteDimensional ℝ E] in
lemma riff_map [UIdx] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : Score) (X : Hard E) (t : Bool) (x : V 4)
    {L : V 4 → E → F} (h : IsLinearMap ℝ (L x)) :
    riff l (fun k z => mapC (L z) (X k z)) t x = L x (riff l X t x) := by
  simp only [riff, Finset.sum_apply, Function.comp_apply, swipe_map h]
  exact (map_sum (h.mk' _) ..).symm

omit [Setup] [Pick] in
lemma kin_linear (m : Mtx) (p : V 4) : IsLinearMap ℝ (kin m p) := by
  poly_fam

def verseWave [UIdx] (v : Verse) (t : Bool) :=
  riff v.l v.a t

variable {v : Hy Verse}

lemma Sung.verse (hv : Sung s v) (t : Bool) :
    Shrill s 0 (verseWave v t) :=
  hv.potential.riff hv.score t

lemma Sung.drum (hv : Sung s v) :
    Shrill s 0 v.drum :=
  hv.coframe.riff hv.score false

lemma Sung.verse_kin (hv : Sung s v) (t : Bool) :
    Shrill s 1 (fun x => kin (frame x) (optic s x) (verseWave v t x)) :=
  (hv.score.riff hv.polar t).congr (.of_forall (funext fun x =>
    riff_map _ _ _ x (L := fun x => kin (frame x) (optic s x)) (kin_linear _ _)))

lemma Sung.drum_src (hv : Sung s v) :
    Shrill s 1 (fun x => wedgeK (optic s x) (v.drum x) +
      (refSol x).I.Ω • Sym.torsionSrc (frame x) (v.cymbal x)) := by
  refine (hv.score.riff (X := fun k x => mapC (wedgeK (optic s x)) (v.e k x) +
    (refSol x).I.Ω • mapC (Sym.torsionSrc (frame x)) (v.a k x)) hv.torsion false).congr (.of_forall ?_)
  intro
  funext x
  simp only [riff, swipe, Verse.drum, Verse.cymbal, buzz, Finset.sum_apply, Function.comp_apply,
    Prod.fst_add, Prod.smul_fst, mapC, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact congrArg₂ (· + ·) (map_sum ((linearRight Rules.bi.wedgeK (optic s x)).mk' _)
    (fun k => (v.e k x).1) _).symm (congrArg (_ • ·)
      (map_sum ((linearRight torsionSrc_bi (frame x)).mk' _) (fun k => (v.a k x).1) _).symm)

/-! ## Projections -/

def polaroid [Load] (s : Bool) (x : V 4) (a : Pot) :=
  a - clear s x (kin (frame x) (optic s x) a)

def bass [Load] (s : Bool) (x : V 4) (e : Legs) :=
  long4 (optic s x) (contract4 (axis s x) e)

def treble [Load] (s : Bool) (x : V 4) (a : Pot) :=
  -((refSol x).I.Ω • Sym.ctr₂ (axis s x) (Sym.torsionSrc (frame x) a))

def Resting [Load] (s : Bool) (x : V 4) (e : Legs) : Prop :=
  Sym.sweep (frame x) (optic s x) (legsMat e) = 0

omit [Setup] [Pick] in
@[toll_rule]
lemma ctr₂_bi {E : Type} [AddCommGroup E] [Module ℝ E] :
    IsBilinearMap ℝ (Sym.ctr₂ (E := E)) := by poly_fam

section
open scoped VRing
omit [Pick]
variable [Load] {x : V 4}

attribute [local toll_rule] bi_eval

lemma polaroid_linear (s : Bool) (x : V 4) :
    IsLinearMap ℝ (polaroid s x) := by
  constructor <;> intro <;> intro <;> unfold polaroid kin <;> tollring

lemma bass_linear (s : Bool) (x : V 4) :
    IsLinearMap ℝ (bass s x) := by
  constructor <;> intro <;> intro <;> unfold bass <;> tollring

lemma treble_linear (s : Bool) (x : V 4) :
    IsLinearMap ℝ (treble s x) := by
  constructor <;> intro <;> intro <;> unfold treble <;> tollring

lemma polaroid_polar (h : Illuminated s x) (a : Pot) :
    Polar s x (polaroid s x a) := by
  rw [polaroid,h.clear_kin, sub_sub_eq_add_sub, add_sub_right_comm, sub_sub_cancel]
  rw [Polar, (kin_linear _ _).map_add]
  exact (congrArg₂ (· + ·) (h.kin_long _) (h.kin_send _)).trans (zero_add _)

omit [Setup] [Load] in
lemma depths (p q : V 4) (e : Legs) :
    Sym.ctr₂ q (wedgeK p e) = dot4 p q • e - long4 p (contract4 q e) := by
  vring

lemma bass_error (h : Illuminated s x) (e : Legs) :
    Sym.ctr₂ (axis s x) (wedgeK (optic s x) e) = e - bass s x e := by
  rw [depths,h.axis_dot,one_smul,bass]

lemma bass_rest (h : Illuminated s x) (e : Legs) :
    Resting s x (bass s x e) := by
  have h₁ : speed s x (bass s x e) = 0 := h.speed_long _
  rw [h.speed_eq, Sym.speed, ← h.time_eq] at h₁
  exact (div_eq_zero_iff.mp h₁).resolve_right h.time_ne

lemma treble_rest [Sym.API] (h : Illuminated s x) {a : Pot} (ha : Polar s x a) :
    Resting s x (treble s x a) := by
  apply Sym.API.sweep_zero h.light ha (-(refSol x).I.Ω)
  change wedgeK _ (treble s x a) = _
  rw [treble,← neg_smul,Rules.bi.wedgeK.smul_right]
  exact congrArg (_ • ·) (Sym.API.wedge_torso ha h.axis_dot)

end

variable [Ready]

/-- Freezing at z. -/
structure Still (s : Bool) (c : Chamber) (z : Hy (V 4)) : Prop where
  point : Ev (z ∈ c.region)
  collar : Ev (z ∈ Lines.collar s)
  optic_spot : Spot slab 0.001 0 (optic s)
  focus : c.Flat (optic s)
  border : c.Flat Tube.frame
  ref : c.Flat refSol

omit [Pick] [Ready] in
lemma Chamber.Flat.discount {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : HF E} (h : c.Flat f) (hf : Ev (Fine f)) (hz : Ev (z ∈ c.region)) :
    Gain (Peak c.region) 0 (fun x => f x - f z) :=
  ⟨c.d,c.width.pos,h.peak hf hz⟩

namespace Still

omit [Ready] in
lemma here (h : Still s c z) : Ev (z ∈ slab) := Chamber.point h.point

omit [Ready] in
lemma in_collar (h : Still s c z) : Ev (z ∈ slab ∩ Lines.collar s) :=
  h.here.and h.collar

omit [Ready] in
lemma pitch (h : Still s c z) : Size 0 (optic s z) :=
  h.optic_spot.val h.here

lemma mtx (h : Still s c z) : Size 0 (Tube.frame z) := spot_frame.val h.here

lemma book (h : Still s c z) : Size 0 (refSol z) := spotRef.val h.here

omit [Ready] in
lemma pitch_change (h : Still s c z) :
    Gain (Peak c.region) 0 (fun x => optic s x - optic s z) :=
  h.focus.discount h.optic_spot.fine h.point

lemma frame_change (h : Still s c z) :
    Gain (Peak c.region) 0 (fun x => Tube.frame x - Tube.frame z) :=
  h.border.discount spot_frame.fine h.point

lemma ref_change (h : Still s c z) :
    Gain (Peak c.region) 0 (fun x => refSol x - refSol z) :=
  h.ref.discount spotRef.fine h.point

lemma verse_frozen (h : Still s c z) (hv : Sung s v) (t : Bool) :
    Gain (Peak c.region) 0 (fun x => kin (frame z) (optic s z) (verseWave v t x)) := by
  refine peak_change (f := fun x =>
    kin (frame x) (optic s x) (verseWave v t x) -
    kin (frame x - frame z) (optic s x) (verseWave v t x) -
    kin (frame z) (optic s x - optic s z) (verseWave v t x)) ?_ ?_
  · have ha := (hv.verse_kin t).peak.shrink c.inside
    unfold kin at *
    toll [ha,h.frame_change,h.pitch_change,peak_const c.region h.mtx,
      h.optic_spot.peak.shrink c.inside, (hv.verse t).peak.shrink c.inside]
  · exact .of_forall (funext fun _ => by unfold kin; tollring)

lemma source_frozen (h : Still s c z) (hv : Sung s v) :
    Gain (Peak c.region) 0 (fun x => wedgeK (optic s z) (v.drum x) +
      (refSol z).I.Ω • Sym.torsionSrc (frame z) (v.cymbal x)) := by
  refine peak_change (f := fun x =>
    (wedgeK (optic s x) (v.drum x) + (refSol x).I.Ω • Sym.torsionSrc (frame x) (v.cymbal x)) -
    wedgeK (optic s x - optic s z) (v.drum x) -
    (refSol x - refSol z).I.Ω • Sym.torsionSrc (frame x) (v.cymbal x) -
    (refSol z).I.Ω • Sym.torsionSrc (frame x - frame z) (v.cymbal x)) ?_ ?_
  · have ha : Peak c.region 0 v.cymbal := (hv.verse false).peak.shrink c.inside
    toll [hv.drum_src.peak.shrink c.inside,h.pitch_change,h.ref_change,h.frame_change,
      spot_frame.peak.shrink c.inside,peak_const c.region h.book,hv.drum.peak.shrink c.inside,ha]
  · exact .of_forall (funext fun _ => by tollring)

variable [SymAPI]

lemma light (h : Still s c z) : Ev (Illuminated s z) :=
  filter_all _ => (¡SymAPI.illuminates) s z ¡h.in_collar

lemma clear_size (h : Still s c z) : Size 0 (clear s z) :=
  (SymAPI.clear s).spot.val h.here

lemma axis_size (h : Still s c z) : Size 0 (axis s z) :=
  (SymAPI.axis s).spot.val h.here

end Still

omit [Ready] [Pick] in
lemma Padlock.error (hg : Padlock c q p g) {w : HF E} (hf : Ev (Fine w)) :
    Gain (Peak c.region) 0 (felt g w - w) :=
  ⟨1, zero_lt_one, filter_all _ => ((¡hg.spot.fine).bi biSMul ¡hf).sub ¡hf, fun hx =>
    Size.zero.congr (filter_all _ => by simp [felt,(¡hg.onKey) _ ¡hx])⟩

attribute [local toll_rule] bi_eval

namespace Still
variable [SymAPI]
/-- The potential wave, or trilled wave, has a melody of polarized tones. -/
lemma verse_melody (h : Still s c z) (hv : Sung s v) (t : Bool) :
    ∃ a : HF Pot,
      Melody c (optic s z) (fun x => Ev (Polar s z x)) a ∧
      Gain (Peak c.region) 0 (a - verseWave v t) := by
  obtain ⟨g,hg⟩ := padlock h.optic_spot h.focus h.point
  let u : HF Pot := verseWave v t
  have ht : TuneUp c (optic s z) (felt g u) :=
    hv.potential.tune hv.score hg t
  refine ⟨polaroid s z ∘ felt g u,
    melody_map (.of_forall (polaroid_linear _ _)) (fun x hx _ => ⟨?_, ?_⟩) ht, ?_⟩
  · unfold polaroid kin
    toll [h.pitch,h.mtx,h.clear_size,hx]
  · exact h.light.mono fun hl => polaroid_polar hl x
  · refine peak_change (f := fun x =>
      polaroid s z ((felt g u - u) x) - clear s z (kin (frame z) (optic s z) (u x))) ?_
      (.of_forall (funext fun _ => by
        simp only [u, Pi.sub_apply, Function.comp_apply, (polaroid_linear s z).map_sub]
        unfold polaroid
        abel))
    have he : Gain (Peak c.region) 0 (felt g u - u) := hg.error (hv.verse t).peak.fine
    have hh : Gain (Peak c.region) 0 (fun x => kin (frame z) (optic s z) (u x)) :=
      h.verse_frozen hv t
    unfold polaroid kin at *
    toll [peak_const c.region h.pitch,peak_const c.region h.mtx,
      peak_const c.region h.clear_size,he,hh]

lemma drum_melody [Sym.API] (h : Still s c z) (hv : Sung s v) :
    ∃ e : HF Legs,
      Melody c (optic s z) (fun x => Ev (Resting s z x)) e ∧
      Gain (Peak c.region) 0 (e - v.drum) := by
  obtain ⟨a,ha,he⟩ := h.verse_melody hv false
  change Gain (Peak c.region) 0 (a - v.cymbal) at he
  obtain ⟨g,hg⟩ := padlock h.optic_spot h.focus h.point
  have ht : TuneUp c (optic s z) (felt g v.drum) :=
    hv.coframe.tune hv.score hg false
  refine ⟨bass s z ∘ felt g v.drum + treble s z ∘ a, .add
    (melody_map (.of_forall (bass_linear _ _)) (fun x hx _ => ⟨?_, ?_⟩) ht)
    (melody_map (.of_forall (treble_linear _ _)) (fun x hx hp => ⟨?_, ?_⟩) ha), ?_⟩
  · unfold bass
    toll [h.pitch,h.axis_size,hx]
  · exact h.light.mono fun hl => bass_rest hl x
  · unfold treble
    toll [h.book,h.axis_size,h.mtx,hx]
  · exact filter_all _ => treble_rest ¡h.light ¡hp
  refine peak_change (f := fun x =>
    bass s z ((felt g v.drum - v.drum) x) + treble s z ((a - v.cymbal) x) -
    Sym.ctr₂ (axis s z) (wedgeK (optic s z) (v.drum x) +
      (refSol z).I.Ω • Sym.torsionSrc (frame z) (v.cymbal x))) ?_ ?_

  · unfold bass treble
    toll [peak_const c.region h.pitch,peak_const c.region h.axis_size,
      peak_const c.region h.mtx,peak_const c.region h.book,
      hg.error hv.drum.peak.fine, he, h.source_frozen hv]
  · filter_upwards [h.light] with _ hl
    funext x
    change _ = bass s z _ + treble s z _ - _
    simp only [Pi.sub_apply,(bass_linear s z).map_sub,(treble_linear s z).map_sub]
    rw [ctr₂_bi.add_right,bass_error hl,ctr₂_bi.smul_right]
    unfold treble
    abel

end Still

end ADS.Tube.Stability
end

/-! ## Testing in the chamber -/

section
namespace ADS.Tube.Stability

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open CEFE.Wave (kin)
open CEFE.FormCalc

def pipe (e : Legs) (A : Frm Pot) := d₂ (fun i => kinetic e (A i))

poly_compile [pipe]

@[toll_rule]
lemma pipe_bi : IsBilinearMap ℝ pipe := by poly_fam

lemma testGrad_eq (e : Legs) (A : Frm Pot) (a : Pot) : testGrad e A a = pair13 a (pipe e A) := rfl

variable [Setup] [Pick]

def front [UIdx] (b : Fld ℝ) := gate * b

def rear [UIdx] (b : Fld ℝ) := tempo * front b

/-- The setup for a trilinear test in chamber c. -/
structure Pit (s : Bool) (c : Chamber) (z : Hy (V 4)) (b : HF ℝ) : Prop
    extends Still s c z where
  scene : ∃ y : Hy (Frm (V 4)), Scene (frame z) (optic s z) y ∧
    ∀ i : Fin 4, 2 ≤ i → Stripe c (y i) b
  peak : Peak slab 0 b
  drape : Drape s (front b)

namespace Pit

variable [Ready] {s : Bool} {c : Chamber} {z : Hy (V 4)} {b : HF ℝ}

omit [Ready] in
lemma mask (h : Pit s c z b) : Mask c c.tilt (front b) :=
  h.drape.mask.final

lemma back (h : Pit s c z b) : Drape s (rear b) := by
  have ht : Spot slab 0.8 0 tempo := spot_tempo.rate (by unfold q₀; norm_num)
  exact
    { hush := filter_all _ => (¡h.drape.hush).bi biMul ¡ht.fine
      spot := by unfold rear; toll [ht,h.drape.spot]
      avoids := Pin_map biMul h.drape.avoids tempo
      active := Pin_map biMul h.drape.active tempo }

lemma lateMask (h : Pit s c z b) : Mask c c.tilt (rear b) :=
  h.back.mask.final

variable [SlabAPI] [EngineAPI] [TriAPI]
  {f g : HF Pot} {e : HF Legs}

lemma one_frozen (h : Pit s c z b) (he : SetPiece c e (frame z))
    (hf : Player c e f) (hg : Player c e g)
    {a : HF Pot} (ha : Melody c (optic s z) (fun x => Ev (Lines.Polar s z x)) a) :
    Gain Size 0 (mean (fun x => testOne (frame z) (refSol z).I (a x)
      (c.patch (front b) f x) (c.patch (rear b) g x))) := by
  obtain ⟨y,hy,hb⟩ := h.scene
  let L : Hy (Fld Pot → V 4) := fun a => mean (fun x =>
    testOne (frame z) (refSol z).I (a x) (c.patch (front b) f x) (c.patch (rear b) g x))
  refine ha.gain (L := L) (.of_forall ?_) ?_
  · intro
    unfold L testOne
    constructor <;> intro <;> intro <;> gather_into <;> intros <;>
      simp only [Pi.add_apply,Pi.smul_apply] <;> tollring

  rintro a ⟨k,t,u,v,hk,hu,hv,hp,hv'⟩
  have hI : Size 0 (refSol z).I := by toll [h.book]
  have m := h.lateMask.mul hu
  refine gain_congr (TriAPI.one hy hk hI hv hp (hf.tangent he gate_mask hb)
    (hg.acoustic he m) (hf.across hg he h.mask m h.pitch hk t)) ?_
  filter_upwards [hv'] with _ e
  unfold L
  rw [e]
  gather_into
  intros
  simp only [struck, testOne, JC, modulate, Chamber.patch, damp, front, Pi.mul_apply]
  tollring

lemma grad_frozen (h : Pit s c z b) (he : SetPiece c e (frame z))
    {f : HF (Frm Pot)} (hf : Ensemble c e f) (hg : Player c e g)
    {m : HF Legs} (hm : Melody c (optic s z) (fun x => Ev (Resting s z x)) m) :
    Gain Size 0 (mean (fun x => testGrad (m x)
      (c.patch (front b) f x) (c.patch (rear b) g x))) := by
  obtain ⟨y,hy,hb⟩ := h.scene
  let L : Hy (Fld Legs → V 4) := fun m => mean (fun x =>
    testGrad (m x) (c.patch (front b) f x) (c.patch (rear b) g x))
  refine hm.gain (L := L) (.of_forall ?_) ?_
  · intro
    unfold L
    constructor <;> intro <;> intro <;> gather_into <;> intros <;>
      simp only [testGrad_eq,Pi.add_apply,Pi.smul_apply] <;> tollring
  rintro m ⟨k,t,u,v,hk,hu,hv,hp,hv'⟩
  have gMask := h.lateMask.mul hu
  refine gain_congr (TriAPI.grad hy hk hv hp (hf.boxed.patch h.mask.peak).1.fine
    (fun i => (hf.players i).tangent he gate_mask hb) (hf.wedge h.mask)
    (hg.acoustic he gMask)
    (fun i => (hf.players i).across hg he h.mask gMask h.pitch hk t)) ?_
  filter_upwards [hv'] with _ e
  unfold L
  rw [e]
  gather_into
  intros
  simp only [testGrad_eq, struck, modulate, Chamber.patch, damp, Pi.mul_apply]
  tollring

omit [EngineAPI] in
lemma rings (h : Pit s c z b) (he : SetPiece c e (frame z))
    (hf : Player c e f)
    {a : HF Pot} (ha : Melody c (optic s z) (fun x => Ev (Lines.Polar s z x)) a) :
    Blend (Ringing (frame z) (optic s z) (c.patch (front b) f)) a := by
  refine ha.mono ?_
  rintro w ⟨k,t,u,v,hk,hu,hv,hp,hv'⟩
  refine Blend.atom ⟨k,t,u,v,hk,?_,hv,hp,hv'⟩
  have eq : ∀ [UIdx], (fun x => u x • c.patch (front b) f x) =
      c.patch (front b * u) f := by
    intro; funext x; simp only [Chamber.patch,damp,Pi.mul_apply]; tollring
  rw [show (fun [UIdx] x => u x • c.patch (front b) f x) = (fun [UIdx] => c.patch (front b * u) f) from funext fun _ => eq]
  exact hf.acoustic he (h.mask.mul hu)

end Pit

variable [Ready] [SymAPI] {s : Bool} {c : Chamber} {z : Hy (V 4)}

lemma Still.ne (h : Still s c z) : ¬ Gain Size 0 (optic s z) := by
  intro he
  have hh : Gain Size 0 (dot4 (optic s z) (Lines.axis s z)) := by toll [he,h.axis_size]
  have hn : w^(0:ℝ) ≲[loss] 1 := by simp; exact .refl _
  exact val_not_gain.mpr hn (gain_congr hh (h.light.mono fun hl => hl.axis_dot))

variable [SlabAPI] [EngineAPI] [TriAPI] {b : HF ℝ}
  {f g : HF Pot} {e : HF Legs} {v : Hy Verse}

lemma Pit.one (h : Pit s c z b) (he : SetPiece c e (frame z))
    (hf : Player c e f) (hg : Player c e g) (hv : Sung s v) :
    Gain Size 0 (mean (fun x => testOne (frame x) (refSol x).I (v.cymbal x)
      (c.patch (front b) f x) (c.patch (rear b) g x))) := by
  obtain ⟨a,ha,hδ⟩ := h.toStill.verse_melody hv false
  change Gain (Peak _) 0 (a - v.cymbal) at hδ
  let F : HF Pot := c.patch (front b) f
  let G : HF Pot := c.patch (rear b) g
  have wF : Held c.region 0 F := hf.plays h.mask
  have wG : Held c.region 0 G := hg.plays h.lateMask
  have er : Gain Net 0 (fun x =>
      testOne (frame z) (refSol z).I ((a-v.cymbal) x) (F x) (G x) -
      testOne (frame z) (refSol x-refSol z).I (v.cymbal x) (F x) (G x) -
      testOne (frame x-frame z) (refSol x).I (v.cymbal x) (F x) (G x)) := by
    have vc : Peak c.region 0 v.cymbal := (hv.verse false).peak.shrink c.inside
    unfold testOne JC
    toll [vc,hδ,wF,wG, peak_const c.region h.mtx,peak_const c.region h.book,
      h.ref_change,h.frame_change,spotRef.peak.shrink c.inside]
  refine gain_congr (gain_sub (h.one_frozen he hf hg ha) (reap er)) (.of_forall ?_)
  intro
  gather_into
  intros
  simp only [F,G,testOne, JC, Pi.sub_apply]
  tollring

lemma Pit.grad [Sym.API] (h : Pit s c z b) (he : SetPiece c e (frame z))
    {f : HF (Frm Pot)} (hf : Ensemble c e f) (hg : Player c e g)
    (hv : Sung s v) (i : Fin 4) :
    Gain Size 0 (mean (fun x => testGrad (optic s x i • v.drum x)
      (c.patch (front b) f x) (c.patch (rear b) g x))) := by
  obtain ⟨a,ha,hδ⟩ := h.toStill.drum_melody hv
  have ht := h.grad_frozen he hf hg ha
  have hp : Gain Size 0 (optic s z i • mean (fun x =>
      testGrad (a x) (c.patch (front b) f x) (c.patch (rear b) g x))) := by toll [ht,h.pitch]
  have er : Gain Net 0 (fun x =>
      testGrad (optic s z i • ((a - v.drum) x) -
        (optic s x - optic s z) i • v.drum x)
        (c.patch (front b) f x) (c.patch (rear b) g x)) := by
    simp only [testGrad_eq]
    toll [hδ, peak_const c.region h.pitch, h.pitch_change,hv.drum.peak.shrink c.inside,
      hf.boxed.patch h.mask.peak,hg.plays h.lateMask]
  refine gain_congr (gain_sub hp (reap er)) (.of_forall ?_)
  intro
  gather_into
  intros
  simp only [testGrad_eq, Pi.sub_apply]
  tollring

lemma Pit.two [LocAPI] (h : Pit s c z b)
    {u v : HF Split} {l : Hy (Bool → Verse)}
    (hu : Backdrop u) (hl : Played u l)
    (he : SetPiece c (Split.e ∘ u) (frame z))
    (hf : Player c (Split.e ∘ u) f)
    (hv : Boxed c 2 (Split.e ∘ v))
    (hj : JarLaw s c z v)
    (optics : ∀ s, Peak slab 0 (optic s)) :
    Gain Size 0 (mean (fun x =>
      testTwo (optic s x) ((l s).crash x) (c.jar (rear b) v x) (c.patch (front b) f x))) := by
  obtain ⟨a,ha,hδ⟩ := h.toStill.verse_melody (hl.sung s) true
  change Gain (Peak _) 0 (a - (l s).crash) at hδ
  obtain ⟨y,hs,-⟩ := h.scene
  have hd := hf.beat hu hl he h.peak h.drape optics h.pitch h.ne
    (h.focus.peak h.optic_spot.fine h.point) hδ
  have hJ := jar_held hv h.back
  have hF := hf.plays h.mask
  have vc := (hl.sung s).crash.peak.shrink c.inside
  have ht := TriAPI.two hs hJ.1.fine (hj _ h.back) hF.1.fine (cheaper vc hδ).fine
    (h.rings he hf ha) hd
  have er : Gain Net 0 (fun x =>
      testTwo (optic s z) ((a - (l s).crash) x) (c.jar (rear b) v x) (c.patch (front b) f x) -
      testTwo (optic s x - optic s z) ((l s).crash x) (c.jar (rear b) v x) (c.patch (front b) f x)) := by
    unfold testTwo kin
    toll [vc,hδ,hF,hJ,peak_const c.region h.pitch,h.pitch_change]
  refine gain_congr (gain_sub ht (reap er)) (.of_forall ?_)
  intro
  gather_into
  intros
  simp only [testTwo,kin,Pi.sub_apply]
  tollring

end ADS.Tube.Stability
end

/-!
# Assembly of the trilinear tests

* Verifying the geometry hypotheses for the chamber tests.
* Obtaining the chamber-tested gains at the global level;
  removing mask and time cutoff.
* Proving `TestsAPI`.
-/

section
namespace ADS.Tube.Stability

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open CEFE.FormCalc

variable [Setup]

open Lines

/-- Smooth extensions of the transverse coordinates. -/
def channel [Load] (s : Bool) := viaCollar s transverse

def line [Load] (s : Bool) (i : Fin 2) : Fld ℝ := fun x => channel s x i

omit [Setup] in
lemma across_per : RayPer transverse :=
  fun z k => by rw [transverse_add, transverse_deck, add_zero]

section
open SmoothBranching.Extensions

variable [UIdx] [Load] {s : Bool} {x z : V 4}

lemma channel_eq (l : Loaded) (h : OnRay s x z) (hz : z ∈ disc (0.9*r)) :
    channel s x = transverse z :=
  h.collar_eq l (le_of_lt hz) across_per

lemma channel_fine (l : Loaded) (s : Bool) : Fine (channel s) :=
  l.collar_fine s across_per (fun _ _ => transverseL.contDiff.contDiffAt)

omit [UIdx] in
lemma seat : collar s ⊆ tube s (0.9*r) :=
  tube_mono (by darith [Setup.r_pos])

lemma line_parts (l : Loaded) (hx : x ∈ collar s) (i : Fin 2) :
    parts (line s i) x = across s i.succ.succ x := by
  obtain ⟨z,hz,e⟩ := seat hx
  have h : OnRay s x z := ⟨disc_mono collar_inner.le hz,e⟩
  have he : line s i =ᶠ[𝓝 x] (fun y => liftRay s z y i.succ.succ) := by
    filter_upwards [h.lift_on l, (h.lift_cont l).eventually ((disc_open _).eventually_mem hz)]
      with y hy hy'
    exact congrFun (channel_eq l hy hy') i
  rw [h.across_eq l (le_of_lt hz), ← h.jac_lift l]
  funext j
  rw [jacmat_apply]
  exact he.pd_eq.trans (pd_apply ((h.lift_cd l).differentiableAt (by simp)) _)

end

variable [Pick] [Ready]

lemma channel_season (s : Bool) {x : Hy (V 4)} (hx : Ev (x ∈ slab)) :
    SeasonAt q₀ 19 (channel s) x :=
  collar_season s le_rfl (by decide) (.of_forall across_per)
    (fun z hz => transverse_season q₀_pos.le (ev_and.mp hz).2) hx

lemma line_season (s : Bool) (i : Fin 2) {x : Hy (V 4)} (hx : Ev (x ∈ slab)) :
    SeasonAt q₀ 19 (line s i) x :=
  (channel_season s hx).lin (ContinuousLinearMap.proj i)

lemma line_spot (s : Bool) (i : Fin 2) :
    Spot slab 0.001 0 (line s i) :=
  (season_to_spot (loaded.mono fun l => (channel_fine l s).lin (ContinuousLinearMap.proj i))
    (fun _ => line_season s i)).rate (by unfold q₀; norm_num)

lemma line_grad_spot (s : Bool) (i : Fin 2) :
    Spot slab 0.001 0 (parts (line s i)) :=
  (season_to_spot (filter_all _ => (¡(line_spot s i).fine).parts)
    (fun _ hx => (line_season s i hx).parts)).rate (by unfold q₀; norm_num)

open Partition (arc)

def iris [Load] (s : Bool) := viaRay s (rayCut (r * 0.6) (r * 0.8))

def narrowKey [UIdx] [Load] (s : Bool) (i : Fin 2) (x : V 4) :=
  key (w ^ (-0.7:ℝ) * line s i x)

def pane [UIdx] [Load] (s : Bool) : Fld ℝ :=
  fun x => iris s x * (narrowKey s 0 x * narrowKey s 1 x)

/-- Smooth band-pass localized to one family. -/
def radio [UIdx] [Load] (s : Bool) := Real.sin ∘ arc ∘ pane s

section
omit [Pick] [Ready]

lemma iris_lo : 0 ≤ r * 0.6 := by darith [Setup.r_pos]
lemma iris_sep : r * 0.6 < r * 0.8 := by darith [Setup.r_pos]
lemma iris_hi : r * 0.8 < r := by darith [Setup.r_pos]

omit [Setup] in
lemma arc_latch {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) : Latch (φ ∘ arc) := by
  refine ⟨h.comp (contDiff_const.mul Real.smoothTransition.contDiff), ?_, ?_⟩
  · intro x hx
    simp [arc,Real.smoothTransition.zero_of_nonpos (show x ≤ 0 by rarith [hx]),
      Real.smoothTransition.zero_of_nonpos (show (-2:ℝ) ≤ 0 by norm_num)]
  · intro x hx
    simp [Partition.right (show 1 ≤ x by rarith [hx]), Partition.right (show (1:ℝ) ≤ 2 by norm_num)]

end

lemma pane_spot (s : Bool) : Spot slab 0.8 0 (pane s) := by
  have hi : Spot slab 0.8 0 (iris s) :=
    (season_to_spot (filter_all _ => (¡loaded).rayCut_fine s iris_lo iris_sep iris_hi)
      (fun _ => via_rayCut_season s iris_lo iris_sep iris_hi)).rate (by unfold q₀; norm_num)
  have hk (i) : Spot slab 0.8 0 (narrowKey s i) :=
    (key_latch.mask (line_spot s i) (show (0:ℝ) ≤ 0.7 by norm_num)).rate (by norm_num)
  unfold pane
  toll [hi,hk 0,hk 1]

lemma pane_arc_spot {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (s : Bool) :
    Spot slab 0.8 0 (φ ∘ arc ∘ pane s) :=
  spot_safe (arc_latch h).cd (arc_latch h).safe (pane_spot s).fine
    (fun i => ((pane_spot s).pd i).mono (by norm_num))

lemma radio_spot (s : Bool) : Spot slab 0.8 0 (radio s) :=
  pane_arc_spot Real.contDiff_sin s

variable {s : Bool}

omit [Pick] [Ready] in
lemma radio_aim [UIdx] [Load] {x : V 4} (h : radio s x ≠ 0) :
    x ∈ collar s ∧ ∀ i, |line s i x| ≤ 2 * w^(0.7:ℝ) := by
  have hp : pane s x ≠ 0 := fun e => h (Partition.zero e.le)
  unfold pane at hp
  obtain ⟨hi,hk⟩ := mul_ne_zero_iff.mp hp
  refine ⟨by_contra fun hn => hi (via_rayCut_off iris_lo iris_sep hn), fun i => ?_⟩
  have hx : narrowKey s i x ≠ 0 := by
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hk
    fin_cases i <;> assumption
  have hh := (key_ne hx).le
  rw [abs_mul,abs_of_pos (wppos _), Real.rpow_neg wpos.le,
    inv_mul_le_iff₀ (wppos _), mul_comm] at hh
  exact hh

lemma radio_core (s : Bool) :
    Ev (∀ x ∈ tube s (w^(0.8:ℝ)), radio s x = 1) := by
  filter_upwards [loaded,
    wp_lt (show (0:ℝ)<0.8 by norm_num) (show 0 < r*0.6 by darith [Setup.r_pos])]
    with _ l hr x hx
  have hi : iris s x = 1 :=
    l.rayCut_inner iris_lo iris_sep iris_hi (subset_closure (tube_mono hr.le hx))
  obtain ⟨z,hz,he⟩ := hx
  have hz' := disc_mono (hr.trans (by darith [Setup.r_pos] : r*0.6 < 0.9*r)).le hz
  have ha : OnRay s x z := ⟨disc_mono collar_inner.le hz',he⟩
  have hk (i) : narrowKey s i x = 1 := by
    apply key_on
    rw [line,channel_eq l ha hz', abs_mul, abs_of_pos (wppos _),
      Real.rpow_neg wpos.le, inv_mul_le_iff₀ (wppos _), mul_one]
    exact (norm_le_pi_norm (transverse z) i).trans ((le_of_lt hz).trans (wple (by norm_num)))
  have hp : pane s x = 1 := by simp [pane,hi,hk]
  exact (congrArg Real.sin (Partition.right hp.ge)).trans Real.sin_pi_div_two

omit [Pick] [Ready] in
lemma separation_slack : Ev (2*w^(0.7:ℝ) + w^(0.8:ℝ) < w^(0.6:ℝ)) := by
  have h : Size 0.7 (3*w^(0.7:ℝ)) := by toll [Size.wp 0.7]
  filter_upwards [h.test (c := 0.65) (by norm_num)] with _ h
  have hw : w^(0.8:ℝ) ≤ w^(0.7:ℝ) := wple (by norm_num)
  have ht : w^(0.65:ℝ) < w^(0.6:ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt wpos Setup.lt (by norm_num)
  have hz := (Real.le_norm_self _).trans h
  rarith [hw,ht,hz]

lemma radio_filter (s : Bool) : Pinned (outskirts (!s) 0.8) (front (radio s)) := by
  filter_upwards [loaded, separation_slack,
    wp_lt (show (0:ℝ)<0.8 by norm_num) Setup.r_pos] with _ l hs hr x hx hn
  by_contra h
  obtain ⟨hg,hb⟩ := mul_ne_zero_iff.mp h
  obtain ⟨ha,hi⟩ := radio_aim hb
  obtain ⟨z,hz,e⟩ := seat ha
  have hy : OnRay s x z := ⟨disc_mono collar_inner.le hz,e⟩
  apply hn
  refine ⟨hx,?_⟩
  rintro ⟨z',hz',e'⟩
  have hy' : OnRay (!s) x z' := ⟨disc_mono hr.le hz',e'⟩
  have sep := l.separate s (!s) z ((hy.inSlab l).mp hx)
    ((gate_late hg).trans_eq (hy.time l)) hy.valid z' hy'.valid (hy.same l hy') (by cases s <;> decide)
  refine hs.not_ge (sep.trans (add_le_add ?_ (le_of_lt hz')))
  rw [← channel_eq l hy hz]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (wppos _).le)).mpr hi

lemma radio_drape (s : Bool) : Drape s (front (radio s)) := by
  refine ⟨?_,?_,radio_filter s,?_⟩
  · filter_upwards [hush_gate,(radio_spot s).fine] with _ hg hb
    rw [front,mul_comm]
    exact hg.bi biMul hb
  · unfold front
    toll [radio_spot s, spot_gate.rate (by norm_num : (0.02:ℝ) ≤ 0.8)]
  · filter_upwards [loaded] with _ l x hx hn
    by_contra h
    have ha := (radio_aim (mul_ne_zero_iff.mp h).2).1
    exact hn ⟨hx, le_trans (by norm_num)
      (l.sideTube hx (tube_mono iris_hi.le ha))⟩

/-! ## Constructing chamber setup -/

variable {c : Chamber} {z : Hy (V 4)}

lemma Still.radio_stripe (h : Still s c z) (i : Fin 2)
    (hf : c.Flat (parts (line s i))) :
    Stripe c (across s i.succ.succ z) (radio s) := by
  have he : Ev (parts (line s i) z = across s i.succ.succ z) :=
    filter_all _ => line_parts ¡loaded ¡h.collar i
  have hy : Transverse c (across s i.succ.succ z) (line s i) :=
    ⟨(across_spot ..).val h.here,line_spot ..,
      peak_congr (hf.peak (line_grad_spot s i).fine h.point) (he.mono fun e => by rw [e])⟩
  refine .of hy (radio_spot s) (pane_arc_spot Real.contDiff_cos s)
    (.of_forall (fun _ _ => Real.sin_sq_add_cos_sq _)) ?_
  filter_upwards [separation_slack] with _ hs x _ hb
  exact (radio_aim hb).2 i |>.trans
    ((le_add_of_nonneg_right (wppos _).le).trans (hs.le.trans (wple (by norm_num))))

section
variable [SymAPI]

lemma Still.scene (h : Still s c z) :
    Scene (frame z) (optic s z) (fun i => across s i z) := by
  refine
    { margin := SymAPI.within h.in_collar
      size := fun _ => (across_spot ..).val h.here
      one := .of_forall rfl
      transverse := ?_
      dual := ⟨fun i => along s i z, fun _ => (along_spot ..).val h.here,
        filter_all _ => (¡loaded).dual_frame (seat ¡h.collar)⟩ }
  intro i hi
  filter_upwards [loaded,h.collar,h.light] with _ l hc hl
  rw [Sym.dotQ,hl.vec_eq, Rules.bi.dot4.smul_right]
  have de (x y : V 4) : dot4 x y = x ⬝ᵥ y := by
    simp only [dot4,dot,sum3,dotProduct, Fin.sum_univ_four,add_assoc]
    rfl
  rw [de,beam,l.dual_frame (seat hc), ite_eq_right (by omega), smul_zero]

lemma radio_pit (s : Bool) :
    ∀ᶠ c in chambers, ∀ z : Hy (V 4), Ev (z ∈ c.region) → Ev (z ∈ collar s) →
      Pit s c z (radio s) := by
  have he : q₀ ≤ 0.001 := by unfold q₀; norm_num
  have hp := (optic_spot s).rate he
  filter_upwards [chamber_flat hp, chamber_flat (spotRef.rate he),
    chamber_flat (spot_frame.rate he),
    eventually_all.mpr fun i => chamber_flat (line_grad_spot s i)] with c hf hr hm hl z hz hc
  have h : Still s c z := ⟨hz,hc,hp,hf,hm,hr⟩
  refine ⟨h,⟨_,h.scene, fun i hi => ?_⟩,(radio_spot s).peak,radio_drape s⟩
  obtain ⟨j,rfl⟩ : ∃ j : Fin 2, i = j.succ.succ :=
    ⟨⟨i.val - 2, by omega⟩,Fin.ext (by simp; omega)⟩
  exact h.radio_stripe j (hl j)
end

/-! ## Presenting results outside the chamber -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f g : HF E}

def Present (f : HF E) := Gain Size 0 (parade f)

lemma present_net (h : Gain Net 0 f) : Present f :=
  reap (f := fun x => tempo x • f x) (by toll [h,spot_tempo.peak])

omit [Ready] in
lemma Present.congr (hf : Present f) (e : Ev (f = g)) : Present g :=
  gain_congr hf (e.mono fun h => congrArg parade.read h)

omit [Ready] in
lemma Present.add (hf : Present f) (hg : Present g) : Present (f+g) := by
  unfold Present at *
  have h : Gain Size 0 (parade f + parade g) := by toll [hf,hg]
  exact gain_congr h (.of_forall (parade.add ..).symm)

omit [Ready] in
lemma Present.neg (hf : Present f) : Present (-f) := by
  unfold Present at *
  have h : Gain Size 0 (-parade f) := by toll [hf]
  exact gain_congr h (.of_forall (parade.neg ..).symm)

def miss (a : Fld ℝ) (f : Fld E) := fun x => (1 - a x * a x) • f x

def capture [UIdx] (s : Bool) (f : Fld E) :=
  fun x => (front (radio s) x * rear (radio s) x) • f x

lemma present_sheet (s : Bool)
    (hc : ∀ᶠ c in chambers, ∀ z : Hy (V 4), Ev (z ∈ c.region) → Ev (z ∈ collar s) →
      Gain Size 0 (listen c.m (capture s f)))
    (hg : Gain Net 0 (miss gate f))
    (hr : Gain Net 0 (miss (radio s) f)) : Present f := by
  have h : Gain Size 0 (mean (capture s f)) := by
    refine chamber_gain ?_
    filter_upwards [hc] with c h
    rcases chamber_or c (capture s f) with e | ⟨z,hz,hf⟩
    · exact gain_congr (x := 0) ⟨1,zero_lt_one, Size.zero⟩ (e.mono fun e => e.symm)
    · refine h z hz ?_
      filter_upwards [hf] with _ hf
      refine (radio_aim ?_).1
      intro e
      apply hf
      simp [capture,front,e]
  have hf₀ : Present (fun x => ((gate x * radio s x)*(gate x * radio s x)) • f x) := by
    refine gain_congr h (.of_forall ?_)
    intro
    change _ = mean (fun x => tempo x • ((gate x * radio s x)*(gate x * radio s x)) • f x)
    gather_into
    intros
    simp only [capture,rear,front,Pi.mul_apply]
    tollring
  have hf₁ : Present (fun x => gate x • gate x • miss (radio s) f x) :=
    present_net (by toll [hr,spot_gate.peak])
  refine ((hf₀.add hf₁).add (present_net hg)).congr (.of_forall ?_)
  intro; funext
  simp only [miss,Pi.add_apply]
  tollring

lemma Shrill.miss (hf : Shrill s 0 f) :
    Gain (Peak slab) 0 (miss (radio s) f) := by
  have hcut : Peak slab 0 (fun x => 1 - radio s x * radio s x) := by
    toll [(radio_spot s).peak, peak_const slab (Size.const (1:ℝ))]
  have hm : Peak (outskirts s 0.8) 1 (Stability.miss (radio s) f) := by
    unfold Stability.miss
    toll [hcut.shrink (outskirts_sub s 0.8), hf.rapid 0.8 (by norm_num) 1]
  refine ⟨1,zero_lt_one,hm.fine,fun {x} hx => ?_⟩
  by_cases h : Ev (x ∈ tube s (w^(0.8:ℝ)))
  · exact Size.zero.congr (filter_all _ => by simp [Stability.miss,(¡(radio_core s)) _ ¡h])
  exact hm.val (hx.and (ev_not.mpr h))

omit [Ready] [Pick] [FiniteDimensional ℝ E] in
lemma net_replace (h : Gain Net 0 f) (e : Ev (f=g)) : Gain Net 0 g :=
  let ⟨_,ha,h⟩ := h
  ⟨_,ha,h.congr e⟩

end

variable {u v : HF Split} {l : Hy (Bool → Verse)}

section
variable [SlabAPI] [EngineAPI] [MaxAPI] [SymAPI] [TriAPI]

omit [SymAPI] [TriAPI] in
lemma Trial.miss_gate (t : Trial u v) (h : Backdrop u) :
    Gain Sea 0 (miss gate (Split.a ∘ v)) :=
  t.trim h

lemma Trial.sheetOne (t : Trial u v) (h : Backdrop u)
    {w : Hy Verse} (hw : Sung s w) :
    Present (fun x => testOne (frame x) (refSol x).I (w.cymbal x) (v x).a (v x).a) := by
  have hw' : Shrill s 0 w.cymbal := hw.verse false
  refine present_sheet s ?_ ?_ ?_
  · filter_upwards [radio_pit s,h.setting,t.player h] with c hp he hf z hz hc
    refine gain_congr ((hp z hz hc).one (he z hz) hf hf hw) (.of_forall ?_)
    intro
    rw [listen_eq]; gather_into; intros
    simp only [testOne,JC,capture,Chamber.patch,damp,pow_two,Function.comp_apply]
    tollring
  · refine net_replace (f := fun x => testOne (frame x) (refSol x).I
      (w.cymbal x) (miss gate (Split.a ∘ v) x) (v x).a) ?_ (.of_forall ?_)
    · unfold testOne JC
      toll [spot_frame.peak,spotRef.peak,hw'.peak,t.miss_gate h,t.pot]
    · intro; funext x
      simp only [miss,Function.comp_apply,testOne,JC]
      tollring
  · refine net_replace (f := fun x => testOne (frame x) (refSol x).I
      (miss (radio s) w.cymbal x) (v x).a (v x).a) ?_ (.of_forall ?_)
    · unfold testOne JC
      toll [spot_frame.peak, spotRef.peak,hw'.miss,t.pot]
    · intro; funext x
      unfold miss testOne
      tollring

variable {k : Hy (Fin 4 → Fld Split)}

omit [Ready] [SlabAPI] [EngineAPI] [MaxAPI] [SymAPI] [TriAPI] in
lemma Quartet.sea (hk : Quartet u k) : Sea 0 (kineticGroup k) :=
  Surf.pi fun i => (hk.trial i).pot

lemma Trial.sheetGrad [Sym.API] (t : Trial u v) (h : Backdrop u)
    (hk : Quartet u k) (i : Fin 4) {w : Hy Verse} (hw : Sung s w) :
    Present (fun x => testGrad (optic s x i • w.drum x) (kineticGroup k x) (v x).a) := by
  refine present_sheet s ?_ ?_ ?_
  · filter_upwards [radio_pit s,h.setting,hk.ensemble h,t.player h]
      with c hp he hk hv z hz hc
    refine gain_congr ((hp z hz hc).grad (he z hz) hk hv hw i) (.of_forall ?_)
    intro
    rw [listen_eq]; gather_into; intros
    simp only [testGrad_eq,capture,Chamber.patch,damp,pow_two,Function.comp_apply]
    tollring
  · refine net_replace (f := fun x => testGrad (optic s x i • w.drum x)
      (kineticGroup k x) (miss gate (Split.a ∘ v) x)) ?_ (.of_forall ?_)
    · simp only [testGrad_eq]
      toll [(optic_spot s).peak,hw.drum.peak,hk.sea,t.miss_gate h]
    · intro; funext x
      simp only [miss,Function.comp_apply,testGrad_eq]
      tollring
  · refine net_replace (f := fun x => testGrad (optic s x i • miss (radio s) w.drum x)
      (kineticGroup k x) (v x).a) ?_ (.of_forall ?_)
    · simp only [testGrad_eq]
      toll [(optic_spot s).peak,hw.drum.miss,hk.sea,t.pot]
    · intro; funext x
      simp only [miss,testGrad_eq]
      tollring

lemma Trial.sheetTwo [LocAPI] [NegativeAPI] (t : Trial u v) (h : Backdrop u)
    (ex : ExactTest u v) (hl : Played u l) (s : Bool) :
    Present (fun x => testTwo (optic s x) ((l s).crash x)
      (liftScale • (v x).e) (v x).a) := by
  have hyper := peak_const slab liftScale_size
  have ow := (optic_spot s).peak
  have hw := (hl.sung s).crash
  refine present_sheet s ?_ ?_ ?_
  · filter_upwards [radio_pit s,h.setting,t.player h,t.jar h ex s,boxed t.coframe]
      with c hp he hf hj hv z hz hc
    refine gain_congr ((hp z hz hc).two h hl (he z hz) hf hv (hj z hz hc)
      (fun s => (optic_spot s).peak)) (.of_forall ?_)
    intro
    rw [listen_eq]; gather_into; intros
    simp only [testTwo,Wave.kin,capture,Chamber.jar,Pi.smul_apply,
      Chamber.patch,damp,pow_two,Function.comp_apply]
    tollring
  · refine net_replace (f := fun x => testTwo (optic s x) ((l s).crash x)
      (liftScale • (v x).e) (miss gate (Split.a ∘ v) x)) ?_ (.of_forall ?_)
    · unfold testTwo Wave.kin
      toll [ow,hw.peak,t.coframe,hyper,t.miss_gate h]
    · intro; funext x
      simp only [miss,Function.comp_apply,testTwo]
      tollring
  · refine net_replace (f := fun x => testTwo (optic s x) (miss (radio s) (l s).crash x)
      (liftScale • (v x).e) (v x).a) ?_ (.of_forall ?_)
    · unfold testTwo Wave.kin
      toll [ow,hw.miss,t.coframe,hyper,t.pot]
    · intro; funext x
      unfold miss testTwo Wave.kin
      tollring

/-! ## The global tests -/

lemma Trial.showOne (t : Trial u v) (h : Backdrop u) :
    Present (fun x => testOne (frame x) (refSol x).I (u x).a (v x).a (v x).a) := by
  obtain ⟨l,hl⟩ := h.waves
  obtain ⟨f,hf,hp⟩ := hl.potential
  let r : HF Pot := Split.a ∘ u - ∑ s, (l s).cymbal
  have hr : Peak slab 1 r :=
    peak_congr (hp.peak.add (hf.peak.mono (by norm_num)))
      (.of_forall (by intro; unfold r; abel))
  have he : Present (fun x => testOne (frame x) (refSol x).I (r x) (v x).a (v x).a) := by
    apply present_net
    unfold testOne JC
    toll [hr,t.pot,spot_frame.peak,spotRef.peak]
  have hw (s) := t.sheetOne h (hl.sung s)
  refine ((he.add (hw false)).add (hw true)).congr (.of_forall ?_)
  intro; funext x
  unfold r
  rw [sum_pair _ false]
  simp only [Pi.sub_apply,Pi.add_apply,Bool.not_false,Function.comp_apply,testOne]
  tollring

lemma Trial.showGrad [Sym.API] (t : Trial u v) (h : Backdrop u)
    (hk : Quartet u k) (i : Fin 4) :
    Present (fun x =>
      testGrad (pd i (Split.e ∘ u) x - pd i (Split.e ∘ refSol) x) (kineticGroup k x) (v x).a) := by
  obtain ⟨l,hl⟩ := h.waves
  let r : HF Legs := pd i (Split.e ∘ u) - pd i (Split.e ∘ refSol) -
    ∑ s, fun x => optic s x i • (l s).drum x
  have hr : Gain (Peak slab) 0 r := hl.de i
  have he : Present (fun x => testGrad (r x) (kineticGroup k x) (v x).a) := by
    apply present_net
    simp only [testGrad_eq]
    toll [hr,hk.sea,t.pot]
  have hw (s) := t.sheetGrad h hk i (hl.sung s)
  refine ((he.add (hw false)).add (hw true)).congr (.of_forall ?_)
  intro; funext x
  unfold r
  rw [sum_pair _ false]
  simp only [Pi.sub_apply,Pi.add_apply,Bool.not_false,testGrad_eq]
  tollring

end

omit [Pick] [Ready] in
lemma peak_group {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [Nonempty ι] {f : HF (ι → E)} {a : ℝ}
    (h : ∀ i : ι, Gain (Peak slab) a (fun x => f x i)) :
    Gain (Peak slab) a f := by
  choose b hb h using h
  obtain ⟨i,-,hi⟩ := Finset.exists_min_image _ b Finset.univ_nonempty
  exact ⟨_,hb i,(eventually_all.mpr fun i => (h i).fine).mono fun _ hw => Fine.pi hw,
    fun hx => Size.pi fun j => ((h j).mono (hi j (Finset.mem_univ _))).val hx⟩

omit [Ready] in
lemma Played.curl (h : Played u l) :
    Gain (Peak slab) 0 (fun x =>
      barLen • edge₁ (Split.a ∘ u) x -
      wedgeK (optic false x) ((l false).crash x) -
      wedgeK (optic true x) ((l true).crash x)) := by
  let f : HF (Frm Pot) := fun x =>
    barLen • parts (Split.a ∘ u) x -
      long4 (optic false x) ((l false).crash x) -
      long4 (optic true x) ((l true).crash x)
  have hf : Gain (Peak slab) 0 f := by
    refine peak_group fun i => peak_change (h.da i) (.of_forall ?_)
    intro; rw [sum_pair _ false,Bool.not_false,← sub_sub]
    rfl
  refine peak_change (f := d₁ ∘ f) ?_ (.of_forall ?_)
  · toll [hf]
  · intro; funext x
    simp only [f,Function.comp_apply,edge₁, ← d₁_long]
    tollring

variable [SlabAPI] [EngineAPI] [MaxAPI] [SymAPI] [TriAPI] [LocAPI] [NegativeAPI]

lemma Trial.showTwo (t : Trial u v) (h : Backdrop u) (ex : ExactTest u v) :
    Present (fun x => pair22 (edge₁ (Split.a ∘ u) x) (v x).ell) := by
  obtain ⟨l,hl⟩ := h.waves
  have he : Present (fun x => pair13 (v x).a
      (hWedge (v x).e (liftScale •
        (barLen • edge₁ (Split.a ∘ u) x -
        wedgeK (optic false x) ((l false).crash x) -
        wedgeK (optic true x) ((l true).crash x))))) := by
    apply present_net
    toll [peak_const slab liftScale_size,hl.curl,t.coframe,t.pot]
  have hw (s) := t.sheetTwo h ex hl s
  refine ((he.add (hw false)).add (hw true)).neg.congr (.of_forall ?_)
  intro; funext x
  simp only [Pi.neg_apply,Pi.add_apply,Split.ell,EngineAPI.pair22_kinetic,testTwo,Wave.kin]
  rw [smul_sub,smul_sub,smul_smul,stretch_shrink,one_smul]
  have e (a) : colegs (legsMat a) = a := rfl
  simp only [e]
  tollring

omit [Setup] [Pick] [Ready]

/-- The positivity and trilinear testing theorem. -/
theorem makeTests [Sym.API] : TestsAPI where
  positive h t := t.positive h
  one h t := t.showOne h
  grad h t _ hk i := t.showGrad h hk i
  two h t ex := t.showTwo h ex

end ADS.Tube.Stability
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.Stability.makeTests

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
