module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary.Voices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilStrandMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Music
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Playing one ribbon

Reflecting proof. Assemble a single-wave and conjugate calculation.
This file puts together the solutions, the propagation through the
badge, and metric fields for output, including control of the quadratic sources
by the reservoir.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {a : Bobbin} {x : X}

open Screen.Pulse
variable [Cal.ZoomTheory] [GlyphTheory] [Channel.Theory]
open Capsule
variable [Capsule] [Hertz] [OK] [Capsule.Theory] [Pin]

open Drums (FrameTheory)
variable [FrameTheory]

variable [Drums.Theory]
variable [Silk.Ward]
variable {b : Peg} {p q : ℝ}

variable [Waves.GaugeTheory]

open Tint
open Cache (traceZ)

variable [WAction.Theory]

namespace Chime

variable (u : Chime)

open Reed
open Drums (Kit)

/-- Wick terms, pairing directions on the same leg. -/
def tally {A : Type} [AddCommGroup A] [SMul K A] [Prices A] (f : Instrument A) : Plant Peg A :=
  fun b x => ∑ σ, Reed.wick f (kitOf b) x (u.voice σ b)

def mixedSource : PaintF := fun b x =>
  z₂ Kit.wave (kitOf b) x (u.voice true b) (Tint.bar (u.voice false b))

def softSource : PaintF := fun b x => wash (u.tally Kit.wave b x)

def softField (v : Pairing) : Plant Peg Sheet := fun b x =>
  d₁ Kit.g (kitOf b) x (v.soft b) + u.tally Kit.g b x

end Chime

/-! ## Quadratic sources -/

section
open Reed Tint
open Drums (Kit paintRow)

theorem Spot.live (hx : Spot b x) : Live (kitOf b) x :=
  ⟨⟨hx.sound.toFitAt,hx.around,framed⟩,hx.sound⟩

namespace Gallop

theorem poly {n f} (h : Drums.Poly n f) : tape.Crop 0 (fun b => f (kitOf b)) :=
  satin (OK.poly_slow h)

/-- Reservoir fields cost zero. -/
theorem pool {f} (h : Reservoir f) : tape.Crop 0 (fun b => f (kitOf b)) := by
  induction h with
  | fixed hu _ => exact poly hu
  | velvet _ hu => exact velvet_tape (hu _ framed)
  | jet i => exact poly ((slotPoly i).choose_spec)
  | inverse _ i j _ => exact poly (.u i j)
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact (h.mul g).mono (zero_add _).symm.le
  | congr _ e _ h => exact h.congr fun hx => e _ _ hx.spot.live.port

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Total of grounded seeds. -/
theorem total {ι : Type} [Fintype ι] {f : ι → Plant Peg A}
    (h : ∀ i, Grounded p (f i)) : Grounded p (fun b x => ∑ i, f i b x) :=
  ⟨Crop.total (fun i => (h i).toCrop), fun hx ho => Finset.sum_eq_zero fun i _ => (h i).off hx ho⟩

theorem of_pi {ι : Type} [Finite ι] {f : Plant Peg (ι → A)}
    (h : ∀ i, Grounded p (fun b x => f b x i)) : Grounded p f :=
  ⟨.pi (fun i => (h i).toCrop), fun hx ho => funext fun i => (h i).off hx ho⟩

theorem of_rows {f : Plant Peg (Paint A)}
    (h : ∀ i, Grounded p (fun b x => paintRow i (f b x))) : Grounded p f :=
  of_pi fun i => of_pi fun j => of_pi fun k => h (i,j,k,())

theorem row {f : Plant Peg (Paint A)} (h : Grounded p f) (i) :
    Grounded p (fun b x => paintRow i (f b x)) :=
  ⟨((h.toCrop.node i.1).node i.2.1).node i.2.2.1,
    fun hx ho => by rw [h.off hx ho]; rfl⟩

theorem bar_seed {f : Plant Peg KC} (h : Grounded p f) : Grounded p (fun b x => bar (f b x)) :=
  h.linear flipPart fun z hz => show Price p (bar z) from (bar_conj z).symm ▸ hz.conj

theorem tap_seed {f : Plant Peg A} (h : Grounded p f) (e) :
    Grounded (p-J) (fun b => tap e (f b)) := by
  cases e with
  | none => exact h.mono (by zprice [Hertz.high])
  | some i =>
    refine ⟨(h.toCrop.dif (Stores.dir_price i)).mono (by rw [tape_rate]; zprice [Hertz.high]),
      fun hx ho => ?_⟩
    exact (difZ_congr (h.off_near hx ho) _).trans (difZ_const ..)

theorem d₁_seed {g} (hg : Reservoir g)
    {f : Plant Peg (Paint K)} (hf : Grounded p f) :
    Grounded (0+(p-J-J)) (fun b x => d₁ g (kitOf b) x (f b)) := by
  obtain ⟨r,h⟩ := gradient hg
  have s (i) : Grounded (p-J-J) (fun b => slot i (f b)) :=
    tap_seed (tap_seed (row hf _) _) _
  exact (total (fun i => (s i).smul (pool (h.pool i)))).congr
    fun hx => (h.d₁_eq hx.spot.live.port (hf.holAt hx)).symm

variable {φ : Plant Peg K} {m : PaintF}

theorem tap_peel (hφ : tape.Crop (-J) φ) {f : Plant Peg KC}
    (h : Grounded p (fun b x => demod (φ b x) (f b x))) (e) :
    Grounded (p-2*J) (fun b x => demod (φ b x) (tap e (f b) x)) :=
  match e with
  | none => h.mono (by zprice [Hertz.high])
  | some i => lower_note hφ (.const (Stores.dir_price i)) h

def amplify (φ : Plant Peg K) (m : PaintF) : PaintF :=
  fun b x => KC.wave (φ b x) • m b x

structure Peals (φ : Plant Peg K) (p : ℝ) (m : PaintF) : Prop where
  phase : tape.Crop (-J) φ
  grounded : Grounded p m
  skew (b : Peg) (x : X) : sko (m b x) = m b x

namespace Peals
variable (h : Peals φ p m)
include h

theorem chord (hx : Spot b x) : ChordAt (amplify φ m b) x where
  hol := (wave_hol (h.phase.holAt hx)).bilinear (h.grounded.holAt hx)
    ((LinearMap.lsmul KC Color).restrictScalars₁₂ K K)
  skew := .of_forall fun _ => by rw [amplify,sko_c,h.skew]

theorem row_peel (i) : Grounded p
    (fun b x => demod (φ b x) (paintRow i (amplify φ m b x))) :=
  (Gallop.row h.grounded i).congr fun _ => (inv_mul_cancel_left₀ (KC.wave_ne_zero _) _).symm

theorem slot_peel (i) : Grounded (p-4*J)
    (fun b x => demod (φ b x) (slot i (amplify φ m b) x)) :=
  (tap_peel h.phase (tap_peel h.phase (h.row_peel i.2.2) i.2.1) i.1).mono (by zprice [])

theorem linear_peel {f} (hf : Reservoir f) : Grounded (p-4*J)
    (fun b x => demod (φ b x) (z₁ f (kitOf b) x (amplify φ m b))) := by
  obtain ⟨r,d⟩ := gradient hf
  have t := total fun i => (h.slot_peel i).smul (pool (d.pool i))
  rw [zero_add] at t
  exact t.congr fun hx => (d.peel hx.spot.live.port (h.chord hx).hol _).symm
end Peals
end Gallop

namespace Chime.Valid
open Gallop
variable {u : Chime} (h : u.Valid)
include h

theorem chord (hx : Spot b x) (σ) : ChordAt (u.voice σ b) x :=
  ⟨h.holAt hx σ,.of_forall fun _ => h.sko_voice ..⟩

theorem peals (σ) : Peals (phrase σ) (-8*J) (u.jacket σ) :=
  ⟨phrase_crop σ,h.jacket σ,h.sko_jacket σ⟩

theorem quadratic_peel {f} (hf : Reservoir f) (σ k) : Grounded (-24*J)
    (fun b x => demod (phrase σ b x - phrase k b x)
      (z₂ f (kitOf b) x (u.voice σ b) (bar (u.voice k b)))) := by
  obtain ⟨r,d⟩ := gradient hf
  have t := total fun i => (bar_seed ((h.peals k).slot_peel i)).csmul
    ((h.peals σ).linear_peel (d.pool i)).toCrop
  exact (t.mono (by zprice [])).congr fun hx =>
    (d.peel₂ hx.spot.live.port (h.holAt hx σ) (h.holAt hx k) _ _).symm

theorem wick_seed {f} (hf : Reservoir f) (σ) : Grounded (-24*J)
    (fun b x => Reed.wick f (kitOf b) x (u.voice σ b)) := by
  refine (h.quadratic_peel hf σ σ).re.congr fun hx => ?_
  rw [sub_self,demod_zero]
  exact (Audible.wick_re (Audible.of_pool hf) hx.spot.live.port (h.holAt hx σ)).symm

theorem wick_tally {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : Instrument B} (hf : Audible f) (L : B →ₗ[K] K)
    (hs : Reservoir (Audible.project L f)) : Grounded (-24*J)
    (fun b x => L (u.tally f b x)) := by
  refine (total (h.wick_seed hs)).congr fun {b x} hx => ?_
  rw [tally,map_sum]
  exact Finset.sum_congr rfl fun σ _ => (hf.map_wick hx.spot.live.port L (h.holAt hx σ)).symm

def paintRead (i : Drums.PaintIx) : Paint K →ₗ[K] K :=
  ⟨⟨paintRow i,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def fabricRead (i j : Fin 4) : Sq 4 K →ₗ[K] K :=
  ⟨⟨fun m => m i j,fun _ _ => rfl⟩,fun _ _ => rfl⟩

omit h in
theorem wave_reeds (i) : Reservoir (Audible.project (paintRead i) Kit.wave) :=
  stores_poly (Drums.Theory.weights.wave i)

theorem mixed_seed : Grounded (-24*J)
    (Unary.Duet.stripped u.mixedSource) := by
  refine of_rows fun i => (h.quadratic_peel (wave_reeds i) true false).congr fun {b x} hx => ?_
  let a : Audible Kit.wave := Audible.wave
  rw [← a.project_z₂ hx.spot.live.port (paintRead i) (h.holAt hx true)
    (hol_bar (h.holAt hx false)) (paintRow i) (fun _ _ => rfl)]
  rfl

theorem soft_seed : Grounded (-24*J) u.softSource := by
  have g : Grounded (-24*J) (u.tally Kit.wave) :=
    of_rows fun i => h.wick_tally Audible.wave _ (wave_reeds i)
  refine ⟨g.toCrop.wash, fun hx e => ?_⟩
  rw [softSource,g.off hx e]
  apply Tint.ext <;> simp

theorem soft_skew (hx : Spot b x) : sko (u.softSource b x) = u.softSource b x := by
  change sko (wash (∑ σ, Reed.wick Kit.wave (kitOf b) x (u.voice σ b))) = _
  rw [wash,sko_pack,map_zero,map_sum, Finset.sum_congr rfl (fun σ _ =>
    hx.live.wick_skew (h.chord hx σ))]
  rfl

variable (v : Pairing) (hv : Grounded (-100*J) v.soft)
include hv

theorem field_seed : Grounded (-200*J) (u.softField v) := by
  refine of_pi fun i => of_pi fun j => ?_
  let L := fabricRead i j
  have hm : Reservoir (Audible.project L Kit.g) := Stores.fabric i j
  have t := h.wick_tally Audible.fabric L hm
  have d := d₁_seed hm hv
  refine ((d.mono (by zprice [Hertz.high])).add
    (t.mono (by zprice [Hertz.high]))).congr fun hx => ?_
  rw [← Audible.map_d₁ Audible.fabric hx.spot.live.port (hv.holAt hx) L]
  rfl

theorem field_symm (hx : Spot b x) : (u.softField v b x).IsSymm := by
  let L : Sheet →ₗ[K] Sheet := (Matrix.transposeLinearEquiv ..).toLinearMap
  have e : Audible.project L Kit.g = Kit.g :=
    funext fun s => funext fun y => s.d.fabric_symm s.A y
  let g : Audible Kit.g := Audible.fabric
  change L (d₁ Kit.g (kitOf b) x (v.soft b) +
    ∑ σ, Reed.wick Kit.g (kitOf b) x (u.voice σ b)) = _
  rw [map_add,g.map_d₁ hx.live.port (hv.holAt hx),map_sum,
    Finset.sum_congr rfl (fun σ _ => g.map_wick hx.live.port L (h.holAt hx σ)),e]
  rfl

omit hv

theorem heard_hol (σ) (hx : Spot b x) : HolAt (u.heard σ b) x :=
  Audible.z₁_hol Audible.fabric hx.live.port (h.holAt hx σ)

end Chime.Valid
end

/-! ## Assembly -/

namespace Chime
variable (u : Chime)

/-- All paint fields, with equations. -/
structure Duet (v : Pairing) : Prop where
  valid : u.Valid
  played : v.Played (-100*J) u.mixedSource u.softSource

def piece (v : Pairing) (b : Peg) (o : X) : Note where
  o := o
  r := s 860
  kit := kitOf b
  key := keyField b
  phase := fun σ => phrase σ b
  leg := fun σ => u.voice σ b
  mixed := v.mixedField b
  soft := v.soft b

theorem duet (hu : u.Valid) : ∃ v, u.Duet v := by
  have le : -100*J ≤ -24*J := by zprice [Hertz.high]
  obtain ⟨v,hv⟩ := Pairing.play (hu.mixed_seed.mono le) (hu.soft_seed.mono le)
    (fun hx => hx.live.z₂_skew (hu.chord hx true) (hu.chord hx false).bar) hu.soft_skew
  exact ⟨v,hu,hv⟩

namespace Duet

variable {u} {v : Pairing} (h : u.Duet v)
include h

theorem equations (hx : Spot b x) (o) : (u.piece v b o).Wave x where
  base := hx.calm.wave hx.yard
  leg σ := h.valid.silent σ hx
  mixed := h.played.mixed_eq hx
  soft := by
    have e := h.played.soft_eq hx
    rw [softSource,re_wash] at e
    exact e

theorem collapse (hx : Spot b x) (he : z x = 0) (o) : (u.piece v b o).Collapse x :=
  ⟨hx.key_hol,h.valid.collapse hx he,h.played.collapse hx he⟩

variable {o : X}

omit h in
theorem even {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : Plant Peg A} (hf : tape.Crop p f) (ho : Spot b o) :
    (u.piece v b o).Even (f b) where
  hol := hf.hol ho
  price := ⟨_,fun _ hy => hf.price (ho.width hy)⟩

open Reed Gallop

theorem cross : Peals intervalPhase (-100*J) v.cross :=
  ⟨interval_crop,h.played.cross,h.played.skew⟩

theorem slow (ho : Spot b o) {f} (hf : Reservoir f) :
    (u.piece v b o).Envelopes f where
  leg σ := even ((h.valid.peals σ).linear_peel hf).toCrop ho
  mixed := by
    let d := h.cross.linear_peel hf
    let q := h.valid.quadratic_peel hf true false
    apply even (f:=fun a x =>
      demod ((u.piece v a o).gap x) ((u.piece v a o).beat f x)) (p:=-100*J-4*J) _ ho
    refine (d.add (q.mono (by zprice [Hertz.high]))).toCrop.congr fun hx => ?_
    unfold demod
    rw [Note.beat,mul_add]
    rfl
  soft := even ((d₁_seed hf h.played.soft).add
    ((total (h.valid.wick_seed hf)).mono (by zprice [Hertz.high]))).toCrop ho

theorem ready (ho : Spot b o) (he : z o = 0) : (u.piece v b o).Ready where
  wall := he
  rate := show 0 ≤ (s 860 : ℝ) by zprice []
  live _ hy := (ho.width hy).live
  wallAt := ⟨_,fun _ hy => ho.calm.wall (ho.width hy).yard⟩
  tone _ hy := ho.calm.tone (ho.width hy).yard
  leg σ _ hy := h.valid.chord (ho.width hy) σ
  mixed _ hy := h.cross.chord (ho.width hy)
  soft _ hy := ⟨h.played.soft.holAt (ho.width hy),.of_forall fun _ => h.played.skew_soft ..⟩
  slow := h.slow ho
  gap := interval_crop.hol ho
  separated :=
    ⟨J, show (s 860 : ℝ) < J by zprice [Hertz.high], fun _ hy => (ho.width hy).interval_normal⟩
  equations _ hy := h.equations (ho.width hy) _
  collapse _ hy hz := h.collapse (ho.width hy) hz _

variable [WardTheory]

theorem propagated (hx : Spot b x) : (u.piece v b (draw x 0)).Einstein x :=
  WardTheory.propagate _ (h.ready (hx.drawn High.zero) (hx.draw_z High.zero)) _
    (mem_disc.mp (draw_disc hx.loc High.zero)).sub_symm

theorem spoken : u.Spoken := fun σ _ _ hx => (h.propagated hx).leg σ

end Duet
end Chime

/-- All fields to be used for a ribbon. -/
structure Score where
  single : Chime
  pair : Pairing
  legs : Bool → Plant Bobbin Quad
  lift : Plant Bobbin Sheet

namespace Score

variable (r : Score)

def ribbon : Ribbon where
  phase σ := unwind (tune σ)
  geom σ := unwind (r.legs σ)
  lift := unwind r.lift
  coat σ := unpin (r.single.jacket σ)
  cross := unpin r.pair.cross
  soft := unpin r.pair.soft

structure Valid : Prop where
  duet : r.single.Duet r.pair
  song (σ : Bool) : Song σ (-8*J-21*J) (r.legs σ)
  compatible (σ : Bool) : r.single.Compatible σ (r.legs σ)
  border : Border true (-200*J-6*(s 860:ℝ)) (r.single.softField r.pair) r.lift

variable [WardTheory]

theorem make : ∃ r : Score, r.Valid := by
  obtain ⟨u,hu⟩ := Chime.make
  obtain ⟨v,hv⟩ := u.duet hu
  choose m hm mc using hu.song hv.spoken
  obtain ⟨l,hl⟩ := border (hu.field_seed v hv.played.soft) (hu.field_symm v hv.played.soft) true
  exact ⟨⟨u,v,m,l⟩,hv,hm,mc,hl⟩

namespace Valid

variable {r} (h : r.Valid)
include h

theorem fit (hx : Spot b x) (σ) :
    r.ribbon.dgCapsule b.dial b.recp σ x = r.single.heard σ b x :=
  h.compatible σ hx 0

omit h in
private theorem two {g f i : X → Sheet} (hf : Cal.niceM f x) (e : f =ᶠ[nhdsZ x] i) :
    WAction.d2B omega g f f x = WAction.d2B omega g i i x :=
  ((WAction.d2B_slot1 _ _ _ f).congr hf e).trans ((WAction.d2B_slot2 _ _ _ i).congr hf e)

theorem softly (hx : Spot b x) : r.ribbon.einPatch b.dial b.recp x = 0 := by
  refine Eq.trans ?_ (h.duet.propagated hx).soft
  dsimp only [Ribbon.einPatch]
  symm
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  have ht := h.duet.valid.heard_hol σ hx
  exact congrArg₂ (· + ·)
    (two (nice_re ht) ((patch_near (D:=tape) hx).mono fun _ hy => congrArg re (h.fit hy σ).symm))
    (two (nice_im ht) ((patch_near (D:=tape) hx).mono fun _ hy => congrArg im (h.fit hy σ).symm))

theorem show_badge (hx : Spot b x) : r.ribbon.Show b.dial b.recp x := by
  let u := h.duet.equations hx x
  refine ⟨fun σ => h.duet.valid.sko_jacket σ _ _,h.duet.played.skew _ _,
    h.duet.played.skew_soft _ _,fun e => ?_, u.leg, u.mixed,u.soft,
    fun σ => (h.fit hx σ).symm,h.softly hx⟩
  have o := Out.of_gt (lt_trans (by norm_num) e)
  exact ⟨fun σ => (h.duet.valid.jacket σ).off hx o,
    h.duet.played.cross.off hx o,h.duet.played.soft.off hx o⟩

theorem kiss (hx : Spot b x) (he : z x = 0) : r.ribbon.Kiss b.dial b.recp J x :=
  let u := h.duet.collapse hx he x
  ⟨hx.phrase_wall he,u.leg,u.soft,h.border.lift hx⟩

omit h in
private theorem swing {u v : K} (e : High 0 (v-u)) (hu : 0.45 < |u|) :
    0.44 < |v| := by
  have he : |u-v| < 0.01 := (abs_of_pos (by norm_num : (0:K) < 0.01)) ▸
    e.sub_symm.abs_lt (by zprice [])
  have t := (abs_sub_abs_le_abs_sub u v).trans_lt he
  linarith only [t,hu]

theorem flight (hx : (leg σ).patch a x) :
    r.ribbon.Flight a.dial a.recp J σ a.angle x
      (Wire.change σ true a.dial a.angle x 0) where
  phase := by
    change Price _ (tune σ a x - _)
    rw [tune,lensU,Wire.u,freq,mul_assoc (_ * _) lam, mul_assoc lam, add_sub_cancel_left]
    exact (drift_crop.price hx).mono (by zprice [Hertz.high])
  null_error := (eikonal_crop.price hx).mono (by zprice [Hertz.high])
  symmetric := (h.song σ).symmetric hx
  off e := (h.song σ).support hx (swing hx.nick_shift e)
  slice := (h.song σ).slice hx
  ein := (h.song σ).ein hx

theorem good : r.ribbon.Good J 201 (fun σ ξ θ x => Wire.change σ true ξ θ x 0) where
  phase _ := stitch (tune_crop.mono (by zprice [Hertz.high]))
  geom σ := stitch ((h.song σ).crop.mono (by zprice [Hertz.high]))
  lift := stitch (h.border.crop.mono (by zprice [Hertz.high]))
  coat σ := ((h.duet.valid.jacket σ).toCrop.mono (by zprice [Hertz.high])).slow
  cross := (h.duet.played.cross.toCrop.mono (by zprice [Hertz.high])).slow
  soft := (h.duet.played.soft.toCrop.mono (by zprice [Hertz.high])).slow
  flight := fun {ξ} hv {R} hr {σ θ x} hx => h.flight (a:=⟨ξ,R,θ⟩) ⟨hv,hr,hx⟩
  hem := fun {ξ} hv {R} hr {θ x} hx =>
    let e : (leg true).patch ⟨ξ,R,θ⟩ x := ⟨hv,hr,hx⟩
    ⟨h.border.symm e,h.border.support e⟩
  show_badge := fun {ξ} hv {R} hr {_} hx => h.show_badge (b:=⟨ξ,R⟩) ⟨hv,hr,hx⟩
  kiss := fun {ξ} hv {R} hr {_} hx => h.kiss (b:=⟨ξ,R⟩) ⟨hv,hr,hx⟩

end Valid
end Score

omit [Batten] [Hertz]

theorem batten [StrandMore] : Batten where
  inv := Sew.of_strung StrandMore.stamp_inv
  radius := Sew.of_strung StrandMore.radius
  radius_inv := Sew.of_strung StrandMore.radius_inv
  factor := Sew.of_strung StrandMore.factor
  factor_inv := Sew.of_strung StrandMore.factor_inv

/-- At every sufficiently high frequency. -/
theorem sing [WardTheory] [StrandMore]
    (J₀ : ℝ) (hJ : (s 900 : ℝ) ≤ J₀) :
    ∃ w : Ribbon, w.Good J₀ 201 (fun σ ξ θ x => Wire.change σ true ξ θ x 0) := by
  let := batten
  let : Hertz := ⟨J₀,hJ,by zprice [OK.lam_price]⟩
  obtain ⟨r,hr⟩ := Score.make
  exact ⟨_,hr.good⟩

theorem ribbonTheory [WardTheory] [StrandMore] : RibbonTheory where
  music := ⟨201, by norm_num,
    (eventually_ge_atTop (s 900 : ℝ)).mono fun J hJ => sing J hJ⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Unary.ribbonTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary
