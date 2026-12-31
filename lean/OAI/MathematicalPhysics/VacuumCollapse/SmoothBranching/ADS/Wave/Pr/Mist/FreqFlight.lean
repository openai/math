module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist.FreqSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeIncline

/-!
# Packet Weyl fields

We study a single packet of free curvature data (`oscPacket`, `frameWave`).
Here we show how the deck is supplied by the two chiral profiles;
we record qualitative properties (vacuum, regularity, symmetries) and an
energy identity. These will provide the algebraic and regularity input for
the periodic gauge construction of `Seed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI] [FluxTheory]
  [TT.KTheory] [Diamond.ZoomAPI]
  [InstallTheory] [WallMotionTheory]
  [ZoomTheory] [KmanTheory] [Zoom]

structure Gust (U p : ℝ) (u : K) (x : Rad) : Prop where
  pos : 0 < p
  gap : 100*p ≤ U
  u_pos : 0 < u
  scale : ExactPrice U u
  rad : RadBand p x
  inv : rflip x = x

def width (U p : ℝ) : ℝ := U + 100*p

abbrev left (x : Rad) : WallOsc := fun v => x v 0

abbrev color (q u : K) (x : Rad) := kGraviton (oscPacket q u x)

abbrev lens (y : KV 4) := KESU.unstereo y

abbrev red (q u : K) (x : Rad) (y : KV 4) := color q u x (lens y)

abbrev blue (q u : K) (x : Rad) (y : KV 4) := TT.kFlip (color q u x) (lens y)

abbrev united (q u : K) (x : Rad) (y : KV 4) : panes :=
  (red q u x y, blue q u x y)

abbrev vane (q u : K) (x : Rad) := frameWave (oscPacket q u x)

variable {U p r : ℝ} {q u : K} {x : Rad}

theorem gust (g : PulseGood U p u x) : Gust U p u x where
  pos := g.pos
  gap := by linarith [g.gap,g.pos]
  u_pos := g.u_pos
  scale := g.scale
  rad := g.rad
  inv := g.inv

theorem graviton_rescale {x : WallOsc} (h : SoftZ x) (b : K) :
    kGraviton (b • x) = b • kGraviton x := by
  simpa only [cc, algebraMap_smul] using TT.KTheory.graviton_smul (cc b) h

namespace Gust
variable (g : Gust U p u x)
include g
theorem large : 0 < U := by linarith [g.pos,g.gap]
theorem wide : U < width U p := by unfold width; linarith [g.pos]

theorem soft : SoftZ x := g.rad.ess.1

theorem fan : Diamond.Fan p U u (left x) where
  pos := g.pos
  width := g.gap
  u_pos := g.u_pos
  u_price := g.scale
  band := g.rad.band.apply 0
  annular v hv := g.rad.annular v fun h => hv (congrFun h 0)

theorem inst_soft (q : K) : SoftZ (inst q u x) :=
  (install q g.u_pos).soft g.soft

theorem osc_soft (q : K) : SoftZ (oscPacket q u x) :=
  (g.inst_soft q).const_smul (K.sqrt u)

theorem free (q : K) : TT.KFree (color q u x) :=
  TT.KTheory.free_graviton (g.osc_soft q)

theorem antip (v) : x (Pack.antip v) 1 = left x v :=
  congrFun (congrFun g.inv v) 0

theorem scheme (q t : K) (s : KS3) :
    color q u x (t,s) =
      K.sqrt u • (Diamond.ray u (left x) (t-q) s + Diamond.ray u (left x) (t-q) (-s)) := by
  unfold color oscPacket
  rw [graviton_rescale (g.inst_soft q), Pi.smul_apply,
    Diamond.ZoomAPI.kGraviton_inst g.u_pos g.rad.ess, funext g.antip]

theorem even (q t : K) (s : KS3) : color q u x (t,-s) = color q u x (t,s) := by
  rw [g.scheme,g.scheme,show - -s = s from Subtype.ext (neg_neg s.val),add_comm]

end Gust

abbrev rev (y : KV 4) := Hyp.transform 0 (-1) y
abbrev eye (y : KV 4) : KS3 := (lens y).2
abbrev mask (y : KV 4) : M3 K := -(eye y)⁻¹.rotate
abbrev glaze (y : KV 4) := (mask y).map cc

theorem border_mask (y) : Collar.border (mask y) = Hyp.frameRot (-1) y := by
  rw [Hyp.frameRot_inv_k]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem Gust.swap (g : Gust U p u x) (q y) :
    blue q u x y = (glaze y)ᵀ * red q u x (rev y) * glaze y := by
  have h : color q u x (lens y).mirror = red q u x (rev y) := by
    unfold red rev lens
    rw [Hyp.kUnstereo_inversion]
    exact g.even q _ _
  exact congrArg (fun m => (glaze y)ᵀ * m * glaze y) h

/-! ## Regularity

In joint packet families a uniform width is used, through scales varying
with parameters. We have asked for regularity of `x` along arcs and for joint
lifts, in order to have flexibility. In particular we can use isolated
parameters if we are interested only in lifts.
-/

section

variable {X R : Type} [Reps X R] [KClose X] [Arcs X]

structure Crew (r p : ℝ) (S : Set X) (q u : X → K) (x : X → Rad) : Prop where
  r0 : 0 ≤ r
  p0 : 0 < p
  good : ∀ a ∈ S, ∃ U, width U p ≤ r ∧ ∀ b ∈ kBall r a, Gust U p (u b) (x b)
  qreg : RegularZ r q S
  ureg : RegularZ r u S
  qslow : ∀ a ∈ S, ∀ b ∈ kBall r a, High r (q b - q a)
  uslow : ∀ a ∈ S, ∀ b ∈ kBall r a, High r (u b - u a)
  xlifts : LiftPacket x (kThick r S)
  xhol : ∀ a ∈ S, Hol x (kBall r a)

variable {S : Set X} {q u : X → K} {x : X → Rad}

namespace Crew
variable (c : Crew r p S q u x)
include c

theorem gust {a} (ha : a ∈ kThick r S) :
    ∃ U, width U p ≤ r ∧ Gust U p (u a) (x a) := by
  obtain ⟨b,hb,h⟩ := ha
  obtain ⟨U,w,g⟩ := c.good b hb
  exact ⟨_,w,g _ h⟩

theorem limits (a) (ha : a ∈ kThick r S) :
    0 < u a ∧ Price (-r) (u a) ∧ Price (-r) (u a)⁻¹ := by
  obtain ⟨U,w,g⟩ := c.gust ha
  have hw := g.wide.le.trans w
  exact ⟨g.u_pos,g.scale.price.mono (by linarith [g.large]),
    g.scale.inv.price.mono (by linarith)⟩

theorem steady : Steady r u S where
  nonneg := c.r0
  scale a ha := by
    obtain ⟨U,w,g⟩ := c.gust (subset_kThick ha)
    exact ⟨_,g.large,g.wide.le.trans w,g.scale⟩
  reg := c.ureg
  close := c.uslow

theorem root : RegularZ r (fun a => K.sqrt (u a)) S where
  lifts := c.ureg.lifts.sqrt
  hol a ha := by
    obtain ⟨U,w,g⟩ := c.good a ha
    intro v hv m
    refine (c.ureg.hol a ha hv m).sqrt (g _ (m zero_mem_delta)).scale.low ?_
    intro t ht
    exact ((g _ (m ht)).scale.price.sub (g _ (m zero_mem_delta)).scale.price)

private theorem ray :
    RegularZ r (fun y : X × KESU =>
      Diamond.ray (u y.1) (left (x y.1)) (y.2.1 - q y.1) y.2.2) (S ×ˢ Set.univ) := by
  constructor
  · rw [kThick_prod]
    refine Diamond.ZoomAPI.lifts_ray c.p0.le (fun i hi => c.limits _ hi.1)
      ?_ (c.ureg.lifts.comp LiftsOn.id.fst (fun _ h => h.1)) ?_
      (LiftsOn.id.snd.fst.sub (c.qreg.lifts.comp LiftsOn.id.fst (fun _ h => h.1)))
      LiftsOn.id.snd.snd
    · intro i hi
      obtain ⟨_,_,g⟩ := c.gust hi.1
      exact g.fan.band
    · exact (c.xlifts.apply 0).comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ h => h.1.1)
  · rintro ⟨a,y⟩ ⟨ha,-⟩ v hv m
    rw [kBall_prod,kBall_prod] at m
    obtain ⟨U,w,g⟩ := c.good a ha
    have w' : U+20*p ≤ r := by unfold width at w; linarith [c.p0]
    have m₁ : Set.MapsTo (fun t => (v t).1) delta (kBall r a) := fun _ h => (m h).1
    have k := zero_mem_delta
    have d {X Y Z : K} (h : High r (X-Y)) (g : High r (Z-Y)) : High r (X-Z) := by
      simpa using h.sub g
    have path : Diamond.FanPath p U (fun t => u (v t).1) (fun t => left (x (v t).1)) :=
      { fan := fun _ h => (g _ (m₁ h)).fan
        du := fun t h =>
          (d (c.uslow a ha _ (m₁ h)) (c.uslow a ha _ (m₁ k))).mono (by linarith [c.p0])
        arc_u := c.ureg.hol a ha hv.fst m₁
        arc_x := fun z => ((c.xhol a ha hv.fst m₁).apply z).apply 0 }
    refine Diamond.ZoomAPI.arc path (hv.snd.fst.sub (c.qreg.hol a ha hv.fst m₁))
      hv.snd.snd ?_ ?_
    · intro t ht
      rw [sub_sub_sub_comm]
      exact ((d (m ht).2.1 (m k).2.1).sub
        (d (c.qslow a ha _ (m₁ ht)) (c.qslow a ha _ (m₁ k)))).mono w'
    · intro t ht
      have H := kBall_anti w' (kBall_trans (m ht).2.2 (kBall_symm (m k).2.2))
      exact H

theorem color_reg : RegularZ r (fun y : X × KESU =>
    color (q y.1) (u y.1) (x y.1) y.2) (S ×ˢ Set.univ) := by
  have i : TightZ (fun y : X × KESU => y) (S ×ˢ Set.univ) := .id
  have f := i.fst.pair (i.snd.fst.pair ((tightZ_ksph_neg _).comp_univ i.snd.snd))
  have a := c.ray.add (c.ray.pre f c.r0 (fun _ h => ⟨h.1,trivial⟩))
  refine ((c.root.pre i.fst c.r0 (fun _ h => h.1)).smul a).congr ?_
  rw [kThick_prod]
  intro y hy
  obtain ⟨_,_,g⟩ := c.gust hy.1
  exact (g.scheme _ y.2.1 y.2.2).symm

end Crew

theorem lens_tight : TightZ lens deck := by
  constructor
  · rw [show kThick 0 deck = deck from kThick_idem]
    exact tightZ_kesu_unstereo.lifts
  · rw [show kThick 0 deck = deck from kThick_idem]
    exact tightZ_kesu_unstereo.hol
  · rw [show kThick 0 deck = deck from kThick_idem]
    exact fun _ h => tightZ_kesu_unstereo.mapsTo_thick h

namespace Crew

theorem profiles (c : Crew r p S q u x) :
    Family r S (fun a => united (q a) (u a) (x a)) := by
  have i : TightZ (fun y : X × KV 4 => y) (S ×ˢ deck) := .id
  have f := lens_tight.comp i.snd (fun _ h => h.2)
  have a := c.color_reg.pre (i.fst.pair f) c.r0 (fun _ h => ⟨h.1,trivial⟩)
  have f₂ := f.fst.pair (tightZ_ks3_mirror.comp_univ f.snd)
  have b := c.color_reg.pre (i.fst.pair f₂) c.r0 (fun _ h => ⟨h.1,trivial⟩)
  have P := tightZ_ks3_rotate.comp_univ (tightZ_ks3_inv.comp_univ f.snd)
  have O := r_zmat (P.regularZ c.r0).neg
  exact a.pair (r_mm (r_mm (r_trans O) b) O)

theorem wave (c : Crew r p S q u x) :
    Family r S (fun a => vane (q a) (u a) (x a)) :=
  r_twin c.profiles.fst c.profiles.snd

theorem packet [Collar.Theory] (c : Crew r p S q u x) :
    Family r S (fun a => wavePacket (q a) (u a) (x a)) :=
  draft_family c.r0 c.steady c.wave

end Crew
end

namespace Gust

theorem crew (g : Gust U p u x) (q : K) (w : width U p ≤ r) :
    Crew r p (Set.univ : Set K) (fun _ => q) (fun _ => u) (fun _ => x) where
  r0 := (g.large.trans g.wide).le.trans w
  p0 := g.pos
  good _ _ := ⟨_,w, fun _ _ => g⟩
  qreg := .const q
  ureg := .const u
  qslow _ _ _ _ := by rw [sub_self]; exact .zero
  uslow _ _ _ _ := by rw [sub_self]; exact .zero
  xlifts := LiftsOn.comp (p := x) g.soft.lifts LiftsOn.id.snd (fun _ _ => trivial)
  xhol _ _ := .const x

theorem regular (g : Gust U p u x) (q : K) :
    RegularZ (width U p) (united q u x) deck :=
  (g.crew q le_rfl).profiles.slice (Set.mem_univ 0)

theorem wave_reg (g : Gust U p u x) (q : K) (w : width U p ≤ r) :
    RegularZ r (vane q u x) deck :=
  (g.crew q w).wave.slice (Set.mem_univ 0)

end Gust

/-! ## Frame equations -/

variable [DiracTheory]

theorem rim_ortho {O : M3 K} (h : Oᵀ * O = 1) :
    (O.map cc)ᵀ * O.map cc = 1 := by
  simpa [Matrix.transpose_map] using congrArg cc.mapMatrix h

theorem mask_good (y) : (mask y)ᵀ * mask y = 1 ∧ (mask y).det = -1 := by
  unfold mask
  rw [Matrix.transpose_neg, neg_mul_neg, KS3.rotate_transpose_mul, Matrix.det_neg, KS3.rotate_det]
  norm_num

namespace Gust
variable (g : Gust U p u x)
include g

theorem red_stf (q y) : Stf (red q u x y) := (g.free q).stf _

theorem blue_stf (q y) : Stf (blue q u x y) :=
  g.swap q y ▸ pullC_stf (rim_ortho (mask_good y).1) (g.red_stf q _)

theorem curvature (q y) : IsW (vane q u x y) :=
  isW_both (g.red_stf q y) (g.blue_stf q y) _

end Gust

theorem red_eq (q u x y) : WCart.chiral KC.I (vane q u x y) = red q u x y :=
  chiral_both KC.I_sq _ _

theorem blue_eq (q u x y) : WCart.chiral (-KC.I) (vane q u x y) = blue q u x y :=
  neg_chiral_both KC.I_sq _ _

abbrev column (y : KV 4) (i : Fin 4) := (Hyp.frame y).col i

theorem fdM_eq {f : KV 4 → M3 KC} {y} (h : HolAt f y) (i) :
    fdM f y i = difZ f y (column y i) := by
  rw [difZ_eq_sum_D (nice_zoom.mpr h)]
  apply Matrix.ext
  intro a b
  rw [Matrix.sum_apply]
  unfold fdM fd
  rw [Matrix.of_apply]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine congrArg (fun v : KC => Hyp.frame y j i • v) ?_
  exact (((h.hasDifZ _).rowM a).apply b).difZ

theorem disk_dirac {f : KESU → M3 KC} {y} {b : KC}
    (h : HolAt (f ∘ lens) y) (d : TT.kD b f (lens y) = 0) :
    dirac b (f (lens y)) (fdM (f ∘ lens) y) = 0 := by
  have e : TT.kJet f (lens y) = fdM (f ∘ lens) y := by
    funext i
    rw [fdM_eq h]
    exact Hyp.kEderiv_unstereo h i
  rwa [← e]

namespace Gust

theorem red_dirac (g : Gust U p u x) (q : K) {y} (hy : y ∈ kTube) :
    dirac KC.I (red q u x y) (fdM (red q u x) y) = 0 :=
  disk_dirac (f := color q u x)
    ⟨_,(g.regular q).fst.hol y (subset_kThick hy)⟩
    ((TT.KTheory.half (g.free q)).plus _ (KESU.mapsTo_unstereo hy))

theorem blue_dirac (g : Gust U p u x) (q : K) {y} (hy : y ∈ kTube) :
    dirac (-KC.I) (blue q u x y) (fdM (blue q u x) y) = 0 :=
  disk_dirac (f := TT.kFlip (color q u x))
    ⟨_,(g.regular q).snd.hol y (subset_kThick hy)⟩
    ((TT.KTheory.half (g.free q)).minus _ (KESU.mapsTo_unstereo hy))

theorem plus (g : Gust U p u x) (q : K) (y) (hy : y ∈ kTube) :
    ChiralEq KC.I 0 (vane q u x) y := by
  simp only [ChiralEq, red_eq, source_zero]
  exact g.red_dirac q hy

theorem minus (g : Gust U p u x) (q : K) (y) (hy : y ∈ kTube) :
    ChiralEq (-KC.I) 0 (vane q u x) y := by
  simp only [ChiralEq, blue_eq, source_zero]
  exact g.blue_dirac q hy

end Gust

theorem Gust.mirror (g : Gust U p u x) (q : K) (y) (hz : z y = 0) :
    Reflects (cc ∘ tail y) (vane q u x y) := by
  have v : (lens y).2.val = packQ (tail y) 0 := by
    rw [lens,Hyp.val_kUnstereo,hz,Hyp.spatial, sub_eq_zero.mp hz, one_smul]
  have h : tail y ⬝ᵥ tail y = 1 := by
    have e := (lens y).2.property
    rwa [v, dot_packQ, zero_mul, add_zero] at e
  have k : (cc ∘ tail y) ⬝ᵥ (cc ∘ tail y) = 1 := by
    simpa only [Function.comp_apply,dotProduct,map_sum,map_mul,map_one] using congrArg cc h
  rw [reflects_iff KC.I_sq k (g.curvature q y), red_eq, blue_eq]
  have eyeEq : (lens y).2 = KS3.equator ⟨_,h⟩ := Subtype.ext v
  have m : (lens y).mirror = lens y := by
    refine Prod.ext rfl ?_
    change (lens y).2.mirror = _
    rw [eyeEq,KS3.mirror_equator]
  have O : TT.kFlipO (lens y).2 = refM (cc ∘ tail y) := by
    rw [eyeEq]
    exact TT.KTheory.flipO_equator _
  have e := congrFun (TT.KTheory.flip_flip (color q u x)).symm (lens y)
  change red q u x y = pullC (TT.kFlipO (lens y).2)
    (TT.kFlip (color q u x) (lens y).mirror) at e
  rw [O,m] at e
  exact e

/-! ## Time translations and linearity -/

theorem osc_zero (q u : K) : oscPacket q u 0 = 0 := by
  unfold oscPacket
  rcases le_or_gt u 0 with h|h
  · rw [K.sqrt_nonpos h,zero_smul]
  · rw [(install q h).lin.zero,smul_zero]

theorem osc_add {x y : Rad} (q : K) (h : 0 < u) (hx : SoftZ x) (hy : SoftZ y) :
    oscPacket q u (x+y) = oscPacket q u x + oscPacket q u y := by
  rw [oscPacket,(install q h).lin.add hx hy,smul_add]
  rfl

theorem osc_smul (q : K) (h : 0 < u) (hx : SoftZ x) (b : KC) :
    oscPacket q u (b • x) = b • oscPacket q u x := by
  rw [oscPacket,(install q h).lin.smul hx,smul_comm]
  rfl

def coating (P : M3 KC) : panes →ₗ[KC] panes where
  toFun z := (z.1, Pᵀ * z.2 * P)
  map_add' a b := by simp [mul_add,add_mul]
  map_smul' b a := by simp

def reader (y : KV 4) : (KESU → M3 KC) →ₗ[KC] R4 KC where
  toFun C := twinLin (coating (glaze y) (C (lens y), C (lens y).mirror))
  map_add' a b := by rw [← map_add, ← map_add]; rfl
  map_smul' b a := by rw [RingHom.id_apply, ← map_smul, ← map_smul]; rfl

theorem vane_eq (q u x y) : vane q u x y = reader y (color q u x) := rfl

theorem vane_zero (q u) : vane q u 0 = 0 := by
  funext y
  rw [vane_eq,color,osc_zero,TT.KTheory.graviton_zero,map_zero]
  rfl

theorem Gust.vane_add {y : Rad} (g : Gust U p u x) (h : Gust U p u y) (q) :
    vane q u (x+y) = vane q u x + vane q u y := by
  funext z
  rw [vane_eq,color,osc_add _ g.u_pos g.soft h.soft,
      TT.KTheory.graviton_add (g.osc_soft q) (h.osc_soft q), map_add]
  rfl

theorem Gust.vane_smul (g : Gust U p u x) (q) (b : KC) :
    vane q u (b • x) = b • vane q u x := by
  funext z
  rw [vane_eq,color,osc_smul _ g.u_pos g.soft,TT.KTheory.graviton_smul _ (g.osc_soft q),map_smul]
  rfl

theorem lens_slide (y t) : lens (y + slide t) = KESU.shift t (lens y) := by
  have z : space (y + slide t) = space y := by
    funext i
    change y i.succ + put t 0 i.succ = y i.succ
    simp [put]
  refine Prod.ext rfl ?_
  exact congrArg (KSph.unstereo true) z

theorem united_slide (q u x y t) :
    united q u x (y + slide t) = coating (glaze y)
      (color q u x (KESU.shift t (lens y)), color q u x (KESU.shift t (lens y).mirror)) := by
  unfold united red blue
  rw [lens_slide]
  rfl

theorem vane_slide (q u x y t) :
    vane q u x (y + slide t) = reader y (color q u x ∘ KESU.shift t) :=
  congrArg twinLin (united_slide q u x y t)

namespace Gust

theorem periodic (g : Gust U p u x) (q y) (j : K) (hj : IntK j) :
    vane q u x (y + slide (τ*j)) = vane q u x y := by
  rw [vane_slide, vane_eq]
  exact congrArg (reader y) (funext (TT.KTheory.periodic (g.free q) j hj))

theorem pi (g : Gust U p u x) (q y) :
    vane q u x (y + slide K.pi) = -vane q u x y := by
  rw [vane_slide, vane_eq, ← map_neg]
  refine congrArg (reader y) (funext (fun v => ?_))
  exact (g.even q (v.1+K.pi) v.2).symm.trans (TT.KTheory.projective (g.free q) v)

theorem shift (g : Gust U p u x) (q y) :
    vane q u x (y + slide q) = vane 0 u x y := by
  rw [vane_slide, vane_eq]
  refine congrArg (reader y) (funext ?_)
  rintro ⟨t,s⟩
  change color q u x (t+q,s) = _
  rw [g.scheme,g.scheme,add_sub_cancel_right,sub_zero]

theorem sail (g : Gust U p u x) (q) (w : width U p ≤ r) :
    Sail r (vane q u x) where
  nonneg := (g.large.trans g.wide).le.trans w
  reg := g.wave_reg q w
  periodic y := by simpa using g.periodic q y 1 .one
  alg := g.curvature q
  mirror := g.mirror q
  pos := g.plus q
  neg := g.minus q

end Gust

/-! ## Energy law -/

variable [Collar.Theory]

theorem time_deriv {C : KESU → M3 KC} {v} (h : Hol C (kBall r v)) :
    HasDifZ (fun t => C (KESU.shift t v)) 0 1 (kEderiv 0 C v) := by
  intro P
  obtain ⟨V,hV⟩ := h.has_kEderiv 0 P
  refine ⟨V,fun t ht nt => ?_⟩
  have k := hV t ht nt
  rw [show kEframe 0 v = (1,0) from rfl] at k
  simpa [KESU.shift, KSph.toSph_val_self] using k

namespace Gust

theorem osc_energy (g : Gust U p u x) (q) :
    oscPacket q u (rEnergy u x) = u • wEnergy (oscPacket q u x) := by
  rw [oscPacket,(install q g.u_pos).inst_rEnergy g.soft, smul_comm,
      oscPacket,osc_laws.energy.lin.smulK (g.inst_soft q)]

theorem color_energy (g : Gust U p u x) (q) :
    kEderiv 0 (color q u x) = (volt u)⁻¹ • color q u (rEnergy u x) := by
  unfold color
  rw [g.osc_energy,
      graviton_rescale (osc_laws.energy.soft (g.osc_soft q)),
      TT.KTheory.graviton_energy (g.osc_soft q),
      smul_comm u KC.I, ← algebraMap_smul KC u, smul_smul KC.I,
      inv_smul_smul₀ (volt_ne g.u_pos.ne')]

theorem color_time (g : Gust U p u x) (q v) :
    HasDifZ (fun t => color q u x (KESU.shift t v)) 0 1
      ((volt u)⁻¹ • color q u (rEnergy u x) v) := by
  obtain ⟨_,h⟩ := (g.free q).smooth
  have k := time_deriv (h.hol v trivial)
  rwa [g.color_energy] at k

theorem speed (g : Gust U p u x) (q y) :
    HasDifZ (fun t => united q u x (y + slide t)) 0 1
      ((volt u)⁻¹ • united q u (rEnergy u x) y) := by
  rw [funext (united_slide q u x y)]
  let v := lens y
  let L := coating (glaze y)
  change HasDifZ _ _ _ ((volt u)⁻¹ • L
    (color q u (rEnergy u x) v, color q u (rEnergy u x) v.mirror))
  rw [← map_smul]
  have h := ((g.color_time q v).pair (g.color_time q v.mirror)).linear (L.restrictScalars K)
  exact h

theorem rising (g : Gust U p u x) (q) :
    Rising u (vane q u x) (vane q u (rEnergy u x)) := by
  intro y _
  change HasDifZ _ _ _ ((volt u)⁻¹ • twinLin (united q u (rEnergy u x) y))
  rw [← map_smul]
  have h := (g.speed q y).linear (twinLin.restrictScalars K)
  exact h

end Gust

/-! ## Spatial covariance -/

theorem Gust.smul (g : Gust U p u x) (b : KC) : Gust U p u (b • x) :=
  { g with rad := g.rad.smul b, inv := by rw [rflip_linear.map_smul,g.inv] }

theorem Gust.spin [TubeTheory] (g : Gust U p u x) (s : KS3) : Gust U p u (rspin s x) :=
  { g with
    rad := (rspin_laws s).rad g.pos.le g.rad
    inv := by rw [rflip_rspin,g.inv] }

abbrev coat (Q : M3 K) := Q.map cc

theorem coat_trans (Q) : coat Qᵀ = (coat Q)ᵀ := rfl

theorem coat_mul (Q P) : coat (Q*P) = coat Q * coat P :=
  map_mul cc.mapMatrix Q P

theorem coat_det (Q) : (coat Q).det = cc Q.det :=
  (cc.map_det Q).symm

theorem coat_border (Q) : (Collar.border Q).map cc = Collar.border (coat Q) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact map_one cc | exact map_zero cc

theorem pull_pos {Q : M3 KC} (h : Qᵀ * Q = 1) (d : Q.det = 1) (a b) :
    WCart.pull (Collar.border Q) (twin a b) = twin (pullC Q a) (pullC Q b) := by
  unfold twin both
  rw [pull_pack h,d,one_smul]
  simp [pullC,mul_add,add_mul,mul_sub,sub_mul]

theorem pull_neg {Q : M3 KC} (h : Qᵀ * Q = 1) (d : Q.det = -1) (a b) :
    WCart.pull (Collar.border Q) (twin a b) = twin (pullC Q b) (pullC Q a) := by
  unfold twin both
  rw [pull_pack h,d,neg_one_smul]
  simp [pullC,mul_add,add_mul,mul_sub,sub_mul,add_comm, ← smul_neg]

theorem eye_rev (y) : eye (rev y) = (eye y)⁻¹ :=
  congrArg Prod.snd (Hyp.kUnstereo_inversion y)

theorem mask_rev (y) : mask (rev y) = (mask y)ᵀ := by
  unfold mask
  rw [eye_rev, KS3.rotate_inv, Matrix.transpose_neg]

theorem rev_eq (y) : rev y = put (y 0) (-tail y) := by
  unfold rev Hyp.transform
  rw [add_zero, Matrix.neg_mulVec, Matrix.one_mulVec]

theorem rev_rev (y) : rev (rev y) = y := by
  rw [rev_eq,rev_eq]; simp
  funext i; fin_cases i <;> rfl

theorem pullC_mul (P Q a : M3 KC) :
    pullC Q (pullC P a) = pullC (P*Q) a := by simp [pullC,mul_assoc]

theorem pullC_out {Q : M3 KC} (h : Qᵀ * Q = 1) (a) :
    pullC Q (Q * a * Qᵀ) = a := by
  unfold pullC
  rw [← mul_assoc, ← mul_assoc,h, mul_assoc,h,mul_one,one_mul]

theorem Gust.swap' (g : Gust U p u x) (q y) :
    blue q u x y = pullC (coat (mask y)) (red q u x (rev y)) :=
  g.swap q y

theorem Gust.reverse (g : Gust U p u x) (q y) :
    WCart.pull ((Hyp.frameRot (-1) y).map cc) (vane q u x (rev y)) =
      vane q u x y := by
  rw [← border_mask, coat_border]
  have h := mask_good y
  have d : (coat (mask y)).det = -1 := by rw [coat_det,h.2,map_neg,map_one]
  change WCart.pull _ (twin (red _ _ _ _) (blue _ _ _ _)) =
    twin (red _ _ _ _) (blue _ _ _ _)
  rw [pull_neg (rim_ortho h.1) d, g.swap',mask_rev,coat_trans,rev_rev,g.swap',
      pullC_mul,rim_ortho h.1]
  simp [pullC]

abbrev turn (s : KS3) := Hyp.transform 0 s.rotate

theorem turn_eq (s y) : turn s y = put (y 0) (s.rotate *ᵥ tail y) := by
  rw [turn,Hyp.transform, add_zero]

theorem rev_turn (s y) : rev (turn s y) = turn s (rev y) := by
  simp [rev_eq,turn_eq,Matrix.mulVec_neg]

theorem eye_turn (s y) : eye (turn s y) = s * eye y * s⁻¹ := by
  refine Subtype.ext ?_
  change _ = s.adj (KESU.unstereo y).2.val
  rw [eye,lens, Hyp.val_kUnstereo,Hyp.val_kUnstereo,KS3.rotate_pack]
  have h : Collar.factor (tail (turn s y)) = Collar.factor (tail y) := by
    simp [turn_eq, Collar.factor, KS3.rotate_dot]
  simp only [Hyp.spatial,z,h]
  simp [turn_eq,Matrix.mulVec_smul]

theorem mask_turn (s y) :
    mask (turn s y) * s.rotate = s.rotate * mask y := by
  unfold mask
  rw [eye_turn,mul_inv_rev,inv_inv,mul_inv_rev,KS3.rotate_mul,KS3.rotate_mul,
      KS3.rotate_inv s,neg_mul,mul_neg,mul_assoc,mul_assoc,KS3.rotate_transpose_mul,mul_one]

theorem Gust.osc_turn (g : Gust U p u x) (q s) :
    oscPacket q u (rspin s x) = wspin s (oscPacket q u x) := by
  rw [oscPacket,oscPacket,(install q g.u_pos).inst_rspin g.soft,
      (osc_laws.spin s).lin.smulK (g.inst_soft q)]

theorem Gust.red_turn (g : Gust U p u x) (q s y) :
    pullC (coat s.rotate) (red q u (rspin s x) (turn s y)) = red q u x y := by
  have h := WallMotionTheory.kGraviton_wspin (g.osc_soft q) s (turn s y 0) (eye (turn s y))
  dsimp only at h
  have e : s⁻¹ * eye (turn s y) * s = eye y := by rw [eye_turn]; group
  have f : turn s y 0 = y 0 := by rw [turn_eq]; rfl
  change pullC _ (kGraviton _ (turn s y 0, eye (turn s y))) = _
  rw [g.osc_turn,h,e,f]
  exact pullC_out (rim_ortho (KS3.rotate_transpose_mul s)) _

theorem Gust.rotate [TubeTheory] (g : Gust U p u x) (q s y) :
    WCart.pull ((Hyp.frameRot s.rotate y).map cc) (vane q u (rspin s x) (turn s y)) =
      vane q u x y := by
  rw [Hyp.frameRot_rot (KS3.rotate_transpose_mul s) (KS3.rotate_det s), coat_border]
  have d : (coat s.rotate).det = 1 := by rw [coat_det,KS3.rotate_det,map_one]
  change WCart.pull _ (twin (red _ _ _ _) (blue _ _ _ _)) =
    twin (red _ _ _ _) (blue _ _ _ _)
  rw [pull_pos (rim_ortho (KS3.rotate_transpose_mul s)) d, g.red_turn,(g.spin s).swap',rev_turn,
      pullC_mul,← coat_mul,mask_turn,coat_mul, ← pullC_mul,g.red_turn,g.swap']

/-! ## Packet symmetry -/

theorem packet_zero (q u : K) : wavePacket q u 0 = 0 := by
  change draft u (vane q u 0) = 0
  rw [vane_zero,draft_zero]

namespace Gust

variable (g : Gust U p u x)
include g

theorem packet_rotate [TubeTheory] (q s) {y} (hy : y ∈ deck) :
    wavePacket q u x y = (rim s.rotate)ᵀ * wavePacket q u (rspin s x) (turn s y) * rim s.rotate := by
  have h := draft_transform (t := 0) g.large g.scale g.wide.le (KS3.rotate_transpose_mul s) 1
    ((g.spin s).sail q le_rfl) (W := vane q u x)
    (fun y => by rw [one_smul]; exact (g.rotate q s y).symm) hy
  rw [one_smul] at h
  exact h

theorem packet_reverse (q) {y} (hy : y ∈ deck) :
    wavePacket q u x y = (rim (-1))ᵀ * wavePacket q u x (rev y) * rim (-1) := by
  have h := draft_transform (t := 0) (Q := -1) g.large g.scale g.wide.le (by simp) 1
    (g.sail q le_rfl) (W := vane q u x)
    (fun y => by rw [one_smul]; exact (g.reverse q y).symm) hy
  rw [one_smul] at h
  exact h

theorem packet_periodic (q) {y} (hy : y ∈ deck) (j) (hj : IntK j) :
    wavePacket q u x (y + slide (τ*j)) = wavePacket q u x y := by
  have h := draft_slide (t := τ*j) g.large g.scale g.wide.le 1
    (g.sail q le_rfl) (W := vane q u x) (fun y => by rw [one_smul,g.periodic q y j hj]) hy
  rw [one_smul] at h
  exact h.symm

theorem packet_pi (q) {y} (hy : y ∈ deck) :
    wavePacket q u x (y + slide K.pi) = -wavePacket q u x y := by
  have h := draft_slide (t := K.pi) g.large g.scale g.wide.le (-1)
    (g.sail q le_rfl) (W := vane q u x) (fun y => by rw [neg_one_smul,g.pi,neg_neg]) hy
  rw [neg_one_smul] at h
  change draft _ (vane _ _ _) _ = -draft _ (vane _ _ _) _
  rw [h,neg_neg]

theorem packet_shift (q) {y} (hy : y ∈ deck) :
    wavePacket q u x (y + slide q) = wavePacket 0 u x y := by
  have h := draft_slide (t := q) g.large g.scale g.wide.le 1
    (g.sail q le_rfl) (W := vane 0 u x) (fun y => by rw [one_smul,g.shift]) hy
  rw [one_smul] at h
  exact h.symm

theorem packet_smul (q) (b : KC) {y} (hy : y ∈ deck) :
    wavePacket q u (b • x) y = b • wavePacket q u x y := by
  have z : slide 0 = 0 := by funext i; fin_cases i <;> rfl
  have h := draft_slide (t := 0) g.large g.scale g.wide.le b
    (g.sail q le_rfl) (W := vane q u (b • x)) (fun y => by rw [g.vane_smul,z,add_zero]; rfl) hy
  rw [z,add_zero] at h
  exact h

end Gust

/-! ## Exact energy resolvents

Here we complete the periodic inversion argument: we build three other
packets with controlled amplitude cost and exact energy relations.
-/

structure Rigging (U p : ℝ) (u : K) (x a b c : Rad) : Prop where
  gust : Gust U p u x
  ga : Gust U p u a
  gb : Gust U p u b
  gc : Gust U p u c
  ea : rEnergy u a = x
  eb : rEnergy u b = a + watt u • c
  ec : rEnergy u c = b
  pa {r : ℝ} : Price r x → Price (r - 2*p) a
  pc {r : ℝ} : Price r x → Price (r - 6*p) c

namespace Gust

theorem energy (g : Gust U p u x) : Gust U p u (rEnergy u x) := by
  refine { g with rad := energy_laws.rad g.rad u, inv := ?_ }
  rw [← energy_laws.rflip g.soft,g.inv]

theorem small (g : Gust U p u x) : High (2*p) u :=
  ⟨_,by linarith [g.pos,g.gap],g.scale.price⟩

theorem resolve (g : Gust U p u x) {t : K} (ht : High (2*p) t) :
    ∃ y, Gust U p u y ∧ rEnergy u y + t • y = x ∧
      (∀ r, Price r x → Price (r - 2*p) y) := by
  obtain ⟨y,d,e,i,q,_⟩ := energy_laws.inv g.pos.le g.small ht g.rad
  exact ⟨y,{g with rad := d, inv := i g.inv},e,q⟩

theorem rigging (g : Gust U p u x) :
    ∃ a b c, Rigging U p u x a b c := by
  obtain ⟨a,ga,ea,pa⟩ := g.resolve High.zero
  rw [zero_smul,add_zero] at ea
  obtain ⟨d,gd,ed,pd⟩ := ga.resolve g.small.neg
  obtain ⟨c,gc,ec,pc⟩ := gd.resolve g.small
  have gb := gc.energy
  refine ⟨_,_,_,g,ga,gb,gc,ea,?_,rfl,pa _,?_⟩
  · have k : SoftZ (u • c) := gc.soft.const_smul u
    rw [← ec,(energy_laws.lin u).add gb.soft k,
        (energy_laws.lin u).smulK gc.soft,neg_smul,smul_add,smul_smul] at ed
    rw [← ed,watt,sq,← map_mul,algebraMap_smul]
    abel
  · exact fun px => (pc _ (pd _ (pa _ px))).mono (by linarith)

end Gust

variable {a b c : Rad}

theorem Rigging.ladder (R : Rigging U p u x a b c) (q) (w : width U p ≤ r) :
    Ladder r u (vane q u x) (vane q u a) (vane q u b) (vane q u c) where
  ne := R.gust.u_pos.ne'
  sail := R.gust.sail q w
  sa := R.ga.sail q w
  sb := R.gb.sail q w
  sc := R.gc.sail q w
  wa := by rw [← R.ea]; exact R.ga.rising q
  wb := by
    rw [← R.gc.vane_smul,← R.ga.vane_add (R.gc.smul _),← R.eb]
    exact R.gb.rising q
  wc := by rw [← R.ec]; exact R.gc.rising q

theorem Gust.adrift (g : Gust U p u x) (q) : Free (vane q u x) := by
  obtain ⟨_,_,_,R⟩ := g.rigging
  exact (R.ladder q le_rfl).free

theorem Rigging.lifted (R : Rigging U p u x a b c) (q) (w : width U p ≤ r) :
    Lifted r u (vane q u x) (vane q u a) (vane q u b) (vane q u c) where
  toLadder := R.ladder q w
  fa := R.ga.adrift q
  fb := R.gb.adrift q
  fc := R.gc.adrift q

theorem Gust.hull (g : Gust U p u x) (q) (w : width U p ≤ r) :
    Hull r (vane q u x) (wavePacket q u x) := by
  obtain ⟨_,_,_,R⟩ := g.rigging
  exact (R.lifted q w).hull g.large g.scale (g.wide.le.trans w)

theorem Rigging.pb (R : Rigging U p u x a b c) (px : Price r x) :
    Price (r - 8*p) b := by
  rw [← R.ec]
  exact (energy_laws.price R.gc.rad.band
    (R.gust.scale.price.mono R.gust.large.le) (R.pc px)).mono (by linarith)

theorem p_sph {n} (s : KSph n) : Price 0 s.val := s.price_zero
theorem erg_low {v : Sp} (h : Low p v) : Low (2*p) (erg v) := by
  unfold erg
  rw [← krad_sq]
  zprice [h.krad]

theorem Rigging.leading (R : Rigging U p u x a b c) (px : Price r x) (v : Sp) :
    Price (r + 2*U - 20*p) (b v - (erg v ^ 2)⁻¹ • x v) := by
  by_cases h : Low p v
  · have da := (energy_laws.price_error R.ga.rad.band R.gust.scale.price (R.pa px)).apply v
    have db := (energy_laws.price_error R.gb.rad.band R.gust.scale.price (R.pb px)).apply v
    rw [R.ea,Pi.sub_apply,mADens,Pi.one_apply,one_smul] at da
    rw [R.eb,Pi.sub_apply,mADens,Pi.one_apply,one_smul,Pi.add_apply,Pi.smul_apply] at db
    have p₀ := R.gust.pos
    have e := erg_low h
    have u₂ := p_watt R.gust.scale
    let k := erg v
    rw [show b v - (erg v ^ 2)⁻¹ • x v =
        k⁻¹ • (watt u • c v - (a v + watt u • c v - k • b v) -
          k⁻¹ • (x v - k • a v)) from ?_]
    · unfold k
      zprice [p₀,da,db,e,u₂,(R.pc px).apply v]
    · have hk := e.ne_zero
      unfold k
      simp only [smul_sub,smul_add,inv_smul_smul₀ hk]
      rw [← inv_pow,sq,mul_smul]
      abel
  · have eb := not_imp_comm.mp (R.gb.rad.annular v) h
    have ex := not_imp_comm.mp (R.gust.rad.annular v) h
    rw [eb,ex,smul_zero,sub_self]
    exact Price.zero

/-! ## Two classes of joint packet parameters -/

theorem isolated_crew {X R : Type} [Reps X R] {S : Set X} {q u : X → K} {x : X → Rad}
    (hp : 0 < p) (hr : 0 ≤ r)
    (g : ∀ a ∈ S, ∃ U, width U p ≤ r ∧ Gust U p (u a) (x a))
    (lq : LiftsOn q S) (lu : LiftsOn u S) (lx : LiftPacket x S) :
    letI := isolated X
    letI := discrete X
    Crew r p S q u x := by
  let := isolated X
  let := discrete X
  exact
    { p0 := hp
      r0 := hr
      good := fun a ha => by
        obtain ⟨U,w,h⟩ := g a ha
        exact ⟨_,w,fun b hb => by rwa [isolated_ball hb]⟩
      qreg := discrete_regular lq r
      ureg := discrete_regular lu r
      qslow := fun _ _ _ h => by rw [isolated_ball h,sub_self]; exact .zero
      uslow := fun _ _ _ h => by rw [isolated_ball h,sub_self]; exact .zero
      xlifts := by rwa [isolated_thick]
      xhol := fun a _ _ _ m =>
        (Arc.const (x a)).congr fun _ hs => (congrArg x (isolated_ball (m hs))).symm }

theorem token_crew {u : K → K} {x : K → Rad}
    (g : ∀ a ∈ delta, Gust U p (u a) (x a)) (hu : Arc u)
    (slow : ∀ a ∈ delta, High (width U p) (u a - u 0))
    (ax : Arc x) :
    Crew (width U p) p tokens 0 (u ∘ Token.val) (x ∘ Token.val) := by
  have k := g _ zero_mem_delta
  have stay {a b} (ha : a ∈ tokens) (hb : b ∈ kBall (width U p) a) : b ∈ tokens := by
    rw [← thick_tokens (r := width U p)]
    exact ⟨_,ha,hb⟩
  exact
    { r0 := (k.large.trans k.wide).le
      p0 := k.pos
      good := fun _ ha => ⟨U,le_rfl,fun _ hb => g _ (stay ha hb)⟩
      qreg := .const 0
      ureg := token_regular hu _
      qslow := fun _ _ _ _ => by simp
      uslow := fun _ ha _ hb => by
        simpa [Token.val] using (slow _ (stay ha hb)).sub (slow _ ha)
      xlifts := by
        rw [thick_tokens]
        exact (tokens_lifts_joint (S := Set.univ) (fun _ h => (g _ h).soft.lifts)).mono
          (fun _ h => ⟨h,trivial⟩)
      xhol := fun _ _ _ h _ => by
        rcases h with h | ⟨a,h⟩
        · exact ax.congr fun _ hs => by rw [h hs]; rfl
        · exact (Arc.const (x a.val)).congr fun _ hs => by rw [h hs]; rfl }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist
