module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Wrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.MetreDivLine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Einstein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionRescale

/-!
# The metric solve, and conclusion of the response theorem

We use the augmented linearized Einstein operator on each high
signal: the right inverses and a priori bounds are in the physical
complex formulation, so we convert here. We keep the full matrices,
putting an identity on the skew component.

For the nonlinear problem, prescribe an initial metric on ice,
Einstein in a neighborhood of the boundary. We want a gauge-fixed
correction, changing only high signals, to arrange that each high
signal of the Einstein error belongs to its chosen slice.
We solve on the sea (away from the wall). The silence condition
ensures the correction can be extended over the wall by zero.

Here and below `B` is the compactification of the physical error;
both the field and the error carry conformal weights.

Sequence:
* Pull the complex physical key back in two steps: real form
  (`real_key`, also for Rack), then conformal conjugation (`retract`).
  The augmented operator acts on matrix/vector pairs (matrix field,
  would-be slice field).
* Compact B on profiles: regularity and smallness by the finite-jet
  tube and Focus's amplified probes.
* Solve for the augmented pair on all the high signals at once.
  In `output`, the metric takes just the symmetric part of the
  matrix correction. The extra identity on the skew component
  matches that in the key.
* Extend the correction to the ice. Verify the required equations;
  taking symmetric part removes the dummy skew component.
* `vanish`: an approach to high-sector uniqueness using the
  linear bank's bounds for all the high-signal projections.
  The analogous argument for optics is in Wrap.
* Slice estimate using Rack and bootstrap.
* Provide the response theorem via Wrap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc Profile Bell
open scoped FastAdd

open Focus WAction EE.Spot Filter
open scoped Matrix

-- Standing instances kept on sublemmas

set_option linter.unusedSectionVars false

variable [Zoom] [Profile.Theory] [GenericTheory] [IntegrationTheory]
  [ArcTheory] [ElemTheory] [Bell.Theory] [PorchTheory] [ResolveTheory]
  [Cal.ZoomTheory] [WAction.Theory] [SpoolTheory] [Letter.Theory]

variable {d : Day} {c : Concert} {l : Label K}
variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {L : I → Label K}
variable {e a : K} {x : KV 4} {s : Signal} {p q : ℝ}

abbrev Mat := Sq 4 K
abbrev Vec := KV 4
abbrev wet (d : Day) (c : Concert) (e : K) := Mesh.wall c.rate (d.booth.Sea e)
abbrev Season (d : Day) := Set.Icc d.ret 1

theorem thaw (hx : x ∈ seaZone d) : x ∈ iceZone d := hx.1

namespace Pass

variable (D : Pass d c)
include D

theorem inland (t : e ∈ Season d) : d.booth.Sea e ⊆ iceZone d :=
  fun _ hx => thaw (sea_mono D.sound.ground.ticks t.1 hx)

theorem belt (t : e ∈ Season d) : Belt c.rate wallFee (d.booth.Sea e) :=
  belt_sea D.sound.ground.ticks D.sound.ground.frugal D.rate ⟨D.rt.1.trans t.1,t.2⟩

theorem oz (hx : x ∈ iceZone d) : HolAt omega x :=
  D.ice_belt.fringe_omega.holAt D.ice_belt.cozy hx

theorem smooth (hx : x ∈ iceZone d) : HolAt d.g x :=
  (D.g_fringe _).holAt D.ice_belt.cozy hx

theorem healthy (hx : x ∈ iceZone d) : Low 0 (d.g x).det := by
  have a := D.sound.ground
  exact (a.report.metric (ice_disc_dom a.ticks a.frugal D.rt hx D.rt.2 mem_disc_self)).det.low

theorem metric (hx : x ∈ iceZone d) : IsMetricAt d.g x :=
  ⟨Cal.niceM_zoom.mpr (D.smooth hx), Eventually.of_forall D.sound.ground.symm, (D.healthy hx).ne_zero⟩

end Pass

theorem water (hx : x ∈ d.booth.Sea e) : omega x ≠ 0 := (omega_pos_sea hx).ne'

theorem off_foam (hx : x ∈ iceZone d) (n : x ∉ Foam (1/4)) : x ∈ seaZone d := by
  apply mem_sea hx
  exact le_of_not_ge fun s => n ⟨0,.zero,s.trans (mul_le_mul_of_nonneg_right (by norm_num) wallUnit_pos.le)⟩

theorem solo_ok : 0 ∈ soloPad.s := trivial

namespace NearMetric

variable {g : Metrics}

theorem regularly (h : NearMetric d c l (iceZone d) g) (D : Seat d c l) (θ) (hx : x ∈ iceZone d) :
    IsMetricAt (g θ) x :=
  ⟨Cal.niceM_zoom.mpr (h.pat.holAt D.ice solo_ok θ hx),
   mem_of_superset (D.ice_near hx) (fun _ hy => h.symm θ _ hy),
   (Letter.low_det_near ((D.g_fringe _).price hx) (D.healthy hx) ((h.near θ x hx).high (by
     rarith [D.huge]))).ne_zero⟩

theorem sym_error (h : NearMetric d c l (iceZone d) g) (D : Seat d c l) (θ) (hx : x ∈ iceZone d) :
    (B omega (g θ) x).IsSymm :=
  (WAction.Theory.regular (Fintype.card_fin _) (D.oz hx) (h.regularly D θ hx)).symm_T .ein 0

end NearMetric

theorem Pieced.conservation (D : Seat d c l) {f g E : Metrics} {ξ}
    (h : Pieced d c l f g E ξ) :
    (∀ θ, ∀ x ∈ iceZone d, (E θ x).IsSymm) ∧
    (∀ θ, ∀ x ∈ seaZone d, resDiv omega (g θ) (E θ) x = 0) := by
  constructor
  · intro θ x hx
    rw [h.ein θ x hx]
    exact h.base.sym_error D θ hx
  · intro θ x hx
    have m := h.base.regularly D θ (thaw hx)
    have o := D.oz (thaw hx)
    have b : B omega (g θ) =ᶠ[nhdsZ x] E θ :=
      mem_of_superset (D.ice_near (thaw hx)) fun _ hy => (h.ein θ _ hy).symm
    rw [← (resDiv_linear _ _).congr (nice_B o m.nice m.det_ne) b]
    exact resDiv_B (Fintype.card_fin _) o m

/-! ## Matrix operations -/

namespace Warp

def S : Mat →ₗ[K] Mat where
  toFun := Waves.rsym
  map_add' a b := by
    unfold Waves.rsym
    rw [Matrix.transpose_add,add_add_add_comm a b,smul_add]
  map_smul' c a := by
    unfold Waves.rsym
    rw [Matrix.transpose_smul,← smul_add,smul_comm]
    rfl

theorem symmetric (a) : (S a).IsSymm := Waves.rsym_isSymm _

theorem id_sym {a : Mat} (h : a.IsSymm) : S a = a := Waves.rsym_eq h

theorem price_sym {a : Mat} (h : Price p a) : Price p (S a) := by
  have hf : Price 0 (EE.half : K) := by
    rw [EE.half, map_inv₀, map_ofNat]
    exact Price.one.of_le (by norm_num) (by norm_num)
  exact (hf.smul (h.add (fun i j => h j i))).mono (zero_add _).ge

abbrev Pair := Mat × Vec

def jump (d : Day) (s : Signal) (x : Vec) : Vec →ₗ[K] Mat where
  toFun := EE.sym (d.g x *ᵥ d.stem s x)
  map_add' a b := by
    ext i j
    simp only [EE.sym,Matrix.of_apply,Pi.add_apply,Matrix.add_apply]
    ring
  map_smul' c a := by
    ext i j
    simp only [EE.sym, Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem jumped (v) : (jump d s x v).IsSymm :=
  Waves.rjump_isSymm _ _ (fun _ => v) _

def trim (d : Day) (s : Signal) (x : Vec) : Pair →ₗ[K] Pair where
  toFun v := (v.1 - S v.1 + jump d s x v.2, S v.1 *ᵥ d.stem s x)
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,Matrix.add_mulVec]
    rw [add_sub_add_comm,add_add_add_comm]
    rfl
  map_smul' c a := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Matrix.smul_mulVec,←smul_sub,←smul_add]
    rfl

theorem jump_fringes (D : Batch d c P L) (t : e ∈ Season d) (s) :
    Transfer (wet d c e) 0 (jump d s) := by
  intro v hv
  have u := ((D.g_fringe _).mulVec (D.fest.stem t s)).mono (zero_add _).ge
  exact .matrix fun i j => (((u.apply i).mul (.const (hv j))).add
    ((Fringe.const (hv i)).mul (u.apply j))).mono (zero_add _).ge

theorem trim_fringes (D : Batch d c P L) (s) :
    Transfer (seaM d c) 0 (trim d s) := fun _ h =>
  .pair
    ((Fringe.const (h.1.sub (price_sym h.1))).add (jump_fringes D D.ret s _ h.2))
    (((Fringe.const (price_sym h.1)).mulVec (D.fest.stem D.ret s)).mono (zero_add _).ge)

/-! ## Compact linear operator -/

def part : Pair →ₗ[K] Mat := S ∘ₗ LinearMap.fst ..

def deriv (g h : Vec → Mat) (x : Vec) := difZ (fun r => B omega r x) g h

def lin (d : Day) (s : Signal) (v : Vec → Pair) (x : Vec) : Pair :=
  (deriv d.g (part ∘ v) x, 0) + trim d s x (v x)

theorem deriv_congr (g) {h k} (e : h =ᶠ[nhdsZ x] k) : deriv g h x = deriv g k x := by
  have H : (fun c : K => B omega (g+c • h) x) = fun c => B omega (g+c • k) x :=
    funext fun _ => B_agree (e.mono fun _ ey => by simp only [Pi.add_apply,Pi.smul_apply,ey])
  unfold deriv
  conv_lhs => rw [← difZ_line]
  conv_rhs => rw [← difZ_line]
  rw [H]

theorem lin_congr {v w} (e : v =ᶠ[nhdsZ x] w) : lin d s v x = lin d s w x := by
  have t : part ∘ v =ᶠ[nhdsZ x] part ∘ w := e.mono fun _ => congrArg part
  rw [lin, lin,deriv_congr d.g t, of_eventually_nhdsZ (P := fun y => v y = w y) e]

theorem lin_zero : lin d s 0 x = 0 := by
  have p : part ∘ (0 : Vec → Pair) = 0 := funext fun _ => map_zero _
  rw [lin,p, deriv,difZ_dir_zero,Pi.zero_apply,map_zero,add_zero]; rfl

abbrev physical (d : Day) := phys omega d.g

abbrev aug (d : Day) (s : Signal) := Waves.rAug (physical d) (d.stem s)

def weight (x : Vec) := omega x ^ 2

def scale (t : K) : Pair →ₗ[K] Pair :=
  (t • LinearMap.id).prodMap LinearMap.id

def inc (x : Vec) := scale (weight x)⁻¹

theorem jump_scale (s) (v : Vec → Vec) (x) :
    Waves.rjump (physical d) (d.stem s) v x = (weight x)⁻¹ • jump d s x (v x) := by
  unfold Waves.rjump physical phys
  rw [Matrix.smul_mulVec]
  change _ = _ • EE.sym _ _
  ext i j
  simp only [EE.sym,Matrix.of_apply, Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,weight]
  ring

theorem eq_aug (d : Day) (s : Signal) (w : Vec → Pair) (x) :
    aug d s w x =
      (linEinstein (-3) (physical d) (part ∘ w) x +
         ((w x).1 - S (w x).1 + (weight x)⁻¹ • jump d s x (w x).2),
       S (w x).1 *ᵥ d.stem s x) := by
  have sy : ∀ m t, Waves.rslice t (Waves.rsym m) = S m *ᵥ t := fun m t => by
    rw [Waves.rslice,← Matrix.mulVec_transpose,(Waves.rsym_isSymm m).eq]
    rfl
  simp only [aug,Waves.rAug,jump_scale,sy,add_assoc]
  rfl

theorem relates (D : Pass d c) (hx : x ∈ seaZone d)
    {v w : Vec → Pair} (hv : HolAt v x) (r : w =ᶠ[nhdsZ x] fun y => inc y (v y)) :
    aug d s w x = (weight x)⁻¹ • lin d s v x := by
  have o := D.oz (thaw hx)
  have nz : weight x ≠ 0 := pow_ne_zero _ (water hx)
  have t : HolAt (part ∘ v) x := hv.linear part
  have mt := Cal.niceM_zoom.mpr t
  have ev : part ∘ w =ᶠ[nhdsZ x] phys omega (part ∘ v) :=
    r.mono fun y ey => (congrArg part ey).trans (map_smul S _ _)
  have lin_eq : linEinstein (-3) (physical d) (part ∘ w) x =
      (weight x)⁻¹ • deriv d.g (part ∘ v) x := by
    have g := D.metric (thaw hx)
    have a := WAction.Theory.interior (Fintype.card_fin _) o g (water hx)
    rw [← (linEinstein_linear (-3) (physical d)).congr (nice_phys o (water hx) mt) ev.symm,
      deriv, Einstein.difZ_eq_dB (D.smooth (thaw hx)) g.det_ne t o, a.phys_dB mt]
    exact (inv_smul_smul₀ nz _).symm
  have we : w x = ((weight x)⁻¹ • (v x).1,(v x).2) :=
    of_eventually_nhdsZ (P := fun y => w y = inc y (v y)) r
  rw [eq_aug,lin_eq,we,lin]
  simp only [map_smul,Matrix.smul_mulVec,← smul_sub,← smul_add]
  exact Prod.ext rfl (by rw [Prod.smul_snd,Prod.snd_add,zero_add]; rfl)

theorem retract (D : Pass d c) (s) :
    Retracts (seaM d c) (lin d s) (aug d s)
      inc (fun x => scale (weight x))
      (fun x => (weight x)⁻¹ • LinearMap.id) (fun x => weight x • LinearMap.id) 1 := by
  have a : Fringe (seaM d c).pad (-1) weight :=
    (D.sea_belt.fringe_omega.pow 2).mono (by norm_num)
  have b : Fringe (seaM d c).pad (-1) (fun x => (weight x)⁻¹) :=
    ((D.sea_belt.fringe_omega_inv_sea.pow 2).congr fun _ _ => inv_pow ..).mono
      (by unfold wallFee; norm_num)
  have nz : ∀ x ∈ seaZone d, weight x ≠ 0 := fun _ hx => pow_ne_zero _ (water hx)
  refine
    ⟨fun _ h => .pair ((b.smul (.const h.1)).mono (by rarith)) (.const (h.2.mono (by rarith))),
     fun _ h => .pair ((a.smul (.const h.1)).mono (by rarith)) (.const (h.2.mono (by rarith))),
     fun _ h => (b.smul (.const h)).mono (by rarith),
     fun _ h => (a.smul (.const h)).mono (by rarith),
     fun _ hx _ => Prod.ext (smul_inv_smul₀ (nz _ hx) _) rfl,
     fun _ hx _ => smul_inv_smul₀ (nz _ hx) _,
     fun hx hv => relates D hx hv .rfl,
     ?_⟩
  intro w x hx hw
  have v : HolAt (fun y => scale (weight y) (w y)) x :=
    ((a.holAt D.sea_belt.cozy hx).smul hw.fst).pair hw.snd
  rw [relates D hx (w := w) v (mem_of_superset (D.sea_near hx) fun y hy =>
    show w y = inc y (scale (weight y) (w y)) from
      Prod.ext (inv_smul_smul₀ (nz y hy) _).symm rfl)]
  exact (smul_inv_smul₀ (nz x hx) _).symm

/-! ### Real form of a complex bulk key -/

open Tint (re im wash pack)

section

variable {Y Y₀ Z Z₀ : Type}
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
  [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
  [Tint Z Y] [Tint.Plus Z Y] [Tint.Via K Z Y] [Tint.Priced Z Y]

theorem real_key {op : (Vec → Y) → Vec → Y} {base : (Vec → Z) → Vec → Z}
    {M : Mesh Vec} {a : I → Profile.Prism Vec} {N} {p}
    (sound : Sound P M a)
    (k : BulkKeyAt p P M a s N base)
    (h : ∀ {x w}, x ∈ M.s → HolAt w x →
      base w x = pack (op (re w) x) (op (im w) x)) :
    BulkKeyAt p P M a s N op := by
  let m : Y →ₗ[K] Z := (Tint.axes K Z).symm.toLinearMap ∘ₗ (LinearMap.id.prod LinearMap.id)
  let n := (LinearMap.fst ..) ∘ₗ (Tint.axes K Z).toLinearMap
  suffices Retracts M op base (fun _ => m) (fun _ => n) (fun _ => m) (fun _ => n) 0 from
    this.key sound k (by rarith)
  have a1 (y) : re (m y) = y := Tint.re_pack ..
  have a2 (y) : im (m y) = y := Tint.im_pack ..
  have i : Transfer M (-0) (fun _ => m) := fun _ t => .const (by
    rw [neg_zero,Tint.Priced.price_iff (A := Y),a1,a2]
    exact ⟨t,t⟩)
  have j : Transfer M (-0) (fun _ => n) :=
    fun _ t => .const (((Tint.Priced.price_iff (A := Y)).mp t).1.mono neg_zero.le)
  refine ⟨i,j,i,j,fun _ _ => a1,fun _ _ => a1,?_,?_⟩
  · intro f x hx hf
    have b1 : re (fun y => m (f y)) = f := funext fun _ => a1 _
    have b2 : im (fun y => m (f y)) = f := funext fun _ => a2 _
    rw [h hx (hf.linear m), b1,b2]; rfl
  · intro f x hx hf
    rw [h hx hf]
    exact (Tint.re_pack ..).symm

end

theorem physical_nice (D : Pass d c) (t : e ∈ Season d) (hx : x ∈ d.booth.Sea e) :
    Cal.niceM (physical d) x :=
  nice_phys (D.oz (D.inland t hx)) (water hx) (D.metric (D.inland t hx)).nice

theorem wash_phys :
    (d.venueSea c e).physical = wash (physical d) :=
  funext fun _ => (Waves.washM _).symm

theorem wash_vec (T : Vec → Vec) : Mono.colorV T = wash T :=
  funext fun _ => (Waves.washV _).symm

local notation "τ" => d.tickCost
local notation "C" => seaM d c
local notation "many" => (fun i => d.stagePrism c (L i))
local notation "singleP" => (d.stagePrism c l)

theorem bank (D : Batch d c P L) (h : Width a) :
    Bank P C many (Foam a) (lin d) probeFee where
  sound := D.sea
  nonneg := by rarith
  key s hs := by
    have A : BulkKey P C many s (Foam a) (aug d s) := by
      have k := D.fest.aug D.ret hs
        (show a ∈ Set.Icc _ _ from ⟨h.1.trans' (by norm_num),h.2.trans (by norm_num)⟩)
      rw [wash_phys,wash_vec] at k
      exact real_key D.sea k fun hx hw => Waves.Aug_twin (physical_nice D.toPass D.ret hx) _
        (Cal.niceM_zoom.mpr hw.fst)
    refine ⟨(retract D.toPass s).key D.sea A (by rarith),
      fun eq _ hx => lin_congr (mem_of_superset (D.sea_near hx) eq),?_⟩
    intro v eq x hx
    exact (lin_congr (mem_of_superset
      (inter_mem (D.sea_near hx.1) (foam_near h.price hx.2)) eq)).trans lin_zero

/-! ## Regularity of B -/
local notation "bLoss" => (2 * ΛG : ℝ)

theorem jet_stack {M : Mesh Vec} {g : I → Metrics}
    (u : Sound P M many) (h : Stitch P M many p g) :
    Stitch P M many (p-bLoss) (fun i θ x => Letter.bundle x (g i θ)) := by
  have t (i) : Price 0 (Pi.single i 1 : Vec) := by
    intro j
    rw [Pi.single_apply]; split
    · exact .one
    · exact .zero
  have r i := h.diff u (t i)
  exact .pair (h.mono (by rarith)) (.pair
    (.pi fun i => (r i).mono (by rarith))
    (.pi fun i => .pi fun j => ((r j).diff u (t i)).mono (by rarith)))

theorem coat {M : Mesh Vec} {a : Vec → Letter.Bundle Mat}
    {f : Vec → Letter.Bundle Mat → Mat}
    (tube : Letter.Tube M.pad a f) {g : I → Ang → Vec → Letter.Bundle Mat}
    (h : Stitch P M many p g) (hp : 1000 < p) :
    Stitch P M many (-probeFee) (fun i θ x => f x (a x + g i θ x)) :=
  (h.nonlinear hp (fun _ x v => f x (a x + v))
    (tube.fringe.comp (.pair (.comp .right .left) .right))).mono (by rarith)

theorem ein_regular (D : Batch d c P L) {f : I → Metrics} (h : Stitch P C many probeFee f) :
    Stitch P C many (-probeFee) (fun i θ => B omega (d.g + f i θ)) := by
  have a := Letter.stamp D.sound (D.huge.trans D.k_least)
  have cut : C ≤ Mesh.wall σG (iceZone d) :=
    sea_le.trans (Mesh.cord_mono D.ok.rate.1 le_rfl Set.Subset.rfl)
  refine (coat (a.ein.restrict (Mesh.pad_mono cut)) (jet_stack D.sea h) (by rarith)).congr ?_
  intro i hi θ x hx
  have g := D.smooth (thaw hx)
  have k := h.holAt D.sea hi θ hx
  exact ((Letter.ein_eq (g.add k)).trans (congrArg _ (Letter.bundle_add g k))).symm

section

def test (d : Day) (f h : Metrics) (x : Vec) (θ : Ang) (a b : K) :=
  B omega (d.g + (a • (f θ - d.g) + b • h θ)) x

variable {f h : Metrics}

theorem check (D : Seat d c l) (hx : x ∈ seaZone d)
    (i : Pat C singleP q (fun θ => f θ - d.g)) (j : Pat C singleP p h) :
    Focus.Probe q p (test d f h x) :=
  Panel.assemble hx D.sea (ein_regular D.family ((pan i).add (pan' j))) (fun _ _ => rfl)

theorem step (D : Seat d c l) (hx : x ∈ seaZone d)
    (i : Pat C singleP (τ/2) (fun θ => f θ - d.g))
    (j : Pat C singleP p h) (hp : τ/2 ≤ p) :
    Decay (p+τ/4) (fun θ => B omega (f θ + h θ) x - B omega (f θ) x - deriv d.g (h θ) x) :=
  (probe_secant (check D hx i j) D.toPass hp).congr fun θ => by
    rw [deriv,← difZ_line,Panel.slope]
    unfold test
    simp only [one_smul, zero_smul, ←add_assoc, add_sub_cancel, add_zero]

theorem variation (D : Seat d c l) (hx : x ∈ seaZone d)
    (i : Pat C singleP (τ/2) (fun θ => f θ - d.g)) (j : Pat C singleP p h) :
    Decay (p+τ/4) (fun θ => deriv (f θ) (h θ) x - deriv d.g (h θ) x) :=
  (probe_deriv (check D hx i j) D.toPass).congr fun θ => by
    rw [deriv,← difZ_line]
    conv_rhs => rhs; rw [deriv,← difZ_line]
    unfold Panel.slope test
    simp only [one_smul, zero_smul, ←add_assoc, add_sub_cancel, add_zero]

theorem error_price (D : Seat d c l) (hx : x ∈ seaZone d)
    (i : Pat C singleP q (fun θ => f θ - d.g)) (q₀ : probeFee < q) (q₁ : q ≤ τ) (θ) :
    Price (q-2*probeFee) (B omega (f θ) x) := by
  have p := (probe_move (check D hx i (p := 0) (h := 0) .zero) q₀).price θ
  simp only [test,one_smul,zero_smul,add_zero,add_sub_cancel] at p
  rw [←sub_add_cancel (B omega (f θ) x) (B omega d.g x)]
  exact p.add ((D.sound.ein x (thaw hx)).mono (by rarith [q₁,D.k_least]))

end

theorem error_stitch {f : I → Metrics}
    (D : Batch d c P L) (h : Stitch P C many q (fun i θ => f i θ - d.g))
    (q₀ : probeFee < q) (q₁ : q ≤ τ) :
    Stitch P C many (q-2*probeFee) (fun i θ => B omega (f i θ)) := by
  have t := ein_regular D (h.mono q₀.le)
  simp only [add_sub_cancel] at t
  exact t.reprice (fun i hi θ _ hx => error_price (f := f i) (D.at_i hi) hx (h.at_param hi) q₀ q₁ θ)

/-! ## The augmented solve -/

abbrev Bolts := Ang → Vec → Pair

def mend (f : Metrics) (v : Bolts) : Metrics :=
  fun θ => f θ + part ∘ v θ

def output (d : Day) (f : Metrics) (s : Signal) (v : Bolts) (θ : Ang) (x : Vec) : Pair :=
  (B omega (mend f v θ) x,0) + trim d s x (v θ x)

def system (d : Day) (f : I → Metrics) (s : Signal) (v : I → Bolts) (i : I) :=
  output d (f i) s (v i)

theorem initial (f : Metrics) (s : Signal) (θ x) :
    output d f s 0 θ x = (B omega (f θ) x,0) := by
  have t : mend f 0 θ = f θ := funext fun _ => by simp [mend]
  rw [output,t,Pi.zero_apply,Pi.zero_apply,map_zero,add_zero]

theorem patch_price {M : Mesh Vec} {v : I → Bolts} (h : Stitch P M many p v) :
    Stitch P M many p (fun i θ => part ∘ v i θ) :=
  ((show Transfer M 0 (fun _ => part) from fun _ t => Fringe.const (price_sym t.1)).stitch h).mono
    (by rarith)

section
variable {f : I → Metrics} (D : Batch d c P L) (h : Width a) (k : Lining d c P L a f)

local notation "radius" => (4*d.tickCost/5)
local notation "N" => Foam a

include D k in
theorem mend_near {v : I → Bolts} (j : Stitch P C many radius v) :
    Stitch P C many radius (fun i θ => mend (f i) (v i) θ - d.g) :=
  (((k.close.restrict sea_le).mono (by rarith [D.huge])).add (patch_price j)).congr
    (fun _ _ _ _ _ => sub_add_eq_add_sub ..)

include D h k

theorem taut : Taut P C many N (system d f) (lin d) radius (τ/4) where
  regular s _ {v} j := by
    refine ⟨radius-2*probeFee,?_,?_⟩
    · have t := error_stitch (f := fun i => mend (f i) (v i))
        D (mend_near D k j.stitch) (by rarith [D.huge]) (by rarith [D.huge])
      exact (t.pair .zero).add (((trim_fringes D s).stitch j.stitch).mono (by rarith))
    · intro i hi θ x hx fx
      have e : mend (f i) (v i) θ =ᶠ[nhdsZ x] f i θ := by
        filter_upwards [D.sea_near hx,foam_near h.price fx] with y hy fy
        rw [mend,Pi.add_apply,Function.comp_apply,j.hush i hi θ y hy fy,map_zero,add_zero]
      rw [system,output,B_agree e,k.vacuum i hi θ x (thaw hx) fx,j.hush i hi θ x hx fx,map_zero,
        add_zero]; rfl
  step s _ {v w q} qp j b i hi θ x hx := by
    have hp : τ/2 ≤ radius := by rarith [D.huge]
    have r := (step (f := mend (f i) (v i)) (D.at_i hi) hx
      (((mend_near D k j.stitch).mono hp).at_param hi)
      ((patch_price b.stitch).at_param hi) (hp.trans qp)).price θ
    have e : mend (f i) (v i + w i) θ = mend (f i) (v i) θ + part ∘ w i θ :=
      funext fun _ => by simp only [mend,Pi.add_apply,Function.comp_apply,map_add,add_assoc]
    have m (a b c u t : Pair) : a + (u+t) - (b+u) - (c+t) = a-b-c := by abel
    simp only [Pi.sub_apply,system,lift,output,lin,Pi.add_apply,map_add,e,m]
    exact ⟨r,(Price.zero.sub Price.zero).sub Price.zero⟩

theorem solution :
    ∃ v : I → Bolts, Fits P C many N radius v ∧
      (FlatRun d P f → v = 0) ∧
      (∀ i ∈ P.s, ∀ x ∈ seaZone d, average (v i) x = 0) ∧
      ∀ s, s ≠ Signal.low → ∀ i ∈ P.s, ∀ θ, ∀ x ∈ seaZone d,
        sectionOf s (output d (f i) s (v i)) θ x = 0 := by
  have e := error_stitch (f := f) D (k.close.restrict sea_le) (by rarith [D.huge]) (by rarith [D.huge])
  have i (s) : Stitch P C many (radius+probeFee) (system d f s 0) :=
    (((e.pair .zero).mono (by rarith [D.huge])).congr fun _ _ _ _ _ => (initial ..).symm)
  obtain ⟨v,b,z,r,t⟩ := (bank D h).solve (taut D h k) (by rarith [D.huge])
    (fun s _ _ hi θ _ hx => ((i s).sectionOf D.sea s).price _ hi θ _ hx)
  refine ⟨v,b,fun a => z ?_,r,t⟩
  intro s _ j hj θ x hx
  simp only [system,Pi.zero_apply,initial]
  rw [B_agree (mem_of_superset (D.ice_near (thaw hx)) (a j hj θ))]

theorem shut {v : I → Bolts} (b : Quiet P (iceM d c) N v)
    {i} (hi : i ∈ P.s) (θ) (hx : x ∈ iceZone d) (fx : x ∈ N) :
    B omega (mend (f i) (v i) θ) x = 0 := by
  refine (B_agree ?_).trans (k.vacuum i hi θ x hx fx)
  filter_upwards [D.ice_near hx,foam_near h.price fx] with y hy fy
  rw [mend,Pi.add_apply,Function.comp_apply,b i hi θ y hy fy,map_zero,add_zero]

omit D k in
theorem thaw_glue {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [Reps Y Y₀] {v : I → Ang → Vec → Y}
    (b : Quiet P (iceM d c) N v) (j : Stitch P C many p v) : IceS d c P L p v :=
  Stitch.glue_foam (lt_of_lt_of_le (by norm_num) h.1) h.price
    (Stitch.zero.congr fun i hi θ y hy => (b i hi θ y hy.1 hy.2).symm) j

theorem extend :
    ∃ v : I → Bolts, Fits P (iceM d c) many N radius v ∧
      (FlatRun d P f → v = 0) ∧
      (∀ i ∈ P.s, ∀ x ∈ iceZone d, average (v i) x = 0) ∧
      ∀ s, s ≠ Signal.low → ∀ i ∈ P.s, ∀ θ, ∀ x ∈ iceZone d,
        sectionOf s (output d (f i) s (v i)) θ x = 0 := by
  obtain ⟨w,b,z,r,t⟩ := solution D h k
  let v i := clip (seaZone d) (w i)
  have eq i θ {x} (hx : x ∈ seaZone d) : v i θ x = w i θ x := clip_eq hx _ _
  have quiet : Quiet P (iceM d c) N v := by
    intro i hi θ x _ fx
    by_cases e : x ∈ seaZone d
    · exact (eq i θ e).trans (b.hush i hi θ x e fx)
    · exact clip_off e _ _
  refine ⟨v, ⟨thaw_glue h quiet (b.stitch.congr fun _ _ _ _ hx => (eq _ _ hx).symm),quiet⟩, ?_,?_,?_⟩
  · intro u
    funext i θ x
    simp [v,z u,clip]
  · intro i hi x _
    by_cases e : x ∈ seaZone d
    · exact (avg_at (fun θ => eq i θ e)).trans (r i hi x e)
    rw [avg_at (y := x) (g := 0) (fun θ => clip_off e _ _),map_zero,Pi.zero_apply]
  · intro s hs i hi θ x hx
    by_cases fx : x ∈ Foam (1/4)
    · have j : x ∈ N := foam_mono h.1 fx
      refine (sectionOf_congr s (g := 0) ?_ θ).trans (by rw [map_zero]; rfl)
      intro ρ
      rw [output, shut D h k quiet hi ρ hx j,quiet i hi ρ x hx j,map_zero,add_zero]; rfl
    have e := off_foam hx fx
    refine (sectionOf_congr s ?_ θ).trans (t s hs i hi θ x e)
    intro ρ
    have m : mend (f i) (v i) ρ =ᶠ[nhdsZ x] mend (f i) (w i) ρ := by
      filter_upwards [D.sea_near e] with y hy
      simp only [mend,Pi.add_apply,Function.comp_apply,eq i ρ hy]
    rw [output,output,eq i ρ e,B_agree m]

omit D h k

section

variable {A Z : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  {u : Ang → Vec → A} {v : Ang → Vec → Z}

theorem split_sec (m : A →ₗ[K] Z) (e : ∀ θ, m (u θ x) = v θ x) (s θ) :
    m (sectionOf s u θ x) = sectionOf s v θ x :=
  (map_sectionOf ..).trans (sectionOf_congr s e θ)

theorem split_avg (m : A →ₗ[K] Z) (e : ∀ θ, m (u θ x) = v θ x) :
    m (average u x) = average v x :=
  (map_avg m _).trans (congrArg avg (funext e))

end

theorem split_row {E : Metrics} {v w : Bolts}
    (e : ∀ θ, w θ x = (E θ x, 0) + trim d s x (v θ x)) (θ) :
    sectionOf s w θ x = (sectionOf s E θ x,0) + trim d s x (sectionOf s v θ x) := by
  let j := LinearMap.inl K Mat Vec
  change _ = j (sectionOf s E θ x) + _
  rw [map_sectionOf,map_sectionOf]
  rw [←Pi.add_apply,←Pi.add_apply,← map_add]
  exact sectionOf_congr s e θ

theorem split_zero {E : Mat} {v : Pair} (e : S E = E)
    (h : (E,0) + trim d s x v = 0) :
    E + jump d s x v.2 = 0 ∧ part v *ᵥ d.stem s x = 0 := by
  constructor
  · have a : S (E + (v.1 - S v.1 + jump d s x v.2)) = S 0 :=
      congrArg (fun p => S p.1) h
    rwa [map_add,e,map_add,map_sub,id_sym (symmetric _),sub_self,id_sym (jumped _),
      zero_add,map_zero] at a
  · exact (zero_add _).symm.trans (congrArg Prod.snd h)

include D h k in
theorem create :
    ∃ g E ξ, IceS d c P L 0 g ∧ IceS d c P L 0 E ∧ IceS d c P L 0 ξ ∧
      IceS d c P L (4*d.tickCost/5) (fun i θ => g i θ - d.g) ∧
      ∀ i ∈ P.s, Pieced d c (L i) (f i) (g i) (E i) (ξ i) ∧
        Boot d a (f i) (g i) (E i) (ξ i) ∧
        (FlatRun d P f → ∀ θ, ∀ x ∈ iceZone d, g i θ x = f i θ x ∧ ξ i θ x = 0) := by
  obtain ⟨v,b,z,r,t⟩ := extend D h k
  let g i := mend (f i) (v i)
  let E i θ := B omega (g i θ)
  let ξ i θ x := (v i θ x).2
  have rp : 0 ≤ radius := by rarith [D.huge]
  have cg : IceS d c P L radius (fun i θ => g i θ - d.g) :=
    ((k.close.mono (by rarith [D.huge])).add (patch_price b.stitch)).congr
      (fun _ _ _ _ _ => sub_add_eq_add_sub ..)
  have gs : IceS d c P L 0 g :=
    ((cg.mono rp).add (.soft (D.g_fringe _).right)).congr (fun _ _ _ _ _ => sub_add_cancel ..)
  have xs : IceS d c P L 0 ξ := b.stitch.snd.mono rp
  have quiet : Quiet P (iceM d c) N E := fun _ hi θ _ => shut D h k b.hush hi θ
  have es : IceS d c P L 0 E :=
    thaw_glue h quiet ((error_stitch D (cg.restrict sea_le) (by rarith [D.huge])
      (by rarith [D.huge])).mono (by rarith [D.huge]))
  refine ⟨g,E,ξ,gs,es,xs,cg,?_⟩
  intro i hi
  have metric : NearMetric d c (L i) (iceZone d) (g i) :=
    ⟨gs.at_param hi,fun θ x hx => (k.symm i hi θ x hx).add (symmetric _),
     fun θ x hx => (cg.price i hi θ x hx).mono (by rarith [D.huge])⟩
  have pu θ x : part (v i θ x) = (g i - f i) θ x := (add_sub_cancel_left ..).symm
  let u := LinearMap.snd K Mat Vec
  have ux θ x : u (v i θ x) = ξ i θ x := rfl
  have row (s) (hs : s ≠ Signal.low) (θ x) (hx : x ∈ iceZone d) :
      sectionOf s (E i) θ x + jump d s x (sectionOf s (ξ i) θ x) = 0 ∧
      sectionOf s (g i - f i) θ x *ᵥ d.stem s x = 0 := by
    rw [← split_sec u (fun ρ => ux ρ x), ← split_sec part (fun ρ => pu ρ x)]
    have er (ρ) : S (E i ρ x) = E i ρ x := id_sym (metric.sym_error (D.at_i hi) ρ hx)
    exact split_zero (split_sec S er s θ)
      ((split_row (fun _ => rfl) θ).symm.trans (t s hs i hi θ x hx))
  have pin (θ x) (e : v i θ x = 0) : g i θ x = f i θ x ∧ ξ i θ x = 0 := by
    simp only [g,mend,ξ,Pi.add_apply,Function.comp_apply,e,map_zero,add_zero]
    exact ⟨trivial,rfl⟩
  have boot : Boot d a (f i) (g i) (E i) (ξ i) := by
    intro θ x hx fx
    have j := pin θ x (b.hush i hi θ x hx fx)
    exact ⟨j.1,quiet i hi θ x hx fx,j.2⟩
  refine ⟨⟨metric,xs.at_param hi,fun _ _ _ => rfl,?_,fun s hs θ x hx => (row s hs θ x hx).2,
    ⟨?_,fun s hs θ x hx => (row s hs θ x hx).1⟩,boot.quarter h⟩,boot,
    fun j θ x _ => pin θ x (by rw [z j]; rfl)⟩
  · intro x hx; rw [← split_avg part (fun θ => pu θ x),r i hi x hx,map_zero]
  · intro x hx; rw [← split_avg u (fun θ => ux θ x),r i hi x hx,map_zero]

end

/-! ## Uniqueness and kernel -/

theorem vanish {v E : Metrics} {ξ : Vectors} (D : Seat d c l)
    (hv : IceP d c l p v) (hi : IceP d c l p ξ)
    (sym : ∀ θ, ∀ x ∈ iceZone d, (v θ x).IsSymm)
    (mean : ∀ x ∈ iceZone d, average v x = 0)
    (foam : ∀ θ, ∀ x ∈ iceZone d, x ∈ Foam (1/4) → v θ x = 0 ∧ ξ θ x = 0)
    (gauge : Gauge d (iceZone d) v) (sliced : Sliced d (iceZone d) E ξ)
    (step : ∀ q, Pat C singleP q v → ∀ x ∈ seaZone d,
      Decay (q+τ/4) (fun θ => E θ x - deriv d.g (v θ) x)) :
    ∀ θ, ∀ x ∈ iceZone d, v θ x = 0 ∧ ξ θ x = 0 := by
  let w θ x := (v θ x,ξ θ x)
  have hw : Fits soloPad C (fun _ => singleP) (Foam (1/4)) p (fun _ => w) := by
    refine ⟨(hv.pair hi).restrict sea_le, fun _ _ θ x hx fx => ?_⟩
    obtain ⟨e,f⟩ := foam θ x (thaw hx) fx
    exact Prod.ext e f
  have fst (x θ) : LinearMap.fst K Mat Vec (w θ x) = v θ x := rfl
  have snd (x θ) : LinearMap.snd K Mat Vec (w θ x) = ξ θ x := rfl
  intro θ x hx
  by_cases fx : x ∈ Foam (1/4)
  · exact foam θ x hx fx
  suffices w θ x = 0 from ⟨congrArg Prod.fst this,congrArg Prod.snd this⟩
  refine (bank D quarter).erase hw ?_ (gain := τ/4) (by rarith [D.huge]) ?_
    _ solo_ok θ x (off_foam hx fx)
  · exact fun _ _ y hy => Prod.ext ((split_avg _ (fst y)).trans (mean y (thaw hy)))
      ((split_avg _ (snd y)).trans (sliced.zero y (thaw hy)))
  intro q _ b s hs _ _ α y hy
  let R ρ := deriv d.g (v ρ)
  change Price _ (sectionOf s (fun ρ => lin d s (w ρ)) α y)
  have pu z (hz : z ∈ iceZone d) ρ : part (w ρ z) = v ρ z := id_sym (sym ρ z hz)
  have out ρ : lin d s (w ρ) y = (R ρ y, 0) + trim d s y (w ρ y) := by
    have e : part ∘ w ρ =ᶠ[nhdsZ y] v ρ :=
      mem_of_superset (D.sea_near hy) fun z hz => pu z (thaw hz) _
    rw [lin,deriv_congr _ e]
  rw [split_row out]
  have i : (sectionOf s w α y).1 = _ := split_sec _ (fst y) s α
  have j : (sectionOf s w α y).2 = _ := split_sec _ (snd y) s α
  have t : S (sectionOf s w α y).1 = _ := split_sec _ (pu y (thaw hy)) s α
  change Price _ ((_,_) + ((sectionOf s w α y).1 - _ + _, _))
  have J : jump d s y (sectionOf s ξ α y) = -sectionOf s E α y :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (sliced.jump s hs α y (thaw hy)))
  rw [t,i,sub_self,zero_add,j,J,gauge s hs α y (thaw hy)]
  have cost : Price (q+τ/4) (sectionOf s (E-R) α y) := (step q b.stitch.fst y hy).slice s α
  rw [map_sub,Pi.sub_apply,Pi.sub_apply] at cost
  exact ⟨(show Price _ (_ + -_) from by rw [← sub_eq_add_neg, ← neg_sub]; exact cost.neg),
    Price.zero.add Price.zero⟩

theorem sea_close (D : Seat d c l) {g : Metrics}
    (h : NearMetric d c l (iceZone d) g) :
    Pat C singleP (τ/2) (fun θ => g θ - d.g) :=
  ((h.pat.sub (.soft (D.g_fringe _).right)).reprice (fun _ _ => h.near)).restrict sea_le

theorem kernel (D : Seat d c l) {g v ξ}
    (h : MetricKernelData d c l g v ξ p) :
    ∀ θ, ∀ x ∈ iceZone d, v θ x = 0 ∧ ξ θ x = 0 :=
  vanish D h.pat_v h.pat_ξ h.symm h.mean h.foam h.gauge h.sliced fun _ b _ hx =>
    variation (f := g) D hx (sea_close D h.base) b

theorem sliced_sub {U E ξ E' ξ'} (i : Sliced d U E ξ) (j : Sliced d U E' ξ') :
    Sliced d U (E-E') (ξ-ξ') where
  zero y hy := by rw [map_sub,Pi.sub_apply,i.zero y hy,j.zero y hy,sub_self]
  jump s hs θ x hx := by
    change _ + jump d s x (sectionOf s (ξ-ξ') θ x) = _
    rw [map_sub,map_sub,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,map_sub,
      sub_add_sub_comm]
    exact sub_eq_zero.mpr ((i.jump s hs θ x hx).trans (j.jump s hs θ x hx).symm)

theorem unique {f g E ξ g' E' ξ'} (D : Seat d c l)
    (i : Pieced d c l f g E ξ) (j : Pieced d c l f g' E' ξ') :
    ∀ θ, ∀ x ∈ iceZone d, g θ x = g' θ x ∧ E θ x = E' θ x ∧ ξ θ x = ξ' θ x := by
  suffices r : ∀ θ, ∀ x ∈ iceZone d, (g-g') θ x = 0 ∧ (ξ-ξ') θ x = 0 by
    have u θ x (hx : x ∈ iceZone d) : g θ x = g' θ x := sub_eq_zero.mp (r θ x hx).1
    intro θ x hx
    rw [i.ein θ x hx,j.ein θ x hx]
    exact ⟨u θ x hx,B_agree (mem_of_superset (D.ice_near hx) (fun _ => u θ _)),
      sub_eq_zero.mp (r θ x hx).2⟩
  have t : g-g' = (g-f)-(g'-f) := by abel
  refine vanish D (i.base.pat.sub j.base.pat) (i.pat.sub j.pat)
    (fun θ x hx => (i.base.symm θ x hx).sub (j.base.symm θ x hx)) ?_ ?_ ?_
    (sliced_sub i.sliced j.sliced) ?_
  · intro x hx
    rw [t,map_sub,Pi.sub_apply,i.mean x hx,j.mean x hx,sub_self]
  · intro θ x hx fx
    obtain ⟨a,-,b⟩ := i.boot θ x hx fx
    obtain ⟨e,-,u⟩ := j.boot θ x hx fx
    exact ⟨sub_eq_zero.mpr (a.trans e.symm),sub_eq_zero.mpr (b.trans u.symm)⟩
  · intro s hs θ x hx
    rw [t,map_sub,Pi.sub_apply,Pi.sub_apply,Matrix.sub_mulVec,
      i.gauge s hs θ x hx,j.gauge s hs θ x hx,sub_self]
  · intro q b x hx
    have cg := sea_close D i.base
    have cj := sea_close D j.base
    have r : Pat C singleP (max q (τ/2)) (g-g') := by
      rcases max_choice q (τ/2) with t|t
      · rwa [t]
      · rw [t]
        exact (cg.sub cj).congr fun _ _ _ _ _ => sub_sub_sub_cancel_right ..
    refine ((step (f := g') D hx cj r (le_max_right ..)).mono
      (add_le_add_left (le_max_left ..) _)).congr fun θ => ?_
    rw [Pi.sub_apply,add_sub_cancel,← i.ein θ x (thaw hx),← j.ein θ x (thaw hx)]
    rfl

/-! ## The residual slice estimate

Subtracting divergences at two metrics reveals a small coefficient
difference, times the jet of the residual. Here one metric is the
background. Its divergence operator on the slice has a left inverse
(up to the known soft part), so we can bootstrap.

This estimate takes place entirely on a sea; it works with further
retreat as well.
-/

local notation "Here" => d.booth.Sea e

open Letter

section

variable (D : Seat d c l) (t : e ∈ Season d)
include D t

theorem sea_sound : Sound soloPad (wet d c e) (fun _ => singleP) := D.fest.sea t

theorem sea_event (hx : x ∈ Here) : Here ∈ nhdsZ x :=
  near_aperture (D.belt t).cozy hx

theorem split_jet {F : Metrics} (j : Pat (wet d c e) singleP q F) (hx : x ∈ Here) (s θ) :
    bundle x (sectionOf s F θ) =
      sectionOf s (fun ρ y => bundle y (F ρ)) θ x := by
  symm
  have sound := sea_sound D t
  let pr1 : Bundle Mat →ₗ[K] Mat := LinearMap.fst ..
  refine Prod.ext (split_sec (v := F) pr1 (fun _ => rfl) s θ) (Prod.ext (funext fun i => ?_)
    (funext fun i => funext fun k => ?_))
  · let p : Bundle Mat →ₗ[K] Mat :=
      LinearMap.proj i ∘ₗ LinearMap.fst .. ∘ₗ LinearMap.snd ..
    change p _ = difZ _ _ _
    rw [j.difZ_sectionOf sound solo_ok hx]
    exact split_sec p (fun _ => rfl) _ _
  · let p : Bundle Mat →ₗ[K] Mat :=
      LinearMap.proj k ∘ₗ LinearMap.proj i ∘ₗ LinearMap.snd .. ∘ₗ LinearMap.snd ..
    let v : Vec := Pi.single k 1
    have jv := j.diff sound (show Price 0 v from by
      intro a; rw [show v a = _ from Pi.single_apply ..]; split
      · exact .one
      · exact .zero)
    have ev : (fun y => difZ (sectionOf s F θ) y v) =ᶠ[nhdsZ x]
        sectionOf s (fun ρ y => difZ (F ρ) y v) θ :=
      mem_of_superset (sea_event D t hx) fun _ hy => j.difZ_sectionOf sound solo_ok hy _ _ _
    change p _ = difZ (fun y => difZ (sectionOf s F θ) y v) _ _
    rw [difZ_congr ev,jv.difZ_sectionOf sound solo_ok hx]
    exact split_sec p (fun _ => rfl) _ _

theorem nominal {g E : Metrics} (m : NearMetric d c l Here g) (j : Pat (wet d c e) singleP q E)
    (hx : x ∈ Here) (pay : ∀ θ, Price p (resDiv omega (g θ) (E θ) x)) (s θ) :
    Price (min p (q+τ/3)) (resDiv omega d.g (sectionOf s E θ) x) := by
  let f := drope (E := K) x
  let a := bundle x d.g
  let u := applyDiv (f a)
  let v ρ := bundle x (E ρ)
  have sound := sea_sound D t
  have g0 := D.smooth (D.inland t hx)
  have stack := jet_stack sound j
  rw [resDiv_eq g0 ((j.sectionOf sound s).holAt sound solo_ok θ hx),split_jet D t j hx,map_sectionOf]
  suffices h : Decay (min p (q+τ/3)) (fun ρ => u (v ρ)) from h.slice s θ
  constructor
  · intro ρ
    let b := bundle x (g ρ)
    have gh := m.pat.holAt sound solo_ok ρ hx
    have pay' : Price p (applyDiv (f b) (v ρ)) := by
      have k := pay ρ
      rw [resDiv_eq gh (j.holAt sound solo_ok ρ hx)] at k
      exact k
    have diff : Price (τ/2-bLoss) (b-a) := by
      have cg : Pat (wet d c e) singleP (τ/2) (fun θ => g θ - d.g) :=
        (m.pat.sub (.soft (D.g_fringe _).right)).reprice fun _ _ => m.near
      exact bundle_sub gh g0 ▸ (jet_stack sound cg).price _ solo_ok ρ x hx
    have sleeve : Sleeve a f := (drope_tube D.sound).sleeve (D.inland t hx)
    have dv := sleeve.price_sub (diff.high (by rarith [D.huge])) diff
    have dq : Price (q-bLoss) (v ρ) := stack.price _ solo_ok ρ x hx
    have err := (price_applyDiv dv dq).mono (show q+τ/3 ≤ _ by rarith [D.huge])
    rw [map_sub,LinearMap.sub_apply] at err
    rw [← sub_sub_cancel (applyDiv (f b) (v ρ)) (u (v ρ))]
    exact (pay'.mono (min_le_left ..)).sub (err.mono (min_le_right ..))
  · exact (stack.torus sound solo_ok hx).lift.linear u

abbrev rack (d : Day) (s : Signal) := Waves.rRack (physical d) (d.stem s)

theorem rack_key (hs : s ≠ Signal.low) :
    BulkKey soloPad (wet d c e) (fun _ => singleP) s ∅ (rack d s) := by
  have k := D.fest.rack t hs
  rw [wash_phys,wash_vec] at k
  exact real_key (sea_sound D t) k fun hx hw =>
    Waves.Rack_twin (physical_nice D.toPass t hx)
      (Cal.niceV_zoom.mpr ((D.fest.stem t s).holAt (D.belt t).cozy hx)) (Cal.niceV_zoom.mpr hw)

theorem rack_price {F : Vec → Mat} {v} (hx : x ∈ Here) (hF : HolAt F x)
    (pair : ∀ y ∈ Here, F y + jump d s y (v y) = 0)
    (h : Price p (resDiv omega d.g F x)) :
    Price (p-1) (rack d s v x) := by
  have sym : (F x).IsSymm := by
    rw [eq_neg_of_add_eq_zero_left (pair x hx)]
    exact (jumped _).neg
  have i := D.inland t hx
  have o := D.oz i
  have nz := water hx
  have hi := (D.belt t).fringe_omega_inv_sea.price hx
  have m := Cal.niceM_zoom.mpr hF
  have e : resDiv omega d.g F x = omega x • divCov (physical d) (phys omega F) x :=
    divC_phys (Fintype.card_fin _) o nz (D.metric i) m sym
  have j := hi.smul h
  rw [e,inv_smul_smul₀ nz] at j
  have n := nice_phys o nz m
  have ev : (fun y => -phys omega F y) =ᶠ[nhdsZ x] Waves.rjump (physical d) (d.stem s) v := by
    filter_upwards [sea_event D t hx] with y hy
    rw [jump_scale,phys,eq_neg_of_add_eq_zero_left (pair y hy),smul_neg,neg_neg]
    rfl
  have L := divCov_linear (physical d)
  rw [rack,Waves.rRack,←L.congr n.neg ev, L.neg n]
  exact j.neg.mono (by unfold wallFee; rarith)

variable {g E : Metrics} {ξ : Vectors} (h : SliceData d c l (d.booth.Sea e) g E ξ p q)
include h

theorem boost {r : ℝ} (j : Pat (wet d c e) singleP r E) :
    ∀ θ, ∀ x ∈ Here,
      Price (min (p-τ) (r+τ/4)) (E θ x) ∧ Price (min (p-τ) (r+τ/4)) (ξ θ x) := by
  intro θ x hx
  have sound := sea_sound D t
  let a := min (p-τ) (r+τ/4)
  suffices pay : ∀ s, Price a (sectionOf s E θ x) ∧ Price a (sectionOf s ξ θ x) by
    rw [←sum_sectionOf_apply E θ x, ←sum_sectionOf_apply ξ θ x]
    exact ⟨.sum (fun s _ => (pay s).1), .sum (fun s _ => (pay s).2)⟩
  have left : a ≤ p-τ := min_le_left ..
  have right : a ≤ r+τ/4 := min_le_right ..
  intro s
  by_cases hs : s = .low
  · rw [hs,sectionOf_low (j.torus sound solo_ok hx),sectionOf_low (h.pat_ξ.torus sound solo_ok hx),
      h.sliced.zero x hx]
    exact ⟨(h.mean x hx).mono (by rarith [left,D.huge]), .zero⟩
  have jump_eq ρ y (hy : y ∈ Here) :
      sectionOf s E ρ y + jump d s y (sectionOf s ξ ρ y) = 0 :=
    h.sliced.jump s hs ρ y hy
  have pay ρ y (hy : y ∈ Here) : Price (min p (r+τ/3)-1) (rack d s (sectionOf s ξ ρ) y) :=
    rack_price D t hy ((j.sectionOf sound s).holAt sound solo_ok ρ hy) (jump_eq ρ)
      (nominal D t h.base j hy (fun _ => h.drain _ y hy) s ρ)
  have cost : Price a (sectionOf s ξ θ x) := by
    refine ((rack_key D t hs).bound solo_ok (h.pat_ξ.sectionOf sound s)
      ⟨h.pat_ξ.pure_sectionOf sound solo_ok s, fun _ _ _ f => f.elim⟩ pay θ x hx).mono ?_
    rcases min_choice p (r+τ/3) with hp|hp <;> rw [hp] <;> rarith [left,right,D.huge]
  rw [eq_neg_of_add_eq_zero_left (jump_eq θ x hx)]
  exact ⟨((jump_fringes D t s).price hx cost).neg.mono (by rarith),cost⟩

theorem slice :
    ∀ θ, ∀ x ∈ Here, Price (p-τ) (E θ x) ∧ Price (p-τ) (ξ θ x) := by
  obtain ⟨n,hn⟩ := Archimedean.arch (p-τ-q) (show 0 < τ/4 by rarith [D.huge])
  suffices ∀ n : ℕ, ∀ r, p-τ-r ≤ n • (τ/4) → Pat (wet d c e) singleP r E →
      ∀ θ, ∀ x ∈ Here, Price (p-τ) (E θ x) ∧ Price (p-τ) (ξ θ x) from
    this n q hn h.pat_E
  intro m
  induction m with
  | zero =>
    intro r hr j
    have k := boost D t h j
    rw [zero_smul] at hr
    rwa [min_eq_left (by rarith [hr,D.huge])] at k
  | succ m ih =>
    intro r hr j
    have k := boost D t h j
    rcases min_choice (p-τ) (r+τ/4) with a|a
    · rwa [a] at k
    rw [a] at k
    rw [succ_nsmul] at hr
    exact ih _ (by rarith [hr]) (j.reprice fun _ _ θ x hx => (k θ x hx).1)

end

end Warp

/-! ## Conclusion -/

theorem engine : Engine where
  create D h k := Warp.create D h k
  unique D i j := Warp.unique D i j
  conservation D h := Pieced.conservation D h
  kernel D h := Warp.kernel D h
  slice D t h := Warp.slice D t h

omit [Zoom] in
theorem theorem_response [SurfTheory] [SurfPool] : Respond.Theory where
  works h big v := works ⟨⟨h,big,v.ok⟩,v.visible⟩ engine
  joint h big v := joint ⟨⟨h,big,v.ok⟩,v⟩ engine

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Respond.theorem_response

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond
