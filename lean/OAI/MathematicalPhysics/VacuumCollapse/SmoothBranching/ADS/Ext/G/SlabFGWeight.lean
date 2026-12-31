module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG.SlabFGSheet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
The radial operator estimates. First the tangential Einstein equation,
then the gauge and divergence equations.

# Einstein variation estimates

Raw polynomial estimates and the rough operator bound. This includes
a scaled form of the weighted jet: each coordinate derivative paid for by
a factor of ω. Thus, even on the roughest meshing, we only pay the
Euler fee per derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealLinear TensorLinear

section
namespace SlabFG

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

open Cal WAction WAction.Raw

local notation "I" => Fin 4

/-! ## Algebraic estimates -/

section

variable {A A₀ : Type} [Reps A A₀] {P : Pad A}

private def weave (P : Pad A) : EE.Rel (A → K) (A → K) where
  r _ f _ := Fringe P 0 f
  mono h _ := h
  add h k := h.add k
  mul h k := (h.mul k).mono (zero_add _).ge
  neg h := h.neg
  zero := .zero
  one := .const .one
  half := by
    convert Fringe.const (P := P) half_price
    simp [EE.half]

private def bundle (f : A → MJ I K) : MJ I (A → K) :=
  (Matrix.of fun i j a => (f a).1 i j,
   fun k => Matrix.of fun i j a => (f a).2.1 k i j,
   fun k l => Matrix.of fun i j a => (f a).2.2 k l i j)

private def bundleState (f : A → State I K) : State I (A → K) :=
  (bundle (fun a => (f a).1), Matrix.of fun i j a => (f a).2.1 i j, fun a => (f a).2.2)

variable {f : A → MJ I K} {s : A → State I K} {p : ℝ}

private theorem weave_jet (h : Fringe P 0 f) :
    (weave P).jet 0 0 (bundle f) (bundle f) :=
  ⟨h.fst.entry, fun i => (h.snd.fst.apply i).entry,
    fun i j => ((h.snd.snd.apply i).apply j).entry⟩

private theorem weave_state (h : Fringe P 0 s) :
    (weave P).state 0 0 (bundleState s) (bundleState s) :=
  ⟨weave_jet h.fst, h.snd.fst.entry, h.snd.snd⟩

theorem fr_raw_B (h : Fringe P 0 s) : Fringe P 0 (fun a => Raw.B (s a)) := by
  have k := (weave P).T .ein (weave_state h)
  apply Fringe.matrix
  intro i j
  exact Fringe.congr (k i j) fun a _ =>
    congrFun (congrFun (map_T (Pi.evalRingHom _ a) .ein (bundleState s)) i) j

private theorem norm_linear
    {X Y X₀ Y₀ : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] [Reps X X₀]
    [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
    [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y] [Reps Y Y₀]
    [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
    {g : A → X} (hg : Fringe P p g)
    {L : A → X → Y} (lin : ∀ a, IsLinearMap K (L a))
    (hL : ∀ f : A → X, Fringe P 0 f → Fringe P 0 (fun a => L a (f a))) :
    Fringe P p (fun a => L a (g a)) := by
  have i := hL _ (((Fringe.const (ExactPrice.mon p).inv.price).smul hg).mono (neg_add_cancel p).ge)
  refine (((Fringe.const (ExactPrice.mon p).price).smul i).mono (add_zero p).ge).congr ?_
  intro a _
  beta_reduce
  rw [← (lin a).map_smul, smul_smul, mul_inv_cancel₀ (mon_pos p).ne', one_smul]

theorem fr_raw_dB (hs : Fringe P 0 s) (hf : Fringe P p f) :
    Fringe P p (fun a => Raw.dB (s a) (f a)) := by
  apply norm_linear hf (fun a => dT_linear .ein (s a))
  intro v hv
  have k := (weave P).dT .ein (weave_state hs) (weave_jet hv)
  apply Fringe.matrix
  intro i j
  exact Fringe.congr (k i j) fun a _ =>
    congrFun (congrFun
      (map_dT (Pi.evalRingHom _ a) .ein (bundleState s) (bundle v)) i) j

private theorem unwrap {m m' : MJ I (A → K)} {d p : ℕ}
    (h : (weave P).jet d p m m') :
    Fringe P 0 (fun a => mapJet (Pi.evalRingHom _ a) m) := by
  exact Fringe.pair (Fringe.matrix h.val) (Fringe.pair
    (Fringe.pi fun i => Fringe.matrix (h.first i))
    (Fringe.pi fun i => Fringe.pi fun j => Fringe.matrix (h.second i j)))

theorem fr_weight {u : A → K} {v : A → KV 4} {w : A → Sq 4 K}
    (hu : Fringe P 0 u) (hv : Fringe P 0 v) (hw : Fringe P 0 w) (hf : Fringe P p f) :
    Fringe P p (fun a => weight (u a) (v a) (w a) (f a)) := by
  apply norm_linear hf (fun a => weight_linear (u a) (v a) (w a))
  intro g hg
  have k := unwrap ((weave P).weight (q := 0)
    (dz := fun i a => v a i) (ddz := Matrix.of fun i j a => w a i j)
    (z' := 0) (dz' := 0) (ddz' := 0) hu hv.apply hw.entry (weave_jet hg))
  exact k.congr fun a _ => mapJet_weight (Pi.evalRingHom _ a) _ _ _ _

end

/-! ## Scaled operator -/

open EE.Spot

/-- Scaled input slots: ω times first derivatives and ω² times second. -/
def scaleJet (f : Field4) (x : KV 4) : MJ I K :=
  (f x, omega x • dm f x, omega x ^ 2 • ddm f x)

/-- Weighting map on scaled slots. -/
def reweight (x : KV 4) : MJ I K → MJ I K :=
  weight 1 (dz K omega x) (omega x • ddz K omega x)

/-- The Einstein operator acting on scaled slots. -/
def act (d : Day) (x : KV 4) (m : MJ I K) : Sq 4 K :=
  Raw.dB (data omega 0 d.g x) (reweight x m)

theorem act_linear (d : Day) (x : KV 4) : IsLinearMap K (act d x) := by
  unfold act reweight
  constructor
  · intro m n
    rw [(weight_linear ..).map_add]
    exact (dT_linear ..).map_add ..
  · intro a m
    rw [(weight_linear ..).map_smul]
    exact (dT_linear ..).map_smul ..

theorem reweight_eq (f : Field4) (x : KV 4) :
    reweight x (scaleJet f x) = wjet omega f x := by
  rw [wjet, Algebra.algebraMap_self_apply, reweight, jet, scaleJet]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · simp only [weight, Pi.smul_apply, one_smul]
  · simp only [weight, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    module

theorem act_eq (d : Day) (f : Field4) (x : KV 4) :
    act d x (scaleJet f x) = vary d f x := by
  rw [act, reweight_eq]
  rfl

/-! ## Operator bounds -/

variable {x : KV 4} {d : Day} {f : Field4}

theorem dz_dif (g : KV 4 → K) (x : KV 4) (i : I) :
    dz K g x i = difZ g x (Pi.single i 1) := rfl

theorem basis_price (i : I) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j
  rw [Pi.single_apply]
  split; exact .one; exact .zero

variable [Tools]

theorem dm_dif (hf : HolAt f x) (i : I) :
    dm f x i = difZ f x (Pi.single i 1) :=
  Matrix.ext fun j k => ((niceM_zoom.mpr hf).difZ_D i j k).symm

theorem ddm_dif (hf : HolAt f x) (i j : I) :
    ddm f x i j =
      difZ (fun y => difZ f y (Pi.single j 1)) x (Pi.single i 1) := by
  rw [ddm, dm_dif (niceM_zoom.mp (nice_dm (niceM_zoom.mpr hf) j))]
  apply difZ_congr
  exact hf.eventually.mono fun _ h => dm_dif h _

theorem ring_dz : Fringe ringMesh.pad 0 (dz K omega) :=
  Fringe.pi fun i => (ring_omega.diff ring_cozy (basis_price i)).mono (sub_zero _).ge

theorem ring_ddz : Fringe ringMesh.pad 0 (ddz K omega) :=
  Fringe.matrix fun i j =>
    ((ring_dz.apply j).diff ring_cozy (basis_price i)).mono (sub_zero _).ge

theorem dz_wall (hx : ExactPrice 0 (srad x)) (hz : z x = 0) :
    dz K omega x = inward x := by
  funext i
  rw [dz_dif, dif_omega hx, hz, K.cos_zero, one_mul, dotProduct_single, mul_one]

namespace Sheet

variable (h : Sheet d)
include h

theorem fr_dmg : Fringe (base.pad (ceiling d)) 0 (dm d.g) :=
  Fringe.pi fun i => (h.fr_dg (basis_price i)).congr fun _ hx =>
    (dm_dif (h.fr_g.holAt h.roof.cozy hx) _).symm

theorem fr_ddmg : Fringe (base.pad (ceiling d)) 0 (ddm d.g) :=
  Fringe.pi fun i => Fringe.pi fun j =>
    (h.fr_ddg (basis_price i) (basis_price j)).congr fun _ hx =>
      (ddm_dif (h.fr_g.holAt h.roof.cozy hx) _ _).symm

theorem fr_data : Fringe (base.pad (ceiling d)) 0 (data omega 0 d.g) :=
  (fr_weight h.fr_omega (ring_dz.restrict h.roof.ring) (ring_ddz.restrict h.roof.ring)
    (h.fr_g.pair (h.fr_dmg.pair h.fr_ddmg))).pair (h.fr_inv.pair .zero)

theorem fr_ein : Fringe (base.pad (ceiling d)) d.k (WAction.B omega d.g) :=
  (fr_raw_B h.fr_data).reprice fun _ hx => h.ein_price hx

end Sheet

variable {l : Lace} {s : Set (KV 4)} {p : ℝ}

theorem Reach.fr_act (h : Reach d l s) {m : KV 4 → MJ I K}
    (hm : Fringe (l.pad s) p m) :
    Fringe (l.pad s) p (fun x => act d x (m x)) :=
  fr_raw_dB (h.fr_data.restrict h.pad)
    (fr_weight (Fringe.const .one) (ring_dz.restrict h.ring)
      (((ring_omega.smul ring_ddz).restrict h.ring).mono (zero_add 0).ge) hm)

theorem Sheet.price_act (h : Sheet d) (hx : x ∈ ceiling d) {m : MJ I K} (hm : Price p m) :
    Price p (act d x m) :=
  (h.top.fr_act (Fringe.const hm)).price hx

theorem Brim.fr_dm (h : Brim l s) (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (p - l.c) (dm f) :=
  Fringe.pi fun i => (hf.diff h.cozy (basis_price i)).congr fun _ hx =>
    (dm_dif (hf.holAt h.cozy hx) _).symm

theorem Brim.fr_ddm (h : Brim l s) (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (p - l.c - l.c) (ddm f) :=
  Fringe.pi fun i => Fringe.pi fun j => (h.fr_dm ((h.fr_dm hf).apply j)).apply i

omit [Zoom] [Tools] in
theorem Lace.Fit.fee (f : l.Fit) : 0 ≤ l.fee :=
  f.r0.trans (le_max_left ..)

namespace Reach

variable (h : Reach d l s)
include h

theorem fr_first (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (p - l.fee) (fun x => omega x • dm f x) := by
  apply ((ring_omega.restrict h.ring).smul (h.fr_dm hf)).reprice
  intro x hx i
  beta_reduce
  rw [Pi.smul_apply, dm_dif (hf.holAt h.cozy hx), h.omega_chord (h.sub hx),
    mul_comm, mul_smul]
  exact ((h.fr_chord.price (h.sub hx)).smul (h.diff_price hf hx (basis_price i))).mono
    (zero_add _).ge

theorem fr_scale (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (p - 2 * l.fee) (scaleJet f) := by
  refine (hf.mono (by rlinear [h.fit.fee])).pair
    (((h.fr_first hf).mono (by rlinear [h.fit.fee])).pair ?_)
  apply (((ring_omega.restrict h.ring).pow 2).smul (h.fr_ddm hf)).reprice
  intro x hx i j
  beta_reduce
  rw [Pi.smul_apply, Pi.smul_apply, ddm_dif (hf.holAt h.cozy hx),
    h.omega_chord (h.sub hx), mul_comm (z x), mul_pow, mul_smul]
  exact (((h.fr_chord.price (h.sub hx)).pow 2).smul
    (h.diff_price₂ hf hx (basis_price i) (basis_price j))).mono (by rw [mul_zero, zero_add])

theorem fr_vary (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (p - 2 * l.fee) (vary d f) :=
  (h.fr_act (h.fr_scale hf)).congr fun x _ => act_eq d f x

end Reach

/-! ## Tangential decode -/

def readout (d : Day) (x : KV 4) := decode (inward x) (d.g x) (chord x)

def test (d : Day) (f : Field4) (x : KV 4) := readout d x (vary d f x)

section
omit [Tools]

theorem readout_linear (d : Day) (x : KV 4) : IsLinearMap K (readout d x) :=
  ⟨fun _ _ => decode_add .., fun _ _ => decode_smul ..⟩

section

variable {A A₀ B B₀ : Type} [Reps A A₀] [Reps B B₀] [Prices B] [Arcs B] {P : Pad A} {g : A → B}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe.zleft (h : Fringe P (0+p) g) : Fringe P p g :=
  h.mono (zero_add p).ge

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe.zright (h : Fringe P (p+0) g) : Fringe P p g :=
  h.mono (add_zero p).ge

variable {u v : A → KV 4} {a b : A → Sq 4 K}

theorem price_Id : Price 0 (1 : Sq 4 K) := by
  intro i j
  rw [Matrix.one_apply]
  split; exact .one; exact .zero

theorem price_two : Price 0 (2 : K) := by zprice []

theorem fr_bar (hu : Fringe P 0 u) : Fringe P 0 (fun x => bar (u x)) :=
  (Fringe.const price_Id).sub (hu.vecMulVec hu).zleft

theorem fr_face (hu : Fringe P 0 u) (ha : Fringe P p a) :
    Fringe P p (fun x => face (u x) (a x)) :=
  (((fr_bar hu).matMul ha).zleft.matMul (fr_bar hu)).zright

theorem fr_chin (hu : Fringe P 0 u) (ha : Fringe P p a) :
    Fringe P p (fun x => chin (u x) (a x)) :=
  (ha.mulVec hu).zright.sub
    ((((Fringe.const half_price).mul
      (hu.dot (ha.mulVec hu).zright).zleft).zleft.smul hu).zright)

theorem fr_sym (hu : Fringe P 0 u) (hv : Fringe P p v) :
    Fringe P p (fun x => EE.sym (u x) (v x)) :=
  (hu.vecMulVec hv).zleft.add (hv.vecMulVec hu).zright

theorem fr_pair {q : ℝ} (ha : Fringe P p a) (hb : Fringe P q b) :
    Fringe P (p+q) (fun x => EE.pair (a x) (b x)) :=
  Fringe.sum fun i _ => Fringe.sum fun j _ => (ha.entry i j).mul (hb.entry i j)

end

end

namespace Reach

variable (h : Reach d l s)
include h

theorem fr_ispeed : Fringe (l.pad s) 0 (fun x => (speed (inward x) (d.g x))⁻¹) := by
  have pf := (h.fr_inward.dot (((h.fr_inv.restrict h.pad).mulVec h.fr_inward).zleft)).zleft
  exact (pf.inv fun _ hx => (h.speed_exact (h.sub hx)).low).mono (neg_zero).ge

theorem fr_ichord : Fringe (l.pad s) 0 (fun x => (chord x)⁻¹) :=
  ((h.fr_chord.inv fun _ hx => (h.chord_exact hx).low).restrict h.pad).mono (neg_zero).ge

theorem fr_screen : Fringe (l.pad s) 0 (fun x => screen (inward x) (d.g x)) := by
  have i := h.fr_inv.restrict h.pad
  have u := (i.mulVec h.fr_inward).zleft
  exact i.sub (h.fr_ispeed.smul (u.vecMulVec u).zleft).zleft

theorem fr_readout (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) p (fun x => readout d x (f x)) := by
  have c := ((Fringe.const half_price).mul (fr_pair h.fr_screen hf).zleft).zleft
  have b := fr_face h.fr_inward (hf.sub (c.smul (h.fr_g.restrict h.pad)).zright)
  have a := ((Fringe.const price_two.neg).mul ((h.fr_ichord.pow 2).mono (mul_zero _).ge)).zleft
  exact ((a.mul h.fr_ispeed).zleft.smul b).zleft

theorem fr_test (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (p - 2 * l.fee) (test d f) :=
  h.fr_readout (h.fr_vary hf)

end Reach

namespace Sheet

variable (h : Sheet d) {a : Sq 4 K}
include h

theorem price_readout (hx : x ∈ ceiling d) (ha : Price p a) :
    Price p (readout d x a) :=
  (h.top.fr_readout (Fringe.const ha)).price hx

theorem readout_zero (hx : x ∈ ceiling d) :
    readout d x a = 0 ↔ face (inward x) a = 0 :=
  decode_zero_iff (h.metric hx) (h.speed_exact hx).ne_zero (h.chord_exact hx).ne_zero _

theorem nice_omega (hx : x ∈ ceiling d) : nice omega x :=
  h.fr_omega.holAt h.roof.cozy hx

theorem flat_readout (hx : x ∈ ceiling d) (ha : a.IsSymm) :
    Flat (inward x) (readout d x a) :=
  flat_decode (inward_dot (h.roof.exact hx)) (h.metric hx).isSymm _ ha

theorem symm_vary (hx : x ∈ ceiling d) (hf : SymAt f x) : (vary d f x).IsSymm :=
  (WAction.Theory.regular (Fintype.card_fin _) (h.nice_omega hx)
    (h.isMetricAt hx)).symm_dT _ _ hf

theorem flat_test (hx : x ∈ ceiling d) (hf : SymAt f x) :
    Flat (inward x) (test d f x) :=
  h.flat_readout hx (h.symm_vary hx hf)

end Sheet

/-! ## Local linearity -/

open Filter

theorem Brim.sym (b : Brim l s) (hf : Fringe (l.pad s) p f)
    (k : ∀ y ∈ s, (f y).IsSymm) (hx : x ∈ s) : SymAt f x :=
  ⟨niceM_zoom.mpr (hf.holAt b.cozy hx), (b.evs hx).mono k⟩

section

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C]

structure Local (T : (KV 4 → B) → KV 4 → C) (x : KV 4) : Prop where
  congr {f g : KV 4 → B} : HolAt f x → f =ᶠ[nhdsZ x] g → T f x = T g x
  add {f g : KV 4 → B} : HolAt f x → HolAt g x → T (f + g) x = T f x + T g x
  smul {f : KV 4 → B} : HolAt f x → ∀ a : K, T (a • f) x = a • T f x

variable {T : (KV 4 → B) → KV 4 → C} {f g : KV 4 → B}

omit [Tools] [Prices B] [Cart B] in
theorem Local.zero (L : Local T x) : T 0 x = 0 := by
  simpa only [zero_smul] using L.smul (f := 0) (.const _) 0

omit [Tools] in
theorem Local.sub (L : Local T x) (hf : HolAt f x) (hg : HolAt g x) :
    T (f - g) x = T f x - T g x := by
  rw [eq_sub_iff_add_eq, ← L.add (f := f - g) (hf.sub hg) hg, sub_add_cancel]

variable {R : Type} [Reps B R]

omit [Cart B] in
theorem Local.eq (L : Local T x) (b : Brim l s) (hf : Fringe (l.pad s) p f)
    (hx : x ∈ s) (e : EqOn f g s) :
    T f x = T g x :=
  L.congr (hf.holAt b.cozy hx) ((b.evs hx).mono fun _ hy => e hy)

end

theorem locally_vary (d : Day) : Local (vary d) x where
  congr hf := (dT_slot ..).congr (niceM_zoom.mpr hf)
  add hf hg := (dT_slot ..).add (niceM_zoom.mpr hf) (niceM_zoom.mpr hg)
  smul hf a := (dT_slot ..).smul a (niceM_zoom.mpr hf)

theorem locally_test (d : Day) : Local (test d) x where
  congr hf e := congrArg (readout d x) ((locally_vary d).congr hf e)
  add hf hg := by
    unfold test
    rw [(locally_vary d).add hf hg, (readout_linear ..).map_add]
  smul hf a := by
    unfold test
    rw [(locally_vary d).smul hf a, (readout_linear ..).map_smul]

/-! ## Normal slots and sharp radial estimate -/

/-- Pure normal model for the scaled jet. -/
def modelJet (x : KV 4) (a b c : Sq 4 K) : MJ I K :=
  (a, fun i => (chord x * inward x i) • b,
   fun i j => (chord x ^ 2 * (inward x i * inward x j)) • c)

variable {a b c : Sq 4 K}

omit [Tools] in
theorem model_sub (x : KV 4) (a b c c' : Sq 4 K) :
    modelJet x a b c - modelJet x a b c' = modelJet x 0 0 (c - c') := by
  refine Prod.ext (sub_self a) (Prod.ext (funext fun i => ?_) (funext fun _ => funext fun _ => ?_))
  · simp only [modelJet, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, sub_self, smul_zero]
  · exact (smul_sub ..).symm

namespace Sheet

variable (h : Sheet d)
include h

theorem model_principal (hx : x ∈ ceiling d) (hc : Flat (inward x) c) :
    readout d x (act d x (modelJet x 0 0 c)) = c := by
  have e : reweight x (modelJet x 0 0 c) =
      (0, 0, EE.plane (inward x) ((-(chord x ^ 2)) • c)) := by
    simp only [reweight, weight, modelJet, smul_zero, sub_zero, add_zero, one_pow, one_smul]
    refine Prod.ext rfl (Prod.ext rfl (funext fun _ => funext fun _ => ?_))
    dsimp only
    rw [EE.plane, smul_smul, neg_mul_neg, mul_comm (chord x ^ 2)]
  rw [act, e]
  exact decode_plane (inward_dot (h.roof.exact hx)) (h.metric hx)
    (h.speed_exact hx).ne_zero (h.chord_exact hx).ne_zero hc _ _

theorem model_wall (hx : x ∈ ceiling d) (hz : z x = 0)
    (ha : Flat (inward x) a) (hb : Flat (inward x) b) :
    readout d x (act d x (modelJet x a b ((2:K) • b))) = 0 := by
  have e u v : reweight x (modelJet x u v ((2:K) • v)) = rootJet (inward x) u v := by
    rw [reweight, dz_wall (h.roof.exact hx) hz, omega_wall hz, zero_smul, modelJet,
      h.chord_wall hx hz, weight, rootJet]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
    · dsimp only; module
    · dsimp only; rw [Matrix.zero_apply]; module
  have ej : scaleJet d.g x = modelJet x (d.g x) 0 ((2:K) • 0) := by
    simp only [scaleJet, modelJet, omega_wall hz, sq, zero_mul, zero_smul, smul_zero]
    rfl
  have unit := inward_dot (h.roof.exact hx)
  rw [h.readout_zero hx, act, data, ← reweight_eq, ej, e, e, Pi.zero_apply,
    dB_root unit (h.metric hx) (h.normal_wall hz) ha.symm ha.ker hb.symm hb.ker,
    face_smul]
  have f : face (inward x) (Matrix.vecMulVec (inward x) (inward x)) = 0 := by
    tensor_linear unfolding [face] [bar_kills unit]
  rw [f, smul_zero]

theorem model_cost {v : ℝ} (hx : x ∈ ceiling d) (hz : Price v (z x))
    (ha : Flat (inward x) a) (hb : Flat (inward x) b) (hc : Flat (inward x) c)
    (pa : Price p a) (pb : Price p b) :
    Price (p + v - σG)
      (readout d x (act d x (modelJet x a b c)) - (c - (2:K) • b)) := by
  have mod : Fringe (base.pad (ceiling d)) p (fun y => modelJet y a b ((2:K) • b)) := by
    have e := h.roof.fr_inward
    refine (Fringe.const pa).pair (.pair (.pi fun i => ?_) (.pi fun i => .pi fun j => ?_))
    · exact ((h.fr_chord.mul (e.apply i)).zleft.smul (Fringe.const pb)).zleft
    · have f := (h.fr_chord.pow 2).mono (mul_zero _).ge
      exact ((f.mul ((e.apply i).mul (e.apply j)).zleft).zleft.smul
        (Fringe.const ((price_two.smul pb).mono (zero_add p).ge))).zleft
  have q := h.freeze hx (h.top.fr_readout (h.top.fr_act mod)) hz
  have i := h.roof.inward_set hx h.roof.zero
  rw [h.model_wall (h.roof.zero.set hx) (h.roof.z_set hx h.roof.zero) (i.symm ▸ ha)
    (i.symm ▸ hb), sub_zero] at q
  rw [← h.model_principal hx (hc.sub (hb.smul (2:K))), ← model_sub x a b,
    (act_linear ..).map_sub, (readout_linear ..).map_sub, sub_sub_cancel]
  exact q

end Sheet

/-! ## Flat slots -/

def plaque (e : KV 4) (a : Sq 4 K) : Sq 4 K := face e (evenM a)

def Levelled (s : Set (KV 4)) (f : Field4) := ∀ x ∈ s, Flat (inward x) (f x)

section
omit [Tools]

variable {e : KV 4}

theorem even_symm (a : Sq 4 K) : (evenM a).IsSymm :=
  (show (a + aᵀ).IsSymm by rw [Matrix.IsSymm, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]).smul _

theorem even_eq (ha : a.IsSymm) : evenM a = a := by
  rw [evenM, ha.eq, ← two_smul K a, inv_smul_smul₀ two_ne_zero]

theorem flat_plaque (he : e ⬝ᵥ e = 1) (a : Sq 4 K) : Flat e (plaque e a) :=
  flat_face he (even_symm a)

theorem Flat.plaque (ha : Flat e a) : plaque e a = a := by
  unfold SlabFG.plaque
  rw [even_eq ha.symm, ha.face]

theorem plaque_linear (e : KV 4) : IsLinearMap K (plaque e) := by
  unfold plaque evenM
  constructor
  · intro a b
    rw [Matrix.transpose_add, add_add_add_comm, smul_add, face_add]
  · intro t a
    rw [Matrix.transpose_smul, ← smul_add, smul_comm, face_smul]

end

theorem Brim.fr_plaque (h : Brim l s) (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) p (fun y => plaque (inward y) (f y)) :=
  fr_face h.fr_inward ((Fringe.const half_price).smul (hf.add hf.transpose)).zleft

section
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
variable {u : KV 4 → B}

theorem rad_linear {L : KV 4 → B → C} (hx : ExactPrice 0 (srad x))
    (lin : IsLinearMap K (L (inward x))) (price : ∀ ⦃p : ℝ⦄ ⦃b⦄, Price p b →
      Price p (L (inward x) b))
    (hf : HolAt u x) :
    rad (fun y => L (inward y) (u y)) x = L (inward x) (rad u x) := by
  apply HasDifZ.difZ
  intro p
  obtain ⟨r, hr⟩ := hf.hasDifZ (inward x) p
  refine ⟨max 1 r, fun t ht hn => ?_⟩
  beta_reduce
  rw [(line_high hx (ht.high (zero_lt_one.trans_le (le_max_left ..)))).2,
    ← lin.map_sub, ← lin.map_smul, ← lin.map_sub]
  exact price (hr t (ht.mono (le_max_right ..)) hn)

end

theorem Brim.rad_plaque (h : Brim l s) (hf : Fringe (l.pad s) p f) (hx : x ∈ s) :
    rad (fun y => plaque (inward y) (f y)) x = plaque (inward x) (rad f x) :=
  rad_linear (h.exact hx) (plaque_linear _) (fun _ _ pa => (h.fr_plaque (.const pa)).price hx)
    (hf.holAt h.cozy hx)

theorem Levelled.rad (lev : Levelled s f) (h : Brim l s) (hf : Fringe (l.pad s) p f) :
    Levelled s (rad f) := by
  intro x hx
  have e : SlabFG.rad (fun y => plaque (inward y) (f y)) x = SlabFG.rad f x :=
    difZ_congr ((h.evs hx).mono fun _ hy => (lev _ hy).plaque) _
  rw [← e, h.rad_plaque hf hx]
  exact flat_plaque (inward_dot (h.exact hx)) _

/-! ## Estimate -/

def second (f : Field4) (x : KV 4) : Sq 4 K :=
  z x ^ 2 • rad (rad f) x

/-- (D−3)D. -/
def ind (f : Field4) (x : KV 4) : Sq 4 K :=
  second f x - (2:K) • eul f x

namespace Reach

variable (h : Reach d l s) {q q' v : ℝ}
include h

theorem jet_cost (hx : x ∈ s) (hf : Fringe (l.pad s) p f)
    (hz : Price v (z x)) (hf₀ : Level l x q f)
    (hf₁ : Level l x q' (rad f)) (r : q' ≤ q - l.r) (zq : q' ≤ q - v) :
    Price (q' + 2*v - l.r)
      (scaleJet f x - modelJet x (f x) (eul f x) (second f x)) := by
  have hol := hf.holAt h.cozy hx
  have ch := h.omega_chord (h.sub hx)
  have po : Price v (omega x) :=
    ch.symm ▸ (hz.mul (h.chord_exact (h.sub hx)).price).mono (add_zero _).ge
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · change Price _ (f x - f x)
    rw [sub_self]; exact .zero
  · rw [scaleJet, modelJet]
    dsimp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Pi.smul_apply]
    rw [dm_dif hol, eul, smul_smul, mul_right_comm, mul_comm (chord x) (z x),
      ← ch, mul_smul, ← smul_sub]
    have k := tang_price h.toBrim hf hx hf₀ (basis_price i)
    rw [dotProduct_single, mul_one] at k
    exact (po.smul k).mono (by rlinear [zq])
  · rw [scaleJet, modelJet]
    dsimp only [Prod.snd_sub, Pi.sub_apply, Pi.smul_apply]
    rw [ddm_dif hol, second, smul_smul, mul_right_comm, ← mul_pow,
      mul_comm (chord x) (z x), ← ch, mul_smul, ← smul_sub]
    have k := tang_price₂ h.toBrim hf hx hf₀ hf₁ r (basis_price i) (basis_price j)
    rw [dotProduct_single, mul_one, dotProduct_single, mul_one] at k
    exact ((po.pow 2).smul k).mono (by norm_num; rlinear [])

/-- Sharp radial estimate for the tangential Einstein operator in radial gauge. -/
theorem sharp_test (hx : x ∈ s) (hf : Fringe (l.pad s) p f) (lev : Levelled s f)
    (hz : Price v (z x)) (hf₀ : Level l x q f)
    (hf₁ : Level l x q' (rad f)) (r : q' ≤ q - l.r) (zq : q' ≤ q - v) :
    Price (q' + 2*v - l.r) (test d f x - ind f x) := by
  have e := h.sub hx
  have k := h.price_readout e (h.price_act e (h.jet_cost hx hf hz hf₀ hf₁ r zq))
  rw [(act_linear ..).map_sub, act_eq, (readout_linear ..).map_sub] at k
  rw [test, ← sub_add_sub_cancel _ (readout d x (act d x
    (modelJet x (f x) (eul f x) (second f x))))]
  apply k.add
  have b := h.toBrim
  have lev₁ := lev.rad b hf
  have lev₂ := lev₁.rad b (fr_rad b hf)
  have pc : Price (v + q') (eul f x) := hz.smul hf₁.price
  exact (h.model_cost e hz (lev _ hx) ((lev₁ _ hx).smul _) ((lev₂ _ hx).smul _)
    (hf₀.price.mono (by rlinear [zq])) pc).mono (by rlinear [h.rate])

end Reach

end SlabFG
end

/-!
# Radial gauge operator

We parameterize compact gauge with a vector field v, the physical
vector field being zv. The gauge variation aims especially to correct
slots involving a radial component. So we look at its 'chin' component,
raised using g to undo the principal coefficient.
-/

section
namespace SlabFG

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

open Cal WAction EE.Spot

local notation "I" => Fin 4

abbrev Arrow := KV 4 → KV 4

def button (d : Day) (x : KV 4) (a : Sq 4 K) : KV 4 :=
  (d.g x)⁻¹ *ᵥ chin (inward x) a

/-- Correction factor from conformal scaling. -/
def tilt (x : KV 4) (a : KV 4) := (chord x)⁻¹ * (a ⬝ᵥ dz K omega x)

/-- Infinitesimal gauge action at x on covariant field data (h,k), k = z dh,
when v has value a and z dv = b. -/
def tug (x : KV 4) (a : KV 4) (b : I → KV 4) (h : Sq 4 K) (k : I → Sq 4 K) :=
  EE.lieCov a (fun i => inward x i • a + b i) h k - (2 * tilt x a) • h

def swing (v : Arrow) (h : Field4) : Field4 := fun x =>
  tug x (v x) (z x • dv v x) (h x) (z x • dm h x)

def gauge (d : Day) (v : Arrow) := swing v d.g

def grab (d : Day) (v : Arrow) : Arrow := fun x => button d x (gauge d v x)

theorem button_linear (d : Day) (x : KV 4) : IsLinearMap K (button d x) := by
  unfold button
  exact ⟨fun _ _ => by rw [chin_add, Matrix.mulVec_add],
    fun _ _ => by rw [chin_smul, Matrix.mulVec_smul]⟩

variable {x : KV 4} {d : Day} {l : Lace} {s : Set (KV 4)} {p q : ℝ}
  {a : KV 4} {b : I → KV 4} {v : Arrow} {f : Field4}

section
variable (x) (a a' : KV 4) (b b' : I → KV 4) (m : Sq 4 K) (k : I → Sq 4 K)

theorem tug_add : tug x (a + a') (b + b') m k = tug x a b m k + tug x a' b' m k := by
  tensor_linear unfolding [tug, tilt, EE.lieCov]

theorem tug_sub : tug x (a - a') (b - b') m k = tug x a b m k - tug x a' b' m k := by
  rw [eq_sub_iff_add_eq, ← tug_add, sub_add_cancel, sub_add_cancel]

theorem tug_smul (c : K) : tug x (c • a) (c • b) m k = c • tug x a b m k := by
  tensor_linear unfolding [tug, tilt, EE.lieCov]

theorem tug_symm (hm : m.IsSymm) (hk : ∀ i, (k i).IsSymm) : (tug x a b m k).IsSymm := by
  have ek : (fun i => (k i)ᵀ) = k := funext hk
  unfold Matrix.IsSymm
  tensor_linear unfolding [tug, EE.lieCov] [hm.eq, ek]

theorem tug_bottom : tug x a b 0 0 = 0 := by
  tensor_linear unfolding [tug, EE.lieCov]

end

variable [Tools]

theorem locally_gauge (d : Day) : Local (gauge d) x where
  congr hv e := by
    rw [gauge, gauge, swing, swing, dv_congr (niceV_zoom.mpr hv) e, hood_self e]
  add hv hw := by
    rw [gauge, gauge, gauge, swing, swing, swing, Pi.add_apply,
      show dv (_ + _) x = _ from dv_add (niceV_zoom.mpr hv) (niceV_zoom.mpr hw),
      smul_add, tug_add]
  smul hv c := by
    rw [gauge, gauge, swing, swing, Pi.smul_apply,
      show dv (_ • _) x = _ from dv_const_smul c (niceV_zoom.mpr hv),
      smul_comm, tug_smul]

theorem locally_grab (d : Day) : Local (grab d) x where
  congr hv e := congrArg (button d x) ((locally_gauge d).congr hv e)
  add hv hw := by
    rw [grab, grab, grab, (locally_gauge d).add hv hw, (button_linear ..).map_add]
  smul hv c := by
    rw [grab, grab, (locally_gauge d).smul hv c, (button_linear ..).map_smul]

theorem dv_dif (hv : HolAt v x) (i : I) : dv v x i = difZ v x (Pi.single i 1) :=
  funext fun j => ((niceV_zoom.mpr hv).difZ_D i j).symm

theorem Brim.fr_zdv (h : Brim l s) (hv : Fringe (l.pad s) p v) :
    Fringe (l.pad s) (p - l.fee) (fun x => z x • dv v x) := by
  apply Fringe.pi
  intro i
  have k := h.fr_z.smul (hv.diff h.cozy (basis_price i))
  exact (k.reprice (fun _ hx => h.diff_price hv hx (basis_price i))).congr fun x hx => by
    beta_reduce
    rw [Pi.smul_apply, dv_dif (hv.holAt h.cozy hx)]

namespace Reach

variable (h : Reach d l s)
include h

theorem fr_button (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) p (fun x => button d x (f x)) :=
  ((h.fr_inv.restrict h.pad).mulVec (fr_chin h.fr_inward hf)).zleft

theorem fr_tilt (hv : Fringe (l.pad s) p v) :
    Fringe (l.pad s) p (fun x => tilt x (v x)) :=
  (h.fr_ichord.mul (hv.dot (ring_dz.restrict h.ring)).zright).zleft

theorem fr_tug {B : KV 4 → I → KV 4} {k : KV 4 → I → Sq 4 K}
    (hv : Fringe (l.pad s) p v) (hb : Fringe (l.pad s) p B)
    (hf : Fringe (l.pad s) q f) (hk : Fringe (l.pad s) q k) :
    Fringe (l.pad s) (p+q) (fun x => tug x (v x) (B x) (f x) (k x)) := by
  have e i := ((h.fr_inward.apply i).smul hv).zleft.add (hb.apply i)
  refine Fringe.sub (Fringe.matrix fun i j => ?_)
    (((Fringe.const price_two).mul (h.fr_tilt hv)).zleft.smul hf)
  exact Fringe.sum (s := Finset.univ) fun a _ =>
    (((hv.apply a).mul ((hk.apply a).entry i j)).add
      (((e i).apply a).mul (hf.entry a j))).add (((e j).apply a).mul (hf.entry i a))

theorem fr_tug_g {B : KV 4 → I → KV 4} (hv : Fringe (l.pad s) p v)
    (hb : Fringe (l.pad s) p B) :
    Fringe (l.pad s) p (fun x => tug x (v x) (B x) (d.g x) (z x • dm d.g x)) :=
  (h.fr_tug hv hb (h.fr_g.restrict h.pad)
    (h.fr_z.smul (h.fr_dmg.restrict h.pad)).zleft).zright

theorem fr_gauge (hv : Fringe (l.pad s) p v) :
    Fringe (l.pad s) (p - l.fee) (gauge d v) :=
  h.fr_tug_g (hv.mono (sub_le_self _ h.fit.fee)) (h.fr_zdv hv)

theorem fr_grab (hv : Fringe (l.pad s) p v) :
    Fringe (l.pad s) (p - l.fee) (grab d v) :=
  h.fr_button (h.fr_gauge hv)

theorem fr_zdm (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (p - l.fee) (fun x => z x • dm f x) := by
  apply (h.fr_z.smul (h.fr_dm hf)).reprice
  intro x hx i
  beta_reduce
  rw [Pi.smul_apply, dm_dif (hf.holAt h.cozy hx)]
  exact h.diff_price hf hx (basis_price i)

theorem fr_swing (hv : Fringe (l.pad s) p v) (hf : Fringe (l.pad s) q f) :
    Fringe (l.pad s) (p + q - 2*l.fee) (swing v f) :=
  (h.fr_tug (hv.mono (sub_le_self _ h.fit.fee)) (h.fr_zdv hv)
    (hf.mono (sub_le_self _ h.fit.fee)) (h.fr_zdm hf)).mono (by rlinear [])

end Reach

/-! ## Principal radial symbol and sharp estimate -/

namespace Sheet

variable (h : Sheet d)
include h

theorem symm_gauge (hx : x ∈ ceiling d) (v : Arrow) :
    (gauge d v x).IsSymm :=
  tug_symm _ _ _ _ _ (h.cloth.symm _) fun i => ((h.isMetricAt hx).jet.d_symm i).smul (z x)

theorem unbutton (hx : x ∈ ceiling d) (m : Sq 4 K) :
    d.g x *ᵥ button d x m = chin (inward x) m := by
  rw [button, Matrix.mulVec_mulVec, (h.metric hx).mul_inv, Matrix.one_mulVec]

theorem flat_button (hx : x ∈ ceiling d) {m : Sq 4 K} (hm : m.IsSymm)
    (he : button d x m = 0) : Flat (inward x) m :=
  flat_of_chin (inward_dot (h.roof.exact hx)) hm
    (by rw [← h.unbutton hx, he, Matrix.mulVec_zero])

theorem price_button (hx : x ∈ ceiling d) {m : Sq 4 K} (hm : Price p m) :
    Price p (button d x m) :=
  (h.top.fr_button (Fringe.const hm)).price hx

theorem tug_principal (hx : x ∈ ceiling d) (a : KV 4) :
    button d x (tug x 0 (fun i => inward x i • a) (d.g x) (z x • dm d.g x)) = a := by
  have e : tug x 0 (fun i => inward x i • a) (d.g x) (z x • dm d.g x) =
      EE.sym (inward x) (d.g x *ᵥ a) := by
    tensor_linear unfolding [tug, EE.lieCov, tilt, EE.sym] [(h.metric hx).isSymm.eq]
  rw [button, e, chin_sym (inward_dot (h.roof.exact hx)),
    Matrix.mulVec_mulVec, (h.metric hx).inv_mul, Matrix.one_mulVec]

theorem normal_inv (hx : x ∈ ceiling d) (hz : z x = 0) :
    (d.g x)⁻¹ *ᵥ inward x = inward x := by
  calc
    _ = (d.g x)⁻¹ *ᵥ (d.g x *ᵥ inward x) := by rw [h.normal_wall hz]
    _ = _ := by rw [Matrix.mulVec_mulVec, (h.metric hx).inv_mul, Matrix.one_mulVec]

theorem tug_wall (hx : x ∈ ceiling d) (hz : z x = 0) (a : KV 4) :
    button d x (tug x a 0 (d.g x) (z x • dm d.g x)) = bar (inward x) *ᵥ a := by
  have e : tilt x a = a ⬝ᵥ inward x := by
    rw [tilt, h.chord_wall hx hz, inv_one, one_mul, dz_wall (h.roof.exact hx) hz]
  rw [tug, e, hz, zero_smul]
  tensor_linear unfolding [button, chin, EE.lieCov, bar]
    [(h.metric hx).isSymm.eq, (h.metric hx).inv_mul,
      inward_dot (h.roof.exact hx), h.normal_wall hz, h.normal_inv hx hz]

theorem tug_cost {w : ℝ} (hx : x ∈ ceiling d) (hz : Price w (z x)) (ha : Price q a) :
    Price (q + w - σG) (button d x (tug x a 0 (d.g x) (z x • dm d.g x)) -
      bar (inward x) *ᵥ a) := by
  have k := h.freeze hx (h.top.fr_button (h.top.fr_tug_g (Fringe.const ha) .zero)) hz
  rw [h.tug_wall (h.roof.zero.set hx) (h.roof.z_set hx h.roof.zero),
    h.roof.inward_set hx h.roof.zero] at k
  exact k

end Sheet

theorem Reach.sharp_grab {w : ℝ} (h : Reach d l s) (hx : x ∈ s)
    (hv : Fringe (l.pad s) p v) (hz : Price w (z x)) (lev : Level l x q v) :
    Price (q + w - l.r) (grab d v x - (eul v x + bar (inward x) *ᵥ v x)) := by
  have e := h.sub hx
  have a := h.tug_cost e hz lev.price
  have dv' : Price (q + w - l.r)
      (z x • dv v x - fun i => inward x i • eul v x) := by
    intro i
    rw [Pi.sub_apply, Pi.smul_apply, eul, dv_dif (hv.holAt h.cozy hx),
      smul_comm _ (z x), ← smul_sub]
    have k := tang_price h.toBrim hv hx lev (basis_price i)
    rw [dotProduct_single, mul_one] at k
    exact (hz.smul k).mono (by rlinear [])
  have b := (h.fr_button (h.fr_tug_g .zero (Fringe.const dv'))).price hx
  rw [grab, gauge, swing, ← sub_add_sub_cancel _
    (eul v x + button d x (tug x (v x) 0 (d.g x) (z x • dm d.g x)))]
  rw [add_sub_add_left_eq_sub]
  refine Price.add ?_ (a.mono (by rlinear [h.rate]))
  rw [← h.tug_principal e (eul v x), ← (button_linear ..).map_add,
    ← (button_linear ..).map_sub, ← tug_add, ← tug_sub, zero_add, add_zero, sub_self]
  exact b

/-! ## Gauge and Einstein -/

theorem swing_lie (hx : ExactPrice 0 (srad x)) (hv : HolAt v x) (f : Field4) :
    swing v f x =
      wLie .ein (fun y => z y • v y) (fun y => tilt y (v y)) f x := by
  have e : dv (fun y => z y • v y) x =
      (fun i => inward x i • v x + (z x • dv v x) i) := by
    funext i
    rw [dv_smul (nice_zoom.mpr (ring_z.holAt ring_cozy hx)) (niceV_zoom.mpr hv),
      D_zoom, (hasDifZ_z hx _).difZ, dotProduct_single, mul_one, Pi.smul_apply]
  rw [swing, tug, wLie, lieCov, e]
  congr 1
  tensor_linear unfolding [EE.lieCov]

private theorem volume_zero : IsVolumeAt d.g 0 x where
  nice := nice_const _
  compat := Filter.Eventually.of_forall fun y i => by
    rw [show D i (0 : KV 4 → K) y = 0 from D_const i _, EE.linVol, Pi.zero_apply]
    simp

theorem Sheet.interior (h : Sheet d) (hx : x ∈ ceiling d) (hz : z x ≠ 0) :
    Interior omega d.g x :=
  WAction.Theory.interior (Fintype.card_fin _) (h.nice_omega hx) (h.isMetricAt hx)
    ((h.omega_chord hx).symm ▸ mul_ne_zero hz (h.chord_exact hx).ne_zero)

namespace Reach

variable (h : Reach d l s)
include h

theorem vary_gauge (hv : Fringe (l.pad s) p v) :
    EqOn (vary d (gauge d v)) (swing v (B omega d.g)) s := by
  apply h.eq_off (h.fr_vary (h.fr_gauge hv)) (h.fr_swing hv (h.fr_ein.restrict h.pad))
  intro x hx hz
  have motion := (h.interior (h.sub hx) hz).motion volume_zero
    (niceV_zoom.mpr ((h.fr_z.smul hv).holAt h.cozy hx))
    (nice_zoom.mpr ((h.fr_tilt hv).holAt h.cozy hx))
    ((h.evs hx).mono fun y hy => by
      rw [smul_dotProduct, h.omega_chord (h.sub hy), tilt,
        smul_eq_mul, smul_eq_mul, mul_assoc,
        mul_inv_cancel_left₀ (h.chord_exact (h.sub hy)).ne_zero])
  rw [swing_lie (h.exact hx) (hv.holAt h.cozy hx)]
  unfold B
  rw [motion.lie_T]
  exact (locally_vary d).eq h.toBrim (h.fr_gauge hv) hx fun _ hy =>
    swing_lie (h.exact hy) (hv.holAt h.cozy hy) d.g

theorem price_gauge (hv : Fringe (l.pad s) p v) :
    Fringe (l.pad s) (p + d.k - 2 * l.fee) (vary d (gauge d v)) :=
  (h.fr_swing hv (h.fr_ein.restrict h.pad)).congr (h.vary_gauge hv).symm

end Reach

open Filter

theorem Sheet.vac_zone (h : Sheet d) (hz : Price σG (z x)) :
    B omega d.g =ᶠ[nhdsZ x] 0 :=
  eventually_of_mem (disc_mem_nhdsZ σG) fun y hy =>
    h.vac y (hall (by simpa only [add_sub_cancel] using hz.add (z_high_sub hy).price))

theorem Reach.vac_gauge (h : Reach d l s) (hv : Fringe (l.pad s) p v)
    (hx : x ∈ s) (hz : Price σG (z x)) :
    vary d (gauge d v) x = 0 := by
  have e := h.vac_zone hz
  have m := niceM_zoom.mpr (h.fr_ein.holAt h.roof.cozy (h.sub hx))
  rw [h.vary_gauge hv hx, swing, hood_self e, dm_congr m e,
    show dm (0 : Field4) x = 0 from dm_const _ x, Pi.zero_apply, smul_zero, tug_bottom]

end SlabFG
end

/-!
# Bianchi and the divergence estimate

The drain operator is used to propagate constraints over a collar,
and to confine source errors to special slots along rays. We prove an
estimate at its indicial system. We also need the approximate linearized
Bianchi identity; we prove this by applying exact Bianchi to perturbed
metrics. The quadratic remainder bound obtained here is used again when
reading off the wall stress.
-/

namespace SlabFG

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open scoped Tools

open Cal WAction EE.Spot

local notation "I" => Fin 4

/-- Scaled slots: D and W are first derivatives times ω. -/
def siphon (u : Sq 4 K) (D : I → Sq 4 K) (n : KV 4)
    (H : Sq 4 K) (W : I → Sq 4 K) : KV 4 :=
  EE.divCov u (EE.christ u D) H W + EE.pair u H • n
    - (4:K) • (H *ᵥ (u *ᵥ n))

def first (f : Field4) (x : KV 4) := omega x • dm f x

theorem siphon_eq (g f : Field4) (x : KV 4) :
    siphon (g x)⁻¹ (first g x) (dz K omega x) (f x) (first f x)
      = resDiv omega g f x := by
  rw [siphon, first, first, resDiv, divC, divCov, christ]
  tensor_linear unfolding [EE.divCov, EE.christ, EE.nabla]

theorem siphon_sub (u : Sq 4 K) (D : I → Sq 4 K) (n : KV 4)
    (H G : Sq 4 K) (W V : I → Sq 4 K) :
    siphon u D n (H-G) (W-V) = siphon u D n H W - siphon u D n G V := by
  tensor_linear unfolding [siphon, EE.divCov, EE.nabla, EE.pair]

variable {d : Day} {x : KV 4} {p q : ℝ} {l : Lace} {s : Set (KV 4)}
variable {f g : Field4}

section

variable {A A₀ : Type} [Reps A A₀] {P : Pad A}
  {u H : A → Sq 4 K} {D W : A → I → Sq 4 K} {n : A → KV 4}

theorem fr_christ (hu : Fringe P 0 u) (hd : Fringe P p D) :
    Fringe P p (fun a => EE.christ (u a) (D a)) := by
  have c : Fringe P 0 (fun _ => EE.half : A → K) := by
    simp only [EE.half, map_inv₀, map_ofNat]
    exact Fringe.const half_price
  refine Fringe.pi fun i => Fringe.pi fun j => Fringe.pi fun k => ?_
  exact (c.mul (Fringe.sum (s := Finset.univ) fun l _ =>
    ((hu.entry i l).mul ((((hd.apply j).entry k l).add ((hd.apply k).entry j l)).sub
      ((hd.apply l).entry j k))).zleft)).zleft

theorem fr_div {Γ : A → I → I → I → K} (hu : Fringe P 0 u)
    (hc : Fringe P 0 Γ) (hh : Fringe P p H) (hw : Fringe P p W) :
    Fringe P p (fun a => EE.divCov (u a) (Γ a) (H a) (W a)) := by
  refine Fringe.pi fun i => Fringe.sum fun j _ => Fringe.sum fun k _ =>
    ((hu.entry j k).mul ?_).zleft
  exact ((hw.apply j).entry k i).sub (Fringe.sum (s := Finset.univ) fun l _ =>
    let c := (hc.apply l).apply j
    ((c.apply k).mul (hh.entry l i)).zleft.add ((c.apply i).mul (hh.entry k l)).zleft)

theorem fr_siphon (hu : Fringe P 0 u) (hd : Fringe P 0 D) (hn : Fringe P 0 n)
    (hh : Fringe P p H) (hw : Fringe P p W) :
    Fringe P p (fun a => siphon (u a) (D a) (n a) (H a) (W a)) :=
  ((fr_div hu (fr_christ hu hd) hh hw).add ((fr_pair hu hh).zleft.smul hn).zright).sub
    ((Fringe.const (show Price 0 (4:K) by zprice [])).smul
      (hh.mulVec (hu.mulVec hn).zleft).zright).zleft

end

def sluice (d : Day) (x : KV 4) :=
  siphon (d.g x)⁻¹ (first d.g x) (dz K omega x)

variable [Tools]

theorem locally_drain (d : Day) : Local (drain d) x where
  congr hf := (resDiv_linear ..).congr (niceM_zoom.mpr hf)
  add hf hg := (resDiv_linear ..).add (niceM_zoom.mpr hf) (niceM_zoom.mpr hg)
  smul hf a := (resDiv_linear ..).smul a (niceM_zoom.mpr hf)

theorem Sheet.fr_first_g (h : Sheet d) : Fringe (base.pad (ceiling d)) 0 (first d.g) :=
  (h.fr_omega.smul h.fr_dmg).zleft

theorem Reach.fr_sluice (h : Reach d l s) {W : KV 4 → I → Sq 4 K}
    (hf : Fringe (l.pad s) p f) (hw : Fringe (l.pad s) p W) :
    Fringe (l.pad s) p (fun x => sluice d x (f x) (W x)) :=
  fr_siphon (h.fr_inv.restrict h.pad) (h.fr_first_g.restrict h.pad) (ring_dz.restrict h.ring) hf hw

theorem Reach.fr_drain (h : Reach d l s) (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (p - l.fee) (drain d f) :=
  (h.fr_sluice (hf.mono (sub_le_self _ h.fit.fee)) (h.fr_first hf)).congr
    fun x _ => siphon_eq d.g f x

/-! ## Sharp estimate -/

namespace Sheet

variable (h : Sheet d) {m n : Sq 4 K}
include h

theorem sluice_wall (hx : x ∈ ceiling d) (hz : z x = 0)
    (hm : m.IsSymm) (hn : n.IsSymm) (hf : face (inward x) m = 0) :
    sluice d x m (fun i => (chord x * inward x i) • n) =
      n *ᵥ inward x - (3:K) • (m *ᵥ inward x) - bar (inward x) *ᵥ (m *ᵥ inward x) := by
  have u := inward_dot (h.roof.exact hx)
  have iv := (h.metric hx).inv_isSymm.eq
  have e := h.normal_inv hx hz
  have tr : EE.pair (d.g x)⁻¹ m = inward x ⬝ᵥ (m *ᵥ inward x) := by
    rw [← face_chin hm (inward x), hf, zero_add]
    tensor_linear unfolding [EE.pair, EE.sym] [u, iv, e]
  rw [sluice, dz_wall (h.roof.exact hx) hz, first, omega_wall hz, zero_smul,
    h.chord_wall hx hz, siphon, tr]
  tensor_linear unfolding [EE.divCov, EE.nabla, EE.christ, bar] [hn.eq, iv, e]

theorem sluice_cost {v : ℝ} (hx : x ∈ ceiling d) (hz : Price v (z x))
    (hm : m.IsSymm) (hn : n.IsSymm) (hf : face (inward x) m = 0)
    (pm : Price q m) (pn : Price q n) :
    Price (q + v - σG)
      (sluice d x m (fun i => (chord x * inward x i) • n) -
        (n *ᵥ inward x - (3:K) • (m *ᵥ inward x) - bar (inward x) *ᵥ (m *ᵥ inward x))) := by
  have j := h.freeze hx (h.top.fr_sluice (Fringe.const pm)
    (Fringe.pi fun i =>
      ((h.fr_chord.mul (h.roof.fr_inward.apply i)).zleft.smul (Fringe.const pn)).zleft)) hz
  have e := h.roof.inward_set hx h.roof.zero
  rw [h.sluice_wall (h.roof.zero.set hx) (h.roof.z_set hx h.roof.zero)
    hm hn (e.symm ▸ hf), e] at j
  exact j

end Sheet

theorem eul_symm (hf : SymAt f x) : (eul f x).IsSymm := by
  have hv := niceM_zoom.mp hf.nice
  have e : (fun y => (f y)ᵀ) =ᶠ[nhdsZ x] f := hf.symm
  apply Matrix.IsSymm.smul
  have k := iter_transpose hv (hv.congr e.symm) 1 (fun _ => inward x)
  rw [iterZ_one, iterZ_one, difZ_congr e] at k
  exact k.symm

theorem Reach.sharp_drain {v : ℝ} (h : Reach d l s) (hx : x ∈ s)
    (hf : Fringe (l.pad s) p f) (hz : Price v (z x)) (lev : Level l x q f)
    (pe : Price q (eul f x)) (sym : SymAt f x) (face0 : face (inward x) (f x) = 0) :
    Price (q + v - l.r) (drain d f x -
      (eul f x *ᵥ inward x - (3:K) • (f x *ᵥ inward x) - bar (inward x) *ᵥ (f x *ᵥ inward x))) := by
  have e := h.sub hx
  have j := h.sluice_cost e hz (hood_self sym.symm :) (eul_symm sym) face0 lev.price pe
  have ch := h.omega_chord e
  have po : Price v (omega x) :=
    ch.symm ▸ (hz.mul (h.chord_exact e).price).mono (add_zero _).ge
  have k : Price (q + v - l.r)
      (first f x - fun i => (chord x * inward x i) • eul f x) := by
    intro i
    rw [Pi.sub_apply, first, Pi.smul_apply, eul, smul_smul, mul_right_comm,
      mul_comm (chord x) (z x), ← ch, mul_smul, ← smul_sub, dm_dif (hf.holAt h.cozy hx)]
    have t := tang_price h.toBrim hf hx lev (basis_price i)
    rw [dotProduct_single, mul_one] at t
    exact (po.smul t).mono (by rlinear [])
  rw [← sub_add_sub_cancel _
    (sluice d x (f x) (fun i => (chord x * inward x i) • eul f x))]
  refine Price.add ?_ (j.mono (by rlinear [h.rate]))
  rw [drain, ← siphon_eq, sluice, ← siphon_sub, sub_self]
  exact (h.fr_sluice .zero (Fringe.const k)).price hx

/-! ## Varying the metric -/

theorem locally_scale : Local scaleJet x where
  congr hf e := by
    unfold scaleJet
    rw [hood_self e, dm_congr (niceM_zoom.mpr hf) e, ddm_congr (niceM_zoom.mpr hf) e]
  add {f g} hf hg := by
    have h := niceM_zoom.mpr hf
    have k := niceM_zoom.mpr hg
    unfold scaleJet
    rw [show dm (f+g) x = _ from dm_add h k, show ddm (f+g) x = _ from ddm_add h k,
      smul_add, smul_add]
    rfl
  smul {f} hf c := by
    have h := niceM_zoom.mpr hf
    unfold scaleJet
    rw [show dm (c • f) x = _ from dm_const_smul c h,
      show ddm (c • f) x = _ from ddm_const_smul c h,
      smul_comm (omega x) c, smul_comm (omega x ^ 2) c]
    rfl

theorem Sheet.fr_scale_g (h : Sheet d) :
    Fringe (base.pad (ceiling d)) 0 (scaleJet d.g) :=
  h.fr_g.pair (h.fr_first_g.pair
    (((h.fr_omega.pow 2).mono (mul_zero _).ge).smul h.fr_ddmg).zleft)

/-- Metric segment. -/
def ramp (d : Day) (f : Field4) (t : K) := d.g + t • f

omit [Tools] in
theorem ramp_zero (d : Day) (f : Field4) : ramp d f 0 = d.g := by
  rw [ramp, zero_smul, add_zero]

/-- Disc for the segment parameter. -/
abbrev basin := Mesh.disc 0 (disc 0 (0 : K))

section
omit [Tools]
variable {t : K}

theorem basin_mem : t ∈ basin.s ↔ High 0 t := by
  change t ∈ disc 0 0 ↔ _
  rw [mem_disc, sub_zero]

theorem basin_zero : (0 : K) ∈ basin.s := mem_disc_self

theorem basin_cozy : basin.Cozy := by
  apply Mesh.cozy_disc
  intro x hx y hy
  have k := (mem_disc.mp hy).add (mem_disc.mp hx)
  rwa [sub_add_sub_cancel] at k

theorem fr_basin : Fringe basin.pad 0 (fun t => t) where
  lift := .id
  price ht := (basin_mem.mp ht).price
  arc hp := hp.plot.1

end

namespace Reach

variable (h : Reach d l s) (hf : Fringe (l.pad s) (2 * l.fee) f)
variable {t : K}
include h hf

theorem ramp_det (hx : x ∈ s) (ht : t ∈ basin.s) :
    ExactPrice 0 (ramp d f t x).det := by
  have e := h.firm (h.sub hx)
  have g : Fringe basin.pad 0 (fun t => ramp d f t x) :=
    (Fringe.const e.price).add
      (fr_basin.smul (Fringe.const ((hf.price hx).mono (by rlinear [h.fit.fee])))).zleft
  have k := g.det.mono (mul_zero _).ge
  have a := (k.hol_disc basin_cozy basin_zero).high_sub_disc
    (fun _ hy => k.price hy) ht mem_disc_self (mem_disc.mp ht)
  change High (0 + 0 - 0) ((ramp d f t x).det - (ramp d f 0 x).det) at a
  rw [ramp_zero, sub_zero, add_zero] at a
  simpa only [add_sub_cancel] using e.det.add a

local notation "P" => (Pad.prod (Lace.pad l s) basin.pad)

theorem ramp_scale : Fringe P 0 (fun a => scaleJet (ramp d f a.2) a.1) := by
  have g := h.fr_scale_g.restrict h.pad
  have k := (h.fr_scale hf).mono (sub_self _).ge
  apply (g.left.add (fr_basin.right.smul k.left).zleft).congr
  intro a ha
  have hol := hf.holAt h.cozy ha.1
  beta_reduce
  rw [ramp, ← locally_scale.smul hol, ← locally_scale.add
    ((h.fr_g.restrict h.pad).holAt h.cozy ha.1) (show HolAt (a.2 • f) a.1 from
      (HolAt.const _).smul hol)]

theorem ramp_inv : Fringe P 0 (fun a => (ramp d f a.2 a.1)⁻¹) :=
  (h.ramp_scale hf).fst.invMatrix fun _ ha => (h.ramp_det hf ha.1 ha.2).low

theorem ramp_B : Fringe P 0 (fun a => B omega (ramp d f a.2) a.1) := by
  have k := ((ring_omega.smul ring_ddz).zleft.restrict h.ring)
  have j := fr_weight (Fringe.const Price.one) (ring_dz.restrict h.ring).left k.left
    (h.ramp_scale hf)
  have u : Fringe P 0 (fun a => wjet omega (ramp d f a.2) a.1) :=
    j.congr fun _ _ => reweight_eq ..
  exact fr_raw_B (u.pair ((h.ramp_inv hf).pair .zero))

omit h hf [Tools] in
theorem basin_fix (hx : x ∈ s) : basin.pad.Map P (fun t => (x, t)) :=
  Pad.Map.pair (.const hx) .id

omit h hf [Tools] in
theorem space_fix (ht : t ∈ basin.s) : (l.pad s).Map P (fun x => (x,t)) :=
  Pad.Map.pair .id (.const ht)

theorem basin_B (hx : x ∈ s) : Fringe basin.pad 0 (fun t => B omega (ramp d f t) x) :=
  ((h.ramp_B hf).comp (basin_fix hx) :)

omit h hf in
theorem vel_ramp (d : Day) (f : Field4) : WAction.vel (ramp d f) 0 = f := by
  funext y
  unfold WAction.vel
  change dotM (fun t : K => d.g y + t • f y) 0 = f y
  rw [dotM_zoom (niceAtM_zoom.mpr ((HolAt.const _).add (HolAt.id.smul (.const _))))]
  have j := (HasDifZ.const (d.g y)).add
    ((HasDifZ.id (x := (0:K)) (v := 1)).smul (.const (f y)))
  rw [zero_smul, one_smul, add_zero, zero_add] at j
  exact j.difZ

theorem nice_joint (hx : x ∈ s) : niceJointM (ramp d f) 0 x := by
  intro i j
  have a := (h.isMetricAt (h.sub hx)).nice i j
  have b := niceM_zoom.mpr (hf.holAt h.cozy hx) i j
  exact a.toJoint.add (niceAt.id.toJoint.smul b.toJoint)

theorem dif_ramp_B (hx : x ∈ s) :
    difZ (fun t => B omega (ramp d f t) x) 0 1 = vary d f x := by
  have a := (h.basin_B hf hx).holAt basin_cozy basin_zero
  have ng := h.nice_joint hf hx
  have j := (dotM_zoom (niceAtM_zoom.mpr a)).symm.trans
    (dotM_B omega ng (h.ramp_det hf hx basin_zero).ne_zero)
  rw [vel_ramp d f, ramp_zero d f] at j
  exact j

theorem ramp_error (pq : 0 < q) (pt : Price q t) :
    Fringe (l.pad s) (2*q) (B omega (ramp d f t) - B omega d.g - t • vary d f) := by
  have ht := basin_mem.mpr (pt.high pq)
  have e0 : (0:ℝ) ≤ d.k := by rlinear [h.high]
  have b := (h.ramp_B hf).comp (space_fix ht)
  have c := (h.fr_ein.restrict h.pad).mono e0
  have g := ((Fringe.const (pt.mono pq.le)).smul
    ((h.fr_vary hf).mono (sub_self _).ge)).zleft
  apply ((b.sub c).sub g).reprice
  intro x hx
  have a := h.basin_B hf hx
  have hol := a.hol_disc basin_cozy basin_zero
  have k := hol.price_secant_disc (fun _ hy => a.price hy) mem_disc_self ht le_rfl
    (by rw [sub_self]; exact .zero) (show Price q (t - 0) by rwa [sub_zero])
  have v := (a.holAt basin_cozy basin_zero).difZ_dir_smul t 1
  rw [h.dif_ramp_B hf hx, smul_eq_mul, mul_one] at v
  rw [ramp_zero, sub_zero t, v] at k
  exact k.mono (by rlinear [show basin.cost = 0 from rfl])

theorem ramp_metric (m : ∀ x ∈ s, (f x).IsSymm)
    (ht : t ∈ basin.s) (hx : x ∈ s) :
    IsMetricAt (ramp d f t) x where
  nice := niceM_zoom.mpr ((h.fr_g.holAt h.roof.cozy (h.sub hx)).add
    ((HolAt.const t).smul (hf.holAt h.cozy hx)))
  eventually_isSymm := (h.evs hx).mono fun y hy => (h.cloth.symm y).add ((m y hy).smul t)
  det_ne := (h.ramp_det hf hx ht).ne_zero

theorem drain_change {r : ℝ} (hg : Fringe (l.pad s) r g) (hx : x ∈ s)
    (pq : 0 < q) (pt : Price q t) :
    Price (r - l.fee + q)
      (resDiv omega (ramp d f t) g x - drain d g x) := by
  have k : Fringe basin.pad (r - l.fee)
      (fun u => resDiv omega (ramp d f u) g x) :=
    (fr_siphon ((h.ramp_inv hf).comp (basin_fix hx))
      (((h.ramp_scale hf).comp (basin_fix hx)).snd.fst)
      (Fringe.const (ring_dz.price (h.exact hx)))
      (Fringe.const ((hg.price hx).mono (sub_le_self _ h.fit.fee)))
      (Fringe.const ((h.fr_first hg).price hx))).congr fun _ _ => siphon_eq _ _ _
  have p := (k.hol_disc basin_cozy basin_zero).price_sub_disc
    (fun _ hu => k.price hu) (basin_mem.mpr (pt.high pq)) mem_disc_self
    (show Price q (t - 0) by rwa [sub_zero])
  rw [ramp_zero, show basin.cost = 0 from rfl, sub_zero] at p
  exact p

theorem normal_drain (m : ∀ x ∈ s, (f x).IsSymm) (hx : x ∈ s) :
    Price (d.k - l.fee) (drain d (vary d f) x) := by
  let t := mon d.k
  have pq : (0:ℝ) < d.k := by rlinear [h.high]
  have pt : ExactPrice d.k t := .mon _
  have ht := basin_mem.mpr (pt.price.high pq)
  have e := h.ramp_error hf pq pt.price
  have baseB := h.fr_ein.restrict h.pad
  have tvar := ((Fringe.const pt.price).smul ((h.fr_vary hf).mono (sub_self _).ge)).zright
  have pert : Fringe (l.pad s) d.k (B omega (ramp d f t)) :=
    (((e.mono (by rlinear [pq])).add tvar).add baseB).congr fun _ _ => by
      simp only [Pi.sub_apply, Pi.smul_apply, sub_add_cancel]
  have nm := h.nice_omega (h.sub hx)
  have j := h.drain_change hf pert hx pq pt.price
  rw [resDiv_B (Fintype.card_fin _) nm (h.ramp_metric hf m ht hx), zero_sub] at j
  have L := locally_drain (x := x) d
  have i := (h.fr_drain e).price hx
  have ch := pert.holAt h.cozy hx
  have cb := baseB.holAt h.cozy hx
  rw [L.sub (show HolAt (B omega (ramp d f t) - B omega d.g) x from ch.sub cb)
    (show HolAt (t • vary d f) x from tvar.holAt h.cozy hx), L.sub ch cb,
    show drain d (B omega d.g) x = 0 from resDiv_B (Fintype.card_fin _) nm
      (h.isMetricAt (h.sub hx)),
    L.smul ((h.fr_vary hf).holAt h.cozy hx), sub_zero] at i
  have j' := j.neg
  rw [neg_neg] at j'
  have k := pt.inv.price.smul (j'.sub (i.mono (by rlinear [])))
  rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ pt.ne_zero, one_smul] at k
  exact k.mono (by rlinear [])

omit hf

/-- Approximate Bianchi identity at conormal cost. -/
theorem drain_vary (fg : Fringe (l.pad s) p g) (m : ∀ x ∈ s, (g x).IsSymm)
    (hx : x ∈ s) :
    Price (p + d.k - 3 * l.fee) (drain d (vary d g) x) := by
  let t := mon (2 * l.fee - p)
  have pt : ExactPrice (2 * l.fee - p) t := .mon _
  have r : Fringe (l.pad s) (2*l.fee) (t • g) :=
    ((Fringe.const pt.price).smul fg).mono (by rlinear [])
  have e := h.normal_drain r (fun _ hy => (m _ hy).smul t) hx
  have i : EqOn (vary d (t • g)) (t • vary d g) s :=
    fun _ hy => (locally_vary d).smul (fg.holAt h.cozy hy) t
  rw [(locally_drain d).eq h.toBrim (h.fr_vary r) hx i,
    (locally_drain d).smul ((h.fr_vary fg).holAt h.cozy hx)] at e
  have k := pt.inv.price.smul e
  rw [smul_smul, inv_mul_cancel₀ pt.ne_zero, one_smul] at k
  exact k.mono (by rlinear [])

/-- Stability of nondegeneracy and the quadratic Einstein error. -/
theorem quadratic (fg : Fringe (l.pad s) p g) (hp : 2*l.fee < p) (hx : x ∈ s) :
    ExactPrice 0 ((d.g + g) x).det ∧
    Price (2*(p - 2*l.fee)) (B omega (d.g + g) x - B omega d.g x - vary d g x) := by
  let t := mon (p - 2 * l.fee)
  have pt : ExactPrice (p - 2 * l.fee) t := .mon _
  have ht := sub_pos.mpr hp
  have r : Fringe (l.pad s) (2*l.fee) (t⁻¹ • g) :=
    ((Fringe.const pt.inv.price).smul fg).mono (by rlinear [])
  have e : ramp d (t⁻¹ • g) t = d.g + g := by rw [ramp, smul_inv_smul₀ pt.ne_zero]
  rw [← e]
  refine ⟨h.ramp_det r hx (basin_mem.mpr (pt.price.high ht)), ?_⟩
  simpa only [Pi.sub_apply, Pi.smul_apply, (locally_vary d).smul (fg.holAt h.cozy hx),
    smul_inv_smul₀ pt.ne_zero] using (h.ramp_error r ht pt.price).price hx

end Reach

end SlabFG

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
