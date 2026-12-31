module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse.Hook

/-!
# Microscope scaling

To read off the principal part of the quadratic response we will
use affine charts around a point in the disk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Mist
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI]
  [Collar.Theory] [KmanTheory] [KBridgeTheory] [ZoomTheory] [Zoom]

variable [FluxTheory] [TT.KTheory] [Diamond.ZoomAPI] [InstallTheory] [WallMotionTheory]
  [DiracTheory] [WAction.Theory] [Ward.KStripTheory]
variable [EE.Theory] [Ward.CurlbackTheory] [FG.Theory]

/-! ## Changing the defining scale

With compact metric fixed, dilation of defining function scales
the *second* variation of compact Ricci-cosmological term with degree 2.
-/

namespace Resize

open WAction.Raw
open Ext.EE (duo)
open scoped DualNumber

variable {ι R : Type} [CommRing R] [Algebra ℚ R] [Fintype ι]

def jet (c : R) (h : MJ ι R) : MJ ι R :=
  (h.1, c • h.2.1, c^2 • h.2.2)

def state (c : R) (s : State ι R) : State ι R :=
  (jet c s.1, s.2)

lemma duoJ_scale (c : R) (h k : MJ ι R) :
    duoJ (jet c h) (jet c k) = jet (duo c 0) (duoJ h k) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  all_goals simp only [duoJ, jet, EE.duo_pow, Pi.smul_apply, EE.duoM_smul, zero_smul, add_zero]

def lin (s : State ι R) (h : MJ ι R) :=
  EE.linRicci s.2.1 s.1.2.1 s.1.2.2 h.1 h.2.1 h.2.2

lemma lin_scale (c : R) (s : State ι R) (h : MJ ι R) :
    lin (state c s) (jet c h) = c^2 • lin s h := by
  simpa only [one_mul, one_smul] using! EE.linRicci_rescale (one_mul (1 : R)) c
    s.2.1 s.1.2.1 s.1.2.2 h.1 h.2.1 h.2.2

lemma d2_eq (s : State ι R) (h k : MJ ι R) (i j) :
    Raw.d2N s h k i j = (lin (tangent s h) (constJ k) i j).snd := by
  rw [Raw.d2N, Raw.d2T, ← Raw.dN, dN_eq]
  have h3 : TrivSqZeroExt.snd (3 : R[ε]) = 0 := by
    rw [show (3 : R[ε]) = 1 + 1 + 1 by norm_num]
    simp
  simp [lin, constJ, duoJ, h3]

lemma d2_scale (c : R) (s : State ι R) (h k : MJ ι R) :
    Raw.d2N (state c s) (jet c h) (jet c k) = c^2 • Raw.d2N s h k := by
  have hs : tangent (state c s) (jet c h) = state (duo c 0) (tangent s h) :=
    Prod.ext (duoJ_scale ..) rfl
  have hz : jet c (0 : MJ ι R) = 0 := Prod.ext rfl (Prod.ext (smul_zero _) (smul_zero _))
  have hk := duoJ_scale c k 0
  rw [hz, ← constJ, ← constJ] at hk
  ext i j
  rw [Matrix.smul_apply, d2_eq, d2_eq, hs, hk, lin_scale, EE.duo_pow]
  simp

lemma weight_scale (c b : R) (b' : ι → R) (b'' : Matrix ι ι R) (h : MJ ι R) :
    weight (c * b) (c • b') (c • b'') h = jet c (weight b b' b'' h) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  all_goals
    simp only [Raw.weight, jet, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    module

end Resize

local notation "ι" => algebraMap K KC

lemma resize {z z' : V4 K → K} (c : K) (hz : ∀ x, nice z x)
    (hc : ∀ x, z' x = c * z x) (g h k : Disk K KC) (x : V4 K) :
    d2N z' g h k x = c^2 • d2N z g h k x := by
  have dz_eq y : dz KC z' y = ι c • dz KC z y := by
    funext i
    simp only [dz, hc, map_mul]
    exact D_const_mul _ (nice_map (hz y)) i
  have ddz_eq : ddz KC z' x = ι c • ddz KC z x := by
    ext i j : 1
    simp only [ddz, Matrix.of_apply, dz_eq, Pi.smul_apply, smul_eq_mul]
    exact D_const_mul (ι c) ((nice_map (E := KC) (hz x)).diff j) i
  have jet_eq (a : Disk K KC) : wjet z' a x = Resize.jet (ι c) (wjet z a x) := by
    rw [wjet, hc, map_mul, dz_eq, ddz_eq, Resize.weight_scale]
    rfl
  have state_eq : data z' 0 g x = Resize.state (ι c) (data z 0 g x) := Prod.ext (jet_eq g) rfl
  rw [d2N, d2T, state_eq, jet_eq, jet_eq, ← Raw.d2N, Resize.d2_scale,
    ← map_pow, algebraMap_smul]
  rfl

/-! ## Small affine chart -/

variable [TubeTheory] [LinChangeTheory] [KPolarAPI] [PlumeTheory]

structure Port where
  U : ℝ
  p : ℝ
  q : K
  u : K
  x : Rad
  good : PulseGood U p u x

namespace Port

variable (P : Port)

abbrev h := wavePacket P.q P.u P.x
abbrev H := stressH P.q P.u P.x
abbrev cost := pulseCost P.U P.p
def fee := 10^10 * P.p

theorem pos : 0 < P.p := P.good.pos
theorem gap : 10^30 * P.p ≤ P.U := P.good.gap
theorem scale : ExactPrice P.U P.u := P.good.scale
theorem u_pos : 0 < P.u := P.good.u_pos
theorem ample : 0 < P.U := by linarith [P.pos,P.gap]
theorem rate : 10^6 * P.p ≤ P.fee := by unfold fee; linarith [P.pos]
theorem credit : 0 ≤ P.fee := by linarith [P.pos,P.rate]

theorem plume : Plume P.U P.p P.q P.u P.x := PlumeTheory.plume P.good P.q

end Port

structure Scope (P : Port) where
  y : V4 K
  l : K
  m : K
  δ : ℝ
  width : ℝ
  Z : ℝ
  lne : l ≠ 0
  mne : m ≠ 0
  gain : 0 ≤ δ
  depth : width ≤ 0
  z_pos : 0 < z y
  boundary : ExactPrice Z (z y)
  tiny : Price (Z + δ + P.p - width) l
  small : Price P.U l

namespace Scope

variable {P : Port} (s : Scope P) {X : V4 K}

def set : Set (V4 K) := {X | Price s.width X}
abbrev A := Hyp.frame s.y
abbrev B := s.A.map inc
def point (X : V4 K) := s.y + s.l • (s.A *ᵥ X)
def conf (X : V4 K) := (z s.y)⁻¹ * z (s.point X)
def mat (X : V4 K) := Hyp.coframe s.y * Hyp.frame (s.point X)

theorem zero_mem : 0 ∈ s.set := by change Price s.width (0 : V4 K); zprice []
theorem deck_y : s.y ∈ deck := subset_kThick ((kTube_iff _).mpr s.z_pos.le)
theorem yp : Price 0 (tail s.y) := deck_price s.deck_y
theorem Ap : Price 0 s.A := p_frame s.yp
theorem base : 0 ≤ s.Z := by zprice [s.boundary,p_z s.yp]

theorem close (hX : X ∈ s.set) :
    Price (s.Z + s.δ + P.p) (s.point X - s.y) := by
  rw [point,add_sub_cancel_left]
  zprice [s.Ap,s.tiny,show Price s.width X from hX]

theorem z_diff (hX : X ∈ s.set) :
    Price (s.Z + s.δ + P.p) (z (s.point X) - z s.y) :=
  p_z_sub s.deck_y (s.close hX)

theorem pos (hX : X ∈ s.set) : 0 < z (s.point X) := by
  by_contra! hn
  have pz := (s.z_diff hX).neg.of_le s.z_pos.le (by linarith)
  zprice [pz,s.boundary,s.gain,P.pos]

theorem exactZ (hX : X ∈ s.set) : ExactPrice s.Z (z (s.point X)) := by
  zprice [s.z_diff hX,s.boundary,s.gain,P.pos]

theorem tube (hX : X ∈ s.set) : s.point X ∈ kTube :=
  (kTube_iff _).mpr (s.pos hX).le

theorem on_deck (hX : X ∈ s.set) : s.point X ∈ deck := subset_kThick (s.tube hX)

theorem pt_price (hX : X ∈ s.set) : Price 0 (tail (s.point X)) :=
  deck_price (s.on_deck hX)

theorem point_zero : s.point 0 = s.y := by simp [point]

theorem orth (X) : s.A * s.mat X = Hyp.frame (s.point X) := by
  rw [mat,A,← mul_assoc,Hyp.frame_co,one_mul]

theorem point_d (X v) : HasDifZ s.point X v (s.l • (s.A *ᵥ v)) := by
  rw [← zero_add (s.l • _)]
  exact HasDifZ.add (.const _) ((HasDifZ.id.linear s.A.mulVecLin).const_smul _)

theorem Jac_point (X) : Jac s.point X = s.l • s.A := by
  ext i j
  change difZ (fun a => s.point a i) X (Pi.single j 1) = _
  rw [((s.point_d X _).apply i).difZ,Matrix.mulVec_single_one]
  rfl

theorem Jac_det (X) : (Jac s.point X).det ≠ 0 := by
  rw [Jac_point,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ s.lne)
    (Matrix.det_ne_zero_of_right_inverse (Hyp.frame_co _))

theorem point_reg {p S} : RegularZ p s.point S :=
  (RegularZ.const _).add ((RegularZ.const _).smul (RegularZ.id'.linear s.A.mulVecLin))

theorem nice_point (X) : niceV s.point X :=
  fun i => ⟨0,(s.point_reg.apply i).hol X (Set.mem_univ X)⟩

/-! ## Compact stress -/

def read (k : Disk K KC) (X : V4 K) := s.Bᵀ * k (s.point X) * s.B
def bg := s.read (FG.base KC)
def wave := s.m⁻¹ • s.read P.h
def factor := (s.l * z s.y / s.m)^2

theorem read_eq : s.read = WAction.pull s.point (fun _ => s.l⁻¹) := by
  funext k X
  rw [WAction.pull,WAction.jac,Jac_point,Matrix.map_smul,
    Matrix.transpose_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    smul_smul,smul_smul,mul_assoc,← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ s.lne),one_smul]
  rfl
  simp [Algebra.smul_def]

theorem wave_bar : waveBar s.wave = s.m⁻¹ • s.read (waveBar P.h) := by
  have e : s.B.map (starRingEnd KC) = s.B := by ext i j : 1; simp [B,inc]
  funext X
  rw [waveBar,wave, Pi.smul_apply,read,Matrix.map_smul,Matrix.map_mul,Matrix.map_mul,
    Matrix.transpose_map,e]
  rfl
  simp [Algebra.smul_def]

theorem read_re (k X) :
    (s.read k X).map KC.re = s.Aᵀ * (k (s.point X)).map KC.re * s.A := by
  ext i j
  simp [read,B,inc,Matrix.mul_apply]

theorem sym (hX : X ∈ s.set) : SymAt P.h (s.point X) := by
  refine ⟨fun i j => ⟨_,(P.plume.regular.entry i j).hol _ (s.tube hX)⟩,?_⟩
  filter_upwards [(Collar.nice_z _).eventually_pos (s.pos hX)] with y hy
  exact P.plume.symm _ (subset_kThick ((kTube_iff _).mpr hy.le))

theorem sym_bar (hX : X ∈ s.set) : SymAt (waveBar P.h) (s.point X) :=
  ⟨fun i j => ⟨_,(P.plume.regular.entry i j).conj.hol _ (s.tube hX)⟩,
    (s.sym hX).symm.mono fun _ hy => hy.map _⟩

def big (X : V4 K) := s.l⁻¹ * z (s.point X)

theorem nice_big (X) : nice s.big X :=
  (nice_const _).mul ((Collar.nice_z _).comp (s.nice_point X))

theorem big_read (hX : X ∈ s.set) :
    d2N s.big s.bg (s.read P.h) (s.read (waveBar P.h)) X =
      s.read (d2N z (FG.base KC) P.h (waveBar P.h)) X := by
  rw [bg,read_eq]
  exact (WAction.Theory.covariant (z' := s.big)
    (Fintype.card_fin _) (s.nice_point X) (s.Jac_det X)
    (nice_const _) (inv_ne_zero s.lne)
    (Collar.nice_z _) (s.pos hX).ne' (Eventually.of_forall fun _ => rfl)
    FG.metric_base 0 0 0 (by simp)).d2T_pull .ric (s.sym hX) (s.sym_bar hX)

theorem conf_read (hX : X ∈ s.set) :
    d2N s.conf s.bg s.wave (waveBar s.wave) X =
      ((s.l / z s.y) ^ 2 * s.m⁻¹ * s.m⁻¹) •
        s.read (d2N z (FG.base KC) P.h (waveBar P.h)) X := by
  have a : niceM (s.read P.h) X := by
    rw [read_eq]
    exact nice_pull (s.nice_point _) (nice_const _) (s.sym hX).nice
  have b : niceM (s.read (waveBar P.h)) X := by
    rw [read_eq]
    exact nice_pull (s.nice_point _) (nice_const _) (s.sym_bar hX).nice
  have e x : s.conf x = s.l / z s.y * s.big x := by
    unfold conf big
    field_simp [s.lne]
  have f (k) := d2T_slot1 .ric s.big 0 s.bg X k
  have g (k) := d2T_slot2 .ric s.big 0 s.bg X k
  rw [resize _ s.nice_big e, wave_bar, wave, d2N, (f _).smul_base _ a, (g _).smul_base _ b,
    ← d2N, s.big_read hX, smul_smul, smul_smul]

end Scope

def flare (z : V4 K → K) (g h : Disk K KC) (X) :=
  -(d2N z g h (waveBar h) X).map KC.re

def glow (h : Disk K KC) := flare 1 (fun _ => Hyp.η4) h

namespace Scope

variable {P : Port} (s : Scope P) {X : V4 K}

theorem read_stamp (hX : X ∈ s.set) :
    s.factor • stamp P.H (s.point X) =
      (s.conf X)⁻¹ ^ 4 •
        ((s.mat X)ᵀ * flare s.conf s.bg s.wave X * s.mat X) := by
  have rem (c : K) (a : M4 KC) : (c • a).map KC.re = c • a.map KC.re := by
    ext; simp
  rw [flare,s.conf_read hX,rem,read_re,← smul_neg,← neg_mul,← mul_neg,
    ← P.plume.source_rev _ (s.tube hX),mul_smul_comm,smul_mul_assoc,
    smul_smul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,smul_mul_assoc,smul_smul,
    stamp,← s.orth,Matrix.transpose_mul]
  refine congrArg₂ (· • ·) ?_ ?_
  · unfold conf factor
    field_simp [s.z_pos.ne',(s.pos hX).ne']
  · simp only [mul_assoc]

/-! ## Comparing fields

Filtration for powers of the fee. Both fields regular on set.
-/

theorem dampen (hX : X ∈ s.set) : kBall P.fee X ⊆ s.set := by
  intro Y hy
  change High _ (Y - X) at hy
  change Price s.width X at hX
  show Price s.width Y
  zprice [hX,hy,s.depth,P.credit]

theorem stable : kThick P.fee s.set ⊆ s.set := by
  rintro _ ⟨_,hx,hy⟩; exact s.dampen hx hy

variable {M R : Type} [Reps M R] [Arcs M]

abbrev Reg (f : V4 K → M) := RegularZ P.fee f s.set

theorem point_comp {q S} {f : V4 K → M} (h : RegularZ q f S)
    (d : kTube ⊆ S) (b : q ≤ P.cost) :
    s.Reg (fun X => f (s.point X)) := by
  refine h.comp s.point_reg (fun _ hx => d (s.tube hx)) ?_
  intro X hx Y hy
  change High _ (Y - X) at hy
  change High _ (_ - _)
  rw [point,point,add_sub_add_left_eq_sub,← smul_sub,← Matrix.mulVec_sub]
  unfold Port.cost pulseCost at b
  zprice [s.small,hy,s.Ap,b,P.rate]

theorem point_zero_cost {S} {f : V4 K → M} (h : RegularZ 0 f S)
    (d : kTube ⊆ S) : s.Reg (fun X => f (s.point X)) :=
  s.point_comp h d (by unfold Port.cost pulseCost; linarith [P.ample,P.pos])

variable [Prices M] [AddCommGroup M]

structure Sim (n : ℕ) (f g : V4 K → M) : Prop where
  actual : s.Reg f
  model : s.Reg g
  bound {X : _} : X ∈ s.set → Price (-(n * P.fee)) (f X)
  diff {X : _} : X ∈ s.set → Price (s.δ - n * P.fee) (f X - g X)

namespace Sim

variable {s} {n m : ℕ}
variable [Module K M] [Cart M]
  [AddCommGroup R] [Module ℝ R] [RepsCart M R]
variable {f g u v : V4 K → M}

theorem bound' (h : s.Sim n f g) (hx : X ∈ s.set) : Price (-(n * P.fee)) (g X) := by
  zprice [h.bound hx,h.diff hx,s.gain]

theorem mono (h : s.Sim n f g) (e : n ≤ m) : s.Sim m f g := by
  have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr e) P.credit
  exact ⟨h.actual,h.model,fun hx => (h.bound hx).mono (neg_le_neg w),
    fun hx => (h.diff hx).mono (sub_le_sub_left w _)⟩

theorem congr (h : s.Sim n f g) (e : Set.EqOn f u s.set) (o : Set.EqOn g v s.set) :
    s.Sim n u v :=
  ⟨h.actual.congr (e.mono s.stable),h.model.congr (o.mono s.stable),
    fun hx => e hx ▸ h.bound hx,
    fun hx => by rw [← e hx,← o hx]; exact h.diff hx⟩

theorem left (h : s.Sim n f g) (e : Set.EqOn f u s.set) : s.Sim n u g :=
  h.congr e (fun _ _ => rfl)

theorem right (h : s.Sim n f g) (e : Set.EqOn g v s.set) : s.Sim n f v :=
  h.congr (fun _ _ => rfl) e

theorem self (r : s.Reg f) (b : ∀ X ∈ s.set, Price (-(n * P.fee)) (f X)) :
    s.Sim n f f :=
  ⟨r,r,fun hx => b _ hx,fun _ => by rw [sub_self]; zprice []⟩

theorem drop (r : s.Reg f) (b : ∀ X ∈ s.set, Price (s.δ - n * P.fee) (f X)) :
    s.Sim n f (fun _ => 0) :=
  ⟨r,.const _,fun hx => by zprice [b _ hx,s.gain],fun hx => by rw [sub_zero]; exact b _ hx⟩

theorem const {a : M} (p : Price 0 a) : s.Sim n (fun _ => a) (fun _ => a) :=
  self (.const _) fun _ _ => p.mono (neg_nonpos.mpr (mul_nonneg (by positivity) P.credit))

theorem zero : s.Sim n (fun _ => (0 : M)) (fun _ => 0) := const (by zprice [])

theorem neg (h : s.Sim n f g) : s.Sim n (fun X => -f X) (fun X => -g X) :=
  ⟨h.actual.neg,h.model.neg,fun hx => (h.bound hx).neg,
    fun hx => by simpa only [neg_sub'] using (h.diff hx).neg⟩

theorem add (h : s.Sim n f g) (k : s.Sim n u v) :
    s.Sim n (fun X => f X + u X) (fun X => g X + v X) :=
  ⟨h.actual.add k.actual,h.model.add k.model,fun hx => (h.bound hx).add (k.bound hx),
    fun hx => by rw [add_sub_add_comm]; exact (h.diff hx).add (k.diff hx)⟩

theorem sub (h : s.Sim n f g) (k : s.Sim n u v) :
    s.Sim n (fun X => f X - u X) (fun X => g X - v X) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {α : Type} [Fintype α] {f g : α → V4 K → M}
    (h : ∀ i, s.Sim n (f i) (g i)) :
    s.Sim n (fun X => ∑ i, f i X) (fun X => ∑ i, g i X) := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i t hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem hol (h : s.Sim n f g) (hx : X ∈ s.set) : HolAt f X := ⟨_,h.actual.hol _ hx⟩
theorem hol' (h : s.Sim n f g) (hx : X ∈ s.set) : HolAt g X := ⟨_,h.model.hol _ hx⟩

theorem dif (h : s.Sim n f g) {v} (p : Price 0 v) :
    s.Sim (n+1) (fun X => difZ f X v) (fun X => difZ g X v) := by
  refine ⟨RegularZ.difZ_self h.actual (.const _),RegularZ.difZ_self h.model (.const _),
    fun hx => ?_, fun hx => ?_⟩
  · apply ((h.actual.hol _ hx).price_difZ_disc
      (fun _ hy => h.bound (s.dampen hx hy)) mem_kBall p).mono
    push_cast; linarith
  · rw [← (h.hol hx).difZ_sub (h.hol' hx)]
    apply (((h.actual.sub h.model).hol _ hx).price_difZ_disc
      (fun _ hy => h.diff (s.dampen hx hy)) mem_kBall p).mono
    push_cast; linarith

theorem smul {a b : V4 K → K} (h : s.Sim n a b) (k : s.Sim m f g) :
    s.Sim (n+m) (fun X => a X • f X) (fun X => b X • g X) := by
  refine ⟨h.actual.smul k.actual,h.model.smul k.model,fun hx => ?_, fun hx => ?_⟩
  · push_cast; apply ((h.bound hx).smul (k.bound hx)).mono; linarith
  · rename_i X; rw [← sub_add_sub_cancel _ (a X • g X) _,← smul_sub, ← sub_smul]
    push_cast
    exact Price.add (((h.bound hx).smul (k.diff hx)).mono (by linarith))
      (((h.diff hx).smul (k.bound' hx)).mono (by linarith))

theorem mul {a b f g : V4 K → KC} (h : s.Sim n a b) (k : s.Sim m f g) :
    s.Sim (n+m) (fun X => a X * f X) (fun X => b X * g X) := by
  refine ⟨h.actual.mul k.actual,h.model.mul k.model,fun hx => ?_, fun hx => ?_⟩
  · push_cast; apply ((h.bound hx).mul (k.bound hx)).mono; linarith
  · rename_i X; rw [← sub_add_sub_cancel _ (a X * g X) _,← mul_sub,← sub_mul]
    push_cast
    exact Price.add (((h.bound hx).mul (k.diff hx)).mono (by linarith))
      (((h.diff hx).mul (k.bound' hx)).mono (by linarith))

theorem ofK {f g : V4 K → K} (h : s.Sim n f g) :
    s.Sim n (fun X => inc (f X)) (fun X => inc (g X)) :=
  ⟨h.actual.ofK,h.model.ofK,fun hx => (h.bound hx).ofK,
    fun hx => by rw [← map_sub]; exact (h.diff hx).ofK⟩

theorem re {f g : V4 K → KC} (h : s.Sim n f g) :
    s.Sim n (fun X => (f X).re) (fun X => (g X).re) :=
  ⟨h.actual.re,h.model.re,fun hx => (h.bound hx).re,
    fun hx => by simpa using (h.diff hx).re⟩

theorem star {f g : V4 K → KC} (h : s.Sim n f g) :
    s.Sim n (fun X => conj (f X)) (fun X => conj (g X)) :=
  ⟨h.actual.conj,h.model.conj,fun hx => (h.bound hx).conj,
    fun hx => by rw [← map_sub]; exact (h.diff hx).conj⟩

variable {F G : V4 K → Matrix (Fin 4) (Fin 4) M}

theorem entry (h : s.Sim n F G) (i j) :
    s.Sim n (fun X => F X i j) (fun X => G X i j) :=
  ⟨h.actual.entry i j,h.model.entry i j,fun hx => (h.bound hx).entry i j,
    fun hx => (h.diff hx).entry i j⟩

theorem matrix (h : ∀ i j, s.Sim n (fun X => F X i j) (fun X => G X i j)) :
    s.Sim n F G :=
  ⟨.matrix fun i j => (h i j).actual, .matrix fun i j => (h i j).model,
    fun hx i j => (h i j).bound hx,fun hx i j => (h i j).diff hx⟩

theorem transpose (h : s.Sim n F G) :
    s.Sim n (fun X => (F X)ᵀ) (fun X => (G X)ᵀ) :=
  matrix fun _ _ => h.entry _ _

theorem mm {F G U V : Disk K K} (h : s.Sim n F G) (k : s.Sim m U V) :
    s.Sim (n+m) (fun X => F X * U X) (fun X => G X * V X) := by
  refine matrix fun i j => ?_
  simp only [Matrix.mul_apply]
  exact sum fun _ => (h.entry _ _).smul (k.entry _ _)

theorem lift {F G : Disk K K} (h : s.Sim n F G) :
    s.Sim n (fun X => (F X).map inc) (fun X => (G X).map inc) :=
  matrix fun i j => (h.entry i j).ofK

theorem bar {F G : Disk K KC} (h : s.Sim n F G) :
    s.Sim n (waveBar F) (waveBar G) :=
  matrix fun i j => (h.entry i j).star

theorem Dc {f g : V4 K → KC} (h : s.Sim n f g) (i) : s.Sim (n+1) (D i f) (D i g) :=
  h.dif (v := Pi.single i 1) (by intro; simp [Pi.single_apply]; split <;> zprice [])

end Sim

/-! ## Passing through the curvature polynomial -/

def rel : EE.Rel (V4 K → KC) (V4 K → KC) where
  r := s.Sim
  mono h := h.mono
  add h := h.add
  neg h := h.neg
  mul h := h.mul
  zero := .zero
  one := Sim.const (a := (1 : KC)) (by zprice [])
  half := Sim.const (a := ((2⁻¹ : ℚ) : KC)) (by push_cast; zprice [])

namespace Sim

open WAction.Raw (stackM stackJet stackState stack_weight stack_d2T)
variable {s} {n : ℕ} {h k : Disk K KC}

theorem jet (hh : s.Sim n h k) :
    s.rel.jet 1 n (stackJet (WAction.jet h)) (stackJet (WAction.jet k)) :=
  ⟨hh.entry, fun _ i j => (hh.entry i j).Dc _,
    fun _ _ i j => ((hh.entry i j).Dc _).Dc _⟩

variable {z z' : V4 K → K} {g g' : Disk K KC}

theorem wjet_rel (hz : s.Sim 0 z z') (hh : s.Sim n h k) :
    s.rel.jet 1 n (stackJet (wjet z h)) (stackJet (wjet z' k)) := by
  unfold wjet
  rw [stack_weight,stack_weight]
  exact s.rel.weight (p := n) (q := 0) hz.ofK
    (fun _ => hz.ofK.Dc _) (fun _ _ => (hz.ofK.Dc _).Dc _) hh.jet

private theorem of_rel (hh : s.rel.mat n (stackM h) (stackM k)) : s.Sim n h k :=
  .matrix hh

theorem flare (hz : s.Sim 0 z z') (hg : s.Sim 0 g g')
    (hi : s.Sim 0 (fun X => (g X)⁻¹) (fun X => (g' X)⁻¹))
    (hh : s.Sim 1 h k) :
    s.Sim 4 (flare z g h) (flare z' g' k) := by
  have state : s.rel.state 1 0 (stackState (data z 0 g)) (stackState (data z' 0 g')) :=
    ⟨hz.wjet_rel hg,hi.entry,s.rel.zero⟩
  have source : s.Sim 4 (d2N z g h (waveBar h)) (d2N z' g' k (waveBar k)) := by
    apply of_rel
    unfold d2N d2T
    rw [stack_d2T,stack_d2T]
    exact s.rel.d2T .ric state (hz.wjet_rel hh) (hz.wjet_rel hh.bar)
  exact matrix fun i j => (source.entry i j).re.neg

end Sim

/-! ## Frozen background -/

theorem freeze [Module K M] [Cart M]
    {f : V4 K → M} (r : RegularZ 0 f deck)
    (p : ∀ Y ∈ deck, Price 0 (f Y)) :
    s.Sim 0 (fun X => f (s.point X)) (fun _ => f s.y) := by
  refine ⟨s.point_zero_cost r subset_kThick,.const _,fun hx => ?_,fun hx => ?_⟩
  · simpa using p _ (s.on_deck hx)
  · apply (slide_price r p s.deck_y _ (s.close hx)).mono
    · push_cast; linarith [s.base,P.pos]
    · linarith [s.base,s.gain,P.pos]

theorem frame_sim : s.Sim 0 (fun X => Hyp.frame (s.point X)) (fun _ => s.A) :=
  s.freeze (Road.deck_id le_rfl).frame (fun _ h => p_frame (deck_price h))

theorem coframe_sim :
    s.Sim 0 (fun X => Hyp.coframe (s.point X)) (fun _ => Hyp.coframe s.y) :=
  s.freeze (Road.deck_id le_rfl).coframe (fun _ h => p_coframe (deck_price h))

def comat (X) := Hyp.coframe (s.point X) * s.A

theorem mat_sim : s.Sim 0 s.mat (fun _ => 1) :=
  ((Sim.const (n := 0) (p_coframe s.yp)).mm s.frame_sim).right fun _ _ => Hyp.co_frame _

theorem comat_sim : s.Sim 0 s.comat (fun _ => 1) :=
  (s.coframe_sim.mm (Sim.const (n := 0) s.Ap)).right fun _ _ => Hyp.co_frame _

theorem bg_eq (X) :
    s.bg X = ((s.comat X)ᵀ * mink * s.comat X).map inc := by
  rw [comat,Matrix.transpose_mul,← mul_assoc, mul_assoc s.Aᵀ, mul_assoc s.Aᵀ, mink,Hyp.co_metric]
  rw [Matrix.map_mul,Matrix.map_mul]
  rfl

theorem co_mat (X) : s.comat X * s.mat X = 1 := by
  rw [comat, mul_assoc,s.orth,Hyp.co_frame]

theorem bg_inv (X) :
    (s.bg X)⁻¹ = (s.mat X * mink * (s.mat X)ᵀ).map inc := by
  rw [s.bg_eq]
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (s.comat X),s.co_mat,mul_one,
    mul_assoc _ mink mink,frame_unit,mul_one,← Matrix.transpose_mul,
    (mul_eq_one_comm.mp (s.co_mat X)),Matrix.transpose_one]
  simp

theorem eta_inc : mink.map inc = Hyp.η4 := by
  simp [mink,Hyp.η4]
  intro i; cases i using Fin.cases <;> simp [put]

theorem mink_price : Price 0 mink := by
  intro i j
  simp [mink,Hyp.η4,Matrix.diagonal_apply]
  split
  · cases i using Fin.cases <;> simp [put] <;> zprice []
  · zprice []

theorem mink_sim : s.Sim 0 (fun _ => mink) (fun _ => mink) := Sim.const mink_price

theorem bg_sim : s.Sim 0 s.bg (fun _ => Hyp.η4) :=
  ((s.comat_sim.transpose.mm s.mink_sim).mm s.comat_sim).lift.congr
    (fun _ _ => (s.bg_eq _).symm)
    (fun _ _ => by rw [Matrix.transpose_one,one_mul,mul_one,eta_inc])

theorem bg_inv_sim : s.Sim 0 (fun X => (s.bg X)⁻¹) (fun _ => Hyp.η4⁻¹) :=
  ((s.mat_sim.mm s.mink_sim).mm s.mat_sim.transpose).lift.congr
    (fun _ _ => (s.bg_inv _).symm)
    (fun _ _ => by
      rw [Matrix.transpose_one,one_mul,mul_one,← eta_inc]
      symm; apply Matrix.inv_eq_right_inv
      rw [← Matrix.map_mul,frame_unit]; simp)

theorem conf_exact (hx : X ∈ s.set) : ExactPrice 0 (s.conf X) := by
  unfold conf
  zprice [s.boundary,s.exactZ hx]

theorem conf_sim : s.Sim 0 s.conf (fun _ => 1) := by
  have r := s.point_zero_cost (Road.deck_id le_rfl).boundary subset_kThick
  refine ⟨(RegularZ.const _).mul r,.const _,fun hx => ?_,fun hx => ?_⟩
  · zprice [s.conf_exact hx]
  · rw [conf,← inv_mul_cancel₀ s.z_pos.ne', ← mul_sub]
    zprice [s.boundary,s.z_diff hx,P.pos]

theorem inv_sim : s.Sim 0 (fun X => (s.conf X)⁻¹) (fun _ => 1) := by
  refine ⟨s.conf_sim.actual.inv (fun _ hx => s.conf_exact (s.stable hx)),
    .const _,fun hx => ?_,fun {X} hx => ?_⟩
  · zprice [s.conf_exact hx]
  · have h := s.conf_exact hx
    rw [show (s.conf X)⁻¹ - 1 = -(s.conf X)⁻¹ * (s.conf X - 1)
      by field_simp [h.low.ne_zero]; ring]
    zprice [h,s.conf_sim.diff hx]

theorem wave_reg : s.Reg s.wave :=
  (RegularZ.const _).smul
    (r_mm (r_mm (.const _) (s.point_comp P.plume.regular (fun _ => id) le_rfl)) (.const _))

/-- Approximation hypothesis on the free packet. -/
abbrev Cast (k : Disk K KC) := s.Sim 1 s.wave k

variable {s} {k : Disk K KC}

theorem stamp_sim (c : s.Cast k) :
    s.Sim 4 (fun X => s.factor • stamp P.H (s.point X)) (glow k) := by
  have G := s.conf_sim.flare s.bg_sim s.bg_inv_sim c
  have M := (s.mat_sim.transpose.mm G).mm s.mat_sim
  have V : s.Sim 0 (fun X => (s.conf X)⁻¹ ^ 4) (fun _ => 1) := by
    have I := s.inv_sim
    simpa [smul_eq_mul,show 4 = (1+1+1+1 : ℕ) from rfl,pow_succ] using
      ((I.smul I).smul I).smul I
  exact (V.smul M).congr (fun _ hx => (s.read_stamp hx).symm)
    (fun _ _ => by simp; rfl)

theorem unstamp (H : Disk K K) (x : V4 K) :
    (Hyp.coframe x)ᵀ * stamp H x * Hyp.coframe x =
      EE.rev (kBg x) (kBg x)⁻¹ (H x) := by
  rw [stamp,← mul_assoc,← mul_assoc,← Matrix.transpose_mul,Hyp.frame_co,
    Matrix.transpose_one,one_mul,mul_assoc,Hyp.frame_co,mul_one]

theorem pair_price {M N : M4 K} {p : ℝ} (h : Price 0 M) (k : Price p N) :
    Price p (EE.pair M N) := by
  rw [EE.pair_eq_trace]
  have e : Price p (Mᵀ * N) := by zprice [h,k]
  exact Price.sum fun i _ => e.entry i i

theorem unstamped {H : Disk K K} {x : V4 K} (h : Price 0 (tail x))
    {a : K} {p : ℝ} (k : Price p (a • stamp H x)) :
    Price p (a • H x) := by
  have c := p_coframe h
  have r : Price p (EE.rev (kBg x) (kBg x)⁻¹ (a • H x)) := by
    rw [EE.rev_smul, ← unstamp, ← smul_mul_assoc, ← mul_smul_comm]
    zprice [c,k]
  have g : Price 0 (kBg x) := by
    rw [show kBg x = _ from (Hyp.co_metric x).symm, ← mink]
    zprice [c,mink_price]
  have i : Price 0 (kBg x)⁻¹ := by
    rw [inverse_basis]
    zprice [p_frame h,mink_price]
  have b : Price 0 (EE.half : K) := by norm_num [EE.half]; zprice []
  rw [← (metric x).isMetric.rev_rev (Fintype.card_fin _) (a • H x), EE.rev]
  zprice [r,g,b,pair_price i r]

theorem source_bound (c : s.Cast k) (hx : X ∈ s.set) :
    Price (-(4 * P.fee)) (s.factor • P.H (s.point X)) := by
  simpa using unstamped (s.pt_price hx) ((stamp_sim c).bound hx)

end Scope

abbrev Port.color (P : Port) := colorize P.H

theorem Port.cost_nonneg (P : Port) : 0 ≤ P.cost := by
  unfold Port.cost pulseCost
  linarith [P.pos,P.ample]

theorem Port.color_reg (P : Port) : RegularZ P.cost P.color kTube :=
  .matrix fun _ _ => (P.plume.source_regular.entry _ _).ofK

theorem License.licensed {n f} (a : License n f) (P : Port) (t) :
    RegularZ P.cost (f P.color t) kTube :=
  a.regular P.color_reg P.cost_nonneg t

theorem License.scaled {f} (h : License 0 f) (P : Port) {x : V4 K} (m : x ∈ deck)
    {p : ℝ} {a : K} (b : Price p (a • P.H x)) (t) :
    Price p (a • f P.color t x) := by
  generalize e : 0 = n at h
  induction h with
  | entry n i j =>
    change Price p (a • inc _)
    rw [Algebra.smul_def, ← inc, ← map_mul]
    exact (b.entry i j).ofK
  | add _ _ v w => rw [smul_add]; exact (v e).add (w e)
  | scale _ w v =>
    rw [← mul_smul_comm]
    zprice [v e,w.price t _ m]
  | step => cases e

/-! ## Differential order -/

namespace Scope

variable {P : Port} (s : Scope P) {X : V4 K}

def unit (n : ℕ) := s.factor * s.l ^ n / z s.y

theorem next (n) : s.unit (n+1) = s.unit n * s.l := by unfold unit; rw [pow_succ]; ring

def scale (n : ℕ) (f : Scalar) (X) := s.unit n • f (s.point X)

structure Reads (n : ℕ) (f g : Scalar) : Prop where
  regular : RegularZ P.cost f kTube
  sim : s.Sim (4+n) (s.scale n f) g

namespace Reads

variable {s} {n : ℕ} {f g u v : Scalar}

theorem add (h : s.Reads n f g) (k : s.Reads n u v) :
    s.Reads n (fun Y => f Y + u Y) (fun X => g X + v X) :=
  ⟨h.regular.add k.regular,(h.sim.add k.sim).left fun _ _ => (smul_add ..).symm⟩

theorem sub (h : s.Reads n f g) (k : s.Reads n u v) :
    s.Reads n (fun Y => f Y - u Y) (fun X => g X - v X) :=
  ⟨h.regular.sub k.regular,(h.sim.sub k.sim).left fun _ _ => (smul_sub ..).symm⟩

theorem mul (h : s.Reads n f g) (r : RegularZ P.cost u kTube)
    (k : s.Sim 0 (fun X => u (s.point X)) v) :
    s.Reads n (fun Y => u Y * f Y) (fun X => v X * g X) :=
  ⟨r.mul h.regular,((k.mul h.sim).mono (by omega)).left fun _ _ => mul_smul_comm ..⟩

theorem raise (h : s.Reads n f g) : s.Reads (n+1) f (fun _ => 0) := by
  have a : s.Sim 1 (fun _ => s.l) (fun _ => 0) :=
    .drop (.const _) fun _ _ => by zprice [s.tiny,s.base,s.depth,P.pos,P.credit]
  refine ⟨h.regular, ((a.smul h.sim).mono (by omega)).congr ?_ (fun _ _ => zero_smul ..)⟩
  intro X _
  simp [scale,next,smul_smul,mul_comm]

theorem direction (h : s.Reads n f g) (hx : X ∈ s.set) (i) :
    ∑ j, s.mat X j i • D j (s.scale n f) X = s.scale (n+1) (Q i f) X := by
  have o := h.sim.hol hx
  change ∑ j, _ • difZ (s.scale n f) X (Pi.single j 1) = _
  simp_rw [← o.difZ_dir_smul]
  rw [← o.difZ_dir_sum,
    show (∑ j, s.mat X j i • Pi.single j 1) = (s.mat X).col i
      by ext; simp [Pi.single_apply,Finset.sum_apply]]
  have r : HolAt f (s.point X) := ⟨_,h.regular.hol _ (s.tube hx)⟩
  unfold scale
  rw [(((s.point_d X _).comp r).const_smul _).difZ,
    show s.A *ᵥ (s.mat X).col i = (Hyp.frame (s.point X)).col i by rw [← s.orth]; rfl,
    r.difZ_dir_smul, smul_smul,next]
  rfl

theorem step (h : s.Reads n f g) (i) : s.Reads (n+1) (Q i f) (D i g) := by
  have a := Sim.sum fun j => (s.mat_sim.entry j i).smul (h.sim.Dc j)
  refine ⟨reg_Q h.regular P.cost_nonneg _, (a.mono (by omega)).congr
      (fun _ hx => h.direction hx i) ?_⟩
  intro X hx
  simp [Matrix.one_apply]

end Reads

end Scope

/-! ## Flat Maxwell comparison -/

/-- Model first-order Maxwell source. -/
def plumelet (b : KC) (H : Disk K K) (j : X3) (a : X4) (X : V4 K) :=
  b * (D j.succ (fun X => inc (H X a 0)) X -
    D 0 (fun X => inc (H X a j.succ)) X)

/-- Flat electric curvature source. -/
def quiver (b : KC) (H : Disk K K) (i j : X3) (X : V4 K) :=
  let f := plumelet b H j
  D 0 (f i.succ) X -
    KC.I * (D (i+1).succ (f (i+2).succ) X - D (i+2).succ (f (i+1).succ) X) -
    D i.succ (f 0) X

def Sensor.quiver (b : KC) (H : Disk K K) : Sensor → Scalar
  | .eye i j => Pulse.quiver b H i j
  | .hooded r s i j => D r.succ (D s.succ (Pulse.quiver b H i j))

namespace Scope

variable {P : Port}

theorem lower_read {s : Scope P} {k} (c : s.Cast k)
    {f} (h : License 0 f) (t) :
    s.Reads 1 (f P.color t) (fun _ => 0) := by
  refine ⟨h.licensed P t,.drop ((RegularZ.const _).smul
    (s.point_comp (h.licensed P t) (fun _ => id) le_rfl)) ?_⟩
  intro X hx
  have w := h.scaled P (s.on_deck hx) (source_bound c hx) t
  rw [scale,unit,pow_one,mul_comm s.factor,mul_div_right_comm,← smul_smul]
  zprice [s.boundary,s.tiny,s.depth,w,P.pos,P.credit]

theorem contour_read {s : Scope P} {k} (c : s.Cast k) (i j) :
    s.Reads 0 (contour P.color i j) (fun X => inc (glow k X i j)) := by
  refine ⟨(License.contour_pass 0 i j).licensed P 0, ?_⟩
  refine (s.conf_sim.smul ((stamp_sim c).entry i j)).ofK.congr ?_ ?_
  · intro X _
    beta_reduce
    rw [scale,Port.color,read_contour,Algebra.smul_def (s.unit 0),← inc,← map_mul,
      Matrix.smul_apply,smul_eq_mul,smul_eq_mul,unit,conf]
    congr 1
    ring
  · intro X _
    simp

/-- Phase approximation. -/
abbrev Tuned (s : Scope P) (t : K) (b : KC) :=
  s.Sim 0 (fun X => token t (s.point X)) (fun _ => b)

theorem frozen (s : Scope P) (t) : s.Tuned t (token t s.y) :=
  s.freeze (Wax.phase.reg t).thick (Wax.phase.price t)

variable {s : Scope P} {k} (c : s.Cast k) {t : K} {b} (d : s.Tuned t b)
include c d

private theorem head_read (j a) {f} (h : License 0 f) :
    s.Reads 1 (fun Y => token t Y * (rotorLine P.color j a Y + f P.color t Y))
      (plumelet b (glow k) j a) := by
  have v := ((((contour_read c a 0).step j.succ).sub
    ((contour_read c a j.succ).step 0)).add (lower_read c h t)).mul
    ((Wax.phase.reg t).weaken P.cost_nonneg) d
  simp only [add_zero] at v
  exact v

theorem ink_read (j) : s.Reads 1 (ink P.color t j) (plumelet b (glow k) j 0) :=
  head_read c d j 0 (License.low_pass 0 j)

theorem ink₂_read (j i) :
    s.Reads 1 (ink₂ P.color t j i) (plumelet b (glow k) j i.succ) :=
  head_read c d j i.succ (License.low₂_pass 0 i j)

theorem paint_read (i j) : s.Reads 2 (paint P.color t i j) (quiver b (glow k) i j) := by
  have h := ink₂_read c d j
  have w := ((((h (i+2)).step (i+1).succ).sub ((h (i+1)).step (i+2).succ)).add
    (h i).raise).mul (.const KC.I) (.const (by zprice []))
  simp only [add_zero] at w
  exact (((h i).step 0).sub w).sub ((ink_read c d j).step i.succ)

theorem grab_read (i : Sensor) :
    s.Reads i.order (i.grab P.color t) (i.quiver b (glow k)) := by
  cases i with
  | eye => exact paint_read c d _ _
  | hooded => exact ((paint_read c d _ _).step _).step _

end Scope

section

variable {X : V4 K} {H : Disk K K} (h : niceM H X)
include h

theorem nice_plumelet (b j a) : nice (plumelet b H j a) X :=
  (nice_const _).mul
    (((nice_map (E := KC) (h a 0)).diff _).sub ((nice_map (h _ _)).diff _))

theorem nice_quiver (b i j) : nice (quiver b H i j) X := by
  have a := nice_plumelet h b j
  exact (((a _).diff _).sub ((nice_const _).mul
    (((a _).diff _).sub ((a _).diff _)))).sub ((a _).diff _)

theorem plumelet_d (i j a) :
    D i (plumelet 1 H j a) X =
      inc (EE.Spot.ddm H X i j.succ a 0 - EE.Spot.ddm H X i 0 a j.succ) := by
  let r := (h a 0).diff j.succ
  let s := (h a j.succ).diff 0
  rw [D_congr (nice_plumelet h 1 j a) (g := fun X =>
    ι (D j.succ (fun Y => H Y a 0) X - D 0 (fun Y => H Y a j.succ) X)),
    D_map (r.sub s), D_sub r s]
  · rfl
  · filter_upwards [h.eventually] with Y hy
    rw [plumelet,one_mul,inc,D_map (hy _ _),D_map (hy _ _),map_sub]

theorem quiver_real (i j) : (quiver 1 H i j X).re = ribbon H X i j := by
  simp [quiver,plumelet_d h,ribbon,inc]
  ring

omit h in
private theorem shine_d {f : Scalar} {g : V4 K → K} (hf : nice f X)
    (e : ∀ᶠ Y in hood X, (f Y).re = g Y) (i) :
    (D i f X).re = D i g X := by
  change HolAt f X at hf
  have n : nice (fun Y => (f Y).re) X := hf.linear shine
  rw [← D_congr n e]
  exact ((hf.hasDifZ (Pi.single i 1)).linear shine).difZ.symm

theorem quiver_dr (i j b) :
    (D b (quiver 1 H i j) X).re = D b (fun Y => ribbon H Y i j) X :=
  shine_d (nice_quiver h _ _ _) (h.eventually.mono fun _ a => quiver_real a i j) b

theorem quiver_view (e : Sensor) :
    (e.quiver 1 H X).re = e.view (flatLoad H X) := by
  cases e with
  | eye => exact quiver_real h _ _
  | hooded _ s i j =>
    exact shine_d ((nice_quiver h _ _ _).diff _)
      (h.eventually.mono fun _ a => quiver_dr a i j s.succ) _

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse
