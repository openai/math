module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet.Shield
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaPDOAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet

open scoped Names

open_stabilization_methods

/-!
# The packet's physical indicial model

After conormal propagation, compare each signed equation with the
physical collar model (same scalar phase to first order, same
transport term on the lifted horizon). The error retains two
conormal slots and is of order `H^{1.06}`, adequate for traditional
pointwise transport. Combine both signs to obtain the model used in
the flux test. See `Venue.Valid.model`.

We also compare the original wave data, after applying
`Λ^{1−S}`, with expressions built out of the model solution at
the terminal seam. Besides a smooth nonvanishing (at the source)
factor on that term, the displacement-dual component involves a
divergence. Error is `H¹` on the velocity-dual component, `L²` on
the displacement-dual component. This interface (`Broadcast`)
allows testing on probes in physical space, and recovering rough
wave-appropriate regularity.

Compare Hg3.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.RealArith
section
open scoped SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Packet

open SmoothBranching.Micro SmoothBranching.Ultra Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I J : Type} [Fintype I] [Fintype J] {P : ℝ} {k : ℕ}

namespace Smooth
open SmoothBranching.Extensions
open SmoothBranching.Stab.Packet.Smooth
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ → V 3 → E} (h : Smooth k a)
include h

lemma of_le {l} (hl : l ≤ k) : Smooth l a :=
  ⟨h.cd.of_le (by exact_mod_cast hl),h.per⟩

lemma slice (t) : ContDiff ℝ k (a t) :=
  h.cd.comp (contDiff_const.prodMk contDiff_id)

lemma post {f : E → F} (hf : ContDiff ℝ k f) :
    Smooth k (fun t x => f (a t x)) :=
  ⟨hf.comp h.cd,fun t x j => by rw [h.per t x j]⟩

lemma path : HPath univ k 0 (fun t (z : Ph) => a t z.1) where
  cd _ _ _ := h.cd.contDiffAt.comp _ (contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd))
  deck _ _ _ := h.per _ _
  dil _ _ _ _ _ := by rw [Real.rpow_zero,one_smul]; rfl

lemma jnorm_cont : Continuous (fun p : ℝ × V 3 => jnorm k (a p.1) p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hg : TendsCAt k (𝓝 p) (fun q => a q.1) (a p.1) p.2 :=
    ((tendsCAt_const (continuous_fst.tendsto p)).prodMk tendsCAt_id).andThen
      h.cd.contDiffAt.tendsCAt
  have hg' := hg.tendsto_jnorm (by rfl)
  have hu := hg'.comp (tendsto_id.prodMk (continuous_snd.tendsto p))
  exact hu

lemma jet_bound (P) : ∃ C, ∀ t ∈ Slab P, ∀ x, jnorm k (a t) x ≤ C := by
  obtain ⟨C,hc⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := P)).prod cell_compact).bddAbove_image
    h.jnorm_cont.continuousOn
  refine ⟨C, fun t ht x => ?_⟩
  obtain ⟨y,hy,j,rfl⟩ := cell_repr x
  rw [← jnorm_comp_add_right,show (fun x => a t (x + grid j)) = a t from
    funext fun x => h.per t x j]
  exact hc ⟨(t,y),⟨ht,hy⟩,rfl⟩

lemma tor_bound (P) : ∃ C, ∀ t ∈ Slab P, TorBall (sob k) (a t) C := by
  obtain ⟨_,hc⟩ := h.jet_bound P
  exact ⟨_,fun t ht => torBall_of_jnorm (h.per _) (h.slice _) (hc t ht)⟩

end Smooth

/-! ## True multiplication -/

def physical (a : ℝ → V 3 → Matrix J I ℂ) : Fam I J := fun t => vmulOp (a t)

lemma physical_cont {a : ℝ → V 3 → Matrix J I ℂ} (h : Smooth k a) :
    EntryContinuousOn (Slab P) (physical a) := by
  rintro ⟨n,i⟩ ⟨m,j⟩
  simp only [physical,mat_vmulOp]
  exact analyze_param_cont (f := fun t x => a t x i j)
    ((h.cd.continuous.matrix_elem i j).continuousOn) _

lemma physical_maps {a : ℝ → V 3 → Matrix J I ℂ} (h : Smooth k a) (l : ℝ)
    (hl : |l| ≤ k := by norm_num) :
    MapsOn (Slab P) (vsob l) (vsob l) (physical a) :=
  let ⟨_,hc⟩ := h.jet_bound P
  ⟨_,fun t ht => bd_vmulOp_jet (h.per _) (h.slice _) (hc t ht) hl⟩

variable {l : ℝ} {y : TV I}

lemma Reg.physical {a : ℝ → V 3 → Matrix J I ℂ} (hy : Packet.Reg P l y) (h : Smooth k a)
    (hl : |l| ≤ k := by norm_num) (hl' : |l-1| ≤ k := by norm_num) :
    Packet.Reg P l (instant (physical a) y) :=
  ((physical_maps h _ hl).ap (wpg_fitsOn hy)).wpg_mem
    ((physical_cont h).cont (physical_maps h _ hl') (compactWt_vsob (by rarith)) hy)

/-! ## Comparing true multiplication with regularized quantization -/

omit [Fintype I] [Fintype J] in
lemma maps_unif {l s : ℝ} {A : Fam I J}
    (h : ∀ (t : Hy ℝ), Ev (t ∈ Slab P) → OBd .base (vsob l) (vsob s) (A t) 1) :
    MapsOn (Slab P) (vsob l) (vsob s) A := by
  obtain ⟨n, hn⟩ := uniformize
    (fun n t => t ∈ Slab P → Bd (vsob l) (vsob s) (A t) n)
    (filter_all _ => fun t _ _ hle hb ht => (hb ht).mono (Nat.cast_le.mpr hle)) (by
      intro t
      by_cases ht : Ev (t ∈ Slab P)
      · obtain ⟨C, hb, hc⟩ := h t ht
        obtain ⟨c, he⟩ := bound_one_iff.mp (Budget.bound_base.mp hc)
        obtain ⟨n, hn⟩ := exists_nat_gt c
        exact ⟨n, filter_all _ => fun _ =>
          (¡hb).mono ((le_abs_self _).trans ((¡he).trans hn.le))⟩
      · exact ⟨0, filter_all _ => fun h => ((¡(ev_not.mpr ht)) h).elim⟩)
  exact ⟨_, ev_const.mp hn⟩

def flatSym {E : Type} (a : ℝ → V 3 → E) (t) (z : Ph) := a t z.1

def render (a : ℝ → V 3 → Matrix J I ℂ) : Fam I J :=
  emit (flatSym a)

section
variable [QuantAPI]

lemma render_Q {a : ℝ → V 3 → Matrix J I ℂ} (h : Smooth k a)
    (hk : 10000 ≤ k := by decide) : Q₂ P 0 (flatSym a) (render a) :=
  emit_Q₂ h.path hk

variable [ParaAPI] [ParaPDOAPI] [Nonempty (Stencil 3)]

lemma Smooth.cost {a : ℝ → V 3 → Matrix J I ℂ} (h : Smooth 10000 a) :
    MapsOn (Slab P) (vsob (-4)) (vsob 8) (physical a - render a) := by
  apply maps_unif
  intro t ht
  obtain ⟨r,hf⟩ := h.tor_bound P
  norm_num at hf
  obtain ⟨st⟩ := (inferInstance : Nonempty (Stencil 3))
  let c : ParaCfg 3 := ⟨st,0,true⟩
  obtain ⟨C,-,hm⟩ := st.bd_sub_pmul (by constructor <;> norm_num : ParaGain 3 10000 (-4) 8 0) I J
  have hp : OBd .base (vsob (-4)) (vsob 8) (physical a t - c.pmul (a t)) 1 :=
    ⟨_,ht.mono fun hx => hm c rfl rfl (hf _ hx), Budget.base.of_bound (.const _)⟩
  have hf' : a t ≲g[Budget.base,torGauge (sob 10000)] 1 :=
    ⟨_,ht.mono fun hx => hf _ hx,Budget.base.of_bound (.const _)⟩
  obtain ⟨b,⟨δ,hd,he,hb⟩,h0,h1⟩ := ((emit_Q h.path).op t ht).approx (-12) (.inl rfl)
  rw [zero_sub] at h0
  have h2 : OrdOp .base (-12) (c.pmul (a t) - weyl b) :=
    ParaCfg.pmul_sub_qt (c := c) ⟨_,.of_forall rfl⟩ (Budget.base.of_bound (.const _)) hf' hb
      ⟨hd,by rarith [he],by rarith [hd]⟩ h0 (by norm_num) (by norm_num) (by norm_num) _
  have rule (T : Hy (Op3 I J)) (h : OrdOp .base (-12) T) :
      OBd .base (vsob (-4)) (vsob 8) T 1 := by
    obtain ⟨c,hc,hb⟩ := h 8
    rw [show (8:ℝ) + -12 = -4 by norm_num] at hb
    exact ⟨_,hb,hc⟩
  simpa only [sub_sub_sub_cancel_right,sub_add_sub_cancel] using!
    hp.add ((rule _ h2).sub (rule _ h1))

lemma render_error {a : ℝ → V 3 → Matrix J I ℂ} (h : Smooth k a)
    (hy : Packet.Reg P l y) (hk : 10000 ≤ k := by decide) (hl : -4 < l := by rarith) :
    Packet.Reg P 8 (instant (physical a) y - instant (render a) y) := by
  rw [← instant_sub]
  have hc := (physical_cont (P := P) h).sub (render_Q h hk).cont
  have hm := (h.of_le hk).cost (P := P)
  exact (hm.ap (wpg_fitsOn (hy.mono hl.le))).wpg_mem
    (hc.cont hm (compactWt_vsob hl) hy)

end

omit [Fintype I] in
lemma Reg.sub {x y : TV I} (hx : Packet.Reg P l x) (hy : Packet.Reg P l y) : Packet.Reg P l (x-y) :=
  (wpg_valid ..).sub_mem hx hy

omit [Fintype I] in
lemma Reg.sum {ι : Type*} {s : Finset ι} {x : ι → TV I}
    (h : ∀ i ∈ s, Packet.Reg P l (x i)) : Packet.Reg P l (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => Reg.add) (wpg_valid ..).zero_mem h

variable [DecidableEq I]

def badge (α : ℝ → V 3 → ℂ) (t : ℝ) (x : V 3) : Matrix I I ℂ := α t x • 1

lemma Smooth.badge {α : ℝ → V 3 → ℂ} (h : Smooth k α) :
    Smooth k (badge (I := I) α) :=
  h.post (contDiff_id.smul contDiff_const)

lemma Smooth.complex {α : ℝ → V 3 → ℝ} (h : Smooth k α) :
    Smooth k (fun t x => (α t x : ℂ)) :=
  h.post Complex.ofRealCLM.contDiff

lemma Smooth.coord {X : ℝ → V 3 → V 3} (h : Smooth k X) (i) :
    Smooth k (fun t x => X t x i) :=
  h.post (contDiff_apply ℝ ℝ i)

def dop (i : Fin 3) : Fam I I := fun _ => vdiffOp i

def iXi (i : Fin 3) (_ : ℝ) (z : Ph) : ℂ := Complex.I * z.2 i

lemma path_iXi (i) : HPath univ k 1 (iXi i) where
  cd _ _ _ :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((contDiffAt_pi.mp (contDiffAt_snd.comp _ contDiffAt_snd)) i))
  deck _ _ _ _ := rfl
  dil _ _ _ _ _ := by simp [iXi,dilPhase,mul_left_comm]

lemma dop_q [QuantAPI] (i) :
    Q₂ P 1 (fun t z => iXi i t z • 1) (dop (I := I) i) := by
  have h : HPath univ 10000 1 (fun t z => iXi i t z • (1 : Matrix I I ℂ)) :=
    (path_iXi i).map ((ContinuousLinearMap.toSpanSingleton ℂ _).restrictScalars ℝ)
  exact ⟨⟨.const _,fun _ _ => Quant.vdiff i⟩,(emit_Q₂ h).jet⟩

lemma Reg.diff [QuantAPI] (hy : Packet.Reg P l y) (i) : Packet.Reg P (l-1) (instant (dop i) y) :=
  (dop_q i).toQ.psi.family.apply hy

/-! ## Quantizing vector fields -/

def fieldPhase (X : ℝ → V 3 → V 3) (t : ℝ) (z : Ph) : ℝ := -(X t z.1 ⬝ᵥ z.2)

lemma Smooth.fieldPhase {X : ℝ → V 3 → V 3} (h : Smooth k X) :
    HPath univ k 1 (fieldPhase X) where
  cd _ _ _ := by
    unfold Packet.fieldPhase dotProduct
    exact (ContDiffAt.sum fun i _ => (((h.coord i).cd.contDiffAt.comp _
      (contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd)))).mul
      ((contDiffAt_pi.mp (contDiffAt_snd.comp _ contDiffAt_snd)) i)).neg
  deck _ _ _ j := by
    exact congrArg (fun v => -(v ⬝ᵥ _)) (h.per _ _ j)
  dil _ _ _ _ _ := by simp [Packet.fieldPhase,dilPhase,dotProduct_smul]

def fieldSym (X : ℝ → V 3 → V 3) (t : ℝ) : MSym 3 I I :=
  oscSym (fieldPhase X t)

def color (X : ℝ → V 3 → V 3) (i : Fin 3) :=
  badge (I := I) (fun t x => (X t x i : ℂ))

lemma Smooth.color {X} (h : Smooth k X) (i) :
    Smooth k (color (I := I) X i) :=
  (h.coord i).complex.badge

omit [Fintype I] in
lemma fieldSym_eq (X) (t z) :
    fieldSym (I := I) X t z = ∑ i, iXi i t z • color X i t z.1 := by
  simp [fieldSym,oscSym,fieldPhase,dotProduct,Finset.mul_sum,Finset.sum_smul,color,badge,
    iXi,-Complex.coe_smul,smul_smul,mul_left_comm,mul_comm]

def preField (m : Fin 3 → Fam I I) := ∑ i, compose (m i) (dop i)

def postField (m : Fin 3 → Fam I I) := ∑ i, compose (dop i) (m i)

def symField (m : Fin 3 → Fam I I) := (2:ℂ)⁻¹ • (postField m + preField m)

def paints (X : ℝ → V 3 → V 3) (i) := render (I := I) (color X i)

variable {X : ℝ → V 3 → V 3}

namespace Smooth
open SmoothBranching.Stab.Packet.Smooth

variable (h : Smooth k X)
include h

lemma pre_Q [QuantAPI] (hk : 10000 ≤ k := by decide) :
    Packet.Q P 1 (99/100) (fieldSym X) (preField (I := I) (paints X)) := by
  have hp := Q.sum (s := Finset.univ) (P := P) (I := I) fun i _ =>
    ((render_Q (h.color i) hk).toQ.gain _).comp ((dop_q i).toQ.gain _)
  rw [zero_add] at hp
  refine hp.congr fun _ _ _ _ => ?_
  simp only [fieldSym_eq,Finset.sum_apply, Matrix.mul_smul, Matrix.mul_one, flatSym]

lemma sym_Q [QuantAPI] (hk : 10000 ≤ k := by decide) :
    Packet.Q P 1 (198/100) (fieldSym X) (symField (I := I) (paints X)) := by
  have hp := Q.sum (s := Finset.univ) (P := P) (I := I) fun i _ =>
    (dop_q i).symmetric (render_Q (h.color i) hk)
  rw [add_zero,← Finset.smul_sum,Finset.sum_add_distrib] at hp
  exact hp.congr fun _ _ _ _ => by simp only [fieldSym_eq,Finset.sum_apply,flatSym]

lemma post_Q [QuantAPI] (hk : 10000 ≤ k := by decide) :
    Packet.Q P 1 (99/100) (fieldSym X) (postField (I := I) (paints X)) := by
  have hp := Q.sum (s := Finset.univ) (P := P) (I := I) fun i _ =>
    ((dop_q i).toQ.gain _).comp ((render_Q (h.color i) hk).toQ.gain _)
  rw [add_zero] at hp
  refine hp.congr fun _ _ _ _ => ?_
  simp only [fieldSym_eq,Finset.sum_apply, Matrix.smul_mul, Matrix.one_mul, flatSym]

end Smooth

def actual (X : ℝ → V 3 → V 3) (i) := physical (I := I) (color X i)

lemma pre_actual (X) (t) : preField (I := I) (actual X) t = actField (X t) := by
  rw [preField, Finset.sum_apply]
  rfl

namespace Smooth
open SmoothBranching.Stab.Packet.Smooth

variable (h : Smooth k X)
include h

lemma post_actual (hk : 1 ≤ k) (t) :
    postField (I := I) (actual X) t - preField (actual X) t =
      vmulOp (fun x => divergence (X t) x • 1) := by
  rw [postField, preField, Finset.sum_apply, Finset.sum_apply,← Finset.sum_sub_distrib]
  simp only [actual,compose,dop,physical]
  have he i := vdiffOp_comm_vmulOp ((h.color (I := I) i).per t)
    (((h.color i).slice t).of_le (by exact_mod_cast hk)) i
  simp only [he,← map_sum]
  apply congrArg vmulOp
  funext x
  rw [Finset.sum_apply,divergence, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  let L : V 3 →L[ℝ] Matrix I I ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℝ 1).comp (ContinuousLinearMap.proj i)
  rw [show Packet.color (I := I) X i t = L ∘ X t from funext fun _ => Complex.coe_smul _ _]
  exact DFunLike.congr_fun ((L.hasFDerivAt.comp x
    ((h.slice t).differentiable (by exact_mod_cast Nat.ne_of_gt hk) x).hasFDerivAt).fderiv) _

variable [QuantAPI] [ParaAPI] [ParaPDOAPI] [Nonempty (Stencil 3)]

lemma pre_error (hy : Packet.Reg P l y)
    (hk : 10000 ≤ k := by decide) (hl : -2 ≤ l := by rarith) :
    Packet.Reg P 7 (instant (preField (actual X)) y - instant (preField (paints X)) y) := by
  simp only [preField,map_sum, LinearMap.sum_apply,instant_comp,← Finset.sum_sub_distrib]
  exact Reg.sum fun i _ => (render_error (h.color i) (hy.diff i) hk (by rarith [hl])).mono
    (by norm_num)

lemma post_error (hy : Packet.Reg P l y)
    (hk : 10000 ≤ k := by decide) (hl : -2 ≤ l := by rarith) :
    Packet.Reg P 7 (instant (postField (actual X)) y - instant (postField (paints X)) y) := by
  simp only [postField,map_sum, LinearMap.sum_apply,instant_comp,← Finset.sum_sub_distrib,
    ← map_sub]
  exact Reg.sum fun i _ =>
    ((render_error (h.color i) hy hk (by rarith [hl])).diff i).mono (by norm_num)

lemma sym_error (hy : Packet.Reg P l y)
    (hk : 10000 ≤ k := by decide) (hl : -2 ≤ l := by rarith) :
    Packet.Reg P 7 (instant (symField (actual X)) y - instant (symField (paints X)) y) := by
  simp only [symField,map_smul,instant_add,LinearMap.smul_apply,← smul_sub]
  rw [add_sub_add_comm]
  exact (fixedQ_good ..).pg_smul_mem _ ((h.post_error hy hk hl).add (h.pre_error hy hk hl))

end Smooth

omit [DecidableEq I] in
lemma Q.order [QuantAPI] {d e r : ℝ} {a} {A : Fam I J} (h : Packet.Q P d r a A) (he : d ≤ e) :
    Packet.Q P e r a A :=
  ⟨h.cont,fun t ht => (h.op t ht).order he⟩

/-! ## Reduction to physical indicial transport -/

variable {u : Tube} {a : Axis}

lemma Tube.Good.drift (hu : u.Good a) (t) :
    actField (I := I) (u.v t) = symField (actual u.v) t +
      vmulOp (fun x => u.shift t x • 1) := by
  rw [symField, Pi.smul_apply, Pi.add_apply,
    sub_eq_iff_eq_add.mp (hu.smooth_v.post_actual (by decide) t), pre_actual,add_assoc,
    ← two_smul ℂ,smul_add,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),add_right_comm,
    ← map_smul, ← map_add]
  suffices he : (2:ℂ)⁻¹ • (fun x => divergence (u.v t) x • (1 : Matrix I I ℂ)) +
      (fun x => u.shift t x • 1) = 0 by rw [he,map_zero,zero_add]
  ext; simp [Tube.shift]; ring

namespace Venue

local notation "K" => Fin 10
local notation "Mat" => Matrix K K ℂ

variable {v : Venue} {σ : Bool} {L : ℝ → V 3 → Mat}

/-- The leftover scalar principal symbol. -/
def drift (v : Venue) (u : Tube) (σ) (t) :=
  oscSym (I := K) (Packet.ham v.w σ t) + fieldSym u.v t

def lower (u : Tube) (L : ℝ → V 3 → Mat) (t x) :=
  L t x - u.shift t x • 1

lemma lower_smooth (hu : u.Good v.a) (hb : v.Beam u L) :
    Smooth 100000 (lower u L) :=
  ⟨hb.smooth.cd.sub (hu.shift.cd.smul contDiff_const),fun t x j => by
    rw [lower,hu.shift.per,hb.smooth.per];rfl⟩

lemma lower_zero (hu : u.Good v.a) (hb : v.Beam u L) (σ) :
    v.a.Zero (turn σ (turn σ (v.ld v.S) - flatSym (lower u L))) := by
  intro t x hx
  have he := hb.value t x 0 hx (by rw [abs_zero]; exact hu.pos.le)
  rw [Axis.loc_zero] at he
  rw [turn, Pi.sub_apply, Pi.sub_apply, turn, rot_rot]
  change v.ld v.S t _ - (L t (v.a.h.phase t x).1 - _) = 0
  rw [he,key]
  exact sub_eq_zero.mpr (add_sub_cancel_right ..).symm

lemma Valid.drift_path (h : v.Valid) (hu : u.Good v.a) (σ) :
    HPath univ 10002 1 (v.drift u σ) :=
  ((osc_path (h.rotates.region.path_p σ)).of_le (by decide)).add
    ((osc_path hu.smooth_v.fieldPhase).of_le (by decide))

lemma Valid.drift_zero (h : v.Valid) (hu : u.Good v.a) (σ) :
    v.a.Double (turn σ (v.drift u σ)) := by
  let d t z := v.p t z + fieldPhase u.v t z
  have hd : HPath univ 1 1 d :=
    (h.ham.path.of_le (by decide)).add (hu.smooth_v.fieldPhase.of_le (by decide))
  have hd' : v.a.Double d := by
    simpa only [sub_eq_add_neg] using! hu.match_ham
  let L := pol σ • phaseLin K
  have eq : turn σ (v.drift u σ) = fun t => L ∘ d t := by
    funext t z
    have e : fieldPhase u.v t (rot σ z) = pol σ * fieldPhase u.v t z := by
      simp [fieldPhase,rot,dilPhase,dotProduct_smul]
    rw [turn, drift, Pi.add_apply, fieldSym, oscSym, oscSym, v.ham_turn,rot_rot,e,
      ← add_smul,← mul_add,← Complex.ofReal_add,← mul_add]
    change _ = pol σ • phaseLin K (d t z)
    rw [← map_smul, phaseLin_apply];rfl
  rw [eq]
  refine ⟨fun t x hx => by simp only [Function.comp_apply,hd'.1 t x hx,map_zero],
    fun t x hx => ?_⟩
  have hn : (v.a.h.phase t x).2 ≠ 0 := h.good.pole.valid.p_ne t x
  have hd := ((hd.slice (mem_univ t)).cd hn).differentiableAt (by decide)
  rw [(L.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv,hd'.2 _ _ hx]
  simp

variable [QuantAPI] [ParaAPI] [ParaPDOAPI] [Nonempty (Stencil 3)]

lemma Valid.transport (h : v.Valid) (hu : u.Good v.a) (hb : v.Beam u L)
    {p} (hp : Generators.Good p v.a) {ζ} {y : TV K} (hy : Transmission v p ζ σ y) :
    ∃ e, (p.wire σ).CM v.P 2 (106/100) e ∧
      PathDerivOn (Slab v.P) y (fun t =>
        vmulOp (L t) (y t) - actField (u.v t) (y t) + e t) := by
  obtain ⟨g,f,hg,hf,he⟩ := hy.law
  let b := turn σ (v.ld v.S)
  have bp := turn_path (h.pathd v.S) σ
  have bq := (emit_Q (P := v.P) bp).gain (198/100)
  let T := symField (paints u.v) (I := K)
  have q : Packet.Q v.P 1 (198/100) (v.drift u σ) (g - emit b + T) := by
    refine ((hg.quant.sub (bq.order (by norm_num))).add hu.smooth_v.sym_Q).congr ?_
    intro t _ z _
    simp only [Pi.add_apply, Pi.sub_apply,genSym,drift,add_sub_cancel_right]
  have h₁ := hp.two hy.cm (h.drift_path hu σ) q (h.drift_zero hu σ)
  have hl := lower_smooth hu hb
  have h₂ := hp.one hy.cm.prev
    ((bp.of_le (by decide)).sub (hl.path.of_le (by decide)))
    ((bq.sub (render_Q hl).toQ).gain _) (lower_zero hu hb σ)
  have h₃ := Rig.cm_of_reg (m := 2) (l := 106/100) (hp.valid σ)
    (((hf.mono (by norm_num)).add
      ((hu.smooth_v.sym_error hy.cm.reg).mono (by norm_num))).sub
      ((render_error hl hy.cm.reg).mono (by norm_num)))
  refine ⟨_, (h₃.add h₁.lo).add h₂.lo, he.congr_deriv (fun t _ => ?_)⟩
  have eq : physical (Venue.lower u L) t =
      vmulOp (L t) - vmulOp (fun x => u.shift t x • 1) :=
    map_sub vmulOp _ _
  simp only [Pi.add_apply,Pi.sub_apply,instant_apply,LinearMap.add_apply,LinearMap.sub_apply,
    hu.drift,eq,b,T]
  abel

end Venue

/-! ## Extracting the needed conormal consequences -/

def loadPower (b : ℝ → V 3 → ℝ) (n : ℕ) : Fam I I :=
  fun t => multiply (fun x => (b t x : ℂ)^n)

namespace Generators.Good
open SmoothBranching.Stab.Packet.Generators SmoothBranching.Stab.Packet.Generators.Good

variable [QuantAPI] [ParaAPI] [ParaPDOAPI] [Nonempty (Stencil 3)]
  {σ : Bool} {p : Generators} (hp : p.Good a) (hu : u.Good a)
include hp hu

lemma tangential (hy : (p.wire σ).CM a.P 2 (106/100) y)
    (hX : Tangent u.b X) :
    Packet.Reg a.P (103/100) (fun t => actField (X t) (y t)) := by
  have hz : a.Zero (turn σ (fieldSym (I := I) X)) := by
    intro t x hx
    have he := hX.field t (a.h.phase t x).1
    rw [hu.grad _ _ hx,dotProduct_comm] at he
    change _ ⬝ᵥ (a.h.phase t x).2 = 0 at he
    simp [turn,fieldSym,oscSym,fieldPhase,rot,dilPhase,dotProduct_smul,he]
  have h := hp.one hy ((osc_path hX.smooth.fieldPhase).of_le (by decide)) hX.smooth.pre_Q hz
  have hi := ((hX.smooth.pre_error hy.reg).mono (show 103/100 ≤ (7:ℝ) by norm_num)).add
    (h.reg.mono (by rarith))
  rw [sub_add_cancel] at hi
  simpa only [show instant (preField (actual X)) y = _ from
    funext fun t => congrArg (· (y t)) (pre_actual X t)] using hi

lemma weight {m : ℕ} (hy : (p.wire σ).CM a.P (m+1) l y) (hl : 0 ≤ l)
    (hml : l + m ≤ 6) :
    (p.wire σ).CM a.P m (l + 97/100)
      (instant (physical (badge (fun t x => (u.b t x : ℂ)))) y) := by
  have hb := hu.smooth_b.complex.badge (I := I)
  have hz : a.Zero (turn σ (flatSym (badge (I := I) (fun t x => (u.b t x : ℂ))))) := by
    intro t x hx
    simp [turn,flatSym,badge,rot,dilPhase,hu.on t x hx]
  have h := hp.one hy (hb.path.of_le (by decide)) ((render_Q hb).toQ.gain _) hz
  rw [sub_zero] at h
  have herr := render_error hb hy.reg (hl := by rarith [hl])
  have ht := (Rig.cm_of_reg (hp.valid σ) (herr.mono ?_)).add h
  · rwa [sub_add_cancel] at ht
  rarith [hml]

lemma weights {n : ℕ} (hy : (p.wire σ).CM a.P n l y) (hl : 0 ≤ l)
    (hs : l+n ≤ 7) :
    Packet.Reg a.P (l+n*(97/100)) (instant (loadPower u.b n) y) := by
  induction n generalizing l y with
  | zero =>
    rw [show instant (loadPower u.b 0) y = y from funext fun t => by
      simp [instant_apply,loadPower,multiply,vmulOp_const]
      exact DFunLike.congr_fun mmulOp_one _,
      Nat.cast_zero,zero_mul,add_zero]
    exact hy.reg
  | succ n ih =>
    rw [Nat.cast_succ] at hs ⊢
    have hi := ih (hp.weight hu hy hl (by rarith [hs])) (by rarith [hl]) (by rarith [hs])
    apply pg_congr (hi.mono (by rarith))
    intro t ht
    have hf : Fits 1 (y t) := by rw [← vsob_zero]; exact (hy.reg.fits ht).vmono hl
    have hc := (hu.smooth_b.complex.slice t).continuous
    rw [instant_apply,instant_apply,instant_apply,physical,loadPower,loadPower,multiply,multiply,
      vmulOp_vmulOp _ _ hf]
    · simp only [badge, Matrix.smul_mul, Matrix.one_mul, smul_smul,pow_succ]
    · exact (hc.pow n).smul continuous_const
    · exact hc.smul continuous_const

end Generators.Good

lemma Venue.Valid.model [Geometry.Sheet.PoleAPI] [Geometry.Sheet.RayAPI] [Gear.TurnAPI]
    [QuantAPI] [ParaAPI] [ParaPDOAPI] [Nonempty (Stencil 3)]
    {v : Venue} (h : v.Valid) (hu : u.Good v.a)
    {ζ : ℂ} (hz : ‖ζ‖ = 1) {p} (hp : Generators.Good p v.a)
    {y : Bool → TV (Fin 10)} (hy : ∀ σ, Transmission v p ζ σ (y σ)) :
    ∃ s, Model v.a u (h.roof hu hz) s ∧ s.y = y false - y true := by
  obtain ⟨L,hL⟩ := h.beam hu
  obtain ⟨f,hf,tf⟩ := h.transport hu hL hp (hy false)
  obtain ⟨g,hg,tg⟩ := h.transport hu hL hp (hy true)
  let s : Singular (Fin 10) := ⟨v.P,u.b,u.v,L,y false - y true,f - g,ζ⟩
  refine ⟨s,⟨h.good,hu,?_,rfl,rfl,rfl,h.matched hu hz hL,h.roof_hyp hu hz⟩,rfl⟩
  refine ⟨h.positive,hu.smooth_b,hu.periodic_b.eq,hu.grad_ne h.good,
    hu.smooth_v.of_le (by decide),hL.smooth,
    (hy false).cm.reg.sub (hy true).cm.reg,?_,?_,?_,hf.reg.sub hg.reg,?_,?_⟩
  · intro n hn
    change Packet.Reg v.P n (instant (loadPower u.b n) (y false - y true))
    rw [map_sub]
    have hd : (n:ℝ) ≤ 3 := by exact_mod_cast hn
    have hi σ := hp.weights hu ((hy σ).cm.weaken (hk := show n ≤ 4 by omega))
      (by norm_num) (by rarith [hd])
    exact ((hi false).sub (hi true)).mono (by rarith [hd])
  · simp only [s,Pi.sub_apply,smul_sub]
    rw [sub_sub_sub_comm]
    exact ((hy false).jump.sub (hy true).jump).vmono (by norm_num)
  · exact (tf.sub tg).congr_deriv fun t _ => by simp only [s,Pi.sub_apply,map_sub]; abel
  · change Packet.Reg v.P 3 (instant (loadPower u.b 2) (f-g))
    rw [map_sub]
    exact ((hp.weights hu hf (by norm_num) (by norm_num)).sub
      (hp.weights hu hg (by norm_num) (by norm_num))).mono (by norm_num)
  · intro X hX
    simpa only [s,Pi.sub_apply,map_sub] using!
      (hp.tangential hu hf hX).sub (hp.tangential hu hg hX)

end

/-! ## Reconstruction -/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Packet

open SmoothBranching.Micro SmoothBranching.Ultra Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] [DecidableEq I] {P : ℝ}

def reader [SignChoice] (w : Medium I) (S : ℝ) (σ b : Bool) : Fam I I :=
  fun t => weightOp (vsob (1-S)) ∘ₗ adj (bentry (fr w S t).D σ b)

def ratio (w : Medium I) (t) (z : Ph) :=
  freqRad (1/2) z / (2 * Real.sqrt ((w t).H z))

def panel (w : Medium I) (σ b : Bool) (t : ℝ) (z : Ph) : Matrix I I ℂ :=
  (((ratio w t z * pol σ : ℝ) : ℂ) *
    if b then Complex.I else (ham w (!σ) t z : ℂ)) • 1

lemma Studio.reader_Q [SignChoice] [SignStaticAPI] [SignAPI] [QuantAPI]
    {w : Medium I} {c : ParaCfg 3} (h : Studio P w c) (S σ b) :
    Packet.Q P (if b then 0 else 1) (99/100) (panel w σ b) (reader w S σ b) := by
  have hc : EntryContinuousOn (Slab P) (fun t => bentry (fr w S t).D σ b) := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp only [mat_bentry]
    exact (h.frame S).deriv.cont _ _
  have hq : Packet.Q P (signLevel S b) 1
      (fun t z => ((w t).encSym S σ b z • (1 : Matrix I I ℂ))ᴴ)
      (fun t => adj (bentry (fr w S t).D σ b)) :=
    ⟨cont_adj hc, fun t ht => ((h.room.model S ht).qD σ b).adj⟩
  have hm : Packet.Q P (1-S) 2 (fun _ z => freqRad (1-S) z • (1 : Matrix I I ℂ))
      (fun _ => weightOp (vsob (1-S))) :=
    ⟨.const _,fun _ _ => Quant.weightRad _⟩
  rw [show (if b then 0 else 1) = 1-S + signLevel S b by
    cases b <;> simp only [signLevel] <;> split <;> ring]
  refine ((hm.gain _).comp (hq.gain _)).congr (fun t _ z hz => ?_)
  have hr : ratio w t z =
      freqRad (1-S) z * freqRad (S-1/2) z / (2 * Real.sqrt ((w t).H z)) := by
    rw [ratio,← freqRad_add hz]
    ring_nf
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
    ← Complex.coe_smul,smul_smul,panel,hr]
  congr 1
  cases b <;> simp [WC.encSym,ham] <;> ring

omit [DecidableEq I] in
lemma path_ratio {w : Medium I} (h : WC.Region univ 200000 w) :
    HPath univ 200000 0 (ratio w) where
  cd ht _ hz :=
    ((HClass.freqRad (k := 200000) (1/2)).path.cd ht hz).div
      (contDiffAt_const.mul ((h.path_H.cd ht hz).sqrt (h.H_pos ht hz).ne'))
      (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (Real.sqrt_pos.mpr (h.H_pos ht hz)).ne')
  deck ht _ hz j := by
    rw [ratio, h.path_H.deck ht hz j]
    rfl
  dil ht _ hz _ hr := by
    rw [ratio, freqRad_dil, h.path_H.dil ht hz hr,Real.rpow_zero,one_smul, Real.rpow_one,
      smul_eq_mul, Real.sqrt_mul hr.le, mul_left_comm (2:ℝ), abs_of_pos hr,
      ← Real.sqrt_eq_rpow, mul_div_mul_left _ _ (Real.sqrt_pos.mpr hr).ne']; rfl

lemma path_panel {w : Medium I} (h : WC.Region univ 200000 w) (σ b : Bool) :
    HPath univ 200000 (if b then 0 else 1) (panel w σ b) := by
  have hr : HPath univ 200000 0 (fun t z => ((ratio w t z * pol σ : ℝ) : ℂ)) :=
    (path_ratio h).map (Complex.ofRealCLM.comp
      (ContinuousLinearMap.toSpanSingleton ℝ (pol σ)))
  let L := (ContinuousLinearMap.toSpanSingleton ℂ (1 : Matrix I I ℂ)).restrictScalars ℝ
  cases b with
  | false =>
    exact (((hr.smul ((h.path_p (!σ)).map Complex.ofRealCLM)).order (by simp)).map L)
  | true =>
    exact ((hr.map ((ContinuousLinearMap.toSpanSingleton ℂ Complex.I).restrictScalars ℝ)).map L)

namespace Venue

structure Receiver (v : Venue) (α : ℝ → V 3 → ℂ) (X : ℝ → V 3 → V 3) : Prop where
  dye : Smooth 100000 α
  field : Smooth 100000 X
  hue (t x) : rad x = 1 →
    α t (v.a.h.phase t x).1 = ratio v.w t (v.a.h.phase t x) * Complex.I
  sound (t x) : rad x = 1 →
    X t (v.a.h.phase t x).1 ⬝ᵥ (v.a.h.phase t x).2 =
      -ham v.w true t (v.a.h.phase t x)

variable {v : Venue}

lemma Valid.receiver (h : v.Valid) {u : Tube} (hu : u.Good v.a) :
    ∃ α X, v.Receiver α X := by
  let f t x :=
    let z := v.a.h.phase t x
    (ratio v.w t z * Complex.I, (-Packet.ham v.w true t z) • z.2)
  obtain ⟨g,hg,he⟩ := hu.extend 100000 (by decide) f fun t x hx => by
    have hc := (h.good.reg.phase t hx).of_le (show 100000 ≤ _ by decide)
    have hn : (v.a.h.phase t x).2 ≠ 0 := h.good.pole.valid.p_ne t x
    have hc' := contDiffAt_fst.prodMk hc
    have hb := ((path_ratio h.rotates.region).of_le (show 100000 ≤ _ by decide)).cd (mem_univ t) hn
    have hp := ((h.rotates.region.path_p true).of_le (show 100000 ≤ _ by decide)).cd (mem_univ t) hn
    let s (w : ℝ × V 3) := (w.1,v.a.h.phase w.1 w.2)
    have hb' := hb.comp (f := s) (t,x) hc'
    have hc'' : ContDiffAt ℝ 100000
        (fun w : ℝ × V 3 => (ratio v.w w.1 (v.a.h.phase w.1 w.2) : ℂ)) (t,x) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (t,x) hb'
    exact (hc''.mul contDiffAt_const).prodMk
      ((hp.comp (f := s) (t,x) hc').neg.smul hc.snd)
  have e t x (hx : rad x = 1) : g t (v.a.h.phase t x).1 = f t x := by
    rw [← Axis.loc_zero]; exact he t x _ hx (by rw [abs_zero]; exact hu.pos.le)
  refine ⟨_,_,hg.post contDiff_fst,hg.post contDiff_snd,
    fun t x hx => congrArg Prod.fst (e t x hx),fun t x hx => ?_⟩
  have hk : rad (v.a.h.phase t x).2 = 1 := h.good.pole.valid.unit t x
  simp only [e t x hx,f,smul_dotProduct,← rad_sq, hk, one_pow, smul_eq_mul,mul_one]

namespace Receiver

local notation "K" => Fin 10

def hueSym (α : ℝ → V 3 → ℂ) (σ) :=
  (pol σ : ℂ) • flatSym (badge (I := K) α)

variable {α X} (hr : v.Receiver α X)
include hr

omit hr in
lemma opp (v : Venue) (σ t z) :
    ham v.w (!σ) t (rot σ z) = pol σ * ham v.w true t z := by
  cases σ with
  | false =>
    rw [show rot false z = z by simp [rot,pol,dilPhase]]
    simp [pol]
  | true =>
    rw [v.ham_turn true,← mul_assoc, show pol true * pol true = 1 from by norm_num [pol],one_mul]
    rfl

lemma hue_zero (σ) :
    v.a.Zero (turn σ (panel v.w σ true - hueSym α σ)) := by
  intro t x hx
  simp only [turn,panel,hueSym,flatSym,badge,Pi.sub_apply,Pi.smul_apply,ite_true,
    sub_eq_zero, smul_smul]
  have he : α t (rot σ (v.a.h.phase t x)).1 = _ := hr.hue t x hx
  rw [he,ratio,ratio,rot,freqRad_pol,WC.H_pol]
  congr 1
  push_cast; ring

lemma light_zero (σ) :
    v.a.Zero (turn σ (panel v.w σ false -
      fun t z => fieldSym X t z * hueSym α σ t z)) := by
  intro t x hx
  simp only [turn,panel,hueSym,flatSym,badge,Pi.sub_apply,Pi.smul_apply,Bool.false_eq_true,ite_false,
    sub_eq_zero,smul_smul,fieldSym,oscSym,Matrix.smul_mul,Matrix.one_mul,fieldPhase]
  rw [opp]
  rw [ratio,rot,freqRad_pol,WC.H_pol]
  simp only [dilPhase,dotProduct_smul,hr.sound t x hx,hr.hue t x hx,ratio,smul_eq_mul]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma hue_path (σ) : HPath univ 100000 0 (hueSym α σ) :=
  hr.dye.badge.path.map (ContinuousLinearMap.lsmul ℝ ℂ (pol σ))

end Receiver

local notation "K" => Fin 10

namespace Receiver

variable [SignChoice] [SignStaticAPI] [SignAPI] [QuantAPI]
  [ParaAPI] [ParaPDOAPI] [Nonempty (Stencil 3)]
variable {α X} (hr : v.Receiver α X)
  {c : ParaCfg 3} (hs : Studio v.P v.w c) {p} (hp : Generators.Good p v.a)
  {σ ζ} {y : TV K}
include hr hs hp

lemma loud (hy : Transmission v p ζ σ y) :
    Packet.Reg v.P 1 (instant (reader v.w v.S σ true) y -
      (pol σ : ℂ) • instant (physical (badge α)) y) := by
  have ha := ((render_Q (P := v.P) (hr.dye.badge (I := K))).toQ.gain (99/100)).smul
    (pol σ : ℂ)
  have hc := ((path_panel hs.region σ true).of_le (show 10001 ≤ _ by decide)).sub
    ((hr.hue_path σ).of_le (by decide))
  have hd := hp.one hy.cm hc ((hs.reader_Q v.S _ true).sub ha) (hr.hue_zero σ)
  rw [instant_sub,map_smul,LinearMap.smul_apply] at hd
  have he : Packet.Reg v.P 8 ((pol σ : ℂ) • (_ - _)) :=
    (fixedQ_good ..).pg_smul_mem _ (render_error hr.dye.badge hy.cm.reg)
  rw [smul_sub] at he
  simpa only [sub_sub_sub_cancel_right] using! (hd.reg.mono (show 1 ≤ _ by norm_num)).sub (he.mono (by norm_num))

lemma light (hy : Transmission v p ζ σ y) :
    Packet.Reg v.P 0 (instant (reader v.w v.S σ false) y -
      instant (postField (actual X)) ((pol σ : ℂ) • instant (physical (badge α)) y)) := by
  have ha := hr.field.post_Q (P := v.P) (I := K)
  have hc := ((path_panel hs.region σ false).of_le (show 10001 ≤ _ by decide)).sub <|
    ((((osc_path hr.field.fieldPhase).mmul (hr.hue_path σ)).order
      (by norm_num))).of_le (by decide)
  have hq := ha.comp (((render_Q hr.dye.badge).toQ.gain _).smul (pol σ : ℂ))
  rw [add_zero] at hq
  have hd := hp.one hy.cm hc ((hs.reader_Q v.S _ false).sub hq) (hr.light_zero σ)
  rw [instant_sub,instant_comp,map_smul,LinearMap.smul_apply] at hd
  have hv : Packet.Reg v.P (12/100) ((pol σ : ℂ) • instant (physical (badge α)) y) :=
    (fixedQ_good ..).pg_smul_mem _ (hy.cm.reg.physical hr.dye.badge)
  have he : Packet.Reg v.P 8 ((pol σ : ℂ) • (_ - _)) :=
    (fixedQ_good ..).pg_smul_mem _ (render_error hr.dye.badge hy.cm.reg)
  have he := ha.psi.family.apply he
  rw [smul_sub,map_sub] at he
  have hg := (hd.reg.mono (show 0 ≤ _ by norm_num)).sub (he.mono (by norm_num))
  rw [sub_sub_sub_cancel_right] at hg
  have hg := hg.sub ((hr.field.post_error hv).mono (by norm_num))
  rwa [sub_sub_sub_cancel_right] at hg

end Receiver

end Venue

def divField (X : V 3 → V 3) : Op3 I I :=
  ∑ i, vdiffOp i ∘ₗ multiply (fun x => (X x i : ℂ))

lemma post_eq (X) (t) : postField (actual (I := I) X) t = divField (X t) := by
  rw [postField,Finset.sum_apply]
  rfl

def out (S : ℝ) (b : Bool) (x : Data I) :=
  weightOp (vsob (1-S)) (bpr b x)

structure Broadcast (S : ℝ) (α : V 3 → ℂ) (X : V 3 → V 3)
    (x : Data I) (w : FSeq 3 I) : Prop where
  per : TPer α
  cd : ContDiff ℝ 100 α
  per_X : TPer X
  cd_X : ContDiff ℝ 100 X
  high : Fits (vsob 1) (out S true x - multiply α w)
  low : Fits (vsob 0) (out S false x - divField X (multiply α w))

lemma Studio.out [SignChoice] [SignStaticAPI] [SignAPI]
    {w : Medium I} {c : ParaCfg 3} (hs : Studio P w c)
    {S x y l} (hy : Orbit P w c S x y) (hf : Fits (vsob l) (y P)) (b) :
    Packet.out S b x = reader w S false b P (part y false P) +
      reader w S true b P (part y true P) := by
  rw [Packet.out,hs.read_row hy hf b, ← hs.seam, Fintype.sum_bool,map_add,add_comm]
  rfl

lemma Venue.Receiver.broadcast [SignChoice] [SignStaticAPI] [SignAPI] [QuantAPI]
    [ParaAPI] [ParaPDOAPI] [Nonempty (Stencil 3)]
    {v : Venue} {α X} (hr : v.Receiver α X)
    {c : ParaCfg 3} (hs : Studio v.P v.w c)
    {p} (hp : Generators.Good p v.a)
    {x y ζ l} (hy : Orbit v.P v.w c v.S x y) (hf : Fits (vsob l) (y v.P))
    (ht : ∀ σ, Transmission v p ζ σ (part y σ)) :
    Broadcast v.S (α v.P) (X v.P) x (part y false v.P - part y true v.P) := by
  have hk : v.P ∈ Slab v.P := right_mem_Icc.mpr hs.pos.le
  refine ⟨hr.dye.per _, (hr.dye.slice _).of_le (by decide), hr.field.per _,
    (hr.field.slice _).of_le (by decide), ?_, ?_⟩
  · have h := ((hr.loud hs hp (ht false)).add (hr.loud hs hp (ht true))).fits hk
    simp only [pol,Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_one,
      Complex.ofReal_neg,one_smul,neg_one_smul, ← add_sub_add_comm, ← sub_eq_add_neg,
      ← map_sub, Pi.sub_apply,instant_apply] at h
    rw [hs.out hy hf]
    exact h
  · have h := ((hr.light hs hp (ht false)).add (hr.light hs hp (ht true))).fits hk
    simp only [pol,Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_one,
      Complex.ofReal_neg,one_smul,neg_one_smul, map_neg, ← add_sub_add_comm,
      ← sub_eq_add_neg, ← map_sub, Pi.sub_apply,instant_apply] at h
    rw [hs.out hy hf, ← post_eq]
    exact h

lemma maps_multiply {α : V 3 → ℂ} {k : ℕ}
    (hp : TPer α) (hc : ContDiff ℝ k α) {l : ℝ}
    (hl : |l| ≤ k := by norm_num) :
    Maps (vsob l) (vsob l) (multiply (I := I) α) :=
  maps_vmulOp_sob (fun x j => by rw [hp x j]) (hc.smul contDiff_const) hl

lemma maps_divField {X : V 3 → V 3} (hp : TPer X) (hc : ContDiff ℝ 100 X)
    {l : ℝ} (hl : |l| ≤ 100 := by norm_num) :
    Maps (vsob l) (vsob (l-1)) (divField (I := I) X) := by
  refine Maps.sum fun i _ => Maps.comp ?_
    (maps_multiply (k := 100) (fun x j => by simp only [Function.comp_apply,hp x j])
      (Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp hc i)) hl)
  simpa only [← vsob_add,sub_add_cancel] using (bd_vdiffOp (vsob (l-1)) i).maps

namespace Broadcast

variable {S : ℝ} {α : V 3 → ℂ} {X : V 3 → V 3} {x : Data I} {w : FSeq 3 I}

lemma recover (h : Broadcast S α X x w) (hw : Fits (vsob (29/100)) w) :
    Fits (D (S-29/100)) x := by
  have hi := (maps_multiply (k := 100) h.per h.cd).ap hw
  have lo := (maps_divField h.per_X h.cd_X).ap hi
  have h₁ := (h.high.vmono (show _ by norm_num)).add hi
  have h₂ := (h.low.vmono (show _ by norm_num)).add lo
  simp only [sub_add_cancel,out,fits_weightOp_iff,← vsob_add] at h₁ h₂
  apply fits_dual
  rintro (_|_)
  · exact h₂.vmono (by rw [signLevel_false]; rarith)
  · exact h₁.vmono (by rw [signLevel_true]; rarith)

end Broadcast

namespace Venue.Valid

variable {v : Venue} (h : v.Valid)
include h

lemma source_ham {u : Tube} (hu : u.Good v.a) :
    v.p 0 v.a.source =
      Bichar.ham (v.g (tx 0 v.a.source.1)) v.a.source.2 := by
  have he : v.a.path 0 v.a.N 0 = fun t => (Bichar.ray v.g 0 v.a.source t).1 := by
    funext t
    rw [Axis.path,mul_zero,Axis.loc_zero, ← h.good.pole.valid.invariant,← h.post_N]
    rfl
  have hn : v.a.source.2 ≠ 0 := h.good.pole.valid.p_ne _ _
  have hr := (h.laws.source_loop.through 0).lives.deriv
  have hu' := hu.path 0 v.a.N 0 0 v.a.N.2 (by simpa using hu.pos.le)
  simp only [he,Bichar.ray_self] at hu'
  rw [Bichar.ray_self] at hr
  have hh : Sliced (v.g (tx 0 v.a.source.1)) :=
    (h.zephyr.reg _ (by simpa using h.laws.source_loop.start)).sliced
  have hd : u.v 0 v.a.source.1 = Bichar.vel (v.g (tx 0 v.a.source.1)) v.a.source.2 :=
    hu'.unique ((ContinuousLinearMap.fst ℝ (V 3) (V 3)).hasFDerivAt.comp_hasDerivAt 0 hr)
  rw [← Bichar.dot_vel hh hn,← hd,dotProduct_comm,← h.post_N]
  exact sub_eq_zero.mp (hu.match_ham.1 0 _ v.a.N.2)

lemma clear {u : Tube} (hu : u.Good v.a) {α X} (hr : v.Receiver α X) :
    α v.P v.a.source.1 ≠ 0 ∧
    X v.P v.a.source.1 ⬝ᵥ v.a.source.2 ≠ - Bichar.ham (v.g (tx 0 v.a.source.1)) v.a.source.2 := by
  have he : v.a.h.phase v.P v.a.N = v.a.source := by
    have hp : Function.Periodic v.a.h.phase v.P :=
      fun s => funext (h.good.pole.periodic.phase_period s)
    rw [hp.eq,← h.post_N]
    rfl
  have hn : v.a.source.2 ≠ 0 := h.good.pole.valid.p_ne _ _
  have hr₁ := hr.hue v.P _ v.a.N.2
  have hr₂ := hr.sound v.P _ v.a.N.2
  rw [he] at hr₁ hr₂
  rw [hr₁,hr₂,← h.source_ham hu,Packet.ham,h.rotates.period.eq]
  constructor
  · have hp : 0 < ratio v.w v.P v.a.source :=
      div_pos (freqRad_pos hn _) (mul_pos (by norm_num)
        (Real.sqrt_pos.mpr (h.rotates.region.H_pos (mem_univ _) hn)))
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') Complex.I_ne_zero
  · change _ ≠ - (v.w 0).p false _
    simp [WC.p,pol]
    rarith [h.rotates.region.H_pos (mem_univ 0) hn]

end Venue.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet
