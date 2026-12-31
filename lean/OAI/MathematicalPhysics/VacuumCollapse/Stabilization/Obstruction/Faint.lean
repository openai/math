module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Vacuum
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Tools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Approximation for low regularity

Weak errors, density and period estimates with errors.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => V 4

/-!
## Classical convergence in the cylinder gauge

We'll go back and forth between gauges (for estimates) and joint
classical convergence (for geometry). Use only exact-order
comparisons, on regular cylinder fields, and the periodic seam.
-/

section

/-- Going to zero in a gauge, also with finite norm at every index. -/
def Faint {E I : Type} (g : Gauge E) (l : Filter I) (f : I → E) : Prop :=
  ∃ r : I → ℝ, Tendsto r l (𝓝 0) ∧ ∀ i, g (f i) (r i)

variable {E I : Type} {l : Filter I}

section
variable {F : Type} {p : Gauge E} {q : Gauge F} {f f' : I → E} {g : I → F}

theorem Faint.map (hf : Faint p l f) (h : ∀ i r, p (f i) r → q (g i) r) :
    Faint q l g :=
  let ⟨r, hr, hb⟩ := hf
  ⟨r, hr, fun i => h i _ (hb i)⟩

theorem Faint.take (hf : Faint p l f) (C : ℝ)
    (h : ∀ i r, p (f i) r → q (g i) (C*r)) :
    Faint q l g :=
  let ⟨r, hr, hb⟩ := hf
  ⟨fun i => C * r i, (mul_zero C) ▸ hr.const_mul C, fun i => h i _ (hb i)⟩

variable [AddCommGroup E] [Module ℝ E]

theorem Faint.add (hf : Faint p l f) (hf' : Faint p l f') (hp : p.Valid) :
    Faint p l (fun i => f i + f' i) := by
  obtain ⟨r,hr,h⟩ := hf
  obtain ⟨s,hs,h'⟩ := hf'
  exact ⟨_, (by simpa using hr.add hs : Tendsto (fun i => r i + s i) l (𝓝 0)), fun i => hp.add (h i) (h' i)⟩

theorem Faint.sub (hf : Faint p l f) (hf' : Faint p l f') (hp : p.Valid) :
    Faint p l (fun i => f i - f' i) := by
  obtain ⟨r,hr,h⟩ := hf
  obtain ⟨s,hs,h'⟩ := hf'
  exact ⟨_, (by simpa using hr.add hs : Tendsto (fun i => r i + s i) l (𝓝 0)), fun i => hp.sub (h i) (h' i)⟩

theorem faint_of (hp : p.Valid) (hf : ∀ i, p.mem (f i))
    (he : ∀ ε > 0, ∀ᶠ i in l, p (f i) ε) :
    Faint p l f := by
  refine ⟨_, tendsto_order.2 ⟨fun ε hε => .of_forall fun i =>
      hε.trans_le (hp.norm_nonneg (f i)), fun ε hε => ?_⟩, fun i => hp.self (hf i)⟩
  obtain ⟨δ,hδ,h⟩ := exists_between hε
  exact (he δ hδ).mono fun i hi => (hp.norm_le hi).trans_lt h

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : ℝ} {n : ℕ} {v : Ground E} {u : I → Ground E}

theorem iso_slab (hp : 0 < P) (hv : v.Class n univ)
    (ht : Function.Periodic v P) {r} (hi : Iso n (Icc 0 P) v r) :
    Iso n univ v r := by
  rw [Iso_jnorm_iff (.Icc hp) (hv.mono (subset_univ _))] at hi
  refine (Iso_jnorm_iff .univ hv).mpr ⟨hi.1, fun z _ => ?_⟩
  obtain ⟨m,hm,_⟩ := existsUnique_add_zsmul_mem_Ico hp (z 0) 0
  rw [zero_add] at hm
  let a := tx (m • P) (0 : V 3)
  have he : Function.Periodic v.uncurry a := by
    intro y
    unfold a
    rw [uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, ht.zsmul m]
    rfl
  have h := hi.2 (z + a) (by unfold a; rw [Pi.add_apply, tx_zero]; exact Ico_subset_Icc_self hm)
  rwa [← jnorm_comp_add_right, funext he] at h

theorem iso_faint (hp : 0 < P)
    (hu : ∀ i, (u i).Class n univ) (ht : ∀ i, Function.Periodic (u i) P)
    (hx : ∀ i, (u i).Per univ)
    (h : TendsCOn n l (fun i => (u i).uncurry) 0 univ) :
    Faint (Iso n univ) l u := by
  apply faint_of Iso_valid
  · intro i
    exact (Profile.iso ⟨by simpa using class_iff.mp (hu i),fun _ => hx i _ trivial⟩ (ht i) hp)
  intro ε hε
  let K := (fun p : ℝ × V 3 => tx p.1 p.2) '' (Icc 0 P ×ˢ cube)
  have hk : IsCompact K :=
    (isCompact_Icc.prod isCompact_cube).image (continuous_fst.tx continuous_snd)
  have hb := (TendsCOn.tendsto_jnorm_sub (fun _ _ => h _ trivial) hk le_rfl).eventually
    (ge_mem_nhds hε)
  simp only [sub_zero] at hb
  obtain ⟨s,hs,r,hr,he⟩ := mem_prod_iff.mp hb
  filter_upwards [hs] with i hi
  apply iso_slab hp (hu i) (ht i)
  refine (Iso_jnorm_iff (.Icc hp) ((hu i).mono (subset_univ _))).mpr ⟨hε.le, fun z hz => ?_⟩
  obtain ⟨m,hm⟩ := Micro.exists_norm_add_grid_le (sp z)
  have hz' : z + tx 0 (Micro.grid m) ∈ K :=
    ⟨(z 0, sp z + Micro.grid m), ⟨hz, mem_closedBall_zero_iff.mpr hm⟩, by
      dsimp
      simpa only [tx_sp, add_zero] using tx_add (z 0) 0 (sp z) (Micro.grid m)⟩
  have hb' : jnorm n (u i).uncurry (z + tx 0 (Micro.grid m)) ≤ ε :=
    @he (i,_) ⟨hi, subset_of_mem_nhdsSet hr hz'⟩
  rwa [← jnorm_comp_add_right, funext (per_iff.mp (hx i) m)] at hb'

theorem faint_tends (hu : ∀ i, (u i).Class n univ)
    (h : Faint (Iso n univ) l u) :
    TendsCOn n l (fun i => (u i).uncurry) 0 univ := by
  obtain ⟨r,hr,hb⟩ := h
  intro z _
  refine TendsCAt.of_tendsto_jnorm (.of_forall fun y => (hu _).at trivial) ?_
  exact squeeze_zero (fun _ => jnorm_nonneg ..)
    (fun _ => ((Iso_jnorm_iff .univ (hu _)).mp (hb _)).2 _ trivial)
    (hr.comp tendsto_fst)

end

/-!
## Approximating a supported cycle

Smooth in spacetime, preserving all periods; project back to
the support condition using the same spatial extension operator
as in the wave theory. We use an easy isotropic bound with a
generous derivative loss.
-/

section

open SmoothBranching.Micro Stabilization.Branching.Micro

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ParaPhysAPI] [RegAPI]
    {P : ℝ} {v : Ground E} {O : Set (V 3)}

private def extOp (st : Stencil 3) (O : Set (V 3)) : Ground E →ₗ[ℝ] Ground E where
  toFun f t := st.extendPhys O (f t)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a f := funext fun t => map_smul (st.extendPhys O) a (f t)

variable {st : Stencil 3} (h : st.Inward O)
include h

omit [RegAPI] in
private theorem kill {k} (hv : Supported O k v) : extOp st O v = 0 := by
  funext t
  refine ParaPhysAPI.extendPhys_zero h (hv.per _ trivial) ?_ (hv.vanish t)
  simpa only [Function.comp_def, id_eq, uncurry_tx] using
    (class_iff.mp hv.regular).continuous.comp (continuous_const (y := t) |>.tx continuous_id)

private theorem project (hc : ∀ k, v.Class k univ)
    (hv : v.Per univ) (ht : Function.Periodic v P) (hp : 0 < P) (k) :
    Cycle P O k (v - extOp st O v) := by
  have ho := h.torOpen.isOpen
  have hi (n : ℕ) : (Iso n univ).mem v :=
    Profile.iso ⟨by simpa using class_iff.mp (hc n), fun _ => hv _ trivial⟩ ht hp
  have hs : (extOp st O v).Class k univ := by
    obtain ⟨_,_,e⟩ := Iso_extendPhys (E := E) st (k+1)
    obtain ⟨_,hv'⟩ := hi (k+1+6)
    exact Iso_class (e ho hv' hv) isOpen_univ
  obtain ⟨r,hw : WaveBall 5 ..⟩ :=
    Iso_wave_mem (hi 6) .univ hv (hc 1) (by decide) (s := 5) (by norm_num)
  have hk (t) : TorBall (sob 5) (v t) r := (hw.pair t trivial).1
  have low : (3 : ℝ)+2 ≤ 5 := by norm_num
  obtain ⟨_,_,bd⟩ := ParaPhysAPI.bd_extendPhys (E := E) st low
  refine ⟨⟨(hc k).sub hs, fun t h => (hv t h).sub (bd ho (hk t)).per, ?_⟩, ?_⟩
  · exact fun t _ hx => sub_eq_zero.mpr
      (ParaPhysAPI.eqOn_extendPhys h low ⟨_,hk t⟩ hx).symm
  · exact ht.sub (fun t => congrArg (st.extendPhys O) (ht t))

omit h [NormedAddCommGroup E] [NormedSpace ℝ E]
    [RegAPI] [ParaPhysAPI] [FiniteDimensional ℝ E] in
private theorem time_iff :
    Function.Periodic v P ↔ Function.Periodic v.uncurry (tx P 0) := by
  constructor
  · intro h z
    rw [uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, h]
    rfl
  · intro h t
    funext x
    simpa only [← tx_add, add_zero, uncurry_tx] using h (tx t x)

theorem approximate {n} (hv : Cycle P O (n+6) v) (hp : 0 < P) :
    ∃ u : ℕ → Ground E, (∀ i k, Cycle P O k (u i)) ∧
      TendsCOn n atTop (fun i => (u i - v).uncurry) 0 univ := by
  obtain ⟨g,hg,hlim,hper⟩ := PDE.smoothApprox (n := (n+6 : ℕ))
    (by simpa using class_iff.mp hv.regular)
  let f i := Ground.curry (g i)
  have fc i k : (f i).Class k univ := by
    rw [class_iff, uncurry_curry]
    exact (hg i).of_le (WithTop.coe_le_coe.mpr le_top)
  have ft i : Function.Periodic (f i) P := by
    rw [time_iff, uncurry_curry]
    exact hper _ _ (time_iff.mp hv.periodic)
  have fx i : (f i).Per univ := by
    rw [per_iff, uncurry_curry]
    exact fun m => hper _ _ (per_iff.mp hv.per m)
  have dx i : (f i - v).Per univ := fun t ht => (fx i t ht).sub (hv.per t ht)
  have fd : Faint (Iso (n+6) univ) atTop (fun i => f i - v) := by
    refine iso_faint hp (fun i => (fc i _).sub hv.regular)
      (fun i => (ft i).sub hv.periodic) dx ?_
    intro z hz
    have hl : TendsCAt (n+6:ℕ) atTop (fun i => (f i).uncurry) v.uncurry z := by
      simpa [f, uncurry_curry] using hlim z hz
    have a := hl.sub (hv.regular.at trivial).tendsCAt
    simp only [sub_self] at a
    exact a
  have hv0 := kill h hv.toSupported
  obtain ⟨C,_,bd⟩ := Iso_extendPhys (E := E) st n
  have fe : Faint (Iso n univ) atTop (fun i => extOp st O (f i)) :=
    fd.take C fun i _ hi => by
      rw [← sub_zero (extOp st O (f i)), ← hv0, ← map_sub]
      exact bd h.torOpen.isOpen hi (dx i)
  have fd' : Faint (Iso n univ) atTop (fun i => f i - v) :=
    fd.map (fun _ _ hi => Iso_of_le hi (by omega))
  have cy i := project h (fc i) (fx i) (ft i) hp
  refine ⟨_, cy, faint_tends (fun i => (cy i n).regular.sub
    (hv.regular.of_le (by omega))) ?_⟩
  simpa only [sub_right_comm (f _) v] using fd'.sub fe Iso_valid

end

/-!
## Low estimates for high solutions

At a fixed spectral return, a sequence of periodic solutions with
zero projected seam tends to zero in low norm as the forcing tends
to zero in low norm. For this we assume the spectral cut negative.

No passage to completion. We work in the original splitting at 32,
measuring things in a much weaker (s=3) norm.
-/

section

variable {I J : Type} [Fintype I] {l : Filter J} {x : Return I} {r : ℝ}

local notation "N" => Phase.gauge (E := I → ℝ) 3

variable {f u : J → Ground (I → ℝ)} {v g : J → Phase (I → ℝ)}
variable {d : ℕ} {R : Phase (I → ℝ) →ₗ[ℝ] V d}

theorem faint_seam (s : x.Split r) (hr : x.rate < 0)
    (hv : ∀ i, (x.X 32).mem (v i)) (hg : ∀ i, (x.X 32).mem (g i)) (hp : ∀ i, x.proj (v i) = 0)
    (he : ∀ i, g i = v i - x.A (v i))
    (hf : Faint N l g) :
    Faint N l v := by
  obtain ⟨_,b⟩ := s.split
  have pg i : x.proj (g i) = 0 := by
    rw [he, map_sub, b.comm (hv i), hp, map_zero, sub_self]
  have w : (N).Valid := Phase.gauge_valid
  obtain ⟨C,hC⟩ := s.low (s := 3) (by norm_num) (by norm_num)
  have fg (n : ℕ) : Faint N l (fun i => (x.A ^ n) (g i)) :=
    hf.take (C * Green.weight x.rate n) fun i _ hi => by
      simpa only [pg, sub_zero] using hC.power n (hg i) hi
  have diff (n : ℕ) : Faint N l (fun i => v i - (x.A ^ n) (v i)) := by
    induction n with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, sub_self]
      exact ⟨_, tendsto_const_nhds, fun _ => w.zero⟩
    | succ n ih =>
      simpa only [he, map_sub, sub_add_sub_cancel, pow_succ, Module.End.mul_apply]
        using ih.add (fg n) w
  have ht : Tendsto (fun n : ℕ => Green.weight x.rate n) atTop (𝓝 0) := by
    simp only [Green.weight, Int.cast_natCast, Real.exp_nat_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hr)
  obtain ⟨n,hn⟩ := ((ht.const_mul C).eventually
    (ge_mem_nhds (show C * 0 < 1/2 by rw [mul_zero]; norm_num))).exists
  change C * Green.weight x.rate n ≤ 1/2 at hn
  refine (diff n).take 2 (fun i a h => ?_)
  have hi := w.self (Shop.state_mem.mp
    (Shop.state_mem_of_le (hv i) (by norm_num))).2
  have h' := hC.power n (hv i) hi
  rw [hp, sub_zero] at h'
  have h'' := w.norm_le (w.add h h')
  rw [sub_add_cancel] at h''
  exact w.mono hi (by linarith only [h'', mul_le_mul_of_nonneg_right hn (w.norm_nonneg (v i))])

structure Weak (x : Return I) (l : Filter J) (f : J → Ground (I → ℝ)) : Prop where
  high i : (x.Y 32).mem (f i)
  low : Faint (x.Y 3) l f

section

variable [RunAPI] [LabelAPI] (b : x.Base r) (s : x.Split r)

include b

theorem faint_run (hf : Weak x l f) (hu : ∀ i, x.m.Sol x.c 32 x.slab (f i) (u i))
    (hv : Faint N l (fun i => (u i).pair 0)) :
    Faint (Wave 3 x.slab) l u := by
  obtain ⟨a,ha,hA⟩ := hf.low
  obtain ⟨c,hc,hC⟩ := hv
  obtain ⟨M,hM⟩ := ((b.post.ready.can20.mono (subset_univ x.slab)).of_le
    (by norm_num : (3:ℝ) ≤ 20)).estimate b.pos Machine.aligned_zero (by norm_num)
  refine ⟨fun i => M * (c i + (x.P - 0) * a i), ?_, fun i => ?_⟩
  · simpa using (hc.add (ha.const_mul (x.P - 0))).const_mul M
  · exact hM.ws ((hu i).of_le (by norm_num)) (hC i)
      (Shop.force_mem_of_le (hf.high i) (by norm_num)) (Shop.forceBall (hA i)).ws

theorem faint_kick (hf : Weak x l f) :
    (∀ i, (x.X 32).mem (x.kick (f i))) ∧ Faint N l (fun i => x.kick (f i)) := by
  let w i := x.solve (0, f i)
  have lo : (20 : ℝ) ≤ 32 := by norm_num
  refine ⟨fun i => b.kick_mem lo b.high (hf.high i), ?_⟩
  have hw i : x.m.Sol x.c 32 x.slab (f i) (w i) ∧ (w i).pair 0 = 0 :=
    b.solve lo b.high ⟨_, Shop.state_valid.zero⟩ (hf.high i)
  have he i : x.kick (f i) = (w i).pair x.P := by
    rw [b.step lo (hw i).1, (hw i).2, map_zero, zero_add]
  have h0 : Faint N l (fun i => (w i).pair 0) := by
    simp only [fun i => (hw i).2]
    exact ⟨_, tendsto_const_nhds, fun _ => Phase.gauge_valid.zero⟩
  simp only [he]
  exact (faint_run b hf (fun i => (hw i).1) h0).map
    fun _ _ (hi : WaveBall ..) => hi.pair _ b.right

include s

theorem tendsto_kick (hR : x.Reads R) (hf : Weak x l f) :
    Tendsto (fun i => x.get R (x.kick (f i))) l (𝓝 0) := by
  obtain ⟨hm,h⟩ := faint_kick b hf
  obtain ⟨C,hC⟩ := s.low (s := 3) (by norm_num) (by norm_num)
  obtain ⟨a,ha,ha'⟩ : Faint (x.X 32) l (fun i => x.proj (x.kick (f i))) :=
    h.take C fun i _ => hC.projection (hm i)
  obtain ⟨D,hD⟩ := hR.bound
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ => norm_nonneg _) (fun i => hD.2 (ha' i)) (by simpa using ha.const_mul D)

theorem faint_periodic (hR : x.Reads R) (hr : x.rate < 0)
    (hf : Weak x l f) (hu : ∀ i, x.m.Sol x.c 32 x.slab (f i) (u i))
    (hp : ∀ i, (u i).pair x.P = (u i).pair 0)
    (hz : ∀ i, x.get R ((u i).pair 0) = 0) :
    Faint (Wave 3 x.slab) l u := by
  obtain ⟨hm,h⟩ := faint_kick b hf
  refine faint_run b hf hu (faint_seam s hr (fun i => (hu i).pair_mem b.left) hm
    (fun i => ?_) (fun i => ?_) h)
  · obtain ⟨_, hs⟩ := s.split
    rw [← hR.emb_read (hs.projects.mem _)]
    exact (congrArg _ (hz i)).trans (map_zero _)
  · rw [eq_sub_iff_add_eq, add_comm]
    exact (b.step (by norm_num) (hu i)).symm.trans (hp i)

end

variable [RegAPI]

theorem faint_wave_iso (hp : 0 < x.P)
    (hu : ∀ i, Cycle x.P outside 1 (u i))
    (h : Faint (Wave 3 x.slab) l u) :
    Faint (Iso 1 univ) l u := by
  obtain ⟨C,_,c⟩ := Tri_iso (E := I → ℝ) 1
  norm_num at c
  refine h.take C fun i a hi => iso_slab hp (hu i).regular (hu i).periodic (c ?_)
  obtain ⟨h1,h2,h3⟩ := Wave_iff.mp hi
  exact (Tri_dt_iff (j := 0) h1 (.Icc hp)).mpr ⟨h2, Tri_iff.mpr (by simpa using h3)⟩

theorem weak_of (hc : x.c = East.shop) (hp : 0 < x.P)
    (hf : ∀ i, Supported outside 32 (f i))
    (h : Faint (Iso 3 univ) l f) :
    Weak x l f := by
  obtain ⟨C,_,c⟩ := Iso_wave (E := I → ℝ) (k := 3) (by decide)
  refine ⟨fun i => (hf i).force hc (by decide) (by norm_num) _ _ hp, h.take C fun i a hi => ?_⟩
  have hw := c hi .univ (hf i).per ((hf i).regular.of_le (by decide))
  unfold Return.Y
  rw [hc]
  exact Wave_force (Wave_mono hw (subset_univ _)) (fun _ _ => (hf i).safe _) (by norm_num)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction
