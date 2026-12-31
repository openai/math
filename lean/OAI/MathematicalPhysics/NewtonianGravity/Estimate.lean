module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lift
public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Trail
public import OAI.MathematicalPhysics.NewtonianGravity.Nonlinear
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Special
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.NC.PairsNC

/-!
# Advance estimates

Use the periodicity in yaw. The compactness condition for fast clocks
is smallness after multiplication by λ.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Filter Set
open scoped Topology Three.FastCore Real

/-! ## Compact localization and analytic error bounds -/

section

variable {ι E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter ι} {z : ι → E} {v w : ι → ℝ}

open Three Asymptotics

lemma Three.Lands.aEst {U : Set F} [CompleteSpace G] {φ : F → G} {x : ι → F}
    (hf : Lands x l U) (ha : ∀ x ∈ U, AnalyticAt ℝ φ x) :
    AEst l x 1 (fun _ => φ) 1 := by
  obtain ⟨_, hc, hs, ht⟩ := Lands.iff_compact.mp hf
  exact AEst.fixed_compact hc (fun x hx => ha x (hs hx)) ht

variable {f : ι → E → F}

lemma AEst.center_vanish (h : AEst l z v f w) (hw : w =o[l] (1 : ι → ℝ)) :
    Tendsto (fun i => f i (z i)) l (𝓝 0) :=
  (isLittleO_one_iff ℝ).mp (h.isBigO.trans_isLittleO hw)

lemma AEst.near_vanish (h : AEst l z v f w) (hw : w =o[l] (1 : ι → ℝ)) :
    Tendsto (fun p => f p.1 p.2) (OAI.MathematicalPhysics.NewtonianGravity.near l z v) (𝓝 0) :=
  (isLittleO_one_iff ℝ).mp (h.near.isBigO.trans_isLittleO (hw.comp_tendsto tendsto_fst_near))

variable {g : ι → E → F} {U : Set F}

lemma AErr.land (h : AErr l z v w f g) (hg : Lands (fun i => g i (z i)) l U)
    (he : Tendsto w l (𝓝 0)) : Lands (fun i => f i (z i)) l U := by
  exact hg.offset ((AEst.isBigO h).trans_tendsto he)

lemma AErr.map [CompleteSpace G] (h : AErr l z v w f g)
    (hg : AMov l z v g 1) (hc : Lands (fun i => g i (z i)) l U) (he : w =o[l] (1 : ι → ℝ))
    (φ : F → G) (ha : ∀ x ∈ U, AnalyticAt ℝ φ x) :
    AErr l z v w (fun i y => φ (f i y)) (fun i y => φ (g i y)) := by
  have hd := (hc.aEst ha).mov.comp_sub hg h he
  simp only [Pi.one_apply, one_mul, div_one] at hd
  exact hd

end

section Periodic

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter ι} {x : ι → E} {r : ι → ℝ}

private theorem shift {p : ℝ} (hp : 0 < p) (y : ℝ) :
    ∃ n : ℤ, y + n • p ∈ Icc 0 p := by
  have h := existsUnique_add_zsmul_mem_Ico hp y 0
  rw [zero_add] at h
  obtain ⟨n, hn⟩ := h.exists
  exact ⟨n, hn.1, hn.2.le⟩

theorem AMov.comp_periodic [CompleteSpace F]
    {f : ι → E → ℝ} (hf : AMov l x r f 1)
    {g : ℝ → F} {p : ℝ} (hp : 0 < p) (hg : Function.Periodic g p)
    (ha : ∀ y, AnalyticAt ℝ g y) :
    AEst l x r (fun i z => g (f i z)) 1 := by
  choose n hn using fun i => shift hp (f i (x i))
  have hf' := hf.add (.const hf.pos (fun i => n i • p))
  have hx : Tendsto (fun i => f i (x i) + n i • p) l (𝓝ˢ (Icc 0 p)) :=
    (tendsto_principal.mpr (Eventually.of_forall hn)).mono_right principal_le_nhdsSet
  have h := (AEst.fixed_compact isCompact_Icc (fun a _ => ha a) hx).comp_mov
    (f := fun i y => f i y + n i • p) hf'
  exact h.congr (Eventually.of_forall fun _ => (hg.zsmul _ _).symm)

theorem AMov.yawBase {f : ι → E → ℝ}
    (hf : AMov l x r f 1) (D : Three.Dim) :
    AEst l x r (fun i z => D.yaw (f i z)) 1 :=
  hf.comp_periodic (by positivity) D.yaw_periodic D.analyticAt_yaw

end Periodic

namespace Three

open Dim Dim.Inputs Asymptotics

variable {D : Dim} {I : D.Idx} {ι : Type} {l : Filter ι}

theorem Lands.advance {e : ι → D.Inputs × D.Base} {s : ι → ℝ}
    (he : Lands e l (region I)) (ht : Tendsto (fun i => (e i).1.lam * s i) l (𝓝 0)) :
    (∀ᶠ i in l, (e i).1.AdvanceOK I (e i).2 (s i)) ∧
      ∀ y : ι → ℝ, Lands (fun i => ((e i).1, (e i).1.advance I (e i).2 (s i) (y i))) l (region I) := by
  have h := he.prodMk (Lands.of_tendsto ht (mem_singleton (0 : ℝ)))
  have hr : ∀ z ∈ region I ×ˢ {0}, Ready I z := by
    rintro ⟨x, t⟩ ⟨hx, rfl⟩
    exact ready_zero hx
  have ev := h.eventually (fun z hz => (hr z hz).reg.1)
  refine ⟨ev.mono (fun _ r => ready_iff.mp r), fun y => ?_⟩
  obtain ⟨K, hk, hm⟩ := (h.map (T := region I)
    (fun z hz => (hr z hz).reg.2.continuousAt) (fun _ hz => (hr _ hz).good)).env
  refine hk.yawImage.lands (hm.mono fun i hi => ?_)
  rw [advance_eq]
  exact D.mem_yawImage hi _

namespace Dim

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : ι → E} {r w : ι → ℝ}

/-- Analytic inputs and base compactly entering the good region. -/
structure Ambient (I : D.Idx) (l : Filter ι) (x : ι → E) (r : ι → ℝ)
    (e : ι → E → D.Inputs × D.Base) : Prop where
  est : AEst l x r e 1
  lands : Lands (fun i => e i (x i)) l (region I)

namespace Ambient

lemma const {e : ι → D.Inputs × D.Base}
    (hr : ∀ᶠ i in l, 0 < r i) (he : Lands e l (region I)) :
    Ambient I l x r (fun i _ => e i) :=
  ⟨.const hr he.isBigO_one, he⟩

variable {e : ι → E → D.Inputs × D.Base}
    (he : Ambient I l x r e)

include he

lemma landing : Lands (fun p => e p.1 p.2) (near l x r) (region I) :=
  (he.lands.comp tendsto_fst_near).offset ((isLittleO_one_iff ℝ).mp he.est.mov.littleO)

lemma stays :
    ∃ K, Bounded I K ∧ ∀ᶠ p in near l x r, e p.1 p.2 ∈ K :=
  he.landing.env

private lemma cf_unit :
    AEst l (fun i => e i (x i)) 1 (fun _ p => p.1.cf I p.2) 1 :=
  he.lands.aEst fun _ hp => (Inputs.Good.ncAt_cf hp).analyticAt

lemma cf : AEst l x r (fun i z => (e i z).1.cf I (e i z).2) 1 :=
  he.cf_unit.comp_mov he.est.mov

lemma cf_sub {f : ι → E → D.Inputs × D.Base}
    (hd : AEst l x r (fun i z => f i z - e i z) w) (hw : w =o[l] (1 : ι → ℝ)) :
    AEst l x r (fun i z => (f i z).1.cf I (f i z).2 - (e i z).1.cf I (e i z).2) w := by
  simpa using! he.cf_unit.mov.comp_sub he.est.mov hd hw

variable {s : ι → E → ℝ}
  (ht : AEst l x r (fun i z => (e i z).1.lam * s i z) w)
  (hw : w =o[l] (1 : ι → ℝ))
include ht hw

/-- Small exterior displacement even for unbounded yaw. -/
theorem displacement (y : ι → E → ℝ) :
    AEst l x r (fun i z =>
      (e i z).1.advance I (e i z).2 (s i z) (y i z) - D.yaw (y i z) (e i z).2) w := by
  let p i z := (e i z, (0 : ℝ))
  let q i z := (e i z, (e i z).1.lam * s i z)
  have hp := he.lands.prodMk
    (Lands.of_tendsto tendsto_const_nhds (mem_singleton (0 : ℝ)))
  have ha : ∀ z ∈ region I ×ˢ {0}, AnalyticAt ℝ (coast I) z := by
    rintro ⟨x, t⟩ ⟨hx, rfl⟩
    exact (ready_zero hx).reg.2.analyticAt
  have hd : AEst l x r (fun i z => q i z - p i z) w := by
    simpa only [p, q, Prod.mk_sub_mk, sub_self, sub_zero] using!
      (AEst.zero (F := D.Inputs × D.Base) ht.pos).prodMk ht
  have h := (hp.aEst ha).mov.comp_sub
    (a := q) (b := p) (he.est.mov.prodMk (.zero ht.pos)) hd hw
  simp only [Pi.one_apply, one_mul, div_one, p, coast_zero] at h
  refine h.snd.congr (.of_forall fun z => ?_)
  rw [advance_eq]
  refine Prod.ext rfl ?_
  rw [Prod.snd_sub, Prod.snd_sub, Prod.snd_sub]
  exact (sub_self _).trans (sub_self _).symm

theorem ok :
    ∀ᶠ p in near l x r, (e p.1 p.2).1.AdvanceOK I (e p.1 p.2).2 (s p.1 p.2) :=
  (he.landing.advance (ht.near_vanish hw)).1

theorem advance {y : ι → E → ℝ} (hy : AMov l x r y 1) :
    Ambient I l x r
      (fun i z => ((e i z).1, (e i z).1.advance I (e i z).2 (s i z) (y i z))) := by
  refine ⟨he.est.fst.prodMk ?_,
    (he.lands.advance (ht.center_vanish hw)).2 (fun i => y i (x i))⟩
  have h := (he.displacement ht hw y).mono hw.isBigO
  have hb : AEst l x r (fun i z => D.yaw (y i z) (e i z).2) 1 := by
    simpa using! (hy.yawBase D).clm_apply he.est.snd
  simpa using! h.add hb

theorem advance_sub {y : ι → E → ℝ} (hy : AEst l x r y w) :
    AEst l x r (fun i z =>
      (e i z).1.advance I (e i z).2 (s i z) (y i z) - (e i z).2) w := by
  have h := (AEst.fixed (l := l) (D.analyticAt_yaw 0) tendsto_const_nhds).mov.comp_sub
    (a := y) (b := fun _ _ => 0) (.zero ht.pos)
    (hy.congr (.of_forall fun _ => sub_zero _)) hw
  have hh := h.clm_apply he.est.snd
  simp [D.yaw_zero] at hh
  simpa using! (he.displacement ht hw y).add hh

end Ambient

end Dim
end Three

namespace NC

open Three
variable {κ α : Type} {S : Late κ α} {y : α → ℝ}

theorem Cheap.spinorYaw (h : Cheap S y) (d) :
    Cheap S (fun i => @Spinor.yaw d (y i)) := by
  have z : Cheap S (fun _ => @Spinor.halfTurnGen d) :=
    .const (by intro _ _; exact RunsR.halfTurnGen)
  have g := h.div_const (.ofNat 2)
  exact (g.cos.smul .clm_one).add (g.sin.smul z)

theorem Cheap.yawBase {θ : α → ℝ}
    (h : Cheap S θ) (D : Dim) : Cheap S (fun a => D.yaw (θ a)) := by
  refine Cheap.clm_prodMap ?_ (h.spinorYaw D.d)
  nc

variable {D : Dim} {a : α → D.Args} {I : κ → D.Idx}

/-- Environment kept near compacta (possibly varying from fiber to fiber). -/
@[expose] def Late.Env (S : Late κ α) (I : κ → D.Idx) (e : α → D.Inputs × D.Base) : Prop :=
  ∀ᶠ k in S.outer, Lands e (S.fiber k) (Dim.region (I k))

/-- Numerical advancement when the coupled time `lam * T` is cheap
and tends to zero, and yaw angle is cheap (it needn't tend to zero).
Use sine/cosine and a single fixed NC germ procedure for the compact
operation, on each fiber. -/
theorem Cheap.advance
    {θ : α → D.Inputs} {b : α → D.Base} {T : α → ℝ}
    (hθ : Cheap S θ) (hb : Cheap S b) (hT : Cheap S (fun i => (θ i).lam * T i)) (hy : Cheap S y)
    (he : S.Env I (fun i => (θ i, b i)))
    (ht : ∀ᶠ k in S.outer, Tendsto (fun i => (θ i).lam * T i) (S.fiber k) (𝓝 0)) :
    Cheap S (fun i => (θ i).advance (I (S.proj i)) (b i) (T i) (y i)) := by
  simp only [Dim.Inputs.advance_eq]
  refine (hy.yawBase D).clm_apply (((hθ.pair hb).pair hT).post_fiber_compact
    (f := fun k => Dim.Inputs.coast (I k)) ((he.and ht).mono ?_)).snd
  rintro k ⟨he, ht⟩
  refine (he.prodMk (Lands.of_tendsto ht (mem_singleton (0 : ℝ)))).mono ?_
  rintro ⟨x, t⟩ ⟨hx, rfl⟩
  exact (Dim.Inputs.ready_zero hx).reg.2

/-! ## Full lifts -/

open Two Final

lemma Cheap.pairsPC {d} {x : α → Pairs d ℝ} (h : Cheap S x) :
    Cheap S (fun a => Three.pairsPC d (x a)) := by
  exact (Cheap.const (NCConst.pairsPC d)).clm_apply h

lemma Cheap.pairsPC_symm {d} {x : α → PC d} (h : Cheap S x) :
    Cheap S (fun a => (Three.pairsPC d).symm (x a)) := by
  exact (Cheap.const (NCConst.pairsPC_symm d)).clm_apply h

lemma Cheap.loc (ha : Cheap S a) (h : S.Env I (fun i => ((a i).1, (a i).2.1))) :
    Cheap S (fun i => (a i).loc (I (S.proj i))) := by
  have hα := (ha.fst.pair ha.snd.fst).post_fiber_compact (f := fun k z => z.1.α (I k) z.2)
  exact (hα (h.mono fun _ hl => hl.mono fun _ => Dim.Inputs.Good.ncAt_α)).pair ha.snd.snd.pairsPC

/-- Cheap evaluation of the full lift from that of the readout.
The coupled clock must tend to zero on each fiber. -/
lemma Cheap.fullLift {b : α → Arr D.d} {t : α → Prim D.d}
    (ha : Cheap S a) (h : S.Env I (fun i => ((a i).1, (a i).2.1)))
    (hb : Cheap S (fun i => CE.readout (t i) (b i) ((a i).loc (I (S.proj i)))))
    (ht : ∀ᶠ k in S.outer, Tendsto (fun i => (a i).1.lam *
      (b i).clock (t i) ((a i).loc (I (S.proj i)))) (S.fiber k) (𝓝 0)) :
    Cheap S (fun i => Three.fullLift (I (S.proj i)) (b i) (t i) (a i)) := by
  have hc := hb.snd.fst.add ((ha.loc h).fst.fst.mul hb.snd.snd)
  unfold Three.fullLift
  exact Cheap.pair (ha.fst.advance ha.snd.fst (ha.fst.fst.fst.mul hc) hb.snd.snd h ht)
    hb.fst.pairsPC_symm

end NC
end OAI.MathematicalPhysics.NewtonianGravity
