module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFBlocked
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOLength
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Second
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.LengthOK

/-!
# Two-step algebra

In particular, compressed next order composes. We pass to standard
shadows on each factor: replacing one factor by its shadow costs a
lower-order error that drops twice if sandwiched by packing. Since
the principal operators all commute to leading order with packing,
this gain transfers to the packed block of the product.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf

section

variable {I J : Type} [Fintype I] [Fintype J] {Y : Mfd 3} [Pack Y]

/-- An atlas operator, principal and next left symbols.
The operator is globally principal as in `BlockedLayer`. It admits a
standard PDO model (`shadow`) to next order *in the packed diagonal block*.
Thus the second symbol is usable e.g. to compute action between
polarized packed states in the WKB calculation. No second symbol
for the full torus action is asserted.

Using a shadow lets us compose at operator level only; all manipulations
of the symbols themselves go through the inherited `F.Second`. -/
structure TwoLayer (i : PBun Y I) (j : PBun Y J) (m : ℝ) (A : ℝ → FOp 3 I J)
    (a a' : ℝ → MSym 3 I J) : Prop extends RF.BlockedLayer i j m A a where
  shadow : ∃ B : ℝ → FOp 3 I J, F.Second m B a a' ∧
    ∀ t : Hy ℝ, FIO Y .core sharp (m-2) (j.proj ∘ₗ (A t - B t) ∘ₗ i.proj)

lemma TwoLayer.next {i : PBun Y I} {j : PBun Y J} {m : ℝ} {A a a'}
    (h : TwoLayer i j m A a a') : HomGood (m-1) a' := by
  obtain ⟨_, hs, _⟩ := h.shadow
  exact hs.next

end

namespace TwoLayer

open scoped ComplexConjugate

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {Y : Mfd 3} [Pack Y] {i : PBun Y I} {j : PBun Y J} {k : PBun Y K}
    {m n : ℝ} {A C : ℝ → FOp 3 I J} {a a' c c' : ℝ → MSym 3 I J}

lemma cong_order (h : TwoLayer i j m A a a') (e : m = n) :
    TwoLayer i j n A a a' := e ▸ h

lemma congr_op (h : TwoLayer i j m A a a') (e : A = C) :
    TwoLayer i j m C a a' := e ▸ h

lemma of_second (h : F.Second m A a a') (g : RF.BlockedLayer i j m A a) :
    TwoLayer i j m A a a' := by
  refine ⟨g, A, h, fun t => ?_⟩
  simp only [sub_self, LinearMap.zero_comp, LinearMap.comp_zero]
  exact .zero

variable [FIO.API]

lemma expansion (h : TwoLayer i j m A a a') (t : Hy ℝ) :
    FIO Y .core sharp (m-2)
      (j.proj ∘ₗ (A t - F.qh (a t + a' t)) ∘ₗ i.proj) := by
  obtain ⟨_, hs, d⟩ := h.shadow
  have k := (d t).add (((FIO.proj j).comp
    ((FIO.of_std (hs.final_error t)).comp (FIO.proj i))).cong_order (by simp))
  simpa only [← LinearMap.comp_add, ← LinearMap.add_comp, sub_add_sub_cancel] using k

omit [FIO.API] in
private lemma sync_high (h : TwoLayer i j m A a a') (t : Hy ℝ) :
    SyncedHigh Rad.core sharp i j (homCut (a t)) := by
  apply SyncedHigh.mono _ (Rad.core_lt_wide.trans Rad.wide_lt_buffer).le
  apply SyncedHigh.of_homCut _ Rad.buffer.lt_one.le
  exact .of_forall (fun [_] => h.sync t)

lemma comp [QTAPI] {B : ℝ → FOp 3 J K} {b b' : ℝ → MSym 3 J K}
    (g : TwoLayer j k n B b b') (h : TwoLayer i j m A a a') :
    TwoLayer i k (n+m) (fun t => B t ∘ₗ A t) (fun t z => b t z * a t z)
      (fun t => F.behind (b t) (b' t) (a t) (a' t)) := by
  obtain ⟨U, hu, d⟩ := h.shadow
  obtain ⟨V, hv, e⟩ := g.shadow
  refine ⟨g.toBlockedLayer.comp h.toBlockedLayer, (fun t => V t ∘ₗ U t), hv.comp hu, fun t => ?_⟩
  have a₀ := h.front t
  have b₀ := g.front t
  have u₀ := Lead.of_leading (P := paint Y .core) (hu.lead t)
  have v₀ := Lead.of_leading (P := paint Y .core) (hv.lead t)
  have d₁ := a₀.fgap.sub_trans u₀.fgap.sub_symm
  have e₁ := b₀.fgap.sub_trans v₀.fgap.sub_symm
  have hl := (FIO.proj_gain_left b₀.fio d₁ (b₀.comm_proj (g.sync_high t))
    ((d t).cong_order (by ring))).cong_order (show n+(m-1)-1 = n+m-2 by ring)
  have hr := (FIO.proj_gain_right e₁ u₀.fio (u₀.comm_proj (h.sync_high t))
    ((e t).cong_order (by ring))).cong_order (show (n-1)+m-1 = n+m-2 by ring)
  simpa only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
    sub_add_sub_cancel] using hl.add hr

lemma add (h : TwoLayer i j m A a a') (g : TwoLayer i j m C c c') :
    TwoLayer i j m (A+C) (a+c) (a'+c') := by
  obtain ⟨U, hu, d⟩ := h.shadow
  obtain ⟨V, hv, e⟩ := g.shadow
  refine ⟨h.toBlockedLayer.add g.toBlockedLayer, U+V, hu.add hv, fun t => ?_⟩
  simpa only [Pi.add_apply, ← LinearMap.comp_add, ← LinearMap.add_comp,
    add_sub_add_comm] using (d t).add (e t)

/-- Use a blocked layer as the second symbol. -/
lemma raise [QTAPI] (h : RF.BlockedLayer i j m A a) :
    TwoLayer i j (m+1) A 0 a := by
  have hs := F.Second.quant h.top (.of_forall fun t x ξ hn =>
    (h.parity t x _ (neg_ne_zero.mpr hn)).symm.trans (by rw [neg_neg]))
  refine ⟨h.lift (by simp), (fun t => F.qh (a t)), hs.raise, fun t => ?_⟩
  exact ((FIO.proj j).comp ((h.front t).fgap.comp (FIO.proj i))).cong_order (by ring)

omit [FIO.API] in
private lemma cut_congr (e : ∀ t x ξ, ξ ≠ 0 → a t (x,ξ) = c t (x,ξ)) (t) :
    homCut (a t) = homCut (c t) := by
  funext ⟨x,ξ⟩
  by_cases hz : ξ = 0
  · exact (homCut_origin hz).trans (homCut_origin hz).symm
  rw [homCut_apply, homCut_apply, e t x ξ hz]

lemma congr_sym (h : TwoLayer i j m A a a')
    (e : ∀ t x ξ, ξ ≠ 0 → a t (x,ξ) = c t (x,ξ))
    (e' : ∀ t x ξ, ξ ≠ 0 → a' t (x,ξ) = c' t (x,ξ)) :
    TwoLayer i j m A c c' := by
  obtain ⟨U, hu, d⟩ := h.shadow
  have hg := h.toBlockedLayer.congr_sym e
  refine ⟨hg, U, ⟨hu.smooth, hu.real, hg.top, hu.next.congr (.of_forall e'), fun t => ?_⟩, d⟩
  exact (hu.trail t).congr (.of_forall (by intro; rw [F.qh, cut_congr e, F.qh]))
    (.of_forall (cut_congr e' t))

lemma neg (h : TwoLayer i j m A a a') :
    TwoLayer i j m (-A) (-a) (-a') := by
  obtain ⟨U, hu, d⟩ := h.shadow
  have p := Principal.neg hu.slot
  refine ⟨h.toBlockedLayer.neg, -U, ⟨p.smooth, p.real, p.top, ?_, fun t => ?_⟩, fun t => ?_⟩
  · exact hu.next.map (-ContinuousLinearMap.id ℝ _)
  · have hn (f : MSym 3 I J) : homCut (-f) = -homCut f := funext fun _ => smul_neg ..
    simpa only [Pi.neg_apply, F.qh, hn, map_neg, neg_sub_neg, neg_sub] using (hu.trail t).neg
  · simpa only [Pi.neg_apply, neg_sub_neg, LinearMap.sub_comp, LinearMap.comp_sub, neg_sub]
      using (d t).neg

lemma via_second (h : RF.BlockedLayer i j m A a) (hc : F.Second m C a a')
    (eq : ∀ t u, VRapid u → j.proj (A t (i.proj u)) = j.proj (C t (i.proj u))) :
    TwoLayer i j m A a a' := by
  refine ⟨h, C, hc, fun t => ?_⟩
  have all := (FIO.proj j).comp
    (((h.front t).fio.sub (.of_std (hc.lead t).std)).comp (FIO.proj i))
  refine FIO.zero.congr_mat all.ord.byRows (.of_forall ?_)
  intro
  funext p q
  simp only [mat, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  rw [eq t _ (fun s => (ball_unit (vsob s) q).fits), sub_self]
  rfl

lemma sub (h : TwoLayer i j m A a a') (g : TwoLayer i j m C c c') :
    TwoLayer i j m (A-C) (a-c) (a'-c') := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

variable [DeliveryAPI]

lemma vmul {f : ℝ → V 3 → Matrix J I ℂ} (h : Macro f) (hr : ∀ t x, RealMatrix (f t x))
    (hs : ∀ t, Aligned Rad.buffer i j (f t)) :
    TwoLayer i j 0 (fun t => vmulOp (f t)) (fun t z => f t z.1) 0 :=
  of_second (.vmul h (.of_forall hr)) (.vmul Rad.core_lt_buffer.le h hr hs)

lemma matrix {M : Matrix J I ℂ} (hr : RealMatrix M)
    (hs : Aligned Rad.buffer i j (fun _ => M)) :
    TwoLayer i j 0 (fun _ => mmulOp (fun _ => M)) (fun _ _ => M) 0 :=
  (vmul (.const (.const _)) (fun _ _ => hr) (fun _ => hs)).congr_op
    (funext fun _ => vmulOp_const M)

lemma coeff {X : Indices} {f : Coeff X I J} (h : CoeffGood f)
    (hs : ∀ t p, Aligned Rad.buffer i j (fun x => f t x p)) (p : X.Low) :
    TwoLayer i j 0 (fun t => vmulOp (fun x => f t x p)) (fun t z => f t z.1 p) 0 :=
  vmul (h.freeze p) (fun t x => (ev_const.mp h.real) t x p) (fun t => hs t p)

lemma compress [QTAPI] (h : F.Second m A a a')
    (hp : ∀ t x ξ, ξ ≠ 0 → a t (x,-ξ) = (a t (x,ξ)).map conj)
    (hs : ∀ t, Synced Rad.buffer i j (a t)) :
    TwoLayer i j m (fun t => RF.compress i j (A t)) a a' := by
  have hl : RF.Layer Y m A a := .of_principal h.slot hp
  refine via_second (hl.compress hs) h (fun t u hu => ?_)
  rw [hl.compress_proj t i j hu, j.proj_proj]
  exact hl.rapid t (i.proj_rapid hu) 0

end TwoLayer

/-! ## Weyl symbol and length lifts -/

open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {Y : Mfd 3} [Pack Y] {m : ℝ}

/-- Left next symbol for a Weyl-quantized homogeneous principal. -/
def weylNext (a : MSym 3 I J) : MSym 3 I J :=
  (((1/2 : ℝ) : ℂ) / Complex.I) • crossD a

lemma homGood_weylNext {a : Hy (ℝ → MSym 3 I J)} (ha : HomGood m a) :
    HomGood (m-1) (fun t => weylNext (a t)) :=
  (F.hom_sum (fun i => F.hom_px (F.hom_pξ ha i) i) Finset.univ).map
    ((((1/2 : ℝ) : ℂ) / Complex.I) • ContinuousLinearMap.id ℝ _)

lemma second_weyl [QTAPI] {a : Hy (ℝ → MSym 3 I J)} (ha : HomGood m a)
    (hr : Ev (∀ t x ξ, ξ ≠ 0 → (a t (x, -ξ)).map conj = a t (x, ξ))) :
    F.Second m (fun t => weyl (homCut (a t))) a (fun t => weylNext (a t)) := by
  have p := Principal.qt ha hr (1/2)
  refine ⟨p.smooth, p.real, ha, homGood_weylNext ha, fun t => ?_⟩
  have h := ha.cut_sym t
  have s : Leading sharp (m-1)
      (weyl (homCut (a t)) - F.qh (a t)) (weylNext (homCut (a t))) := by
    constructor
    · unfold weylNext
      simpa only [sub_zero] using h.crossD.const_smul ((((1/2 : ℝ) : ℂ) / Complex.I))
    · simp only [F.qh, sub_sub, ← map_add]
      rw [one_add_one_eq_two]
      simpa only [sub_zero, weylNext, weyl] using h.std_change2 (1/2) 0
  refine s.congr_high ((homGood_weylNext ha).cut_sym t) (fun z hz => ?_)
  filter_upwards [eucl_ge_of_high hz 2, F.hom_inf (a t) z hz] with _ high e
  simp only [homCut_eq high, weylNext, Pi.smul_apply, crossD]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have aux : pξ i (homCut (a t)) =ᶠ[𝓝 z] pξ i (a t) :=
    e.fderiv.mono fun _ h => DFunLike.congr_fun h _
  exact DFunLike.congr_fun aux.fderiv_eq _

variable [QTAPI] [FIO.API] [DecidableEq I] {i : PBun Y I} {ℓ : PS 3 → ℝ}

private lemma scalar_layer {T : FOp 3 I I}
    (ha : HomGood m (fun _ : ℝ => fun z => ℓ z • (1 : Matrix I I ℂ)))
    (he : ∀ x ξ, ξ ≠ 0 → ℓ (x, -ξ) = ℓ (x, ξ))
    (hs : ∀ j k : Disk Y, ∀ z, Overlap j k Rad.buffer z.1 → z.2 ≠ 0 →
      ℓ (jumpP j k z) = ℓ z)
    (hr : RealOp T)
    (ht : FTop Y .core sharp m T (homCut (fun z => ℓ z • 1)))
    (hp : ∀ {u}, VRapid u → T (i.proj u) = i.proj (T u))
    (hd : FIO Y .core sharp (m-2)
      (i.proj ∘ₗ (T - weyl (homCut (fun z => ℓ z • 1))) ∘ₗ i.proj)) :
    TwoLayer i i m (fun _ => T) (fun _ z => ℓ z • 1)
      (fun _ => weylNext (fun z => ℓ z • 1)) := by
  have parity (x ξ) (hn : ξ ≠ 0) :
      ℓ (x, -ξ) • 1 = (ℓ (x, ξ) • (1 : Matrix I I ℂ)).map conj := by
    rw [he x ξ hn]
    ext j k
    by_cases h : j = k <;> simp [h]
  have sync : Synced Rad.buffer i i (fun z => ℓ z • 1) := by
    intro j k z ho hn
    simp only [hs j k z ho hn, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  refine ⟨⟨.const ha hr parity ht, fun _ => sync, fun _ => hp⟩,
    (fun _ => weyl (homCut (fun z => ℓ z • 1))), second_weyl ha ?_, fun _ => hd⟩
  exact .of_forall fun _ x ξ hn =>
    (parity x _ (neg_ne_zero.mpr hn)).symm.trans (by rw [neg_neg])

lemma TwoLayer.up (L : LengthLift ℓ i) (h : LengthOK Y ℓ)
    (hs : ∀ j k : Disk Y, ∀ z, Overlap j k Rad.buffer z.1 → z.2 ≠ 0 →
      ℓ (jumpP j k z) = ℓ z) :
    TwoLayer i i 1 (fun _ => L.up) (fun _ z => ℓ z • 1)
      (fun _ => weylNext (fun z => ℓ z • 1)) :=
  scalar_layer (h.one_good I) h.even hs L.up_real L.up_top
    (fun hu => L.up_proj (hu 0)) (L.up_second.cong_order (by norm_num))

lemma TwoLayer.down (L : LengthLift ℓ i) (h : LengthOK Y ℓ)
    (hs : ∀ j k : Disk Y, ∀ z, Overlap j k Rad.buffer z.1 → z.2 ≠ 0 →
      ℓ (jumpP j k z) = ℓ z) :
    TwoLayer i i (-1) (fun _ => L.down) (fun _ z => (ℓ z)⁻¹ • 1)
      (fun _ => weylNext (fun z => (ℓ z)⁻¹ • 1)) :=
  scalar_layer (ℓ := fun z => (ℓ z)⁻¹) (h.inv_one_good I)
    (fun x ξ hn => congrArg Inv.inv (h.even x ξ hn))
    (fun j k z ho hn => congrArg Inv.inv (hs j k z ho hn))
    L.down_real L.down_top (fun hu => L.down_proj (hu 0)) (L.down_second.cong_order (by norm_num))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
