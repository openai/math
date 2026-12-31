module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Regularity
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Uniqueness

/-!
# Preservation of packing

Freeze one smooth solution. Evaluate the low slot and one unweighted
factor of the quadratic term. The rest is linear plus source.
Because the evaluated slots are coherent, the linear operator
commutes with projection. Apply linear uniqueness to the off-packed
component of the solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {m : ℝ}

section
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {p : ℝ → V 3 → P}

private lemma plug {f : ℝ → V 3 → P → E} (h : MacroParam f) (hp : Macro p) :
    Macro (fun t x => f t x (p t x)) where
  per := (h.per.and hp.per).mono fun ⟨i,j⟩ t x k => by dsimp only; rw [i, j]
  jet z := (ShiftJet.id.prodMk (.of_jet (hp.jet z))).post (h.jet _)

private lemma plug_hom {a : ℝ → P → PS 3 → E} (h : HomGood₂ m a) (hp : Macro p) :
    HomGood m (fun t z => a t (p t z.1) z) where
  hom := h.hom.mono fun i t x => i (t,p t x) x
  per := (h.per.and hp.per).mono fun ⟨i,j⟩ t ξ hn x k => by
    dsimp only
    rw [j]
    exact i (t, p t x) ξ hn x k
  jet z hz := by
    have i := ShiftJet.id (b := sharp) (x := z)
    have j := ShiftJet.of_jet ((i.fst.prodMk i.snd.fst).post (hp.jet _))
    exact ((i.fst.prodMk j).prodMk i.snd).post (h.jet _ hz)

end

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {Y : Mfd 3} [Pack Y]

private def put : Arr I →L[ℝ] Matrix (I × I) I ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => Matrix.of fun x j => by classical exact if x.2 = j then u x.1 else 0
      map_add' := by intros; ext i j; by_cases h : i.2 = j <;> simp [h]
      map_smul' := by intros; ext i j; by_cases h : i.2 = j <;> simp [h] }

open Classical in
private lemma put_apply (u : Arr I) (x j) :
    put u x j = if x.2 = j then u x.1 else 0 := rfl

private lemma put_vec (u v : Arr I) : put u *ᵥ v = outer u v := by
  funext x
  classical
  simp [Matrix.mulVec, dotProduct, put_apply, ite_mul, outer_apply]

private lemma put_real {u : Arr I} (h : star u = u) : RealMatrix (put u) := by
  intro i j
  rw [put_apply]
  split
  · exact congrFun h _
  · exact map_zero _

private lemma put_synced {F : PBun Y I} {r : ℝ} {f : V 3 → Arr I} (h : F.Coh r f) :
    Aligned r F (F.tensor F) (fun x => put (f x)) := by
  classical
  intro i j x ho
  refine Matrix.ext_of_mulVec_single fun k => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, put_vec, put_vec, F.tensor_cmat,
    kronecker_outer, h ho]

private lemma BlockedLayer.tight {F : PBun Y I} {G : PBun Y J} {A a}
    (h : BlockedLayer F G m A a) : BlockedLayer F G m A a .core :=
  ⟨h.toLayer, fun t => (h.sync t).mono Rad.core_lt_buffer.le, h.commute⟩

variable {X : Indices}

section
variable (p : StageSetup Y I X)
  (b : ℝ → V 3 → X.Low) (z : ℝ → V 3 → Arr X.U₀)

/-- Frozen in the low data and the left input to the explicit quadratic term. -/
private def frozenOp (t : ℝ) : FOp 3 I I :=
  (p.base.V₁.op t ∘ₗ vmulOp (fun x => p.base.c₀ t x (b t x)) ∘ₗ p.base.U₀.op t) +
  (p.base.V₀.op t ∘ₗ vmulOp (fun x => p.base.c₁ t x (b t x)) ∘ₗ p.base.U₁.op t) +
  (p.base.V₀.op t ∘ₗ vmulOp (fun x => p.base.c₂ t x (b t x)) ∘ₗ
    vmulOp (fun x => put (z t x)) ∘ₗ p.base.U₀.op t)

variable {p b z}
variable [FIO.API] [DeliveryAPI]

private lemma plug_coeff {F : PBun Y J} {G : PBun Y K} {c : Coeff X J K}
    (h : CoeffGood c) (hs : ∀ t v, Aligned Rad.buffer F G (fun x => c t x v))
    (hb : Macro b)
    (sync : ∀ t, ∀ ⦃i j : Disk Y⦄ ⦃x⦄, Overlap i j Rad.core x → b t (Pack.move i j x) = b t x) :
    BlockedLayer F G 0 (fun t => vmulOp (fun x => c t x (b t x)))
      (fun t y => c t y.1 (b t y.1)) .core := by
  refine .vmul le_rfl (plug h.toMacroParam hb) (fun t x => ev_const.mp h.real t x _) ?_
  intro t i j x ho
  dsimp only
  rw [sync t ho]
  exact hs t _ (ho.mono Rad.core_lt_buffer.le)

private lemma keeps_frozen [QTAPI] (hp : Valid p) (hb : Macro b) (hz : Macro z)
    (sync : ∀ t, ∀ ⦃i j : Disk Y⦄ ⦃x⦄, Overlap i j Rad.core x →
      b t (Pack.move i j x) = b t x)
    (coh : ∀ t, p.u₀.Coh Rad.core (z t))
    (real : ∀ t x, star (z t x) = z t x) :
    BlockedLayer p.cell p.cell 1 (frozenOp p b z)
      (fun t y => p.base.G t (b t y.1) y) .core := by
  have c₀ := plug_coeff hp.c₀ hp.c₀_sync hb sync
  have c₁ := plug_coeff hp.c₁ hp.c₁_sync hb sync
  have c₂ := plug_coeff hp.c₂ hp.c₂_sync hb sync
  have cz := BlockedLayer.vmul le_rfl (hz.map put)
    (fun t x => put_real (real t x)) (fun t => put_synced (coh t))
  simp only [Sys.G, Matrix.mul_assoc]
  simpa only [add_zero] using!
    (((hp.V₁.tight.comp (c₀.comp hp.U₀.tight)).cong_order (n := 1) (by simp)).add
      ((hp.V₀.tight.comp (c₁.comp hp.U₁.tight)).cong_order (by simp))).add
      ((hp.V₀.tight.comp (c₂.comp (cz.comp hp.U₀.tight))).lift (by simp))

end

private lemma path_macro {u : ℝ → FSeq 3 I} (hu : PathSmooth u) :
    Macro (fun t => vsynth (u t)) := by
  obtain ⟨R,h⟩ := hu.vanish
  exact macro_of_fixed hu.cd (fun _ => tper_vsynth _) R
    (fun t s ht hs _ => by rw [h _ ht, h _ hs])

private lemma path_array {u : ℝ → FSeq 3 I} (hu : PathSmooth u) :
    ArraySmooth 0 u := by
  apply (ArraySmooth.analyze (path_macro hu) 0).congr
  exact .of_forall (funext fun t => vanalyze_vsynth'
    ((hu.rapid t 2).summable_vsob (by norm_num)))

omit [Fintype I] in
private lemma fitsOn {u : ℝ → FSeq 3 I} (h : ArraySmooth 0 u) (s) :
    FitsOn (Icc 0 1) (vsob s) u := by
  obtain ⟨_,_,_,g⟩ := (wg_evValid (vsob s)).uniform_const (· ∈ Icc 0 1) u 1
    (fun t _ => h.ball t s)
  exact ev_const.mp (g.mono fun g => ⟨_, g⟩)

private lemma vmul_apply {M : ℝ → V 3 → Matrix J I ℂ} (h : Macro M) (t)
    {u} (hu : VRapid u) :
    vmulOp (M t) u = vanalyze (fun x => M t x *ᵥ vsynth u x) :=
  vmulOp_eq_vanalyze (matLp (ev_const.mp (h.nice t).continuous) _)
    ((hu 2).summable_vsob (by norm_num))

variable [FIO.API] {p : StageSetup Y I X}

private def re : Arr I →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)

private def low (p : StageSetup Y I X) (u : ℝ → FSeq 3 I) (t : ℝ) : V 3 → X.Low :=
  p.sys.b t (u t)

private def high (p : StageSetup Y I X) (u : ℝ → FSeq 3 I) (t : ℝ) :=
  p.free.read t (u t)

private lemma rhs (hp : Valid p) {u} (hu : PathSmooth u)
    (hb : Macro (low p u)) (hz : Macro (high p u))
    (real : ∀ t x, star (high p u t x) = high p u t x) (t) :
    p.sys.F t (u t) = p.base.d t + frozenOp p (low p u) (high p u) t (u t) := by
  have v := hz.map put
  have U := hp.U₀.rapid t (hu.rapid t)
  have V := hp.U₁.rapid t (hu.rapid t)
  have K := (Layer.vmul (Y := Y) v (fun t x => put_real (real t x))).rapid t U
  have s := ev_const.mp ((v.nice t).synth_vmul (.of_forall (U 2)) (by norm_num))
  rw [p.F]
  simp only [frozenOp, LinearMap.add_apply, LinearMap.comp_apply]
  rw [vmul_apply (plug hp.c₀.toMacroParam hb) t U,
    vmul_apply (plug hp.c₁.toMacroParam hb) t V,
    vmul_apply (plug hp.c₂.toMacroParam hb) t K, s, add_assoc, add_assoc,
    ← map_add, ← map_add]
  simp only [put_vec]
  rfl

omit [FIO.API] in
open scoped ComplexOrder in
private lemma dissip {N : Matrix I I ℂ} {D : Matrix J I ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : N + Nᴴ = -(r • (Dᴴ * D))) (x : Arr I) :
    (star x ⬝ᵥ N *ᵥ x).re ≤ 0 := by
  have eq : star x ⬝ᵥ Nᴴ *ᵥ x = conj (star x ⬝ᵥ N *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    simp [dotProduct, mul_comm]
  have hz : 0 ≤ star (D *ᵥ x) ⬝ᵥ (D *ᵥ x) :=
    Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
  have hp : (star x ⬝ᵥ ((N + Nᴴ) *ᵥ x)).re ≤ 0 := by
    rw [h, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re, neg_nonpos,
      Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Complex.real_smul,
      Complex.re_ofReal_mul]
    exact mul_nonneg hr (Complex.nonneg_iff.mp hz).1
  rw [Matrix.add_mulVec, dotProduct_add, eq, Complex.add_re, Complex.conj_re] at hp
  exact le_of_not_gt fun he => hp.not_gt (add_pos he he)

variable [QTAPI] [DeliveryAPI]

private lemma preserves {u} {b : ℝ → V 3 → X.Low} {A : ℝ → FOp 3 I I}
    (hp : Valid p) (hu : PathSmooth u) (hb : Macro b)
    (ha : BlockedLayer p.cell p.cell 1 A (fun t y => p.base.G t (b t y.1) y) .core)
    (du : PathDerivOn (Icc 0 1) u (fun t => p.base.d t + A t (u t)))
    (h0 : p.cell.proj (u 0) = u 0) :
    ∀ t ∈ Icc 0 1, p.cell.proj (u t) = u t := by
  classical
  have g := path_array hu
  let w t := p.cell.proj (u t) - u t
  have dw : PathDerivOn (Icc 0 1) w (fun t => A t (w t)) := by
    have dv := (p.cell.proj_maps 0).path du (convex_Icc ..)
      (fitsOn ((hp.d.smooth 0).add (g.op (ha.smooth 0))) _)
    refine (dv.sub du).congr (fun _ _ => rfl) fun t _ => ?_
    dsimp only [Pi.sub_apply, w]
    rw [map_add, map_sub, hp.pack, add_sub_add_left_eq_sub, ha.commute t (hu.rapid t)]
  intro t ht
  refine sub_eq_zero.mp (zero_solution_symmetrized
    (a := fun t y => p.base.G t (b t y.1) y) (fun t _ => ha.front t)
    (plug_hom hp.R hb) (plug_hom hp.Rinv hb)
    (fun _ _ _ hz => (hp.perturbed _ _ _ hz).left_inv) ?_ ?_ dw (sub_eq_zero.mpr h0) t ht)
  · intro t _ z hz
    exact dissip (eucl_nonneg _) (by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        using! (hp.perturbed t _ z hz).dissip)
  · exact fun s => ((.const (p.cell.proj_maps s) : MapsOn _ _ _ _).ap
      (fitsOn g s)).sub (fitsOn g s)

/-- Exact packing is preserved by the evolution. -/
public theorem Valid.preserve [RegularityAPI] (hp : Valid p)
    {u} (hu : PathSmooth u) (hr : ∀ t, vflipConj (u t) = u t)
    (du : PathDerivOn (Icc 0 1) u (fun t => p.sys.F t (u t)))
    (h0 : p.cell.proj (u 0) = u 0) :
    ∀ t ∈ Icc 0 1, p.cell.proj (u t) = u t := by
  have hb : Macro (low p u) :=
    (path_macro (hu.op hp.coat.L.smooth)).map re
  have hz : Macro (high p u) :=
    path_macro (hu.op hp.free.smooth)
  have real t x : star (high p u t x) = high p u t x := by
    suffices e : star (high p u t) = high p u t from congrFun e x
    rw [high, Slot.read, ← vsynth_vflipConj, ev_const.mp hp.free.real t, hr]
  have k := keeps_frozen hp hb hz
    (fun t _ _ _ h => hp.b_sync t (hu.rapid t _) (h.mono Rad.core_lt_reach.le))
    (fun t _ _ _ h => hp.free_coh t (hu.rapid t _) (h.mono Rad.core_lt_reach.le))
    real
  exact preserves hp hu hb k
    (du.congr (fun _ _ => rfl) (fun t _ => rhs hp hu hb hz real t)) h0

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF
