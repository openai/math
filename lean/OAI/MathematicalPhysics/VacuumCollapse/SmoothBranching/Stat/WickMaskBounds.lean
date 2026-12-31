module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Proof of the tensor estimates for Wick bounds

Implementation of `MaskTheory` ([V] D5.1 and infrastructure for Rf).
First the fixed-parameter estimates: costs for orientations of tensors,
contraction along an oppositely oriented port. Then the estimates with
open parameters: we allow adaptation within a Hilbertian factorization
of the family, with a hidden extra input port into which one inserts a
test vector to choose the parameter. Hidden dimensions can be compressed
(to show closedness), added (for convexity) or multiplied (for the open
contraction theorem). This gives convenient rules covering a range of
tensor constructions; notably `wire` — an acyclically oriented triangle,
as in a term arising in multiplication of Wick products, with summed-over
labels on one side of the triangle. (Its proof just groups two parallel
arrows in the contraction order afforded by acyclicity.)

A remark about ranks. The tensors and networks are not limited to any
fixed number of ports. Masks provide a small amount of syntax for
orientations, while the semantic bound `MaskBd` is ultimately just
a bounded-operator estimate (`MaskBd.split`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Micro
open Filter
open scoped Topology ComplexConjugate

variable {I J K R C X Y Z : Type}
variable {m : Mask I} {n : Mask J} {x : Bool} {f : Arr I} {a b : ℝ}

/-! ## Coordinates on rectangular bands -/

namespace Mask

theorem Splits.of_mix {e : R × C ≃ I}
    (h : ∀ p q, m.mix (e p) (e q) = e (p.1,q.2)) :
    m.Splits e :=
  Mask.ext fun p q => show e.symm (m.mix (e p) (e q)) = (p.1,q.2) by
    rw [h, e.symm_apply_apply]

theorem Splits.mix {e : R × C ≃ I} (he : m.Splits e) (p q) :
    m.mix (e p) (e q) = e (p.1,q.2) := by
  rw [← Equiv.symm_apply_eq]
  exact congrArg (fun m => m.mix p q) he

theorem Splits.symm_mix {e : R × C ≃ I} (he : m.Splits e) (i j) :
    e.symm (m.mix i j) = ((e.symm i).1, (e.symm j).2) := by
  obtain ⟨_, rfl⟩ := e.surjective i
  obtain ⟨_, rfl⟩ := e.surjective j
  simp only [he.mix, Equiv.symm_apply_apply]

theorem Splits.flip {e : R × C ≃ I} (he : m.Splits e) :
    m.flip.Splits ((Equiv.prodComm ..).trans e) :=
  .of_mix fun p q => he.mix q.swap p.swap

theorem mix_mix (m : Mask I) (i j k) : m.mix (m.mix i j) k = m.mix i k := by
  simpa only [m.self] using m.law i j k k

theorem mix_mix' (m : Mask I) (i j k) : m.mix i (m.mix j k) = m.mix i k := by
  simpa only [m.self] using m.law i i j k

theorem splits_true : (mask true).Splits (Equiv.prodPUnit I) :=
  .of_mix fun _ _ => rfl

theorem splits_pair : (mask2 true false).Splits (Equiv.refl (I × J)) :=
  .of_mix fun _ _ => rfl

/-- Every mask admits coordinates. -/
theorem exists_splits (m : Mask I) :
    ∃ (R C : Type) (e : R × C ≃ I), m.Splits e := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨p⟩⟩
  · rw [Subsingleton.elim m (mask true)]
    exact ⟨_, _, _, splits_true⟩
  let R := {i // m.mix i p = i}
  let C := {j // m.mix p j = j}
  let e : R × C ≃ I := {
    toFun z := m.mix z.1 z.2
    invFun i := (⟨m.mix i p, m.mix_mix ..⟩, ⟨m.mix p i, m.mix_mix' ..⟩)
    left_inv z := Prod.ext
      (Subtype.ext ((m.mix_mix ..).trans z.1.prop))
      (Subtype.ext ((m.mix_mix' ..).trans z.2.prop))
    right_inv i := (m.law ..).trans (m.self _)
  }
  exact ⟨_, _, e, .of_mix fun _ _ => m.law ..⟩

end Mask

/-! ## Meaning of a mask bound -/

private theorem of_mat {T : Op C R} {M : R → C → ℂ}
    (h : Bd 1 1 T a) (g : ∀ r c, mat T r c = M r c) :
    Bd 1 1 (liftK M) a :=
  h.congr_mat (byRows_liftK _) fun r c => by rw [mat_liftK, g]

private theorem submatrix {T : Op C R} (h : Bd 1 1 T a)
    {r : X → R} {c : Y → C} (hr : Function.Injective r) (hc : Function.Injective c) :
    Bd 1 1 (liftK (fun x y => mat T (r x) (c y))) a := by
  have hs : Bd 1 1 (reindexOp r ∘ₗ T ∘ₗ adj (reindexOp c)) a := by
    simpa only [one_mul, mul_one] using!
      (bd_reindex 1 hr).comp (h.comp (bd_adj_reindex 1 hc))
  refine of_mat hs fun x y => ?_
  rw [mat, LinearMap.comp_apply, LinearMap.comp_apply, adj_reindex_unit]
  rfl

namespace MaskBd

variable {e : R × C ≃ I}

private theorem matrix (he : m.Splits e)
    (h : Bd 1 1 (liftK (fun r c => f (e (r,c)))) a)
    {v : X × Y → I} (hv : Function.Injective v)
    (hm : ∀ p q, m.mix (v p) (v q) = v (p.1,q.2)) :
    Bd 1 1 (liftK (fun x y => f (v (x,y)))) a := by
  rcases isEmpty_or_nonempty (X × Y) with hxy | ⟨⟨x₀, y₀⟩⟩
  · exact of_mat (Bd.zero_of_nonneg h.nonneg)
      (fun x y => isEmptyElim ((x,y) : X × Y))
  let r (x) := (e.symm (v (x,y₀))).1
  let c (y) := (e.symm (v (x₀,y))).2
  have eq (x y) : e (r x, c y) = v (x,y) :=
    e.eq_symm_apply.mp (by
      have h := he.symm_mix (v (x,y₀)) (v (x₀,y))
      simpa only [hm] using h.symm)
  have hr : Function.Injective r := fun x z h =>
    congrArg Prod.fst (hv (show v (x,y₀) = v (z,y₀) by rw [← eq, ← eq, h]))
  have hc : Function.Injective c := fun y z h =>
    congrArg Prod.snd (hv (show v (x₀,y) = v (x₀,z) by rw [← eq, ← eq, h]))
  simpa only [mat_liftK, eq] using submatrix h hr hc

theorem split (he : m.Splits e) :
    MaskBd m f a ↔ Bd 1 1 (liftK (fun r c => f (e (r,c)))) a :=
  ⟨fun h => h e he, fun h _ _ v hv => matrix he h v.injective hv.mix⟩

theorem of_bd (he : m.Splits e) {T : Op C R} (h : Bd 1 1 T a)
    (g : ∀ r c, mat T r c = f (e (r,c))) : MaskBd m f a :=
  (split he).mpr (of_mat h g)

theorem pull (h : MaskBd m f a)
    {u : J → I} (hu : Function.Injective u)
    (hm : ∀ j k, u (n.mix j k) = m.mix (u j) (u k)) :
    MaskBd n (fun j => f (u j)) a := by
  obtain ⟨_, _, e, he⟩ := m.exists_splits
  refine fun _ _ v hv => matrix he (h e he) (hu.comp v.injective) fun p q => ?_
  simp only [Function.comp_apply, ← hm, hv.mix]

theorem nonneg (h : MaskBd m f a) : 0 ≤ a :=
  let ⟨_, _, e, he⟩ := m.exists_splits
  (h e he).nonneg

theorem coord (h : MaskBd m f a) (i) : ‖f i‖ ≤ a := by
  obtain ⟨_, _, e, he⟩ := m.exists_splits
  obtain ⟨⟨r,c⟩, rfl⟩ := e.surjective i
  simpa [mat_liftK] using (h e he).mat_le r c

theorem flip (h : MaskBd m f a) : MaskBd m.flip f a :=
  let ⟨_, _, e, he⟩ := m.exists_splits
  of_bd he.flip (h e he).transp_one fun _ _ => by rw [mat_transp, mat_liftK]; rfl

theorem «conj» (h : MaskBd m f a) : MaskBd m (star f) a := by
  obtain ⟨_, _, e, he⟩ := m.exists_splits
  have g := (h.flip _ he.flip).adj
  rw [inv_one, inv_one] at g
  exact of_bd he g fun _ _ => by rw [mat_adj, mat_liftK]; rfl

theorem of_ball (h : Ball 1 f a) : MaskBd m f a :=
  fun _ _ e _ => bd_liftK_of_hs_one (h.reindex e.injective)

theorem ball_true (h : MaskBd (mask true) f a) : Ball 1 f a := by
  have hb := h _ Mask.splits_true
  let M (i : I) (_ : PUnit.{1}) := f i
  have eq : liftK M (unit .unit) = f := funext fun i => mat_liftK M i _
  rw [← eq]
  exact hb.ap_one (ball_unit ..)

theorem ball (h : MaskBd (mask x) f a) : Ball 1 f a := by
  cases x
  · exact ball_true h.flip
  · exact h.ball_true

theorem single : MaskBd (mask x) f a ↔ Ball 1 f a :=
  ⟨ball, of_ball⟩

theorem vec {T : Op I J} (hm : Maps 1 1 T) :
    MaskBd (mask2 true false) (vecOp T) a ↔ Bd 1 1 T a :=
  ⟨fun h => (h _ Mask.splits_pair).congr_mat hm.byRows (mat_liftK _),
    fun h => of_bd Mask.splits_pair h fun _ _ => rfl⟩

/-! ## Gauge -/

theorem valid (m : Mask I) : (maskGauge m).Valid := by
  obtain ⟨_, _, e, he⟩ := m.exists_splits
  have eq : maskGauge m = (matGauge 1 1).pull (fun f r c => f (e (r,c))) :=
    Gauge.ext fun _ _ => split he
  rw [eq]
  exact (matGauge_valid 1 1).pull (fun _ _ => rfl) (fun _ _ => rfl)

theorem mono (h : MaskBd m f a) (g : a ≤ b) : MaskBd m f b := (valid m).mono h g

theorem zero : MaskBd m 0 0 := (valid m).zero

theorem add {f' : Arr I} (h : MaskBd m f a) (g : MaskBd m f' b) :
    MaskBd m (f + f') (a + b) :=
  (valid m).add h g

theorem rsmul (h : MaskBd m f a) (x : ℝ) : MaskBd m (x • f) (|x| * a) :=
  (valid m).smul x h

theorem smul (h : MaskBd m f a) (x : ℂ) : MaskBd m (x • f) (‖x‖ * a) := by
  intro R C e he
  change Bd 1 1 (liftK (x • fun r c => f (e (r,c)))) _
  rw [map_smul]
  exact (h e he).smul x

theorem isClosed (m : Mask I) (a : ℝ) : IsClosed {f | MaskBd m f a} := by
  obtain ⟨_, _, e, he⟩ := m.exists_splits
  simp only [split he]
  have hc : Continuous fun f : Arr I => fun r c => f (e (r,c)) :=
    continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
  exact (isClosed_mat 1 1 a).preimage hc

theorem isCompact (m : Mask I) (a : ℝ) : IsCompact {f | MaskBd m f a} :=
  (isCompact_pi_infinite (fun _ : I => isCompact_closedBall (0 : ℂ) a)).of_isClosed_subset
    (isClosed m a) (fun _ h i => by
      simpa only [Metric.mem_closedBall, dist_zero_right] using coord h i)

end MaskBd

/-! ## Combining ports -/

namespace Mask

/-- Adding an input. -/
def addIn (e : R × C ≃ I) (K : Type) : (R × C × K) ≃ (I × K) :=
  (Equiv.prodAssoc ..).symm.trans (e.prodCongr (.refl _))

/-- Adding an output. -/
def addOut (e : R × C ≃ I) (K : Type) : ((R × K) × C) ≃ (I × K) where
  toFun p := (e (p.1.1,p.2), p.1.2)
  invFun q := (((e.symm q.1).1, q.2), (e.symm q.1).2)
  left_inv p := by simp
  right_inv q := by simp

/-- Combining orientations. -/
def both (e : R × C ≃ I) (d : X × Y ≃ J) : ((R × X) × C × Y) ≃ (I × J) :=
  (Equiv.prodProdProdComm ..).trans (e.prodCongr d)

variable {e : R × C ≃ I}

theorem Splits.addIn (he : m.Splits e) (K : Type) :
    (m.prod (mask false)).Splits (addIn e K) :=
  .of_mix fun _ _ => Prod.ext (he.mix _ _) rfl

theorem Splits.addOut (he : m.Splits e) (K : Type) :
    (m.prod (mask true)).Splits (addOut e K) :=
  .of_mix fun _ _ => Prod.ext (he.mix _ _) rfl

theorem Splits.both (he : m.Splits e) {d : X × Y ≃ J} (hd : n.Splits d) :
    (m.prod n).Splits (both e d) :=
  .of_mix fun _ _ => Prod.ext (he.mix _ _) (hd.mix _ _)

end Mask

namespace MaskBd

theorem swap {f : Arr (I × J)} (h : MaskBd (m.prod n) f a) :
    MaskBd (n.prod m) (fun q => f q.swap) a :=
  h.pull Prod.swap_injective (fun _ _ => rfl)

theorem row {f : Arr (I × J)} (h : MaskBd (m.prod n) f a) (i) :
    MaskBd n (fun j => f (i,j)) a :=
  h.pull (fun _ _ => congrArg Prod.snd)
    (fun _ _ => Prod.ext (m.self i).symm rfl)

private theorem join {F : Op (C × K) R} {G : Op Y (X × K)}
    (h : Bd 1 1 F a) (g : Bd 1 1 G b) :
    ∃ T : Op (C × Y) (R × X), Bd 1 1 T (a * b) ∧
      ∀ p q, mat T p q = ∑' k, mat F p.1 (q.1,k) * mat G (p.2,k) q.2 := by
  let d : ((C × K) × X) ≃ (C × X × K) :=
    (Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr (Equiv.prodComm ..))
  let V := reindexOp d ∘ₗ onSnd C G
  have hd : Bd 1 1 (reindexOp d) 1 := bd_reindex 1 d.injective
  have hv : Bd 1 1 V b := by simpa using hd.comp (g.onSnd_one C)
  refine ⟨_, (h.onFst_one X).comp hv, fun (r,x) (c,y) => ?_⟩
  let v := pr x (V (unit (c,y)))
  have h₀ : Fits 1 v := (hv.maps.ap (ball_unit 1 (c,y)).fits).pr (w := 1) x
  have hv' (z : C × K) : v z = unit c z.1 * mat G (x,z.2) y :=
    mat_onSnd G (d (z,x)) (c,y)
  change F v r = ∑' k, mat F r (c,k) * mat G (x,k) y
  symm
  apply HasSum.tsum_eq
  have hi : Function.Injective (Prod.mk c : K → C × K) := fun _ _ => congrArg Prod.snd
  have hs (z) (hz : z ∉ Set.range (Prod.mk c)) : mat F r z * v z = 0 := by
    have : z.1 ≠ c := fun he => hz ⟨z.2, Prod.ext he.symm rfl⟩
    rw [hv', unit_of_ne this, zero_mul, mul_zero]
  refine ((hi.hasSum_iff hs).mpr (h.maps.hasSum h₀ r)).congr_fun ?_
  intro k
  simp only [Function.comp_apply, hv', unit_self, one_mul]

private theorem contractIn {f : Arr (I × K)} {g : Arr (J × K)}
    (hf : MaskBd (m.prod (mask false)) f a)
    (hg : MaskBd (n.prod (mask true)) g b) :
    MaskBd (m.prod n) (fun p => ∑' k, f (p.1,k) * g (p.2,k)) (a * b) := by
  obtain ⟨_, _, e, he⟩ := m.exists_splits
  obtain ⟨_, _, d, hd⟩ := n.exists_splits
  obtain ⟨_, h, hh⟩ := join (hf _ (he.addIn K)) (hg _ (hd.addOut K))
  simp only [mat_liftK] at hh
  exact of_bd (he.both hd) h hh

theorem contract {f : Arr (I × K)} {g : Arr (J × K)}
    (hf : MaskBd (m.prod (mask x)) f a)
    (hg : MaskBd (n.prod (mask (!x))) g b) :
    MaskBd (m.prod n) (fun p => ∑' k, f (p.1,k) * g (p.2,k)) (a * b) := by
  cases x
  · exact contractIn hf hg
  · exact (contractIn (m := m.flip) (n := n.flip) hf.flip hg.flip).flip

theorem op {f : Arr (I × K)} {T : Op K X}
    (hf : MaskBd (m.prod (mask x)) f a) (h : Bd 1 1 T b) :
    MaskBd (m.prod (mask x)) (onSnd I T f) (a * b) := by
  have hm := (vec h.maps).mpr h
  have hg : MaskBd (mask2 x (!x)) (vecOp T) b := by
    cases x
    · exact hm.flip
    · exact hm
  have eq : onSnd I T f = fun p => ∑' k, f (p.1,k) * vecOp T (p.2,k) :=
    funext fun p =>
      (h.maps.hasSum (hf.row p.1).ball.fits p.2).tsum_eq.symm.trans
        (tsum_congr fun _ => mul_comm ..)
  rw [eq]
  exact hf.contract hg

theorem trivial {f : Arr I} (h : MaskBd m f a) (n : Mask Unit) :
    MaskBd (m.prod n) (fun p => f p.1) a :=
  h.pull (fun _ _ e => Prod.ext e (Subsingleton.elim ..)) (fun _ _ => rfl)

theorem dot {f : Arr (I × K)} {w : Arr K}
    (hf : MaskBd (m.prod (mask x)) f a) (hw : Ball 1 w b) :
    MaskBd m (fun i => ∑' k, f (i,k) * w k) (a * b) :=
  let hg := (single (x := !x)).mpr hw
  (hf.contract (hg.trivial (mask true)).swap).swap.row ()

theorem finDot [Fintype K] {f : Arr (I × K)} {w : Arr K}
    (hf : MaskBd (m.prod (mask x)) f a) (hw : Ball 1 w b) :
    MaskBd m (fun i => ∑ k, f (i,k) * w k) (a * b) := by
  simpa only [tsum_fintype] using hf.dot hw

end MaskBd

/-! ## Compressing the auxiliary port -/

section

private theorem ball_norm {v : Arr I} {d : ℝ} (hd : 0 ≤ d)
    (h : HasSum (fun i => ‖v i‖ ^ 2) (d ^ 2)) :
    Ball 1 v a ↔ d ≤ a := by
  rw [ball_iff_energy (a := d^2) (by simpa)]
  exact ⟨fun h => (sq_le_sq₀ hd h.1).mp h.2,
    fun h => ⟨hd.trans h, pow_le_pow_left₀ hd h _⟩⟩

private theorem ball_euclid [Fintype I] (v : EuclideanSpace ℂ I) :
    Ball 1 v.ofLp a ↔ ‖v‖ ≤ a :=
  ball_norm (norm_nonneg _) (by rw [EuclideanSpace.norm_sq_eq]; apply hasSum_fintype)

/-- A linear contraction taking the unit ball onto a set covering a
given finite family. Take coordinates on its span. -/
private theorem compress_hilbert [Fintype I]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : I → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ T : Arr I →ₗ[ℂ] E, (∀ x, Ball 1 x 1 → ‖T x‖ ≤ 1) ∧
      ∀ i, ∃ x, Ball 1 x 1 ∧ T x = v i := by
  classical
  let V := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  let J := Fin (Module.finrank ℂ V)
  have hcard : Fintype.card J ≤ Fintype.card I := by
    rw [Fintype.card_fin]
    refine (finrank_span_le_card _).trans ?_
    simpa using Finset.card_image_le (s := Finset.univ) (f := v)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hcard
  let L : Arr J →ₗ[ℂ] EuclideanSpace ℂ J := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
  let e := (stdOrthonormalBasis ℂ V).repr
  refine ⟨V.subtype ∘ₗ e.symm.toLinearEquiv.toLinearMap ∘ₗ L ∘ₗ reindexOp j,
    fun x hx => ?_, fun i => ?_⟩
  · change ‖e.symm (L (reindexOp j x))‖ ≤ 1
    rw [e.symm.norm_map, ← ball_euclid]
    exact hx.reindex j.injective
  · let y : V := ⟨v i, Submodule.subset_span ⟨i,rfl⟩⟩
    let x := adj (reindexOp j) (e y).ofLp
    refine ⟨x, (bd_adj_reindex 1 j.injective).ap_one
      ((ball_euclid _).mpr (by rw [e.norm_map]; exact hv i)), ?_⟩
    have hr : reindexOp j x = (e y).ofLp := funext (adj_reindex_apply j.injective _)
    change (e.symm (L (reindexOp j x)) : E) = _
    rw [hr]
    exact congrArg Subtype.val (e.symm_apply_apply _)

private theorem ball_lp (v : lp (fun _ : J => ℂ) 2) :
    Ball 1 (fun j => v j) a ↔ ‖v‖ ≤ a :=
  ball_norm (norm_nonneg _) (by simpa using lp.hasSum_norm (by norm_num) v)

private theorem compress [Fintype I] (v : I → Arr J) (hv : ∀ i, Ball 1 (v i) 1) :
    ∃ T : Op I J, Bd 1 1 T 1 ∧ ∀ i, ∃ x, Ball 1 x 1 ∧ T x = v i := by
  let u (i) : lp (fun _ : J => ℂ) 2 := ⟨v i,
    (memℓp_gen_iff (by norm_num)).mpr (by simpa using (hv i).fits.summable_sq)⟩
  obtain ⟨T, hT, h⟩ := compress_hilbert u (fun i => (ball_lp _).mp (hv i))
  let L : lp (fun _ : J => ℂ) 2 →ₗ[ℂ] Arr J :=
    { toFun := fun f j => f j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨L ∘ₗ T, .of_unit_ball (fun x hx => (ball_lp _).mpr (hT x hx)), fun i => ?_⟩
  obtain ⟨x, hx, hi⟩ := h i
  exact ⟨x, hx, congrArg L hi⟩

end

/-! ## Open parameter costs -/

variable {P Q : Type}

namespace Fac

section

variable {f : P → Arr I}

theorem mono (h : Fac m f a) (g : a ≤ b) : Fac m f b := by
  intro s
  obtain ⟨_, _, _, h, hu⟩ := h s
  exact ⟨_, _, _, h.mono g, hu⟩

theorem nonneg (h : Fac m f a) : 0 ≤ a :=
  let ⟨_, _, _, h, _⟩ := h ∅
  h.nonneg

theorem restrict (h : Fac m f a) (u : Q → P) : Fac m (fun q => f (u q)) a := by
  classical
  intro s
  obtain ⟨_, _, _, h, hu⟩ := h (s.image u)
  exact ⟨_, _, _, h, fun q hq => hu _ (Finset.mem_image_of_mem _ hq)⟩

theorem pull (h : Fac m f a) {u : J → I} (hu : Function.Injective u)
    (hm : ∀ j k, u (n.mix j k) = m.mix (u j) (u k)) :
    Fac n (fun p j => f p (u j)) a := by
  intro s
  obtain ⟨_, ht, T, h, hw⟩ := h s
  refine ⟨_, ht, (fun q => T (u q.1,q.2)), h.pull ?_ (fun _ _ => Prod.ext (hm ..) rfl),
    fun p hp => ?_⟩
  · exact fun _ _ he => Prod.ext (hu (congrArg Prod.fst he)) (Prod.mk.inj he).2
  obtain ⟨x, hx, h⟩ := hw p hp
  exact ⟨x, hx, fun j => h _⟩

theorem forget (h : Fac (mask false) f a) : Fac m f a := by
  intro s
  obtain ⟨_, _, _, h, hw⟩ := h s
  exact ⟨_, _, _, .of_ball (h.ball (x := false)), hw⟩

theorem fix (h : Fac m f a) (p) : MaskBd m (f p) a := by
  obtain ⟨_, _, _, h, hw⟩ := h {p}
  obtain ⟨x, hx, hf⟩ := hw p (by simp)
  rw [funext hf]
  simpa only [mul_one] using h.finDot hx

theorem smul (h : Fac m f a) (c : ℂ) : Fac m (c • f) (‖c‖ * a) := by
  intro s
  obtain ⟨_, ht, _, h, hw⟩ := h s
  refine ⟨_, ht, _, h.smul c, fun p hp => ?_⟩
  obtain ⟨x, hx, he⟩ := hw p hp
  exact ⟨x, hx, fun i => by
    simp only [Pi.smul_apply, he, smul_eq_mul, Finset.mul_sum, mul_assoc]⟩

theorem rsmul (h : Fac m f a) (c : ℝ) : Fac m (c • f) (|c| * a) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using! h.smul ↑c

theorem «conj» (h : Fac m f a) : Fac m (star f) a := by
  intro s
  obtain ⟨_, ht, _, h, hw⟩ := h s
  refine ⟨_, ht, _, h.conj, fun p hp => ?_⟩
  obtain ⟨x, hx, he⟩ := hw p hp
  exact ⟨_, hx.star, fun i => by
    simp only [Pi.star_apply, he, star_sum, star_mul']⟩

end

theorem const (h : MaskBd m f a) : Fac m (fun _ : P => f) a := by
  intro s
  refine ⟨Unit, inferInstance, _, h.trivial (mask false), fun p _ =>
    ⟨_, ball_unit 1 (), fun i => ?_⟩⟩
  simp

theorem zero : Fac m (0 : P → Arr I) 0 := const .zero

variable {u : P → Arr I}

/-- Change the size of the test vectors. -/
theorem scaled (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ s : Finset P, ∃ (H : Type) (_ : Fintype H) (T : Arr (I × H)),
      MaskBd (m.prod (mask false)) T a ∧
      ∀ p ∈ s, ∃ x : Arr H, Ball 1 x d ∧ ∀ i, u p i = ∑ h, T (i,h) * x h) :
    Fac m u (d * a) := by
  intro s
  obtain ⟨H, _, T, hT, hu⟩ := h s
  refine ⟨H, inferInstance, d • T, by simpa only [abs_of_nonneg hd] using hT.rsmul d,
    fun p hp => ?_⟩
  obtain ⟨x, hx, hi⟩ := hu p hp
  refine ⟨_, hx.normalize, fun i => (hi i).trans (Finset.sum_congr rfl fun h _ => ?_)⟩
  rw [Pi.smul_apply, smul_mul_assoc, ← mul_smul_comm, ← Pi.smul_apply, hx.denormalize]

private theorem output_unit (h : ∀ p, Ball 1 (u p) 1) : Fac (mask true) u 1 := by
  intro s
  obtain ⟨T, hT, hv⟩ := compress (fun p : s => u p) (fun p => h _)
  refine ⟨s, inferInstance, vecOp T, (MaskBd.vec hT.maps).mpr hT, fun p hp => ?_⟩
  obtain ⟨x, hx, h⟩ := hv ⟨p,hp⟩
  refine ⟨x, hx, fun i => (congrFun h i).symm.trans ?_⟩
  exact (hT.maps.hasSum hx.fits i).unique (hasSum_fintype _)

theorem output (ha : 0 ≤ a) (h : ∀ p, Ball 1 (u p) a) : Fac (mask true) u a := by
  have g : Fac (mask true) (a⁻¹ • u) 1 :=
    output_unit fun p => (h p).normalize
  have e : a • (a⁻¹ • u) = u := funext fun p => (h p).denormalize
  simpa only [e, abs_of_nonneg ha, mul_one] using g.rsmul a

/-- Need at most as many hidden coordinates as parameter values. -/
theorem model (h : Fac m u a) (s : Finset P) :
    ∃ T : Arr (I × s), MaskBd (m.prod (mask false)) T a ∧
      ∀ p ∈ s, ∃ x, Ball 1 x 1 ∧ ∀ i, u p i = ∑ j : s, T (i,j) * x j := by
  obtain ⟨H, _, T, hT, hu⟩ := h s
  choose v hv hi using fun p : s => hu p p.prop
  obtain ⟨L, hL, h⟩ := compress v hv
  -- Push the compression map to the other factor
  -- (preserving the operator bound).
  have hm : MaskBd (mask2 false true) (fun q => mat L q.2 q.1) 1 :=
    ((MaskBd.vec hL.maps).mpr hL).swap
  have hc := hT.contract hm
  simp only [tsum_fintype, mul_one] at hc
  refine ⟨_, hc, fun p hp => ?_⟩
  obtain ⟨x, hx, he⟩ := h ⟨p,hp⟩
  refine ⟨x, hx, fun i => (hi ⟨p,hp⟩ i).trans ?_⟩
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← he, ← Finset.mul_sum, (hL.maps.hasSum hx.fits j).unique (hasSum_fintype _)]

theorem isClosed (m : Mask I) (a : ℝ) : IsClosed {u : P → Arr I | Fac m u a} := by
  let F (s : Finset P) (z : Arr (I × s) × (s → Arr s)) (p : s) (i : I) :=
    ∑ j, z.1 (i,j) * z.2 p j
  let S (s : Finset P) : Set (Arr (I × s) × (s → Arr s)) :=
    {T | MaskBd (m.prod (mask false)) T a} ×ˢ {v | ∀ p, Ball 1 (v p) 1}
  let R (s : Finset P) (u : P → Arr I) (p : s) := u p.val
  have eq : {u : P → Arr I | Fac m u a} = ⋂ s, R s ⁻¹' (F s '' S s) := by
    apply Set.ext; intro u
    rw [Set.mem_iInter]
    constructor
    · intro (h : Fac m u a) s
      obtain ⟨T, hT, hu⟩ := h.model s
      choose v hv hi using fun p : s => hu p p.prop
      exact ⟨(T,v), ⟨hT, hv⟩, (funext fun p => funext (hi p)).symm⟩
    · intro h s
      obtain ⟨⟨T,v⟩, ⟨hT,hv⟩, e⟩ := h s
      exact ⟨s, inferInstance, T, hT,
        fun p hp => ⟨_, hv ⟨p,hp⟩, congrFun (congrFun e.symm ⟨p,hp⟩)⟩⟩
  rw [eq]
  refine isClosed_iInter fun s => ?_
  have hc : Continuous (F s) := continuous_pi fun p => continuous_pi fun i =>
    continuous_finsetSum _ fun j _ => ((continuous_apply _).comp continuous_fst).mul
      ((continuous_apply j).comp ((continuous_apply p).comp continuous_snd))
  have hs : IsCompact (S s) := (MaskBd.isCompact _ _).prod
    (isCompact_pi_infinite fun _ => isCompact_ball 1 1)
  exact (hs.image hc).isClosed.preimage (continuous_pi fun _ => continuous_apply _)

open Set in
theorem closed (h : ∀ b, a < b → Fac m u b) : Fac m u a := by
  have ha : 0 ≤ a := le_of_forall_gt_imp_ge_of_dense fun b hb => (h b hb).nonneg
  rcases ha.eq_or_lt with he | ha
  · subst a
    have e : u = 0 := funext fun p => funext fun i =>
      norm_le_zero_iff.mp (le_of_forall_gt_imp_ge_of_dense fun b hb =>
        ((h b hb).fix p).coord i)
    exact e ▸ zero
  have ht : Tendsto (fun b => (a / b) • u) (𝓝[>] a) (𝓝 u) := by
    have h : Tendsto (fun b => b) (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [div_self ha.ne', one_smul] using!
      (tendsto_const_nhds (x := a) |>.div h ha.ne').smul
        (tendsto_const_nhds (x := u))
  apply (isClosed m a).mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with b (hb : a < b)
  have hpos := ha.trans hb
  have g := (h b hb).rsmul (a / b)
  rw [abs_of_pos (div_pos ha hpos), div_mul_cancel₀ _ hpos.ne'] at g
  exact g

end Fac

/-! ## Convexity -/

theorem MaskBd.stackOut {u : J → Arr I} {d : J → ℝ}
    (h : ∀ j, MaskBd m (u j) (d j)) (hd : Ball 1 (fun j => (d j : ℂ)) a) :
    MaskBd (m.prod (mask true)) (fun p => u p.2 p.1) a := by
  obtain ⟨R, C, e, he⟩ := m.exists_splits
  let M j := liftK (fun r c => u j (e (r,c)))
  let T : Op C (R × J) := LinearMap.pi fun p => LinearMap.proj p.1 ∘ₗ M p.2
  have hT : Bd 1 1 T a := .of_unit_ball fun _ hx =>
    Ball.of_pr_norms (w := 1) (fun j => ((h j) e he).ap_one hx) hd
  exact of_bd (he.addOut J) hT fun p c => mat_liftK (fun r s => u p.2 (e (r,s))) p.1 c

theorem MaskBd.stackIn {u : J → Arr I} {d : J → ℝ}
    (h : ∀ j, MaskBd m (u j) (d j)) (hd : Ball 1 (fun j => (d j : ℂ)) a) :
    MaskBd (m.prod (mask false)) (fun p => u p.2 p.1) a :=
  (stackOut (fun j => (h j).flip) hd).flip

namespace Fac

theorem l2_sum {f : J → P → Arr I} (s : Finset J)
    (c : J → ℝ) (w : P → J → ℂ)
    (h : ∀ j ∈ s, Fac m (f j) (c j))
    (ha : 0 ≤ a) (hw : ∀ p, ∑ j ∈ s, ‖w p j‖^2 ≤ a^2) :
    Fac m (fun p => ∑ j ∈ s, w p j • f j p) (a * Real.sqrt (∑ j ∈ s, c j ^ 2)) := by
  apply scaled a ha
  intro t
  choose T hT hu using fun j : s => (h j j.prop).model t
  have hc : Ball 1 (fun j : s => (c j : ℂ)) (Real.sqrt (∑ j ∈ s, c j ^ 2)) := by
    apply Ball.sqrt_energy
    rw [← s.sum_attach (fun j => c j ^ 2)]
    simp only [Wt.one_apply, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact hasSum_fintype _
  refine ⟨t × s, inferInstance, _,
    (MaskBd.stackIn hT hc).pull (Equiv.prodAssoc _ _ _).symm.injective (fun _ _ => rfl),
    fun p hp => ?_⟩
  choose x hx hi using fun j => hu j p hp
  refine ⟨fun k => (w p k.2 • x k.2) k.1, Ball.of_pr_norms (w := 1)
    (fun j => show Ball 1 (w p j • x j) ‖w p j‖ from by
      simpa only [mul_one] using (hx j).smul (w p j)) ?_, fun i => ?_⟩
  · refine Ball.of_energy (hasSum_fintype _) ha ?_
    simpa only [← s.sum_attach (fun j => ‖w p j‖^2), Wt.one_apply, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using! hw p
  · rw [Fintype.sum_prod_type_right, Finset.sum_apply,
      ← s.sum_attach (fun j => (w p j • f j p) i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, hi j i, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_smul_comm _ _ _).symm

private theorem halve {u : P → Arr I} (h : Fac m u a) :
    ∃ v, Fac m v (Real.sqrt a) ∧ (Real.sqrt a : ℂ) • v = u := by
  rcases h.nonneg.eq_or_lt with he | ha
  · subst a
    have e : u = 0 := funext fun p => funext fun i => norm_le_zero_iff.mp ((h.fix p).coord i)
    exact ⟨0, by rw [Real.sqrt_zero]; exact zero, (smul_zero _).trans e.symm⟩
  have hp := Real.sqrt_pos.mpr ha
  have g := h.rsmul (Real.sqrt a)⁻¹
  rw [abs_of_pos (inv_pos.mpr hp),
      show (Real.sqrt a)⁻¹ * a = Real.sqrt a from
        (inv_mul_eq_iff_eq_mul₀ hp.ne').mpr (Real.mul_self_sqrt ha.le).symm] at g
  exact ⟨_, g, smul_inv_smul₀ hp.ne' _⟩

theorem sum {f : J → P → Arr I} [Fintype J] (c : J → ℝ)
    (h : ∀ j, Fac m (f j) (c j)) :
    Fac m (∑ j, f j) (∑ j, c j) := by
  choose v hv he using fun j => (h j).halve
  have hc j := (h j).nonneg
  have ha : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => hc j
  have g := l2_sum Finset.univ _ (fun _ j => (Real.sqrt (c j) : ℂ))
    (fun j _ => hv j) (Real.sqrt_nonneg (∑ j, c j)) (by
      intro p
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hc _),
        Real.sq_sqrt ha, le_refl])
  rw [show (∑ j, f j) = fun p => ∑ j, (Real.sqrt (c j) : ℂ) • v j p by
    funext p
    simp only [← he, Finset.sum_apply, Pi.smul_apply]]
  simpa only [Real.sq_sqrt (hc _), Real.mul_self_sqrt ha] using g

theorem add {u v : P → Arr I} (h : Fac m u a) (g : Fac m v b) :
    Fac m (u + v) (a + b) := by
  have hs (i : Bool) : Fac m (if i then u else v) (if i then a else b) := by
    split <;> assumption
  simpa only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] using sum _ hs

theorem valid (m : Mask I) : (facGauge (P := P) m).Valid where
  nonneg _ _ := nonneg
  mono _ _ _ := mono
  closed _ _ := closed
  zero := zero
  add _ _ _ _ := add
  smul c _ _ h := rsmul h c

/-! ## Integration -/

open MeasureTheory Set

/-- Entrywise integration in a closed convex cone on a function space. -/
private theorem integrate_cone {S : Set (I → ℂ)}
    (hcv : Convex ℝ S) (hsm : ∀ x ∈ S, ∀ c : ℝ, 0 ≤ c → c • x ∈ S)
    (hz : (0 : I → ℂ) ∈ S) (hc : IsClosed S)
    {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → I → ℂ}
    (hi : ∀ i, Integrable (fun t => f t i) μ)
    (h : ∀ᵐ t ∂μ, f t ∈ S) :
    (fun i => ∫ t, f t i ∂μ) ∈ S := by
  by_cases hμ : μ = 0
  · subst μ
    simpa only [integral_zero_measure] using! hz
  have : NeZero μ := ⟨hμ⟩
  rw [← hc.closure_eq, mem_closure_iff_nhds]
  intro N hN
  rw [nhds_pi] at hN
  obtain ⟨s, U, hU, hN⟩ := Filter.mem_pi'.mp hN
  let R : (I → ℂ) →ₗ[ℝ] (s → ℂ) := LinearMap.pi fun i => LinearMap.proj i.val
  let g := fun t => R (f t)
  have hg : Integrable g μ := .of_eval fun i => hi _
  have he : (∫ t, g t ∂μ) ∈ closure (R '' S) := by
    have he : average μ (fun t => μ.real univ • g t) ∈ closure (R '' S) :=
      (hcv.linear_image R).closure.average_mem isClosed_closure
        (h.mono fun t ht => subset_closure
          ⟨_, hsm _ ht _ measureReal_nonneg, map_smul R _ (f t)⟩)
        (hg.smul (μ.real univ))
    rw [average, integral_smul] at he
    rw [← measure_smul_average]
    exact he
  have hU' : univ.pi (fun i : s => U i) ∈ 𝓝 (∫ t, g t ∂μ) :=
    set_pi_mem_nhds finite_univ fun i _ => by
      rw [eval_integral hg.eval]
      exact hU _
  obtain ⟨_, hy, x, hx, rfl⟩ := mem_closure_iff_nhds.mp he _ hU'
  exact ⟨x, hN (fun i hi => hy (⟨i,hi⟩ : s) (mem_univ _)), hx⟩

theorem integral {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → P → Arr I} {c : α → ℝ}
    (hc : Integrable c μ)
    (hi : ∀ p i, Integrable (fun t => f t p i) μ)
    (h : ∀ᵐ t ∂μ, Fac m (f t) (c t)) :
    Fac m (fun p i => ∫ t, f t p i ∂μ) (∫ t, c t ∂μ) := by
  let g (t : α) : Option (P × I) → ℂ := fun
    | none => ↑(c t)
    | some z => f t z.1 z.2
  let R (v : Option (P × I) → ℂ) p i := v (some (p,i))
  let S := {v | Fac m (R v) (v none).re}
  have ha : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := fun _ hx _ hy => add hx hy
  have hs : ∀ x ∈ S, ∀ c : ℝ, 0 ≤ c → c • x ∈ S := by
    intro x hx c hc
    change Fac m (c • R x) (c • x none).re
    simpa only [abs_of_nonneg hc, Complex.real_smul, Complex.re_ofReal_mul] using rsmul hx c
  have hcv : Convex ℝ S := fun _ hx _ hy _ _ hb hd _ => ha _ (hs _ hx _ hb) _ (hs _ hy _ hd)
  have hcl : IsClosed S := by
    rw [isClosed_iff_forall_filter]
    intro x l hl hl' hlx
    apply closed
    intro b hb
    have hc : Continuous R := continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
    have hh : Continuous (fun v : Option (P × I) → ℂ => (v none).re) :=
      Complex.continuous_re.comp (continuous_apply _)
    have he := (hh.continuousAt.mono_left hlx).eventually (gt_mem_nhds hb)
    refine (isClosed m b).mem_of_tendsto (hc.continuousAt.mono_left hlx) ?_
    filter_upwards [le_principal_iff.mp hl', he] with _ hy hb
    exact mono hy hb.le
  have hgi : ∀ i, Integrable (fun t => g t i) μ
    | none => hc.ofReal
    | some _ => hi _ _
  have he : (fun i => ∫ t, g t i ∂μ) ∈ S :=
    integrate_cone hcv hs zero hcl hgi h
  change Fac m (fun p i => ∫ t, f t p i ∂μ) (∫ t, (c t : ℂ) ∂μ).re at he
  rwa [integral_complex_ofReal, Complex.ofReal_re] at he

theorem integral_interval {f : ℝ → P → Arr I} {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume a b)
    (hi : ∀ p i, IntervalIntegrable (fun t => f t p i) volume a b)
    (h : ∀ t ∈ uIcc a b, Fac m (f t) (c t)) :
    Fac m (fun p i => ∫ t in a..b, f t p i) |∫ t in a..b, c t| := by
  have he : ∀ᵐ t ∂(volume.restrict (uIoc a b)), Fac m (f t) (c t) :=
    (ae_restrict_mem measurableSet_uIoc).mono fun t ht => h t (Ioc_subset_Icc_self ht)
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := by
    unfold uIoc
    infer_instance
  have hu := integral hc.def' (fun p i => (hi p i).def') he
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  split
  · simp only [one_smul, abs_of_nonneg hu.nonneg]
    exact hu
  · simpa only [neg_smul, one_smul, abs_neg, abs_one, one_mul, abs_of_nonneg hu.nonneg] using!
      hu.rsmul (-1)

/-! ## Contraction -/

theorem swap {f : P → Arr (I × J)} (h : Fac (m.prod n) f a) :
    Fac (n.prod m) (fun p q => f p q.swap) a :=
  h.pull Prod.swap_injective (fun _ _ => rfl)

private theorem moveHidden {T : Arr ((I × C) × K)}
    (h : MaskBd ((m.prod (mask x)).prod (mask false)) T a) :
    MaskBd ((m.prod (mask false)).prod (mask x))
      (fun q : (I × K) × C => T ((q.1.1,q.2),q.1.2)) a :=
  h.pull (by rintro ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩; simp only [Prod.mk.injEq]; tauto) (fun _ _ => rfl)

private theorem summable_pair {u v : Arr C} (h : Fits 1 u) (g : Fits 1 v) :
    Summable fun c => u c * v c := by
  apply Summable.of_norm
  simp only [norm_mul]
  exact Fits.summable_mul (by simpa only [inv_one]) g

theorem contract {f : P → Arr (I × C)} {g : P → Arr (J × C)}
    (hf : Fac (m.prod (mask x)) f a) (hg : Fac (n.prod (mask (!x))) g b) :
    Fac (m.prod n) (fun p k => ∑' c, f p (k.1,c) * g p (k.2,c)) (a * b) := by
  intro s
  obtain ⟨K, _, T, hT, h⟩ := hf s
  obtain ⟨L, _, S, hS, h'⟩ := hg s
  have hT' := moveHidden hT
  have hS' := moveHidden hS
  let U (q : (I × J) × K × L) := ∑' c, T ((q.1.1,c),q.2.1) * S ((q.1.2,c),q.2.2)
  refine ⟨K × L, inferInstance, U,
    (hT'.contract hS').pull (Equiv.prodProdProdComm ..).injective (fun _ _ => rfl),
    fun p hp => ?_⟩
  obtain ⟨v, hv, hi⟩ := h p hp
  obtain ⟨w, hw, hj⟩ := h' p hp
  refine ⟨outer v w, by simpa only [one_mul] using hv.outer_one hw, fun (i,j) => ?_⟩
  have hs (q : K × L) :
      HasSum (fun c => T ((i,c),q.1) * S ((j,c),q.2) * (v q.1 * w q.2))
        (U ((i,j),q) * outer v w q) :=
    (summable_pair (hT'.row (i,q.1)).ball.fits
      (hS'.row (j,q.2)).ball.fits).hasSum.mul_right _
  apply HasSum.tsum_eq
  refine (hasSum_sum (fun q _ => hs q)).congr_fun fun c => ?_
  rw [hi, hj, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => mul_mul_mul_comm ..

theorem act {f : P → Arr (I × X)} {T : P → Op X Y} {y : Bool}
    (hf : Fac (m.prod (mask x)) f a)
    (ht : Fac (mask2 y (!x)) (fun p => vecOp (T p)) b)
    (hm : ∀ p, Maps 1 1 (T p)) :
    Fac (m.prod (mask y)) (fun p k => T p (fun i => f p (k.1,i)) k.2) (a * b) := by
  have e (p) (k : I × Y) :
      T p (fun i => f p (k.1,i)) k.2 = ∑' i, f p (k.1,i) * vecOp (T p) (k.2,i) :=
    ((hm p).hasSum ((hf.fix p).row k.1).ball.fits k.2).tsum_eq.symm.trans
      (tsum_congr fun _ => mul_comm ..)
  rw [funext (fun p => funext (e p))]
  exact hf.contract ht

theorem map {f : P → Arr (I × X)} {T : P → Op X Y}
    (hf : Fac (m.prod (mask x)) f a) (ht : FacOp (!x) T b) :
    Fac (m.prod (mask x)) (fun p k => T p (fun i => f p (k.1,i)) k.2) (b * a) := by
  rw [mul_comm b]
  exact hf.act (by simpa only [Bool.not_not] using ht.1) ht.2

theorem move {f : P → Arr (I × X)} {y : Bool} (s : Finset X)
    (hf : Fac (m.prod (mask x)) f a)
    (hs : ∀ p i k, k ∉ s → f p (i,k) = 0) :
    Fac (m.prod (mask y)) f (a * Real.sqrt s.card) := by
  have ht : MaskBd (mask2 y (!x)) (vecOp (projOp (s : Set X))) (Real.sqrt s.card) := by
    apply MaskBd.of_ball
    simpa only [inv_one, Wt.one_prod_one, Set.ncard_coe_finset] using
      ball_vec_projOp s.finite_toSet 1
  have hg := hf.act (T := fun _ => projOp (s : Set X)) (const ht) (fun _ => (bd_projOp ..).maps)
  have e : (fun p (k : I × X) => projOp (s : Set X) (fun i => f p (k.1,i)) k.2) = f := by
    funext p k
    by_cases h : k.2 ∈ s
    · rw [projOp_mem _ h]
    · rw [projOp_notMem _ h]
      exact (hs p k.1 _ h).symm
  rwa [e] at hg

theorem trivial {u : P → Arr I} (h : Fac m u a) (n : Mask Unit) :
    Fac (m.prod n) (fun p k => u p k.1) a :=
  h.pull (fun _ _ e => Prod.ext e (Subsingleton.elim ..)) (fun _ _ => rfl)

theorem row {f : P → Arr (I × J)} (h : Fac (m.prod n) f a) (i) :
    Fac n (fun p j => f p (i,j)) a :=
  h.pull (fun _ _ => congrArg Prod.snd) (fun _ _ => Prod.ext (m.self i).symm rfl)

theorem prod {u : P → Arr I} {v : P → Arr J}
    (h : Fac m u a) (g : Fac n v b) :
    Fac (m.prod n) (fun p k => u p k.1 * v p k.2) (a * b) := by
  simpa only [tsum_fintype, Fintype.sum_unique] using
    (h.trivial (mask true)).contract (g.trivial (mask false))

theorem crude_spatial {f : P → Arr (I × X)} (s : Finset I) (ha : 0 ≤ a)
    (hs : ∀ p i, i ∉ s → ∀ x, f p (i,x) = 0)
    (h : ∀ p i, Ball 1 (fun x => f p (i,x)) a) :
    Fac (m.prod (mask true)) f (s.card * a) := by
  have hslot (i : I) :
      Fac (m.prod (mask true)) (fun p k => unit i k.1 * f p (i,k.2)) a := by
    have hv : Fac m (fun _ : P => unit i) 1 := const (.of_ball (ball_unit ..))
    simpa only [one_mul] using hv.prod (output ha (fun p => h p i))
  have eq : f = ∑ i : s, (fun p (k : I × X) => unit i.val k.1 * f p (i,k.2)) := by
    classical
    funext p k
    erw [Finset.sum_apply, Finset.sum_apply, Finset.sum_attach s
      (fun i => unit i k.1 * f p (i,k.2)), Finset.sum_eq_single k.1]
    · rw [unit_self, one_mul]
    · intro i _ h
      rw [unit_of_ne h.symm, zero_mul]
    · intro h
      rw [hs p _ h, mul_zero]
  rw [eq]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] using
    sum (fun _ => a) (fun i : s => hslot i.val)

theorem crude {u : P → Arr I} (s : Finset I) (ha : 0 ≤ a)
    (hs : ∀ p i, i ∉ s → u p i = 0)
    (h : ∀ p i, ‖u p i‖ ≤ a) :
    Fac m u (s.card * a) := by
  have hi : Fac (m.prod (mask true)) (fun p (k : I × Unit) => u p k.1) (s.card * a) :=
    crude_spatial s ha (fun p i hi _ => hs p i hi) (fun p i =>
      Ball.of_energy (hasSum_fintype _) ha (by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (h p i) 2))
  exact hi.swap.row ()

end Fac

namespace FacOp

variable {rev : Bool}

theorem valid (rev : Bool) : (facOpGauge (P := P) (I := I) (J := J) rev).Valid where
  nonneg _ _ h := Fac.nonneg h.1
  mono _ _ _ h g := ⟨Fac.mono h.1 g, h.2⟩
  closed _ _ h := ⟨Fac.closed (fun b hb => (h b hb).1),
    (h _ (lt_add_one _)).2⟩
  zero := ⟨Fac.zero, fun _ => .zero⟩
  add _ _ _ _ h g := ⟨Fac.add h.1 g.1,
    fun p => (h.2 p).add (g.2 p)⟩
  smul c _ _ h := ⟨Fac.rsmul h.1 c,
    fun p => (h.2 p).smul c⟩

theorem comp {T : P → Op J K} {S : P → Op I J}
    (h : FacOp rev T a) (g : FacOp rev S b) :
    FacOp rev (fun p => T p ∘ₗ S p) (a * b) := by
  refine ⟨?_, fun p => (h.2 p).comp (g.2 p)⟩
  have ht : FacOp (!(!rev)) T a := by simpa using h
  exact (g.1.swap.map ht).swap

end FacOp

/-! ## Triangle networks -/

namespace Fac

private theorem fire_maps {T : Vertex X Y Z} (ht : Maps 1 1 T)
    {u : Arr X} (hu : Fits 1 u) : Maps 1 1 (fire T u) := by
  obtain ⟨c, ht⟩ := ht
  refine ⟨c * (wnorm 1 u * 1), .of_unit_ball fun v hv => ?_⟩
  rw [fire_def]
  exact ht.ap (hu.self.outer_one hv)

private theorem mat_fire {T : Vertex X Y Z} (ht : Maps 1 1 T)
    {u : Arr X} (hu : Fits 1 u) (z) (y) :
    mat (fire T u) z y = ∑' x, mat T z (x,y) * u x := by
  have hs := ht.hasSum (hu.self.outer_one (ball_unit 1 y)).fits z
  let v := outer u (unit y)
  have hoff (q) (hq : q ∉ Set.range fun x : X => (x,y)) : mat T z q * v q = 0 := by
    have hy : q.2 ≠ y := fun he => hq ⟨q.1, Prod.ext rfl he.symm⟩
    change mat T z q * (u q.1 * unit y q.2) = 0
    rw [unit_of_ne hy, mul_zero, mul_zero]
  have hi : Function.Injective fun x : X => (x,y) := fun _ _ => congrArg Prod.fst
  rw [mat, fire_def]
  symm
  apply HasSum.tsum_eq
  refine ((hi.hasSum_iff hoff).mpr hs).congr_fun fun x => ?_
  change _ = _ * (u x * unit y y)
  rw [unit_self, mul_one]

variable {y z : Bool} {c : ℝ} {T : P → Vertex X Y Z}

theorem feed {f : P → Arr (I × X)}
    (ht : Fac (mask3 z (!x) y) (fun p => vecOp (T p)) c)
    (hm : ∀ p, Maps 1 1 (T p))
    (hf : Fac (m.prod (mask x)) f a) :
    Fac ((mask2 z y).prod m)
      (fun p q => mat (fire (T p) (fun l => f p (q.2,l))) q.1.1 q.1.2)
      (c * a) := by
  have ht' : Fac ((mask2 z y).prod (mask (!x)))
      (fun p (q : (Z × Y) × X) => mat (T p) q.1.1 (q.2,q.1.2)) c :=
    ht.pull (n := (mask2 z y).prod (mask (!x))) (u := fun (q : (Z × Y) × X) => (q.1.1, q.2, q.1.2))
      (by rintro ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩; simp only [Prod.mk.injEq]; tauto)
      (fun _ _ => rfl)
  have e (p) (q : (Z × Y) × I) :=
    mat_fire (hm p) ((hf.fix p).row q.2).ball.fits q.1.1 q.1.2
  rw [funext (fun p => funext (e p))]
  exact ht'.contract (by simpa using hf)

theorem plug_raw {u : P → Arr X}
    (hu : Fac (mask x) u a)
    (ht : Fac (mask3 z (!x) y) (fun p => vecOp (T p)) c)
    (hm : ∀ p, Maps 1 1 (T p)) :
    Fac (mask2 z y) (fun p => vecOp (fire (T p) (u p))) (c * a) :=
  (ht.feed hm (hu.trivial (mask true)).swap).swap.row ()

theorem plug {u : P → Arr X} {T : Vertex X Y Z} {rev : Bool}
    (hu : Fac (mask x) u a)
    (ht : MaskBd (mask3 (!rev) (!x) rev) (vecOp T) c)
    (hm : Maps 1 1 T) :
    FacOp rev (fun p => fire T (u p)) (c * a) :=
  ⟨plug_raw (T := fun _ => T) hu (const ht) (fun _ => hm),
    fun p => fire_maps hm (hu.fix p).ball.fits⟩

theorem fire_ball {T : Vertex X Y Z} {u : Arr X} {v : Arr Y}
    (ht : MaskBd (mask3 z x y) (vecOp T) c) (hm : Maps 1 1 T)
    (hu : Ball 1 u a) (hv : Ball 1 v b) :
    Ball 1 (fire T u v) (c * a * b) := by
  have hu' : Fac (mask (!x)) (fun _ : Unit => u) a := const (.of_ball hu)
  have hm' : MaskBd (mask2 z y) (vecOp (fire T u)) (c * a) :=
    (plug_raw (T := fun _ => T) hu' (const (by simpa using ht)) (fun _ => hm)).fix ()
  rw [funext (fun z => ((fire_maps hm hu.fits).hasSum hv.fits z).tsum_eq.symm)]
  exact (hm'.dot hv).ball

section

variable {f : P → I × C → Arr X} {g : P → J × C → Arr Y}

private theorem triangle_left [Fintype C]
    (hf : Fac ((m.prod (mask (!y))).prod (mask x)) (fun p q => f p q.1 q.2) a)
    (hg : Fac ((n.prod (mask y)).prod (mask y)) (fun p q => g p q.1 q.2) b)
    (ht : Fac (mask3 z (!x) (!y)) (fun p => vecOp (T p)) c)
    (hm : ∀ p, Maps 1 1 (T p)) :
    Fac ((m.prod n).prod (mask z))
      (fun p (q : (I × J) × Z) => ∑ k, fire (T p) (f p (q.1.1,k)) (g p (q.1.2,k)) q.2)
      (c * a * b) := by
  let F (p : P) (q : (I × Z) × C × Y) :=
    mat (fire (T p) (f p (q.1.1,q.2.1))) q.1.2 q.2.2
  let G (p : P) (q : J × C × Y) := g p (q.1,q.2.1) q.2.2
  have hF : Fac ((m.prod (mask z)).prod (mask (!y))) F (c * a) := by
    have h := (ht.feed hm hf).swap
    let e := Equiv.prodProdProdComm I Z C Y
    refine h.pull e.injective (fun _ _ => ?_)
    cases y <;> rfl
  have hG : Fac (n.prod (mask y)) G b := by
    refine hg.pull (Equiv.prodAssoc J C Y).symm.injective (fun _ _ => ?_)
    cases y <;> rfl
  have e (p : P) (q : (I × Z) × J) :
      (∑' t, F p (q.1,t) * G p (q.2,t)) =
      ∑ k, fire (T p) (f p (q.1.1,k)) (g p (q.2,k)) q.1.2 := by
    have hs := summable_pair ((hF.fix p).row q.1).ball.fits ((hG.fix p).row q.2).ball.fits
    rw [hs.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact ((fire_maps (hm p) ((hf.fix p).row (q.1.1,k)).ball.fits).hasSum
      ((hg.fix p).row (q.2,k)).ball.fits q.1.2).tsum_eq
  have h := hF.contract (n := n) (g := G) (by simpa using hG)
  rw [funext (fun p => funext (e p))] at h
  let u := (Equiv.prodAssoc I J Z).trans
    (((Equiv.refl I).prodCongr (Equiv.prodComm J Z)).trans (Equiv.prodAssoc I Z J).symm)
  exact h.pull u.injective (fun _ _ => rfl)

private theorem triangle [Fintype C] {send : Bool}
    (hf : Fac ((m.prod (mask send)).prod (mask x)) (fun p q => f p q.1 q.2) a)
    (hg : Fac ((n.prod (mask (!send))).prod (mask y)) (fun p q => g p q.1 q.2) b)
    (ht : Fac (mask3 z (!x) (!y)) (fun p => vecOp (T p)) c)
    (hm : ∀ p, Maps 1 1 (T p))
    (hs : x ≠ y → send = x) :
    Fac ((m.prod n).prod (mask z))
      (fun p (q : (I × J) × Z) => ∑ k, fire (T p) (f p (q.1.1,k)) (g p (q.1.2,k)) q.2)
      (c * a * b) := by
  by_cases he : send = (!y)
  · subst send
    rw [Bool.not_not] at hg
    exact triangle_left hf hg ht hm
  have hx : send = x := by
    by_cases e : x = y
    · rw [e]
      cases y <;> cases send <;> first | rfl | exact (he rfl).elim
    exact hs e
  subst send
  -- Take the other pair of edges parallel instead.
  let S (p) := T p ∘ₗ reindexOp Prod.swap
  have hm' (p) : Maps 1 1 (S p) :=
    (hm p).comp (bd_reindex 1 Prod.swap_injective).maps
  have ef (p) (u : Arr Y) (v : Arr X) :
      fire (S p) u v = fire (T p) v u := by
    rw [fire_def, fire_def]
    exact congrArg (T p) (funext fun _ => mul_comm ..)
  have ht' : Fac (mask3 z (!y) (!x)) (fun p => vecOp (S p)) c := by
    let u := (Equiv.refl Z).prodCongr (Equiv.prodComm Y X)
    have e (p) (q : Z × Y × X) : vecOp (S p) q = vecOp (T p) (u q) := by
      change S p (unit (q.2.1,q.2.2)) q.1 = T p (unit (q.2.2,q.2.1)) q.1
      rw [← fire_unit, ← fire_unit, ef]
    rw [funext (fun p => funext (e p))]
    exact ht.pull u.injective (fun _ _ => rfl)
  have hw := triangle_left hg hf ht' hm'
  simp only [ef] at hw
  rw [mul_right_comm c]
  exact hw.pull ((Equiv.prodComm I J).prodCongr (.refl Z)).injective (fun _ _ => rfl)

end

private theorem reindex_slot {f : P → Arr (I × X)}
    (h : Fac (m.prod (mask x)) f a) (e : J ≃ I) (he : m.pull e = n) :
    Fac (n.prod (mask x)) (fun p k => f p (e k.1,k.2)) a := by
  subst n
  refine h.pull (e.prodCongr (Equiv.refl X)).injective (fun _ _ => ?_)
  exact Prod.ext (e.apply_symm_apply _) rfl

theorem wire [Fintype C] {r : Mask K} {f : P → Arr (I × X)} {g : P → Arr (J × Y)}
    (w : Wire I J K C)
    (hf : Fac (m.prod (mask x)) f a)
    (hg : Fac (n.prod (mask y)) g b)
    (ht : Fac (mask3 z (!x) (!y)) (fun p => vecOp (T p)) c)
    (hm : ∀ p, Maps 1 1 (T p))
    (hw : w.Oriented m n r x y) :
    Fac (r.prod (mask z)) (fun p k => w.run (fun i j =>
      fire (T p) (fun l => f p (i,l)) (fun l => g p (j,l))) k.1 k.2) (c * a * b) := by
  obtain ⟨l,t,s,hl,hr,hb,hs⟩ := hw
  have h := triangle
    (f := fun p i x => f p (w.left i,x))
    (g := fun p i y => g p (w.right i,y))
    (hf.reindex_slot _ hl) (hg.reindex_slot _ hr) ht hm hs
  have he : (l.prod t).pull w.both.symm = r := by
    rw [← hb]
    apply Mask.ext
    intro i j
    simp [Mask.pull]
  simp only [Wire.run, Finset.sum_apply]
  exact h.reindex_slot _ he

end Fac

/-! ## Implementation -/

theorem maskTheory : MaskTheory where
  maskGauge_valid := MaskBd.valid
  facGauge_valid := Fac.valid
  facOpGauge_valid := FacOp.valid
  isClosed_mask := MaskBd.isClosed
  isClosed_fac := Fac.isClosed
  split _ := MaskBd.split
  single := MaskBd.single
  vec := MaskBd.vec
  flip := MaskBd.flip
  fix p h := Fac.fix h p
  const := Fac.const
  output := Fac.output
  forget := Fac.forget
  restrict u h := Fac.restrict h u
  pull _ hu hm h := Fac.pull h hu hm
  «conj» := Fac.conj
  smul c h := Fac.smul h c
  l2_sum s c w := Fac.l2_sum s c w
  integral_interval _ := Fac.integral_interval
  contract := Fac.contract
  move := Fac.move
  map := Fac.map
  comp := FacOp.comp
  plug := Fac.plug
  wire := Fac.wire
  fire_ball := Fac.fire_ball
  crude := Fac.crude
  crude_spatial := Fac.crude_spatial

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.maskTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
