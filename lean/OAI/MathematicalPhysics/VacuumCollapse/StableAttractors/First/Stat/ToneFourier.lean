module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.ToneBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FirstHalfPacket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.ConeCheck
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDHSum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Finite spatial Fourier estimates for ToneT

## The white vertex rule

On spatial frequencies the bilinear vertex is just convolution. The
input/output orientation of frequency and the tensor labels determines
a three-legged operator network (cf. V:D5). Four acyclic orientations
suffice. Composition with wires on either side is submultiplicative
in WW-costs by inert-leg amplification. Thus we just estimate the
incidence tensor as an ordinary ℓ² operator in the cut determined by
the orientation; this gives the stated min frequency fee.

* `Port.vertex`: core finite-dimensional rule. Frequency leg added
  as output (+) or input (−); compose in topological order.
* `Space.finite_vertex`: transfer to spatial products via Plancherel.
  Project all three slots to finite sets (no shape requirement),
  giving exactly the orientation-dependent sparse incidence network.
* `Space.vertexT`: on each time slice use the input bands to toss
  out the input projections at negligible cost; increase input
  cutoffs slightly to do this, OK by closure in the price exponent.
  Also deals with deterministic vertices (by L² estimates).
* `Space.vertex`: if charging at worst max input frequency for
  output we can also toss out the output projection. Finally pass to
  vectors (finite sums of separated components).

Related estimates: point evaluation / Bernstein (`Space.whitePoint`,
`Space.bern_pos`, `Space.bern`) at square-root spatial cardinality
cost; finite spatial multipliers (`Space.spatial_mul`).

This is implementation for `PriceAPI`; see there for the exported
statements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Dominance

section sparse

variable {D E F : Type}

/-- Tensor supported on the graph of a partial Latin square. -/
structure Sparse (M : D → E → F → ℂ) : Prop where
  norm_le x y z : ‖M x y z‖ ≤ 1
  left {x x' y z} : M x y z ≠ 0 → M x' y z ≠ 0 → x = x'
  mid {x y y' z} : M x y z ≠ 0 → M x y' z ≠ 0 → y = y'
  right {x y z z'} : M x y z ≠ 0 → M x y z' ≠ 0 → z = z'

namespace Sparse

variable {M : D → E → F → ℂ}

lemma flip (h : Sparse M) : Sparse (fun y x z => M x y z) :=
  ⟨fun _ _ _ => h.norm_le .., h.mid, h.left, h.right⟩

lemma rot (h : Sparse M) : Sparse (fun y z x => M x y z) :=
  ⟨fun _ _ _ => h.norm_le .., h.mid, h.right, h.left⟩

variable [Fintype E] [Fintype F]

lemma slice_le (h : Sparse M) (x : D) (v : F → ℂ) :
    rss (act (fun z y => M x y z) v) ≤ rss v := by
  refine Real.sqrt_le_sqrt ?_
  calc
    _ ≤ ∑ y, ∑ z, ‖v z * M x y z‖ ^ 2 := by
      refine Finset.sum_le_sum fun y _ => ?_
      unfold act
      by_cases hall : ∀ z, M x y z = 0
      · simp [hall]
      obtain ⟨z, hz⟩ := not_forall.mp hall
      rw [Fintype.sum_eq_single z]
      · exact Finset.single_le_sum (f := fun z => ‖v z * M x y z‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
      · intro z' hne
        dsimp only
        rw [show M x y z' = 0 from by_contra fun hm => hne (h.right hm hz), mul_zero]
    _ = ∑ z, ∑ y, ‖v z * M x y z‖ ^ 2 := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hall : ∀ y, M x y z = 0
      · simp [hall]
      obtain ⟨y, hy⟩ := not_forall.mp hall
      rw [Fintype.sum_eq_single y, norm_mul]
      · exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_right (norm_nonneg _) (h.norm_le ..)) _
      · intro y' hne
        simp [show M x y' z = 0 from by_contra fun hm => hne (h.mid hm hy)]

variable [Fintype D]

lemma op_le_left (h : Sparse M) :
    op (fun z (i : D × E) => M i.1 i.2 z) ≤ √(Fintype.card D) := by
  refine op_le (Real.sqrt_nonneg _) fun v => ?_
  rw [rss_prod]
  exact rss_le_const (rss_nonneg _) fun x =>
    (Real.norm_of_nonneg (rss_nonneg _)).trans_le (h.slice_le x v)

lemma op_le_right (h : Sparse M) :
    op (fun z (i : D × E) => M i.1 i.2 z) ≤ √(Fintype.card E) :=
  (op_restrict_out (fun z (i : E × D) => M i.2 i.1 z) (Equiv.prodComm D E).injective).trans
    h.flip.op_le_left

end Sparse
end sparse

section ports

variable {N : Scale} {e e' l : ℝ} {m : Mode}

variable {P A B I D E F : ℋ Type}
  [∀ [Cur], Fintype A] [∀ [Cur], Fintype B] [∀ [Cur], Fintype I]
  [∀ [Cur], Fintype D] [∀ [Cur], Fintype E] [∀ [Cur], Fintype F]

/-- A sparse tensor on (D,E,F) transforms F→(D,E) or (D,E)→F,
charging the lesser of the two frequencies on the pair side. -/
private lemma transform (P : ℋ Type) {M : ℋ (D → E → F → ℂ)} (h : Ev (Sparse M))
    {i j : ℝ}
    (hD : N.Bd (3*i) (Nat.cast (R := ℝ) (Fintype.card D)))
    (hE : N.Bd (3*j) (Nat.cast (R := ℝ) (Fintype.card E))) :
    White N (1.5 * min i j) (fun (_ : P) z (p : D × E) => M p.1 p.2 z) ∧
    White N (1.5 * min i j) (fun (_ : P) (p : D × E) z => M p.1 p.2 z) := by
  suffices wM : N.Bd (1.5 * min i j) (op (fun z (p : D × E) => M p.1 p.2 z)) from
    ⟨white_const P wM, white_const P (wM.congr (Ev.all (op_swap _).symm))⟩
  have hl := h.mono fun h => h.op_le_left
  have hr := h.mono fun h => h.op_le_right
  have hz : Ev (0 ≤ op (fun z (p : D × E) => M p.1 p.2 z)) := Ev.all (op_nonneg _)
  have : Ev (0 ≤ (Fintype.card D : ℝ)) := Ev.all (Nat.cast_nonneg _)
  have h0 : Ev (0 ≤ (Fintype.card E : ℝ)) := Ev.all (Nat.cast_nonneg _)
  dominance

namespace White

lemma inEq {u : ℋ (P → A → B → ℂ)} (h : White N e u) (r : ℋ (I ≃ A)) :
    White N e (fun p i => u p (r i)) :=
  h.restrict_in (f := fun i => r i) (Ev.all fun [_inst : Cur] => r.injective)

lemma outEq {u : ℋ (P → A → B → ℂ)} (h : White N e u) (r : ℋ (I ≃ B)) :
    White N e (fun p a i => u p a (r i)) :=
  h.restrict_out (f := fun i => r i) (Ev.all fun [_inst : Cur] => r.injective)

lemma pre {u : ℋ (P → A → I → ℂ)} {v : ℋ (P → I × D → B → ℂ)}
    (h : White N e u) (k : White N e' v) :
    White N (e+e') (fun p (a : A × D) b => ∑ i, u p a.1 i * v p (i, a.2) b) := by
  classical
  refine ((h.amp D).thenMat k).congr ?_
  apply Ev.all; intro
  funext p a b
  simp only [thenM, ite_mul, zero_mul, Fintype.sum_prod_type,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma post {u : ℋ (P → A → I × D → ℂ)} {v : ℋ (P → I → B → ℂ)}
    (h : White N e u) (k : White N e' v) :
    White N (e+e') (fun p a (b : B × D) => ∑ i, u p a (i, b.2) * v p i b.1) := by
  classical
  refine (h.thenMat (k.amp D)).congr ?_
  apply Ev.all; intro
  funext p a b
  simp only [thenM, mul_ite, mul_zero, Fintype.sum_prod_type,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma preR {u : ℋ (P → A → I → ℂ)} {v : ℋ (P → D × I → B → ℂ)}
    (h : White N e u) (k : White N e' v) :
    White N (e+e') (fun p (a : D × A) b => ∑ i, u p a.2 i * v p (a.1, i) b) :=
  (h.pre (k.inEq (Equiv.prodComm I D))).inEq (Equiv.prodComm D A)

lemma postR {u : ℋ (P → A → D × I → ℂ)} {v : ℋ (P → I → B → ℂ)}
    (h : White N e u) (k : White N e' v) :
    White N (e+e') (fun p a (b : D × B) => ∑ i, u p a (b.1, i) * v p i b.2) :=
  ((h.outEq (Equiv.prodComm I D)).post k).outEq (Equiv.prodComm D B)

lemma bridge {u : ℋ (P → A → B × I → ℂ)} {v : ℋ (P → I × D → E → ℂ)}
    (h : White N e u) (k : White N e' v) :
    White N (e+e') (fun p (a : A × D) (b : B × E) =>
      ∑ i, u p a.1 (b.1, i) * v p (i, a.2) b.2) := by
  classical
  refine (((h.amp D).outEq ((Equiv.prodAssoc B I D).symm)).postR k).congr ?_
  apply Ev.all; intro
  funext p a b
  simp only [Equiv.prodAssoc_symm_apply, ite_mul, zero_mul, Fintype.sum_prod_type,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end White

/-- Adding the frequency leg as output or input, per orientation. -/
inductive Port (N : Scale) (e : ℝ) (f : ℋ (P → A → B → D → ℂ)) : Mode → Prop
  | pos : White N e (fun p a (b : B × D) => f p a b.1 b.2) → Port N e f .pos
  | neg : White N e (fun p (a : A × D) b => f p a.1 b a.2) → Port N e f .neg

namespace Port

variable {f : ℋ (P → A → B → D → ℂ)}

lemma mono (h : Port N e f m) (he : e ≤ e') : Port N e' f m := by
  cases h with
  | pos h => exact pos (h.mono he)
  | neg h => exact neg (h.mono he)

/-- White vertex ledger. f has ports (I,B,D), g (A,I,E). Wire g to f along I;
the sparse tensor wires D,E to the exposed port F. In each orientation,
the comment gives the topological order as evolving boundary legs. -/
lemma vertex {n o : Mode} {i j k : ℝ} (hv : Vertex i j k m n o l)
    (hD : N.Bd (3*i) (Nat.cast (R := ℝ) (Fintype.card D)))
    (hE : N.Bd (3*j) (Nat.cast (R := ℝ) (Fintype.card E)))
    (hF : N.Bd (3*k) (Nat.cast (R := ℝ) (Fintype.card F)))
    {M : ℋ (D → E → F → ℂ)} (hM : Ev (Sparse M))
    {f : ℋ (P → I → B → D → ℂ)} {g : ℋ (P → A → I → E → ℂ)}
    (hf : Port N e f m) (hg : Port N e' g n) :
    Port N (e+e'+l)
      (fun p a b z => ∑ x, ∑ y, ∑ t, f p t b x * g p a t y * M x y z) o := by
  cases hv with
  | slice => cases hf
  | slab => cases hf
  | ppp =>
    rcases hf with hf|_
    rcases hg with hg|_
    -- A → I,E → (B,D),E → B,F
    have h := (transform P hM hD hE).2
    rw [add_comm e e']
    refine pos ((((hg.post hf).outEq (Equiv.prodAssoc B D E).symm).postR h).congr ?_)
    apply Ev.all; intro; funext p a b
    simp only [Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, Finset.sum_mul,
      mul_comm (g _ _ _ _)]
  | nnn =>
    rcases hf with _|hf
    rcases hg with _|hg
    -- A,F → (A,E),D → I,D → B
    have h := (transform P (hM.mono fun h => h.flip) hE hD).1
    rw [add_comm e e', add_comm (e'+e), min_comm i j]
    refine neg ((h.preR ((hg.pre hf).inEq (Equiv.prodAssoc A E D).symm)).congr ?_)
    apply Ev.all; intro; funext p a b
    simp only [Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  | npp =>
    rcases hf with _|hf
    rcases hg with hg|_
    -- A → I,E → (I,D),F → B,F
    have h := (transform P (hM.mono fun h => h.rot.rot.flip) hD hF).1
    rw [add_assoc, add_comm e]
    refine pos ((((hg.postR h).outEq (Equiv.prodAssoc I D F)).post hf).congr ?_)
    apply Ev.all; intro; funext p a b
    simp only [Fintype.sum_prod_type, Equiv.prodAssoc_apply, Finset.sum_mul]
    rw [← Finset.sum_comm_cycle]
    simp only [mul_comm _ (f _ _ _ _), ← mul_assoc]
  | npn =>
    rcases hf with _|hf
    rcases hg with hg|_
    -- A,F → I,(E,F) → I,D → B
    have h := (transform P (hM.mono fun h => h.rot) hE hF).2
    rw [add_assoc, add_comm e]
    refine neg (((hg.bridge h).thenMat hf).congr ?_)
    apply Ev.all; intro; funext p a b
    simp only [thenM, Fintype.sum_prod_type, Finset.sum_mul]
    rw [← Finset.sum_comm_cycle]
    simp only [mul_comm _ (f _ _ _ _), ← mul_assoc]

lemma act {M : ℋ (D → E → ℂ)} (hf : Port N e f m) (hM : N.Bd l (op M)) :
    Port N (e+l) (fun p a b x => ∑ y, f p a b y * M y x) m := by
  cases hf with
  | pos h => exact pos (h.postR (white_const _ hM))
  | neg h =>
    rw [add_comm]
    have hM' : N.Bd l (op (fun x y => M y x)) := hM.congr (Ev.all (op_swap _).symm)
    refine neg (((white_const _ hM').preR h).congr ?_)
    apply Ev.all; intro; funext p a b
    simp only [mul_comm]

lemma scale (hf : Port N e f m) (c : ℂ) : Port N e (fun p a b y => c * f p a b y) m := by
  rw [← zero_add e]
  cases hf with
  | pos h => exact pos (h.smul (N.const_bd _))
  | neg h => exact neg (h.smul (N.const_bd _))

end Port

lemma White.real {m : ℋ (P → A → B → ℂ)} (h : White N e m) :
    White N e (fun p a b => ((m p a b).re : ℂ)) := by
  rw [← zero_add e]
  refine ((h.add h.conj).smul (N.const_bd (2 : ℂ)⁻¹)).congr ?_
  apply Ev.all; intro; funext p a b
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.re_eq_add_conj]
  rw [div_eq_inv_mul]

namespace Port

variable {f : ℋ (P → A → B → D → ℂ)}

lemma real (h : Port N e f m) :
    Port N e (fun p a b y => ((f p a b y).re : ℂ)) m := by
  cases h with
  | pos h => exact pos h.real
  | neg h => exact neg h.real

lemma congr (h : Port N e f m) {g : ℋ (P → A → B → D → ℂ)} (he : Ev (f = g)) :
    Port N e g m := by
  cases h with
  | pos h => exact pos (h.congr (by evt [he]; rw [he]))
  | neg h => exact neg (h.congr (by evt [he]; rw [he]))

lemma mode (h : Port N e f m) : m = .pos ∨ m = .neg := by
  cases h <;> simp

lemma white_pos (h : Port N e f m) (hm : m = .pos) :
    White N e (fun p a (b : B × D) => f p a b.1 b.2) := by
  subst m; cases h; assumption

lemma white_neg (h : Port N e f m) (hm : m = .neg) :
    White N e (fun p (a : A × D) b => f p a.1 b a.2) := by
  subst m; cases h; assumption

end Port

open Torus

variable {d : ℕ} {f : ℋ (P → A → B → X d → ℂ)}

lemma ToneS.port (h : ToneS N m e f) (hm : m = .pos ∨ m = .neg)
    (hD : Few N D) {s : ℋ ((X d → ℂ) → D → ℂ)} (hs : Ev (Sample s)) :
    Port N e (fun p a b => s (f p a b)) m := by
  rcases hm with rfl|rfl
  · exact .pos (h.pos rfl hD s hs)
  · exact .neg (h.neg rfl hD s hs)

lemma ToneS.of_port (hm : m = .pos ∨ m = .neg)
    (hc : Ev (∀ p a b, CPer (f p a b)))
    (h : ∀ {D : ℋ Type} [∀ [Cur], Fintype D], Few N D →
      ∀ s : ℋ ((X d → ℂ) → D → ℂ), Ev (Sample s) →
      Port N e (fun p a b => s (f p a b)) m) :
    ToneS N m e f := by
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · intro he
    rcases hm with rfl|rfl <;> cases he
  · rintro (he|he)
    all_goals rcases hm with rfl|rfl <;> cases he
  · intro he D _ hD s hs
    exact (h hD s hs).white_pos he
  · intro he D _ hD s hs
    exact (h hD s hs).white_neg he

/-- Synthesis with ℝ part. This intermediate step lets us pass through a
real-linear sample even though we're multiplying with complex coefficients. -/
lemma Port.synth_re {m : Mode} {f : ℋ (P → A → B → D → ℂ)} (h : Port N e f m)
    {w : ℋ (D → X d → ℂ)} (hw : Ev (∀ i, CPer (w i)))
    (hb : Ev (∀ x : D → ℝ, rss x ≤ 1 → mass (fun y => ∑ i, x i • w i y) ≤ 1)) :
    ToneS N m e (fun p a b y => ∑ i, (f p a b i).re • w i y) := by
  refine ToneS.of_port h.mode ?_ ?_
  · exact hw.mono fun hw p a b => CPer.sum fun i _ => (hw i).smul _
  intro J _ _ s hs
  have hM : N.Bd 0 (op (fun i => s (w i))) := by
    refine smaller (N.const_bd (1+1 : ℝ)) (Ev.all (op_nonneg _)) ?_
    evt [hs, hw, hb]
    exact hs.matrix hw hb
  refine ((h.real.act hM).mono (add_zero _).le).congr ?_
  evt [hs, hw]
  funext p a b j
  let r (i : D) := (f p a b i).re
  change (∑ i, (r i : ℂ) * s (w i) j) = s (fun y => ∑ i, (r i • w i) y) j
  rw [hs.sum (u := fun i => r i • w i) (fun i _ => (hw i).smul _)]
  simp [hs.smul _ (hw _)]

lemma Port.synth {m : Mode} {f : ℋ (P → A → B → D → ℂ)} (h : Port N e f m)
    {w : ℋ (D → X d → ℂ)} (hw : Ev (∀ i, CPer (w i)))
    (hb : Ev (∀ x : D → ℝ, rss x ≤ 1 → mass (fun y => ∑ i, x i • w i y) ≤ 1)) :
    ToneS N m e (fun p a b y => ∑ i, w i y * f p a b i) := by
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I
  refine ((h.synth_re hw hb).add (((h.scale (-Complex.I)).synth_re hw hb).clm L)).congr ?_
  apply Ev.all; intro; funext p a b y
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [L, ContinuousLinearMap.mul_apply', neg_mul, Complex.neg_re, Complex.I_mul_re,
    neg_neg, Complex.real_smul]
  rw [← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im, mul_comm]

end ports

/-! ## Deterministic vertices -/

open Torus

section det

lemma rss_bilinear {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    (f : I → B → ℂ) (g : A → I → ℂ) :
    rss (fun z : A × B => ∑ i, f i z.2 * g z.1 i) ≤
      rss (fun y : I × B => f y.1 y.2) * rss (fun x : A × I => g x.1 x.2) := by
  simp only [rss_prod, mul_comm (f _ _)]
  change hs (thenM g f) ≤ hs f * hs g
  rw [mul_comm]
  exact (hs_thenM_left _ _).trans
    (mul_le_mul_of_nonneg_left (op_le_hs _) (hs_nonneg _))

variable {d : ℕ} {P A B I : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
  [∀ [Cur], Fintype I] {N : Scale} {e e' : ℝ}

lemma cp_mul {f g : X d → ℂ} (hf : CPer f) (hg : CPer g) :
    CPer (fun x => f x * g x) := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

lemma bd_rms_bilinear
    {f : ℋ (I → B → X d → ℂ)} {g : ℋ (A → I → X d → ℂ)}
    (cg : Ev (∀ a i, CPer (g a i)))
    (hf : ∀ x : ℋ (X d), N.Bd e (rss fun y : I × B => f y.1 y.2 x))
    (hg : N.Bd e' (rss fun z : A × I => mass (g z.1 z.2))) :
    let u : ℋ (A → B → X d → ℂ) := fun a b x => ∑ i, f i b x * g a i x
    Ev (∀ a b, CPer (u a b)) →
      N.Bd (e+e') (rss fun z : A × B => mass (u z.1 z.2)) := by
  intro u cu
  obtain ⟨c, hc, hp, hf⟩ := tighten_all (x := fun x => rss fun y : I × B => f y.1 y.2 x) hf
  refine smaller (hc.mul hg) (Ev.all (rss_nonneg _)) ?_
  evt [cg, cu, hp, hf]
  rw [rss_mass (fun z : A × B => (cu z.1 z.2).1),
    rss_mass (fun z : A × I => (cg z.1 z.2).1)]
  refine mass_le_mul (rss_continuous fun z : A × B => (cu z.1 z.2).1)
    (rss_continuous fun z : A × I => (cg z.1 z.2).1) hp.le fun x => ?_
  rw [Real.norm_of_nonneg (rss_nonneg _), Real.norm_of_nonneg (rss_nonneg _)]
  exact (rss_bilinear (fun i b => f i b x) (fun a i => g a i x)).trans
    (mul_le_mul_of_nonneg_right (hf x) (rss_nonneg _))

variable {u : ℋ (P → I → B → X 4 → ℂ)} {v : ℋ (P → A → I → X 4 → ℂ)}

lemma det_vertex {m : Mode} (hm : m = .sup ∨ m = .slice ∨ m = .slab)
    (hu : ToneT N .sup e u) (hv : ToneT N m e' v) :
    ToneT N m (e+e') (fun p a b x => ∑ i, u p i b x * v p a i x) := by
  obtain ⟨cu, hu⟩ := ToneT.sup_iff.mp hu
  have co : Ev (∀ p a b, CPer (fun x => ∑ i, u p i b x * v p a i x)) := by
    evt [cu, hv.cper] with cu cv
    exact fun p a b => CPer.sum (fun i _ => cp_mul (cu p i b) (cv p a i))
  rcases hm with rfl|rfl|rfl
  · refine ToneT.sup_iff.mpr ⟨co, fun p x => ?_⟩
    exact smaller ((hu p x).mul ((ToneT.sup_iff.mp hv).2 p x))
      (Ev.all (rss_nonneg _))
      (Ev.all (rss_bilinear (fun i b => u p i b x) (fun a i => v p a i x)))
  · refine ToneT.slice_iff.mpr ⟨co, fun p t => ?_⟩
    exact bd_rms_bilinear
      (f := fun i b y => u p i b (X.cons t y))
      (g := fun a i y => v p a i (X.cons t y))
      (hv.cper.mono fun h _ _ => (h ..).slice t)
      (fun y => hu p (X.cons t y)) ((ToneT.slice_iff.mp hv).2 p t)
      (co.mono fun h _ _ => (h ..).slice t)
  · refine ToneT.slab_iff.mpr ⟨co, fun p => ?_⟩
    exact bd_rms_bilinear (f := u p) (g := v p)
      (hv.cper.mono fun h => h p) (hu p) ((ToneT.slab_iff.mp hv).2 p) (co.mono fun h => h p)

end det

/-! ## Finite Fourier estimates on CPer -/

open MeasureTheory

namespace Space

variable {d : ℕ}

def analyze (s : Finset (Z d)) (f : X d → ℂ) (k : s) := fc f k

def synth (s : Finset (Z d)) (v : s → ℂ) (x : X d) :=
  ∑ k : s, wave (lat k.val) x * v k

def proj (s : Finset (Z d)) (f : X d → ℂ) := synth s (analyze s f)

variable {f : X d → ℂ}

lemma sample (s : Finset (Z d)) : Sample (analyze s) := by
  constructor
  · intro f g hf hg
    exact funext fun k => congrFun (fc_add (integrable_μ hf.1) (integrable_μ hg.1)) k
  · intro f c _
    exact funext fun k => congrFun (fc_smul c f) k
  · intro f hf
    refine Real.sqrt_le_sqrt ?_
    have h := plancherel (memLp_μ hf.1 _)
    exact (s.sum_attach _).trans_le
      ((h.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq)

lemma cp_wave (k : Z d) : CPer (wave (lat k)) :=
  ⟨continuous_wave_right _, per_wave _⟩

lemma cp_wave_mul (k : Z d) (c : ℂ) : CPer (fun x => wave (lat k) x * c) :=
  (cp_wave k).map (continuous_id.mul continuous_const)

lemma cp_synth (s : Finset (Z d)) (v : s → ℂ) : CPer (synth s v) :=
  CPer.sum fun _ _ => cp_wave_mul _ _

lemma cp_proj (s : Finset (Z d)) (f : X d → ℂ) : CPer (proj s f) :=
  cp_synth ..

lemma fc_wave_mul_const (k : Z d) (c : ℂ) (z : Z d) :
    fc (fun x => wave (lat k) x * c) z = if k = z then c else 0 := by
  simp only [mul_comm _ c, fc_const_mul, fc_wave]
  simp [Pi.single_apply, eq_comm]

lemma fc_synth (s : Finset (Z d)) (v : s → ℂ) (z : Z d) :
    fc (synth s v) z = if h : z ∈ s then v ⟨z, h⟩ else 0 := by
  unfold synth
  rw [fc_sum]
  · simp only [Finset.sum_apply, fc_wave_mul_const]
    split
    · rename_i h
      rw [Fintype.sum_eq_single (⟨z, h⟩ : ↥s), ite_eq_left rfl]
      exact fun k hk => ite_eq_right (fun e => hk (Subtype.ext e))
    · rename_i h
      refine Finset.sum_eq_zero fun k _ => ?_
      exact ite_eq_right (fun e : k.val = z => h (e ▸ k.property))
  · exact fun _ _ => integrable_μ (cp_wave_mul _ _).1

lemma mass_synth (s : Finset (Z d)) (v : s → ℂ) : mass (synth s v) = rss v := by
  have h := plancherel (memLp_μ (cp_synth s v).1 _)
  unfold mass rss
  rw [← h.tsum_eq, tsum_eq_sum (s := s), ← s.sum_attach]
  · simp only [fc_synth, SetLike.coe_mem, ↓reduceDIte, Subtype.coe_eta, Finset.univ_eq_attach]
  · exact fun z hz => by simp [fc_synth, hz]

lemma rss_wave (s : Finset (Z d)) (x : X d) :
    rss (fun k : s => wave (lat k.val) x) = √(s.card) := by
  simp only [rss, norm_wave, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_one]

lemma norm_synth_le (s : Finset (Z d)) (v : s → ℂ) (x : X d) :
    ‖synth s v x‖ ≤ √(s.card) * rss v := by
  rw [← rss_wave s x]
  exact norm_sum_mul_le _ v

lemma proj_eq (s : Finset (Z d)) (f : X d → ℂ) (x : X d) :
    proj s f x = ∑ k ∈ s, wave (lat k) x * fc f k :=
  s.sum_attach (fun k => wave (lat k) x * fc f k)

lemma norm_proj_le (s : Finset (Z d)) (hf : CPer f) (x : X d) :
    ‖proj s f x‖ ≤ √(s.card) * mass f :=
  (norm_synth_le _ _ _).trans
    (mul_le_mul_of_nonneg_left ((sample s).bound hf) (Real.sqrt_nonneg _))

lemma proj_sub (s : Finset (Z d)) {f g : X d → ℂ} (hf : CPer f) (hg : CPer g) :
    proj s (f-g) = proj s f - proj s g := by
  unfold proj
  rw [(sample s).sub hf hg]
  funext x
  simp only [synth, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Incidence tensor of the frequency vertex. -/
def join (s t r : Finset (Z d)) (x : s) (y : t) (z : r) : ℂ :=
  if x.val + y.val = z.val then 1 else 0

lemma sparse_join (s t r : Finset (Z d)) : Sparse (join s t r) := by
  have hz {x y z} (h : join s t r x y z ≠ 0) : x.val + y.val = z.val :=
    by_contra fun h' => h (ite_eq_right h')
  constructor
  · intro x y z
    unfold join
    split <;> simp
  · exact fun h h' => Subtype.ext (add_right_cancel ((hz h).trans (hz h').symm))
  · exact fun h h' => Subtype.ext (add_left_cancel ((hz h).trans (hz h').symm))
  · exact fun h h' => Subtype.ext ((hz h).symm.trans (hz h'))

lemma analyze_synth_mul (s t r : Finset (Z d)) {I : Type} [Fintype I]
    (u : I → s → ℂ) (v : I → t → ℂ) (z : r) :
    analyze r (fun w => ∑ i, synth s (u i) w * synth t (v i) w) z =
      ∑ x, ∑ y, ∑ i, u i x * v i y * join s t r x y z := by
  let c (x : s) (y : t) := ∑ i, u i x * v i y
  have he : (fun w => ∑ i, synth s (u i) w * synth t (v i) w) =
      fun w => ∑ x : s, ∑ y : t, wave (lat (x.val + y.val)) w * c x y := by
    funext w
    simp only [synth, c, Finset.sum_mul]
    simp only [lat_add, wave_add_left, Finset.mul_sum]
    rw [← Finset.sum_comm_cycle]
    simp only [mul_assoc, mul_left_comm (u _ _)]
  rw [he, analyze, fc_sum]
  · rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [fc_sum, Finset.sum_apply]
    · simp only [fc_wave_mul_const, c, join, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
        Finset.sum_const_zero]
    · exact fun _ _ => integrable_μ (cp_wave_mul _ _).1
  · exact fun _ _ => integrable_μ (CPer.sum fun _ _ => cp_wave_mul _ _).1

lemma mass_wave_le (s : Finset (Z d)) (x : s → ℝ) (hx : rss x ≤ 1) :
    mass (fun y => ∑ i, x i • wave (lat i.val) y) ≤ 1 := by
  have he : (fun y => ∑ i, x i • wave (lat i.val) y) = synth s (fun i => x i) := by
    funext y
    simp only [synth, Complex.real_smul, mul_comm]
  rw [he, mass_synth]
  simpa only [rss, Complex.norm_real] using hx

variable {P A B I : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
  [∀ [Cur], Fintype I]
  {N : Scale} {m n o : Mode} {e e' l i j k : ℝ}

lemma finite_vertex (hv : Vertex i j k m n o l)
    (hm : m = .pos ∨ m = .neg) (hn : n = .pos ∨ n = .neg)
    {s t r : ℋ (Finset (Z d))}
    (hs : N.Bd (3*i) (Nat.cast (R := ℝ) s.card))
    (ht : N.Bd (3*j) (Nat.cast (R := ℝ) t.card))
    (hr : N.Bd (3*k) (Nat.cast (R := ℝ) r.card))
    {u : ℋ (P → I → B → X d → ℂ)} {v : ℋ (P → A → I → X d → ℂ)}
    (hu : ToneS N m e u) (hv' : ToneS N n e' v) :
    ToneS N o (e+e'+l) (fun p a b =>
      proj r (fun x => ∑ i, proj s (u p i b) x * proj t (v p a i) x)) := by
  have hs' : N.Bd (3*i) (Nat.cast (R := ℝ) (Fintype.card ↥s)) := by simpa only [Fintype.card_coe]
  have ht' : N.Bd (3*j) (Nat.cast (R := ℝ) (Fintype.card ↥t)) := by simpa only [Fintype.card_coe]
  have hr' : N.Bd (3*k) (Nat.cast (R := ℝ) (Fintype.card ↥r)) := by simpa only [Fintype.card_coe]
  have h := Port.vertex hv hs' ht' hr' (Ev.all (sparse_join s t r))
    (hu.port hm hs'.modt (Ev.all (sample s)))
    (hv'.port hn ht'.modt (Ev.all (sample t)))
  have h' : Port N (e+e'+l) (fun p a b => analyze r
      (fun x => ∑ i, proj s (u p i b) x * proj t (v p a i) x)) o := by
    refine h.congr ?_
    apply Ev.all; intro; funext p a b z
    exact (analyze_synth_mul s t r (fun i => analyze s (u p i b))
      (fun i => analyze t (v p a i)) z).symm
  exact h'.synth (w := fun i => wave (lat i.val))
    (Ev.all fun _ => cp_wave _) (Ev.all (mass_wave_le r))

/-! ## Spatial multipliers on spacetime -/

lemma cp_tail_wave (k : Z 3) :
    CPer (fun x : X 4 => wave (lat k) (X.tail x)) := by
  refine ⟨(continuous_wave_right _).comp X.continuous_tail, ?_⟩
  intro x j
  exact per_wave k (X.tail x) (fun i => j i.succ)

lemma cp_slice_fc {f : X 4 → ℂ} (hf : CPer f) (k : Z 3) :
    CPer (fun x : X 4 => fc (fun y => f (X.cons (x 0) y)) k) := by
  constructor
  · apply continuous_param_fc
    exact hf.1.comp (by fun_prop)
  · intro x j
    refine congrFun (congrArg fc ?_) k
    funext y
    have : X.cons ((x + step j) 0) y =
        X.cons (x 0) y + step (Fin.cons (j 0) 0) := by
      funext i
      cases i using Fin.cases <;> simp [step_apply]
    rw [this, hf.2]

lemma toneMap_mul (hm : m ≠ .sup) (s : Finset (Z d)) (w : Z d → ℂ)
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ k ∈ s, ‖w k‖ ≤ c) :
    ToneMap m c (fun f => synth s (fun k => w k * analyze s f k)) := by
  refine ⟨hc, fun _ => cp_synth .., ?_, ?_, ?_, fun he => (hm he).elim⟩
  · intro f g hf hg
    rw [(sample s).add hf hg]
    funext x
    simp only [synth, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro f a hf
    rw [(sample s).smul _ hf]
    funext x
    simp only [synth, Pi.smul_apply, Complex.real_smul, Finset.smul_sum, mul_left_comm (a : ℂ)]
  · intro f _ hf
    rw [mass_synth]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sample s).bound hf) hc)
    exact rss_le_mul _ hc fun k => (norm_mul ..).trans_le
      (mul_le_mul_of_nonneg_right (hw k k.property) (norm_nonneg _))

lemma spatial_mul (hm : m ≠ .sup)
    {u : ℋ (P → A → B → X 4 → ℂ)} (hu : ToneT N m e u)
    (s : ℋ (Finset (Z 3))) {w : ℋ (Z 3 → ℂ)}
    (hw : ∀ k : ℋ (Z 3), Ev (k ∈ s) → N.Bd l (w k)) :
    ToneT N m (l+e) (fun p a b x =>
      ∑ k ∈ s, wave (lat k) (X.tail x) * w k *
        fc (fun y => u p a b (X.cons (x 0) y)) k) := by
  obtain ⟨c, hc, hp, h⟩ := tighten (N := N) (e := l) (p := fun c => ∀ k ∈ s, ‖w k‖ ≤ c)
    (fun _ hr => Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hk => hw k hk _ hr)
  refine hu.map (L := fun _ f => synth s (fun k => w k * analyze s f k)) ?_ hc ?_ ?_
  · evt [hp, h]
    exact fun _ => toneMap_mul hm s w hp.le h
  · evt [hu.cper] with hc
    exact fun p a b => CPer.sum (fun k _ => cp_mul
      (cp_mul (cp_tail_wave k) (CPer.const (w k))) (cp_slice_fc (hc p a b) k))
  · apply Ev.all
    intro _ p a b t y
    simp only [X.tail_cons, X.cons_zero, mul_assoc]
    rw [← s.sum_attach]
    rfl

def projT (s : Finset (Z 3)) (f : X 4 → ℂ) (x : X 4) :=
  proj s (fun y => f (X.cons (x 0) y)) (X.tail x)

lemma cp_projT {f : X 4 → ℂ} (hf : CPer f) (s : Finset (Z 3)) : CPer (projT s f) := by
  unfold projT
  simp_rw [proj_eq]
  exact CPer.sum fun k _ => cp_mul (cp_tail_wave k) (cp_slice_fc hf k)

lemma tone_projT (hm : m ≠ .sup)
    {u : ℋ (P → A → B → X 4 → ℂ)} (hu : ToneT N m e u)
    (s : ℋ (Finset (Z 3))) :
    ToneT N m e (fun p a b => projT s (u p a b)) := by
  have h := spatial_mul hm hu s (w := fun _ => 1) (fun _ _ => N.const_bd _)
  unfold projT
  simpa only [proj_eq, zero_add, mul_one] using h

end Space

namespace Space
open scoped Price

variable {N : Scale} {i j : ℝ}

/-- Frequency truncation at weight ≤ N^i. -/
def zone (N : Scale) (i : ℝ) : ℋ (Finset (Z 3)) := (finite_wt (N.val ^ i)).toFinset

lemma bd_zone (N : Scale) (i : ℝ) :
    N.Bd (3*i) (Nat.cast (R := ℝ) (zone N i).card) := by
  have h : N.Bd (3*i) ((3 * N.val ^ i) ^ 3) := by dominance
  refine smaller h (Ev.all (Nat.cast_nonneg _)) ?_
  apply Ev.all; intro
  exact card_wt (Real.rpow_nonneg N.pos.le _) _ fun k hk => by
    simpa [zone] using hk

lemma sqrt_zone (N : Scale) (i : ℝ) : N.Bd (1.5*i) (Real.sqrt (zone N i).card) := by
  have : Ev (0 ≤ ((zone N i).card : ℝ)) := Ev.all (Nat.cast_nonneg _)
  dominance [bd_zone N i]

lemma proj_err {f : ℋ (X 3 → ℂ)} (hf : N.BandT 0 i f) (hij : i < j)
    (x : ℋ (X 3)) : N.Negl (proj (zone N j) f x - f x) := by
  simp only [proj_eq]
  refine hf.partial_sum ?_ x
  intro k _ h
  simpa only [zone, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using bd_le h hij

lemma projT_err {f : ℋ (X 4 → ℂ)} (hf : N.BandT 0 i f) (hij : i < j)
    (x : ℋ (X 4)) : N.Negl (projT (zone N j) f x - f x) := by
  unfold projT
  simpa only [X.cons_tail] using proj_err (hf.slice (d := 3) (x 0)) hij (X.tail x)

variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
  [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
  {m n o : Mode} {e e' l k : ℝ}

variable {f : ℋ (P → A → B → X 4 → ℂ)}

lemma of_proj (hA : Few N A) (hB : Few N B)
    (hb : ∀ (p : ℋ P) (a : ℋ A) (b : ℋ B), N.BandT 0 i (f p a b))
    (hc : Ev (∀ p a b, CPer (f p a b))) (hij : i < j)
    (h : ToneT N m e (fun p a b => projT (zone N j) (f p a b))) :
    ToneT N m e f := by
  have herr : ToneT N m e (fun p a b => projT (zone N j) (f p a b) - f p a b) :=
    ToneT.negl hA hB (hc.mono fun hc _ _ _ => (cp_projT (hc ..) _).sub (hc ..))
      (fun p a b => projT_err (hb p a b) hij)
  simpa using h.sub herr

lemma bern (hA : Few N A) (hB : Few N B)
    (hb : ∀ (p : ℋ P) (a : ℋ A) (b : ℋ B), N.BandT 0 i (f p a b))
    (h : ToneT N .slice e f) :
    ToneT N .sup (e+1.5*i) f := by
  refine ToneT.close fun r hr => ?_
  let j := (r-e)/1.5
  refine of_proj hA hB hb h.cper (show i < j by unfold j; price) ?_
  obtain ⟨hc, h⟩ := ToneT.slice_iff.mp h
  rw [show r = 1.5*j+e by unfold j; price]
  refine ToneT.sup_iff.mpr ⟨hc.mono fun hc _ _ _ => cp_projT (hc ..) _, fun p x => ?_⟩
  refine smaller ((sqrt_zone N j).mul (h p (x 0))) (Ev.all (rss_nonneg _)) ?_
  evt [hc]
  refine rss_le_mul _ (Real.sqrt_nonneg _) fun z => ?_
  rw [Real.norm_of_nonneg (mass_nonneg _)]
  exact norm_proj_le _ ((hc p z.1 z.2).slice (x 0)) _

lemma whitePoint (hA : Few N A) (hB : Few N B)
    (hb : ∀ (p : ℋ P) (a : ℋ A) (b : ℋ B), N.BandT 0 i (f p a b))
    (h : ToneT N .pos e f) (x : ℋ (X 4)) :
    White N (e+1.5*i) (fun p a b => f p a b x) := by
  refine White.close fun r hr => ?_
  let j := (r-e)/1.5
  let s : ℋ (Finset (Z 3)) := zone N j
  have hs : Few N ↥s := by
    unfold Few
    simpa only [Fintype.card_coe] using (bd_zone N j).modt
  have hw := (h.slice (by decide) (x 0)).pos rfl hs _ (Ev.all (sample s))
  have hM : N.Bd (1.5*j) (op (fun (k : s) (_ : Unit) => wave (lat k.val) (X.tail x))) := by
    refine smaller (sqrt_zone N j) (Ev.all (op_nonneg _)) ?_
    apply Ev.all; intro
    rw [op_unique']
    exact (rss_wave s _).le
  have hw' : White N r (fun p a b => projT s (f p a b) x) := by
    rw [show r = e+1.5*j by unfold j; price]
    refine ((hw.postR (white_const _ hM)).outEq (Equiv.prodPUnit B).symm).congr ?_
    apply Ev.all; intro; funext p a b
    simp only [Equiv.prodPUnit_symm_apply, Fin.isValue, mul_comm, projT, proj, synth]
  have herr : White N r (fun p a b => f p a b x - projT s (f p a b) x) := by
    refine white_coarse hA hB fun d => ?_
    refine Ev.forall_dep.mpr fun p => Ev.forall_dep.mpr fun a => Ev.forall_dep.mpr fun b => ?_
    refine (projT_err (hb p a b) (show i < j by unfold j; price) x (d-1) d (by price)).mono ?_
    intro _ h; rw [norm_sub_rev]; exact h
  refine (herr.add hw').congr ?_
  apply Ev.all; intro; funext p a b
  exact sub_add_cancel ..

lemma bern_pos (hA : Few N A)
    {f : ℋ (P → A → Unit → X 4 → ℂ)}
    (hb : ∀ (p : ℋ P) (a : ℋ A), N.BandT 0 i (f p a ()))
    (h : ToneT N .pos e f) :
    ToneT N .sup (e+1.5*i) f := by
  refine ToneT.sup_iff.mpr ⟨h.cper, fun p x => ?_⟩
  obtain ⟨c, hc, hw⟩ := (whitePoint hA (Few.const _) (fun p a _ => hb p a) h x).get
  refine smaller hc (Ev.all (rss_nonneg _)) ?_
  evt [hw]
  refine le_trans ?_ (hw.op_le p)
  rw [op_unique']
  simp [rss, Fintype.sum_prod_type]

/-! ## Passing from finite Fourier to power-banded products -/

variable {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]

lemma proj_prod_err {i' j' : ℝ} (hi : i < i') (hj : j < j')
    {f g : ℋ (X 3 → ℂ)} (hf : N.BandT 0 i f) (hg : N.BandT 0 j g)
    (x : ℋ (X 3)) :
    N.Negl (proj (zone N i') f x * proj (zone N j') g x - f x * g x) := by
  have mf : N.Modt (f x) := hf.reg.modt [] x
  have mg : N.Modt (g x) := hg.reg.modt [] x
  have he : N.Negl ((proj (zone N i') f x - f x) * proj (zone N j') g x +
      f x * (proj (zone N j') g x - g x)) := by
    dominance only [mf, mg, proj_err hf hi x, proj_err hg hj x]
  exact he.congr (by apply Ev.all; intro; ring)

lemma vertex_slack (hv : Vertex i j k m n o l) {a : ℝ} (ha : 0 < a) :
    ∃ l', Vertex (i+a) (j+a) k m n o l' ∧ l' ≤ l + 1.5*a := by
  cases hv
  · exact ⟨_, .slice, by price⟩
  · exact ⟨_, .slab, by price⟩
  · exact ⟨_, .ppp, by price⟩
  · exact ⟨_, .nnn, by price⟩
  · exact ⟨_, .npp, by price⟩
  · exact ⟨_, .npn, by price⟩

lemma tm_proj (hm : m ≠ .sup) (r : Finset (Z 3)) :
    ToneMap m 1 (proj r) := by
  unfold proj
  simpa only [one_mul] using toneMap_mul hm r (fun _ => 1) (by norm_num : (0 : ℝ) ≤ 1) (by simp)

lemma vertexS (hv : Vertex i j k m n o l)
    (hm : m = .pos ∨ m = .neg) (hn : n = .pos ∨ n = .neg)
    (hA : Few N A) (hB : Few N B) (hI : Few N I)
    {r : ℋ (Finset (Z 3))} (hr : N.Bd (3*k) (Nat.cast (R := ℝ) r.card))
    {u : ℋ (P → I → B → X 3 → ℂ)} {v : ℋ (P → A → I → X 3 → ℂ)}
    (bu : ∀ (p : ℋ P) (c : ℋ I) (b : ℋ B), N.BandT 0 i (u p c b))
    (bv : ∀ (p : ℋ P) (a : ℋ A) (c : ℋ I), N.BandT 0 j (v p a c))
    (hu : ToneS N m e u) (hv' : ToneS N n e' v) :
    ToneS N o (e+e'+l) (fun p a b => proj r (fun x => ∑ c, u p c b x * v p a c x)) := by
  refine ToneS.close fun q hq => ?_
  let d := (q - (e+e'+l)) / 1.5
  have hd : 0 < d := by unfold d; price
  obtain ⟨l', hv₂, hl⟩ := vertex_slack hv hd
  have ho : o ≠ .sup := by cases hv <;> decide
  let f : ℋ (P → A → B → X 3 → ℂ) := fun p a b x => ∑ c, u p c b x * v p a c x
  let g : ℋ (P → A → B → X 3 → ℂ) := fun p a b x =>
    ∑ c, proj (zone N (i+d)) (u p c b) x * proj (zone N (j+d)) (v p a c) x
  have cf : Ev (∀ p a b, CPer (f p a b)) := by
    evt [hu.cper, hv'.cper] with cu cv
    exact fun _ _ _ => CPer.sum fun _ _ => cp_mul (cu ..) (cv ..)
  have cg : Ev (∀ p a b, CPer (g p a b)) :=
    Ev.all fun _ _ _ => CPer.sum fun _ _ => cp_mul (cp_proj ..) (cp_proj ..)
  have tg : ToneS N o q (fun p a b => proj r (g p a b)) := by
    refine (finite_vertex hv₂ hm hn (bd_zone N _) (bd_zone N _) hr hu hv').mono ?_
    unfold d at hl; price only [hl]
  have terr : ToneS N o q (fun p a b => g p a b - f p a b) := by
    refine ToneS.negl hA hB ?_ ?_
    · evt [cf, cg]
      exact fun _ _ _ => (cg ..).sub (cf ..)
    · intro p a b x
      simp only [f, g, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Scale.Negl.dhsum hI fun c _ => proj_prod_err (lt_add_of_pos_right _ hd)
        (lt_add_of_pos_right _ hd) (bu p c b) (bv p a c) x
  have te := terr.map (Ev.all (tm_proj ho r)) (N.const_bd _)
  rw [zero_add] at te
  refine (tg.sub te).congr ?_
  evt [cf, cg]
  funext p a b x
  rw [proj_sub _ (cg ..) (cf ..), Pi.sub_apply, sub_sub_cancel]

lemma vertexT (hv : Vertex i j k m n o l)
    (hA : Few N A) (hB : Few N B) (hI : Few N I)
    {u : ℋ (P → I → B → X 4 → ℂ)} {v : ℋ (P → A → I → X 4 → ℂ)}
    (bu : ∀ (p : ℋ P) (c : ℋ I) (b : ℋ B), N.BandT 0 i (u p c b))
    (bv : ∀ (p : ℋ P) (a : ℋ A) (c : ℋ I), N.BandT 0 j (v p a c))
    (hu : ToneT N m e u) (hv' : ToneT N n e' v)
    {r : ℋ (Finset (Z 3))} (hr : N.Bd (3*k) (Nat.cast (R := ℝ) r.card)) :
    ToneT N o (e+e'+l) (fun p a b => projT r (fun x => ∑ c, u p c b x * v p a c x)) := by
  by_cases hm : m = .pos ∨ m = .neg
  · have hn : n = .pos ∨ n = .neg := by cases hv <;> first | decide | simp at hm
    have ho : o ≠ .slab := by cases hv <;> first | decide | simp at hm
    refine ⟨?_, ?_, fun hs => (ho hs).elim⟩
    · evt [hu.cper, hv'.cper] with cu cv
      exact fun _ _ _ => cp_projT (CPer.sum fun _ _ => cp_mul (cu ..) (cv ..)) _
    · intro _ t
      simp only [projT, X.tail_cons, X.cons_zero]
      have tu := hu.slice (by rcases hm with rfl|rfl <;> decide) t
      have tv := hv'.slice (by rcases hn with rfl|rfl <;> decide) t
      exact vertexS hv hm hn hA hB hI hr
        (fun p c b => (bu p c b).slice (d := 3) t) (fun p a c => (bv p a c).slice (d := 3) t) tu tv
  · cases hv
    · rw [add_zero]
      exact tone_projT (by decide)
        (det_vertex (by decide) hu hv') _
    · rw [add_zero]
      exact tone_projT (by decide)
        (det_vertex (by decide) hu hv') _
    all_goals simp at hm

lemma projected {k : ℝ} (hk : max i j ≤ k) (hv : RawV i j m n o l) :
    (m = .sup ∧ n = .sup ∧ o = .sup ∧ l = 0) ∨ Vertex i j k m n o l := by
  cases hv with
  | sup => exact .inl ⟨rfl, rfl, rfl, rfl⟩
  | npp =>
    right
    simpa only [min_eq_left ((le_max_left i j).trans hk)] using
      Vertex.npp (p := i) (q := j) (r := k)
  | npn =>
    right
    simpa only [min_eq_left ((le_max_right i j).trans hk)] using
      Vertex.npn (p := i) (q := j) (r := k)
  | _ => right; constructor

lemma vertex_scalar (hv : RawV i j m n o l)
    (hA : Few N A) (hB : Few N B) (hI : Few N I)
    {u : ℋ (P → I → B → X 4 → ℂ)} {v : ℋ (P → A → I → X 4 → ℂ)}
    (bu : ∀ (p : ℋ P) (c : ℋ I) (b : ℋ B), N.BandT 0 i (u p c b))
    (bv : ∀ (p : ℋ P) (a : ℋ A) (c : ℋ I), N.BandT 0 j (v p a c))
    (hu : ToneT N m e u) (hv' : ToneT N n e' v) :
    ToneT N o (e+e'+l) (fun p a b x => ∑ c, u p c b x * v p a c x) := by
  have hk := lt_add_one (max i j)
  rcases projected hk.le hv with ⟨rfl, rfl, rfl, rfl⟩|vp
  · rw [add_zero]
    exact det_vertex (by decide) hu hv'
  refine of_proj hA hB ?_ ?_ hk (vertexT vp hA hB hI bu bv hu hv' (bd_zone N _))
  · intro p a b
    refine Scale.BandT.finsetSum' ?_ fun c _ => (bu p c b).mul (bv p a c)
    simpa only [Finset.card_univ, Few] using hI
  · evt [hu.cper, hv'.cper] with cu cv
    exact fun _ _ _ => CPer.sum fun _ _ => cp_mul (cu ..) (cv ..)

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma vertex (L : E →L[ℝ] F →L[ℝ] G) (hv : RawV i j m n o l)
    (hA : Few N A) (hB : Few N B) (hI : Few N I)
    {u : ℋ (P → I → B → X 4 → E)} {v : ℋ (P → A → I → X 4 → F)}
    (bu : ∀ (p : ℋ P) (c : ℋ I) (b : ℋ B), N.BandT 0 i (u p c b))
    (bv : ∀ (p : ℋ P) (a : ℋ A) (c : ℋ I), N.BandT 0 j (v p a c))
    (hu : ToneT N m e u) (hv' : ToneT N n e' v) :
    ToneT N o (e+e'+l) (fun p a b x => ∑ c, L (u p c b x) (v p a c x)) := by
  let w : ℋ (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ F) → P → A → B → X 4 → G) :=
    fun s p a b x => ∑ c, L (Auer.incl E s.1 (Auer.proj E s.1 (u p c b x)))
      (Auer.incl F s.2 (Auer.proj F s.2 (v p a c x)))
  refine (ToneT.sum (u := w) ?_).congr ?_
  · rintro ⟨s, t⟩
    let S := Complex.ofRealCLM.comp (Auer.proj E s)
    let T := Complex.ofRealCLM.comp (Auer.proj F t)
    have h := vertex_scalar hv hA hB hI
      (fun p c b => (bu p c b).clm S) (fun p a c => (bv p a c).clm T)
      (hu.clm S) (hv'.clm T)
    refine (h.clm (Complex.reCLM.smulRight (L (Auer.basis E s) (Auer.basis F t)))).congr ?_
    apply Ev.all; intro; funext p a b x
    rw [map_sum]
    simp [w, Auer.incl_apply, S, T, smul_smul, mul_comm]
  · apply Ev.all; intro; funext p a b x
    unfold w
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Fintype.sum_prod_type, ← map_sum, Auer.sum]
    rw [← sum_apply, ← map_sum, Auer.sum]

end Space

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat
