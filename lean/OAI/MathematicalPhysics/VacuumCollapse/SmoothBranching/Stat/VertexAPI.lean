module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensorDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Further rules for vertex costs (V.D1, Rf)

* The trilinear form interpretation of rotations.
* Composition (on any slot) with bounded operators on ℓ².
* Tests for the prices from information on matrix entries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow
open Ultra Micro

/-! ## Composing with operators -/

section
variable {X Y Z W D : Type} {x : Set X} {y : Set Y} {z : Set Z} {w : Set W}

theorem fire_outer (T : Vertex X Y Z) (u : Arr X) (v : Arr Y) :
    fire T u v = T (outer u v) := fire_def _ _ _

theorem fire_pre_fst (T : Vertex X Y Z) (P : Op W X) (u : Arr W) (v : Arr Y) :
    fire (T ∘ₗ onFst Y P) u v = fire T (P u) v := by
  rw [fire_outer, LinearMap.comp_apply, onFst_outer, fire_outer]

theorem fire_pre_snd (T : Vertex X Y Z) (P : Op W Y) (u : Arr X) (v : Arr W) :
    fire (T ∘ₗ onSnd X P) u v = fire T u (P v) := by
  rw [fire_outer, LinearMap.comp_apply, onSnd_outer, fire_outer]

theorem fire_pre_cross (T : Vertex X Y Z) (P : Op W X) (Q : Op D Y) (u : Arr W) (v : Arr D) :
    fire (T ∘ₗ crossOp P Q) u v = fire T (P u) (Q v) := by
  rw [fire_outer, LinearMap.comp_apply, crossOp_outer, fire_outer]

theorem fire_post (T : Vertex X Y Z) (P : Op Z W) (u : Arr X) (v : Arr Y) :
    fire (P ∘ₗ T) u v = P (fire T u v) := by rw [fire_def, fire_def]; rfl

theorem inSupp_pre_fst {T : Vertex X Y Z} {P : Op W X}
    (h : InSupp (x ×ˢ y) T) (g : InSupp w P) :
    InSupp (w ×ˢ y) (T ∘ₗ onFst Y P) :=
  .of_read fun _ _ e => h.read fun _ ha => by
    rw [onFst_apply, onFst_apply]
    exact congrFun (g.read fun _ hi => e ⟨hi, ha.2⟩) _

theorem inSupp_pre_snd {T : Vertex X Y Z} {P : Op W Y}
    (h : InSupp (x ×ˢ y) T) (g : InSupp w P) :
    InSupp (x ×ˢ w) (T ∘ₗ onSnd X P) :=
  .of_read fun _ _ e => h.read fun _ ha => by
    rw [onSnd_apply, onSnd_apply]
    exact congrFun (g.read fun _ hi => e ⟨ha.1, hi⟩) _

theorem box_pre_fst {T : Vertex X Y Z} {P : Op W X}
    (h : Box (x ×ˢ y) z T) (g : InSupp w P) :
    Box (w ×ˢ y) z (T ∘ₗ onFst Y P) :=
  ⟨inSupp_pre_fst h.inp g, h.out.comp _⟩

theorem box_pre_snd {T : Vertex X Y Z} {P : Op W Y}
    (h : Box (x ×ˢ y) z T) (g : InSupp w P) :
    Box (x ×ˢ w) z (T ∘ₗ onSnd X P) :=
  ⟨inSupp_pre_snd h.inp g, h.out.comp _⟩

theorem boxed_pre_fst {T : Vertex X Y Z} {P : Op W X}
    (h : Boxed T) (g : Boxed P) : Boxed (T ∘ₗ onFst Y P) := by
  obtain ⟨_, _, _, -, hy, hz, h⟩ := vertex_box h
  obtain ⟨_, _, hw, -, g⟩ := g
  exact (box_pre_fst h g.inp).boxed (hw.prod hy) hz

theorem boxed_pre_snd {T : Vertex X Y Z} {P : Op W Y}
    (h : Boxed T) (g : Boxed P) : Boxed (T ∘ₗ onSnd X P) := by
  obtain ⟨_, _, _, hx, -, hz, h⟩ := vertex_box h
  obtain ⟨_, _, hw, -, g⟩ := g
  exact (box_pre_snd h g.inp).boxed (hx.prod hw) hz

theorem boxed_pre_cross {T : Vertex X Y Z} {P : Op W X} {Q : Op D Y}
    (h : Boxed T) (g : Boxed P) (f : Boxed Q) :
    Boxed (T ∘ₗ crossOp P Q) := by
  rw [crossOp_eq]
  exact boxed_pre_snd (boxed_pre_fst h g) f

/-! ## Trilinear form -/

open scoped ComplexConjugate

/-- Bilinear pairing. -/
def testArr : Arr X →ₗ[ℂ] Arr X →ₗ[ℂ] ℂ where
  toFun u := pairForm (star u)
  map_add' u v := by rw [star_add, map_add]
  map_smul' c u := by rw [star_smul, map_smulₛₗ, Complex.star_def, starRingEnd_self_apply]; rfl

theorem testArr_eq (u v : Arr X) :
    testArr u v = pair (star u) v := rfl

attribute [irreducible] testArr

theorem testArr_hsum (u v : Arr X) :
    testArr u v = hsum (fun i => u i * v i) := by
  simp only [testArr_eq, pair_def, Pi.star_apply, Complex.star_def, starRingEnd_self_apply]

theorem testArr_comm (u v : Arr X) :
    testArr u v = testArr v u := by rw [testArr_hsum, testArr_hsum]; simp [mul_comm]

theorem testArr_unit_right (u : Arr X) (i : X) :
    testArr u (unit i) = u i := by simp [testArr_eq]

theorem testArr_unit_left (i : X) (v : Arr X) :
    testArr (unit i) v = v i := by rw [testArr_comm, testArr_unit_right]

theorem testArr_proj (u v : Arr X) (x : Set X) :
    testArr (projOp x u) v = testArr u (projOp x v) := by
  rw [testArr_hsum, testArr_hsum]
  refine congrArg _ (funext fun i => ?_)
  by_cases h : i ∈ x
  · rw [projOp_mem u h, projOp_mem v h]
  · rw [projOp_notMem u h, projOp_notMem v h, mul_zero, zero_mul]

theorem vertex_ext_test {T S : Vertex X Y Z} (h : Boxed T) (g : Boxed S)
    (e : ∀ u v r, testArr r (fire T u v) = testArr r (fire S u v)) :
    T = S :=
  vertex_ext h g fun u v => funext fun i => by
    simpa only [testArr_unit_left] using e u v (unit i)

theorem testArr_fire_proj {T : Vertex X Y Z} (h : Box (x ×ˢ y) z T)
    (u : Arr X) (v : Arr Y) (r : Arr Z) :
    testArr (projOp z r) (fire T (projOp x u) (projOp y v)) =
      testArr r (fire T u v) := by
  rw [fire_proj h.inp, testArr_proj, fire_outer, (h.out.write _).proj]

private theorem testArr_rotL_fin (T : Vertex X Y Z) {u : Arr X} {v : Arr Y} {r : Arr Z}
    (hu : FinSupp u) (hv : FinSupp v) (hr : FinSupp r) :
    testArr u (fire (rotL T) v r) = testArr r (fire T u v) := by
  rw [← hu.sum_unit]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [← hv.sum_unit]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← hr.sum_unit]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  rw [testArr_unit_left, testArr_unit_left, fire_unit, fire_unit]
  exact mat_rotL ..

theorem testArr_rotL {T : Vertex X Y Z} (h : Boxed T)
    (u : Arr X) (v : Arr Y) (r : Arr Z) :
    testArr u (fire (rotL T) v r) = testArr r (fire T u v) := by
  obtain ⟨_, _, _, hx, hy, hz, ht⟩ := vertex_box h
  rw [← testArr_fire_proj (box_rotL ht), ← testArr_fire_proj ht]
  apply testArr_rotL_fin <;> apply (supported_projOp _ _).finSupp <;> assumption

theorem testArr_rotR {T : Vertex X Y Z} (h : Boxed T)
    (v : Arr Y) (r : Arr Z) (u : Arr X) :
    testArr v (fire (rotR T) r u) = testArr r (fire T u v) := by
  rw [← rotL_rotL, testArr_rotL (boxed_rotL h), testArr_rotL h]

end

/-! ## Composing peak prices -/

variable {I J K L M : Type}
variable {b : Budget} {p q r A B C : Hy ℝ}

namespace PeakPrice
variable {T : Hy (FVertex I J K)}

theorem pre_fst (h : PeakPrice b T A)
    {P : Hy (FOp 3 L I)} (g : OBd b 1 1 P B) (e : PeakBd b P B) :
    PeakPrice b (T ∘ₗ onFst (Port J) P) (A * B) := by
  constructor
  · intro _ _ _ _ hu hv
    simpa only [fire_pre_fst, mul_assoc] using h.left (e hu) hv
  · intro _ _ _ _ hu hv
    simpa only [fire_pre_fst, mul_assoc] using h.right (g.ap hu) hv

theorem pre_snd (h : PeakPrice b T A)
    {P : Hy (FOp 3 L J)} (g : OBd b 1 1 P B) (e : PeakBd b P B) :
    PeakPrice b (T ∘ₗ onSnd (Port I) P) (A * B) := by
  constructor
  · intro _ _ _ _ hu hv
    simpa only [fire_pre_snd, mul_assoc, mul_left_comm] using h.left hu (g.ap hv)
  · intro _ _ _ _ hu hv
    simpa only [fire_pre_snd, mul_assoc, mul_left_comm] using h.right hu (e hv)

theorem pre_cross (h : PeakPrice b T A)
    {P : Hy (FOp 3 L I)} (g : OBd b 1 1 P B) (e : PeakBd b P B)
    {Q : Hy (FOp 3 M J)} (g' : OBd b 1 1 Q C) (e' : PeakBd b Q C) :
    PeakPrice b (T ∘ₗ crossOp P Q) (A * B * C) := by
  simp only [crossOp_eq]
  exact (h.pre_fst g e).pre_snd g' e'

theorem post (h : PeakPrice b T A)
    {P : Hy (FOp 3 K L)} (g : OBd b 1 1 P B) :
    PeakPrice b (P ∘ₗ T) (B * A) := by
  constructor
  · intro _ _ _ _ hu hv
    simpa only [fire_post, mul_assoc] using g.ap (h.left hu hv)
  · intro _ _ _ _ hu hv
    simpa only [fire_post, mul_assoc] using g.ap (h.right hu hv)

end PeakPrice

/-! ## Additional price estimates -/

/-- Further estimates for vertices. -/
class VertexAPI : Prop where
  pre_fst {X Y Z W : Hy Type} {b : Budget} {p q r A B : Hy ℝ}
      {T : Family (Vertex X Y Z)} {P : Family (Op W X)}
      (h : MaskPrice b p q r T A) (box : Ev (Boxed P)) (g : OBd b 1 1 P B) :
      MaskPrice b p q r (T ∘ₗ onFst Y P) (A * B)
  pre_snd {X Y Z W : Hy Type} {b : Budget} {p q r A B : Hy ℝ}
      {T : Family (Vertex X Y Z)} {P : Family (Op W Y)}
      (h : MaskPrice b p q r T A) (box : Ev (Boxed P)) (g : OBd b 1 1 P B) :
      MaskPrice b p q r (T ∘ₗ onSnd X P) (A * B)
  post {X Y Z W : Hy Type} {b : Budget} {p q r A B : Hy ℝ}
      {T : Family (Vertex X Y Z)} {P : Family (Op Z W)}
      (h : MaskPrice b p q r T A) (box : Ev (Boxed P)) (g : OBd b 1 1 P B) :
      MaskPrice b p q r (P ∘ₗ T) (B * A)
  ball {n : ℕ} {I : Type} [Finite I] {b : Budget} {u : Hy (FSeq n I)} {A : Hy ℝ}
      (h : Peak b u A) : OBall b 1 u A
  /-- Trilinear cost with three ℓ² tests. -/
  cost₂ {X Y Z : Hy Type} {b : Budget} {p q r A B C : Hy ℝ}
      {T : Family (Vertex X Y Z)} {u : Family (Arr X)} {v : Family (Arr Y)}
      (h : MaskPrice b p q r T A)
      (hu : OBall b 1 u B) (hv : OBall b 1 v C) :
      OBall b 1 (fire T u v) (A * bern (min (min p q) r) * B * C)
  /-- Forward operator bound from fixing the first index. -/
  fwd_of_fst {X Y Z : Hy Type} [Testable X] {b : Budget} {A B : Hy ℝ}
      {T : Family (Vertex X Y Z)} {s : Family (Finset X)}
      (h : Ev (InSupp ((s : Set X) ×ˢ Set.univ) T))
      (hs : (fun [UIdx] => (s.card : ℝ)) ≲[b] B ^ 2)
      (test : ∀ i : Family X, Ev (i ∈ s) → OBd b 1 1 (fire T (unit i)) A) :
      OBd b 1 1 T (A * B)
  /-- Forward operator bound from fixing the second index. -/
  fwd_of_snd {X Y Z : Hy Type} [Testable Y] {b : Budget} {A B : Hy ℝ}
      {T : Family (Vertex X Y Z)} {s : Family (Finset Y)}
      (h : Ev (InSupp (Set.univ ×ˢ (s : Set Y)) T))
      (hs : (fun [UIdx] => (s.card : ℝ)) ≲[b] B ^ 2)
      (test : ∀ i : Family Y, Ev (i ∈ s) → OBd b 1 1 ((fire T).flip (unit i)) A) :
      OBd b 1 1 T (A * B)
  /-- Price from an entry bound with fourth-power decay off the convolution plane. -/
  mask_of_mat {I J K : Type} [Finite I] [Finite J] [Finite K] {b : Budget}
      {p q r A : Hy ℝ} {T : Hy (FVertex I J K)}
      (hp : Ev (0 ≤ p)) (hq : Ev (0 ≤ q)) (hr : Ev (0 ≤ r))
      (box : Ev (Boxed T))
      (h : ∀ (i : Hy (Port I)) (j : Hy (Port J)) (k : Hy (Port K)),
        Ev (mat T k (i, j) ≠ 0) →
        brk (freq i.1) ≲[b] p ∧ brk (freq j.1) ≲[b] q ∧ brk (freq k.1) ≲[b] r ∧
        ‖mat T k (i, j)‖ ≲[b] A / brk (freq (k.1 - i.1 - j.1)) ^ 4) :
      MaskPrice b p q r T A
  /-- Test peak price with finite-support arrays only. -/
  of_test {I J K : Type} [Finite I] [Finite J] {b : Budget} {T : Hy (FVertex I J K)} {A : Hy ℝ}
      (box : Ev (Boxed T))
      (test : ∀ (u : Hy (FSeq 3 I)) (v : Hy (FSeq 3 J)) (w : Hy (FSeq 3 K)),
        Ev (FinSupp u) → Ev (FinSupp v) → Ev (FinSupp w) →
        ((Peak b u 1 ∧ OBall b 1 v 1) ∨ (OBall b 1 u 1 ∧ Peak b v 1)) →
        OBall b 1 w 1 →
        ‖testArr w (fire T u v)‖ ≲[b] A) :
      PeakPrice b T A

namespace Peak
export VertexAPI (ball)
end Peak

namespace PeakPrice
export VertexAPI (of_test)
end PeakPrice

namespace MaskPrice
export VertexAPI (pre_fst pre_snd post cost₂)
end MaskPrice

export VertexAPI (fwd_of_fst fwd_of_snd mask_of_mat)

theorem min_facts (p q : Hy ℝ) :
    Ev (min p q ≤ p ∧ min p q ≤ q ∧ (min p q = p ∨ min p q = q)) :=
  .of_forall ⟨min_le_left .., min_le_right .., min_choice ..⟩

theorem max_facts (p q : Hy ℝ) :
    Ev (p ≤ max p q ∧ q ≤ max p q ∧ (max p q = p ∨ max p q = q)) :=
  .of_forall ⟨le_max_left .., le_max_right .., max_choice ..⟩

theorem bern_min_bound {p' q' : Hy ℝ}
    (hp : Ev (0 ≤ p)) (hq : Ev (0 ≤ q)) (hp' : Ev (0 ≤ p')) (hq' : Ev (0 ≤ q'))
    (h : p ≲[b] p') (g : q ≲[b] q') :
    bern (min p q) ≲[b] bern (min p' q') := by
  unfold bern
  ugrow [hp, hq, hp', hq', h, g, min_facts p q, min_facts p' q']

section
variable [VertexAPI]

namespace MaskPrice
open scoped FilterAll

theorem pre_cross {X Y Z W D : Hy Type} {T : Family (Vertex X Y Z)}
    (h : MaskPrice b p q r T A)
    {P : Family (Op W X)} (box : Ev (Boxed P)) (g : OBd b 1 1 P B)
    {Q : Family (Op D Y)} (box' : Ev (Boxed Q)) (g' : OBd b 1 1 Q C) :
    MaskPrice b p q r (T ∘ₗ crossOp P Q) (A * B * C) := by
  simp only [crossOp_eq]
  exact (h.pre_fst box g).pre_snd box' g'

variable [Finite I] [Finite J] {T : Hy (FVertex I J K)}

/-- Pay for peak price just by Sobolev. -/
theorem crude (h : MaskPrice b p q r T A) :
    PeakPrice b T (A * bern (min (min p q) r)) :=
  ⟨fun _ _ _ _ hu hv => h.cost₂ hu.ball hv, fun _ _ _ _ hu hv => h.cost₂ hu hv.ball⟩

theorem lowFee [Freq] (h : MaskPrice b p q r T A) (hb : b ≤ subpow)
    (hp : Ev (0 ≤ p)) (hq : Ev (0 ≤ q)) (hr : Ev (0 ≤ r))
    (low : min (min p q) r ≲ₛ 1) :
    Fee b p q r T A := by
  have he : Ev (0 ≤ min (min p q) r) :=
    filter_all _i => le_min (le_min ¡hp ¡hq) ¡hr
  refine ⟨h, (h.mono hb).crude.trans ?_⟩
  unfold bern
  ugrow [he, low]

end MaskPrice

namespace Fee
variable [Freq] {T : Hy (FVertex I J K)}

theorem pre_fst (h : Fee b p q r T A) (hb : b ≤ subpow)
    {P : Hy (FOp 3 L I)} (box : Ev (Boxed P))
    (g : OBd b 1 1 P B) (e : PeakBd subpow P B) :
    Fee b p q r (T ∘ₗ onFst (Port J) P) (A * B) :=
  ⟨h.mask.pre_fst box g, h.peak.pre_fst (g.mono hb) e⟩

theorem pre_snd (h : Fee b p q r T A) (hb : b ≤ subpow)
    {P : Hy (FOp 3 L J)} (box : Ev (Boxed P))
    (g : OBd b 1 1 P B) (e : PeakBd subpow P B) :
    Fee b p q r (T ∘ₗ onSnd (Port I) P) (A * B) :=
  ⟨h.mask.pre_snd box g, h.peak.pre_snd (g.mono hb) e⟩

theorem pre_cross (h : Fee b p q r T A) (hb : b ≤ subpow)
    {P : Hy (FOp 3 L I)} (box : Ev (Boxed P)) (g : OBd b 1 1 P B) (e : PeakBd subpow P B)
    {Q : Hy (FOp 3 M J)} (box' : Ev (Boxed Q)) (g' : OBd b 1 1 Q C) (e' : PeakBd subpow Q C) :
    Fee b p q r (T ∘ₗ crossOp P Q) (A * B * C) :=
  ⟨h.mask.pre_cross box g box' g', h.peak.pre_cross (g.mono hb) e (g'.mono hb) e'⟩

theorem post (h : Fee b p q r T A) (hb : b ≤ subpow)
    {P : Hy (FOp 3 K L)} (box : Ev (Boxed P)) (g : OBd b 1 1 P B) :
    Fee b p q r (P ∘ₗ T) (B * A) :=
  ⟨h.mask.post box g, h.peak.post (g.mono hb)⟩

end Fee
end

theorem MaskPrice.widen {X Y Z : Hy Type} {T : Family (Vertex X Y Z)} {p' q' r' : Hy ℝ}
    (h : MaskPrice b p q r T A)
    (hp : Ev (0 ≤ p)) (hq : Ev (0 ≤ q)) (hr : Ev (0 ≤ r))
    (hp' : Ev (0 ≤ p')) (hq' : Ev (0 ≤ q')) (hr' : Ev (0 ≤ r'))
    (i : p ≲[b] p') (j : q ≲[b] q') (k : r ≲[b] r') :
    MaskPrice b p' q' r' T A :=
  ⟨h.boxed, h.fwd.trans (.mul (.refl _) (bern_min_bound hp hq hp' hq' i j)),
   h.left.trans (.mul (.refl _) (bern_min_bound hq hr hq' hr' j k)),
   h.right.trans (.mul (.refl _) (bern_min_bound hr hp hr' hp' k i))⟩

theorem Fee.widen [Freq] {T : Hy (FVertex I J K)} {p' q' r' : Hy ℝ}
    (h : Fee b p q r T A)
    (hp : Ev (0 ≤ p)) (hq : Ev (0 ≤ q)) (hr : Ev (0 ≤ r))
    (hp' : Ev (0 ≤ p')) (hq' : Ev (0 ≤ q')) (hr' : Ev (0 ≤ r'))
    (i : p ≲[b] p') (j : q ≲[b] q') (k : r ≲[b] r') :
    Fee b p' q' r' T A :=
  ⟨h.mask.widen hp hq hr hp' hq' hr' i j k, h.peak⟩

/-! ## Discarding negligible vertices -/

section
variable [Freq]

private theorem cost_tiny {X Y : Type} {T : Hy (Op X Y)} {D : Hy ℝ}
    (h : OBd poly 1 1 T D) (hd : Tiny D) (ha : Tame A) :
    OBd b 1 1 T A :=
  let ⟨R, he, hr⟩ := h
  ⟨R, he, b.of_bound (((hd.of_bound hr).rel ha).strict.bound)⟩

private theorem product_tame (hp : Scale p) (hq : Scale q) (ha : Tame A) :
    Tame (A * bern (min p q)) := by
  unfold bern
  fgrow [hp.pos, hq.pos, hp.tame, hq.tame, ha, min_facts p q]

variable {T : Hy (FVertex I J K)}

private theorem cheap {D : Hy ℝ} (h : MaskPrice poly 1 1 1 T D) (hd : Tiny D)
    (hp : Scale p) (hq : Scale q) (hr : Scale r) (ha : Tame A) :
    MaskPrice b p q r T A := by
  have ht : Tiny (D * bern (min 1 1)) := by simpa [bern] using hd
  exact ⟨h.boxed, cost_tiny h.fwd ht (product_tame hp hq ha),
    cost_tiny h.left ht (product_tame hq hr ha), cost_tiny h.right ht (product_tame hr hp ha)⟩

private theorem brk_merge {i j : Hy (Λ 3)}
    (hi : brk (freq i) ≲[poly] 1) (hj : brk (freq j) ≲[poly] 1) :
    brk (freq (i - j)) ≲[poly] 1 := by
  simp only [freq_sub]
  exact (Budget.Bound.of_le (.of_forall (brk_nonneg _)) (.of_forall (brk_sub_le ..))).trans
    (hi.add hj)

variable [VertexAPI] [Finite I] [Finite J] [Finite K]

theorem fee_of_tiny (hp : Scale p) (hq : Scale q) (hr : Scale r) (ha : Tame A)
    (box : Ev (Boxed T))
    (supp : ∀ (i : Hy (Port I)) (j : Hy (Port J)) (k : Hy (Port K)), Ev (mat T k (i, j) ≠ 0) →
      brk (freq i.1) ≲[poly] 1 ∧ brk (freq j.1) ≲[poly] 1 ∧ brk (freq k.1) ≲[poly] 1)
    (h : ∀ (i : Hy (Port I)) (j : Hy (Port J)) (k : Hy (Port K)), Tiny ‖mat T k (i, j)‖) :
    Fee b p q r T A := by
  obtain ⟨D, hd, -, hh⟩ := Testable.uniform (R := poly.Little)
    (ι := Port K × Port I × Port J) (fun z => ‖mat T z.1 z.2‖) (fun _ => 1)
    (fun z => .inr (h z.2.1 z.2.2 z.1))
  have m : MaskPrice poly 1 1 1 T D := by
    have e : Ev ((0 : ℝ) ≤ 1) := .of_forall zero_le_one
    apply mask_of_mat e e e box
    intro i j k he
    obtain ⟨hi, hj, hk⟩ := supp i j k he
    refine ⟨hi, hj, hk, ?_⟩
    have hD : ‖mat T k (i, j)‖ ≲[poly] D :=
      .of_le (.of_forall (norm_nonneg _)) (hh.mono fun g => by simpa using g (k, i, j))
    have pos : Ev (0 < brk (freq (k.1 - i.1 - j.1))) := .of_forall (brk_pos _)
    fgrow [brk_merge (brk_merge hk hi) hj, hD, pos]
  have ht : Tiny D := by fgrow [hd]
  have f := cheap (b := subpow) m ht Scale.one Scale.one Scale.one ha
  exact ⟨cheap m ht hp hq hr ha, by simpa [bern] using f.crude⟩

end

/-! ## Swapping inputs -/

section
variable {X Y Z W : Type}

/-- Swap the two inputs. -/
def swapV : Vertex X Y Z →ₗ[ℂ] Vertex Y X Z where
  toFun T := T ∘ₗ reindexOp Prod.swap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem swapV_def (T : Vertex X Y Z) :
    swapV T = T ∘ₗ reindexOp Prod.swap := rfl

attribute [irreducible] swapV

theorem swapV_swapV (T : Vertex X Y Z) : swapV (swapV T) = T := by
  rw [swapV_def, swapV_def]
  rfl

theorem swapV_pre_fst (T : Vertex X Y Z) (P : Op W X) :
    swapV (T ∘ₗ onFst Y P) = swapV T ∘ₗ onSnd Y P := by
  rw [swapV_def, swapV_def]
  rfl

theorem swapV_pre_snd (T : Vertex X Y Z) (P : Op W Y) :
    swapV (T ∘ₗ onSnd X P) = swapV T ∘ₗ onFst X P := by
  rw [swapV_def, swapV_def]
  rfl

theorem swapV_post (T : Vertex X Y Z) (P : Op Z W) :
    swapV (P ∘ₗ T) = P ∘ₗ swapV T := by
  rw [swapV_def, swapV_def]
  rfl

theorem fire_swapV (T : Vertex X Y Z) (u : Arr Y) (v : Arr X) :
    fire (swapV T) u v = fire T v u := by
  rw [fire_def, fire_def, swapV_def]
  exact congrArg T (funext fun _ => mul_comm ..)

theorem mat_swapV (T : Vertex X Y Z) (k : Z) (w : Y × X) :
    mat (swapV T) k w = mat T k w.swap := by
  rcases w with ⟨j, i⟩
  unfold mat
  rw [← fire_unit, fire_swapV, fire_unit]
  rfl

theorem box_swapV {T : Vertex X Y Z} {x : Set X} {y : Set Y} {z : Set Z}
    (h : Box (x ×ˢ y) z T) : Box (y ×ˢ x) z (swapV T) := by
  rw [swapV_def]
  exact ⟨.of_read fun _ _ e => h.inp.read fun _ hw => e ⟨hw.2, hw.1⟩, h.out.comp _⟩

theorem boxed_swapV {T : Vertex X Y Z} (h : Boxed T) : Boxed (swapV T) := by
  obtain ⟨_, _, _, hx, hy, hz, g⟩ := vertex_box h
  exact (box_swapV g).boxed (hy.prod hx) hz

theorem rotL_swapV {T : Vertex X Y Z} (h : Boxed T) :
    rotL (swapV T) = swapV (rotR T) :=
  (boxed_rotL (boxed_swapV h)).ext (boxed_swapV (boxed_rotR h)) fun _ _ => by
    rw [mat_rotL, mat_swapV, mat_swapV, mat_rotR]
    rfl

theorem rotR_swapV {T : Vertex X Y Z} (h : Boxed T) :
    rotR (swapV T) = swapV (rotL T) := by
  rw [← rotL_rotL, rotL_swapV h, rotL_swapV (boxed_rotR h), rotR_rotR h]

end

theorem obd_swapV {X Y Z : Hy Type} {T : Family (Vertex X Y Z)} (h : OBd b 1 1 T A) :
    OBd b 1 1 (swapV T) A := by
  have g : OBd b 1 1 (reindexOp (Prod.swap (α := X) (β := Y))) 1 :=
    .of_ball (.of_forall (bd_reindex 1 (Equiv.prodComm X Y).injective))
  simpa only [swapV_def, mul_one] using h.comp g

theorem MaskPrice.swap {X Y Z : Hy Type} {T : Family (Vertex X Y Z)}
    (h : MaskPrice b p q r T A) : MaskPrice b q p r (swapV T) A := by
  constructor
  · exact h.boxed.mono fun g => boxed_swapV g
  · simpa only [min_comm] using obd_swapV h.fwd
  · simpa only [min_comm] using (obd_swapV h.right).congr
      (h.boxed.mono fun g => (rotL_swapV g).symm)
  · simpa only [min_comm] using (obd_swapV h.left).congr
      (h.boxed.mono fun g => (rotR_swapV g).symm)

theorem PeakPrice.swap {T : Hy (FVertex I J K)} (h : PeakPrice b T A) :
    PeakPrice b (swapV T) A := by
  constructor
  · intro _ _ _ _ hu hv
    simpa only [fire_swapV, mul_right_comm] using h.right hv hu
  · intro _ _ _ _ hu hv
    simpa only [fire_swapV, mul_right_comm] using h.left hv hu

theorem Fee.swap [Freq] {T : Hy (FVertex I J K)} (h : Fee b p q r T A) :
    Fee b q p r (swapV T) A :=
  ⟨h.mask.swap, h.peak.swap⟩

theorem dop_swapV {X Y Z : Type} (T : ℝ → Vertex X Y Z) (t : ℝ) :
    dop (fun s => swapV (T s)) t = swapV (dop T t) := by
  simp only [swapV_def]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
