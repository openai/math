module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Action.Cocycle
import OAI.ArithmeticGeometry.Langlands.PeriodRR.Action.Reduction
import OAI.ArithmeticGeometry.Langlands.PeriodRR.RiemannRoch

/-!
# Monodromy for cocycles: simple case and main theorem

In the simple case we study sections in degree zero. This gets
us both a constants model (use a shifted lattice), and potential
triviality (tensor with a standard frame, reduce to Sen).
This completes the induction.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open Matrix Filter
open scoped Kronecker

variable {K G : Type} [Field K] {P : Pair K}

namespace Action

variable {D : Action P G} {g : G}

variable {i : Type} [Fintype i]

/-- Span of sections. -/
def span (P : Pair K) (T : Matrix i i K) :=
  Submodule.span K (P.sections T)

variable {T : Matrix i i K}

section Span

theorem span_stable (σ : K →+* K) (ha : ∀ ⦃x⦄, x ∈ P.A → σ x ∈ P.A)
    (hi : ∀ ⦃x⦄, x ∈ P.O → σ x ∈ P.O)
    {C B : Matrix i i K} (hc : Lives P.A C) (hb : Lives P.O B)
    (he : T * C = B * T.map σ) {x : i → K} (hx : x ∈ span P T) :
    C *ᵥ (σ ∘ x) ∈ span P T := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    refine Submodule.subset_span ⟨hc.mulVec (fun j => ha (hx.1 j)), ?_⟩
    have h : T.map σ *ᵥ (σ ∘ x) = σ ∘ (T *ᵥ x) := by
      funext
      rw [Function.comp_apply, RingHom.map_mulVec]
    rw [mulVec_mulVec, he, ← mulVec_mulVec, h]
    exact hb.mulVec (fun j => hi (hx.2 j))
  | zero =>
    rw [show σ ∘ (0 : i → K) = 0 from funext fun _ => map_zero σ, mulVec_zero]
    exact (span P T).zero_mem
  | add x y _ _ hx hy =>
    rw [show σ ∘ (x+y) = σ ∘ x + σ ∘ y from funext fun _ => map_add σ _ _, mulVec_add]
    exact (span P T).add_mem hx hy
  | smul a x _ hx =>
    rw [show σ ∘ (a • x) = σ a • (σ ∘ x) from funext fun _ => map_mul σ _ _, mulVec_smul]
    exact (span P T).smul_mem _ hx

theorem span_action {c d : G → Matrix i i K}
    (hc : ∀ g, Lives P.A (c g)) (hd : ∀ g, Lives P.O (d g))
    (he : ∀ g, D.Arrow g c d T) (g x) (hx : x ∈ span P T) :
    c g *ᵥ (D.σ g ∘ x) ∈ span P T :=
  span_stable _ (D.map_aff g) (D.map_int g) (hc g) (hd g) (he g) hx

theorem span_end {C B : Matrix i i K} (hc : Lives P.A C) (hb : Lives P.O B)
    (he : T * C = B * T) {x} (hx : x ∈ span P T) :
    C *ᵥ x ∈ span P T :=
  span_stable (RingHom.id K) (fun _ h => h) (fun _ h => h) hc hb he hx

end Span

section DegreeZero

variable [DecidableEq i] {c d : G → Matrix i i K}

/-- In degree zero, if sections span, there is an integral trivialization of
the lattice by an affine basis. -/
theorem sections_basis (ht : P.Order T.det 0) (hs : span P T = ⊤) :
    ∃ H, GoodMat P.A H ∧ GoodMat P.O (T * H) := by
  obtain ⟨H,u,h⟩ := unit_of_span hs
  have ha : Lives P.A H := fun i j => (h j).1 i
  have hi : Lives P.O (T * H) := fun i j => (h j).2 i
  have hu := ht.inv.int (by omega)
  have hm := P.O.mul_mem hu hi.det
  rw [det_mul, inv_mul_cancel_left₀ ht.ne] at hm
  obtain ⟨h1,h2⟩ := P.constants ha.det hm
  refine ⟨H, .of_det u ha h1, .of_det ((UnitMat.of_ne ht.ne).mul u) hi ?_⟩
  rw [det_mul, mul_inv]
  exact P.O.mul_mem hu h2

/-- Change basis by sections; recover constants cocycle and integral lattice. -/
theorem model_of_span (hc : ∀ g, Lives P.A (c g))
    (ht : P.Order T.det 0) (hs : span P T = ⊤)
    (hd : ∀ g, Lives P.O (d g)) (he : ∀ g, D.Arrow g c d T) :
    ∃ (b : G → Matrix i i K) (S : Matrix i i K), D.Iso P.A c b ∧
      (∀ g, Lives (P.A ⊓ P.O) (b g)) ∧ GoodMat P.O S ∧ ∀ g, D.Arrow g b d S := by
  obtain ⟨H,ha,hi⟩ := sections_basis ht hs
  let b := D.change c H H⁻¹
  have hb (g) : D.Arrow g b c H := change_arrow ha.unit.mul_inv
  have hi' := (Iso.good ha hb).symm
  have hs (g) := (he g).comp (hb g)
  refine ⟨b, _, hi', fun g => (hi'.affine hc g).inf ?_, hi, hs⟩
  rw [← hi.unit.inv_mul_left (b g), (hs g).eq]
  exact hi.lives_inv.mul ((hd g).mul (hi.lives.map (D.map_int g)))

theorem potential_of_span (L : D.Laws) (hc : ∀ g, Lives P.A (c g))
    (ht : P.Order T.det 0) (hs : span P T = ⊤)
    (he : ∀ g, D.Arrow g c 1 T) :
    D.Potential c := by
  obtain ⟨_,_,hi,hb,hu,h⟩ := model_of_span hc ht hs (fun _ => .one) he
  exact (L.sen hb hu h).transport (hi.symm.mono D.le)

variable [Nonempty i]

theorem section_exists (E : Extension P) (ht : P.Order T.det 0) :
    ∃ x ∈ span P T, (∀ j, x j ∈ P.A) ∧ x ≠ 0 := by
  obtain ⟨x,hx,hn⟩ := E.riemann_roch (.of_ne ht.ne) (ht.int le_rfl)
  exact ⟨x, Submodule.subset_span hx, hx.1, hn⟩

theorem model_simple_aux (E : Extension P) (hs : D.Simple c)
    (hc : ∀ g, Lives P.A (c g)) (ht : P.Order T.det 0)
    (hd : ∀ g, Lives P.O (d g)) (he : ∀ g, D.Arrow g c d T) :
    D.Model c := by
  have h := hs _ (span_action hc hd he) (section_exists E ht)
  obtain ⟨_,_,hi,hb, -, -⟩ := model_of_span hc ht h hd he
  exact model_of hi hb

theorem model_simple (E : Extension P) (hs : D.Simple c)
    (hc : ∀ g, Lives P.A (c g)) (hf : D.Framed c) :
    D.Model c := by
  obtain ⟨T,hu,h⟩ := hf
  obtain ⟨n,ht⟩ := P.exists_order hu.ne
  let a := Classical.arbitrary i
  let k (j : i) := if j = a then -n else 0
  let u j := P.t ^ k j
  have hd : P.Order (diagonal u).det (-n) := by
    have eq (j) : u j = if j = a then P.t ^ (-n) else 1 := by
      unfold u k; split <;> simp
    rw [det_diagonal]
    simpa only [eq, Finset.prod_ite_eq', Finset.mem_univ, ite_true] using Pair.Order.t_pow P (-n)
  let d g := diagonal fun j => u j / D.σ g (u j)
  have h' (g) : D.Arrow g 1 d (diagonal u) := by
    rw [Arrow, diagonal_map (map_zero _), Pi.one_apply, mul_one]
    unfold d
    rw [diagonal_mul_diagonal]
    congr 1
    funext j
    have un : u j ≠ 0 := zpow_ne_zero _ P.t_ne
    rw [div_mul_cancel₀ _ ((map_ne_zero _).mpr un)]
  refine model_simple_aux E hs hc ?_ ?_ (fun g => (h' g).comp (h g))
  · rw [det_mul]
    simpa only [neg_add_cancel] using hd.mul ht
  · intro g x y
    unfold d
    rw [diagonal_apply]
    split
    · exact D.map_t g _
    · exact P.O.zero_mem

end DegreeZero

section Right

variable {j : Type} [Fintype j] [DecidableEq i] [DecidableEq j]

/-- Endomorphisms on the right factor preserving a subspace. -/
def right (W : Submodule K (i × j → K)) : Subalgebra K (Matrix j j K) where
  carrier := {B | ∀ x ∈ W, ((1 : Matrix i i K) ⊗ₖ B) *ᵥ x ∈ W}
  add_mem' ha hb x hx := by
    rw [kronecker_add, add_mulVec]
    exact W.add_mem (ha x hx) (hb x hx)
  mul_mem' ha hb x hx := by
    have := ha _ (hb x hx)
    rwa [mulVec_mulVec, tensor_mul, mul_one] at this
  algebraMap_mem' r x hx := by
    rw [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one, smul_mulVec, one_mulVec]
    exact W.smul_mem _ hx

def slice (t : j) : (i × j → K) →ₗ[K] (i → K) where
  toFun x r := x (r,t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem of_slice {W : Submodule K (i × j → K)} (hr : ∀ B, B ∈ right W)
    {t : j} (ht : W.map (slice t) = ⊤) : W = ⊤ := by
  refine top_unique fun x _ => ?_
  have h (s : j) : slice s x ∈ W.map (slice t) := ht.ge trivial
  choose y hy he using h
  have he' (s r) : y s (r,t) = x (r,s) := congrFun (he s) r
  let I : Matrix i i K := 1
  have hu (s) : (I ⊗ₖ single s t 1) *ᵥ y s ∈ W := hr _ _ (hy s)
  convert W.sum_mem (t := Finset.univ) (fun s _ => hu s) using 1
  funext ⟨a,b⟩
  simp [I, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, single,
    ite_and, Finset.sum_ite_irrel, he']

theorem span_tensor {c : G → Matrix i i K} (hs : D.Simple c)
    {W : Submodule K (i × j → K)} (hr : ∀ B, B ∈ right W)
    (hw : ∀ g x, x ∈ W → (c g ⊗ₖ (1 : Matrix j j K)) *ᵥ (D.σ g ∘ x) ∈ W)
    (hx : ∃ x ∈ W, (∀ a, x a ∈ P.A) ∧ x ≠ 0) :
    W = ⊤ := by
  obtain ⟨x,hx,xa,xn⟩ := hx
  obtain ⟨⟨r,t⟩,hn⟩ := Function.ne_iff.mp xn
  refine of_slice hr (t := t) (hs _ ?_ ⟨slice t x, ⟨x,hx,rfl⟩, fun _ => xa _,
    fun h => hn (congrFun h r)⟩)
  rintro g _ ⟨y,hy,rfl⟩
  refine ⟨_,hw g y hy,?_⟩
  funext
  simp [slice, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

theorem tensor_argument (L : D.Laws) (E : Extension P)
    [Nonempty i] [Nonempty j] {c : G → Matrix i i K}
    (hs : D.Simple c) (hc : ∀ g, Lives P.A (c g)) (he : ∀ g, D.Arrow g c 1 T)
    {M : Matrix j j K} (hm : GoodMat D.S M)
    (ha : ∀ g, Lives P.A (M⁻¹ * M.map (D.σ g)))
    (gen : ∀ R : Subalgebra K (Matrix j j K),
      (∀ X, Lives P.A X → Lives P.O (M * X * M⁻¹) → X ∈ R) → ∀ X, X ∈ R)
    (ho : P.Order (T ⊗ₖ M).det 0) :
    D.Potential c := by
  let d g := M⁻¹ * M.map (D.σ g)
  have hd (g) : D.Arrow g d 1 M := .of_frame (hm.unit.mul_inv_left _)
  have ht (g) : D.Arrow g (tensor c d) 1 (T ⊗ₖ M) := by
    rw [← tensor_one]
    exact (he g).tensor (hd g)
  have ha' (g) : Lives P.A (tensor c d g) := (hc g).tensor (ha g)
  refine potential_tensor (potential_of_span L ha' ho ?_ ht) hm hd
  let W := span P (T ⊗ₖ M)
  have hr : ∀ B, B ∈ right W := by
    apply gen
    intro X xa xi y hy
    exact span_end (Lives.one.tensor xa) (Lives.one.tensor xi)
      (by rw [tensor_mul, tensor_mul, mul_one, one_mul, hm.unit.inv_mul_right]) hy
  refine span_tensor hs hr ?_ (section_exists E ho)
  intro g x hx
  have this := hr (d g)⁻¹ _ (span_action ha' (fun _ => .one) ht g x hx)
  have hu : UnitMat (d g) := hm.unit.inv.mul (hm.unit.map _)
  rwa [mulVec_mulVec, tensor, tensor_mul, one_mul, hu.inv_mul] at this

end Right

variable [DecidableEq i] {c : G → Matrix i i K}

theorem solved_simple (L : D.Laws) (E : Extension P) [Nonempty i]
    (hs : D.Simple c) (hc : ∀ g, Lives P.A (c g)) (hf : D.Framed c) :
    D.Solved c := by
  refine ⟨model_simple E hs hc hf, ?_⟩
  obtain ⟨T,hu,he⟩ := hf
  obtain ⟨d,hd⟩ := P.exists_order hu.ne
  obtain ⟨M,hm,ho,ha,gen⟩ := L.standard (Fintype.card i) inferInstance (-d)
  refine tensor_argument L E hs hc he hm ha gen ?_
  rw [det_kronecker, Fintype.card_fin]
  have := (hd.pow (Fintype.card i)).mul (ho.pow (Fintype.card i))
  rwa [neg_mul, add_neg_cancel] at this

/-- Abstract monodromy result on cocycles. -/
public theorem solve (L : D.Laws) (E : Extension P)
    (hc : ∀ g, Lives P.A (c g)) (hf : D.Framed c) :
    D.Solved c := by
  induction n : Fintype.card i using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases isEmpty_or_nonempty i with
    | inl _ => exact solved_empty
    | inr _ =>
      by_cases hs : D.Simple c
      · exact solved_simple L E hs hc hf
      exact solved_reducible L E hc hf hs (fun j _ _ hj _ ha hf => ih _ (by omega) ha hf rfl)

end Action
end OAI.ArithmeticGeometry.Langlands.PeriodRR
