module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Config
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Matrices

/-!
# Gauging matrix columns

Archimedean certificate for a matrix block over a family of temperatures.
Used at a single value of the contraction parameter J. It consists of witnesses
for a mass bound (a normalized partition-function inequality at secant length
`τ = J²`), independent of row potentials. Hence yields Test paying an extra
charge for the spread in row potential. Stable under products and cheap
postcomposition.

See Block for usage, Four for shear blocks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Row Filter
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] [Places F]

namespace TriStep

abbrev Chain {I R : Type} (K : ℝ) (w : I → ℝ) :=
  Relation.ReflTransGen (TriStep (J:=R) (F:=F) K w)

variable {I R I' R' D : Type} {K : ℝ} {w : I → ℝ} {x y : I → R → F}

lemma mono (h : TriStep K w x y) {L} (le : K ≤ L) : TriStep L w x y := by
  intro i
  obtain ⟨s, c, a, b⟩ := h i
  refine ⟨s, c, fun k hk => ?_, b⟩
  obtain ⟨h₁,h₂⟩ := a k hk
  exact ⟨h₁, fun v => (h₂ v).trans <| Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr h₁.le))⟩

lemma chain_mono (h : Chain K w x y) {L} (le : K ≤ L) : Chain L w x y :=
  Relation.ReflTransGen.mono (r:=TriStep K w) (p:=TriStep L w)
    (fun _ _ g => mono g le) _ _ h

lemma lift (e : I' ≃ I × D) (A : D → (R → F) →ₗ[F] (R' → F))
    {w' : I' → ℝ} (v : D → ℝ)
    (hw : ∀ i, w' i = w (e i).1 + v (e i).2)
    (h : TriStep K w x y) :
    TriStep K w' (fun i => A (e i).2 (x (e i).1)) (fun i => A (e i).2 (y (e i).1)) := by
  intro i
  obtain ⟨s, c, a, b⟩ := h (e i).1
  let u : I ↪ I' := ⟨fun j => e.symm (j, (e i).2), fun j k h => congrArg Prod.fst (e.symm.injective h)⟩
  have hu (k) : e (u k) = (k, (e i).2) := e.apply_symm_apply _
  refine ⟨s.map u, fun j => c (e j).1, ?_, ?_⟩
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hl
    simpa [hw,hu] using a k hk
  · have b' : y (e i).1 = x (e i).1 + ∑ k ∈ s, c k • x k := by
      ext j; simp [b]
    intro j
    simp only [b', map_add, map_sum, map_smul, Finset.sum_map, hu]
    simp

lemma chain_lift (e : I' ≃ I × D) (A : D → (R → F) →ₗ[F] (R' → F))
    {w' : I' → ℝ} (v : D → ℝ)
    (hw : ∀ i, w' i = w (e i).1 + v (e i).2)
    (h : Chain K w x y) :
    Chain K w' (fun i => A (e i).2 (x (e i).1)) (fun i => A (e i).2 (y (e i).1)) :=
  Relation.ReflTransGen.lift (r:=TriStep K w) (p:=TriStep K w')
    (fun z i => A (e i).2 (z (e i).1)) (fun _ _ => lift e A v hw) _ _ h

end TriStep

namespace Gauge

/-- Witness for the mass bound at one temperature. Uses denominator constant K. -/
def OK {I R : Type} [Fintype I] (t K H τ ε : ℝ) (x : I → R → F) (w : I → ℝ) (z : ℝ) : Prop :=
  ∃ (q : I → ℝ) (y : I → R → F) (L : I → IPlace F → ℝ),
    (∀ i, |q i - w i| ≤ ε) ∧
    TriStep.Chain (K*t) (fun i => -q i) x y ∧
    (∀ i r (σ : IPlace F), σ.abs (y i r) ≤ Real.exp (t * L i σ)) ∧
    (∑ i, Real.exp ((q i + τ * arch (L i)) / H)) ≤
      (∑ i, Real.exp (q i / H)) * Real.exp (τ * z / H)

variable {I R I' R' : Type} [Fintype I] [Fintype I']
variable {t K H τ ε z : ℝ} {x : I → R → F} {w : I → ℝ}

lemma OK.mono (h : OK t K H τ ε x w z) (ht : 0 ≤ t) {K' ε'} (hk : K ≤ K') (he : ε ≤ ε') :
    OK t K' H τ ε' x w z := by
  obtain ⟨q,y,L,a,b,c⟩ := h
  exact ⟨q,y,L, fun i => (a i).trans he,
    TriStep.chain_mono b (mul_le_mul_of_nonneg_right hk ht), c⟩

lemma cheap (he : 0 ≤ ε)
    (hx : ∀ i r (σ : IPlace F), σ.abs (x i r) ≤ Real.exp (t*z)) :
    OK t K H τ ε x w z := by
  refine ⟨w,x,fun _ _ => z, by simp [he], .refl, hx, ?_⟩
  simp only [arch_const, add_div, Real.exp_add, ← Finset.sum_mul]
  exact le_rfl

lemma OK.post (h : OK t K H τ ε x w z) (T : (R → F) →ₗ[F] (R' → F)) (c : ℝ)
    (hT : ∀ x (σ : IPlace F) b, 0 ≤ b → (∀ r, σ.abs (x r) ≤ b) →
      ∀ r', σ.abs (T x r') ≤ b * Real.exp (t*c)) :
    OK t K H τ ε (fun i => T (x i)) w (z+c) := by
  obtain ⟨q,y,L,a,g,b,m⟩ := h
  refine ⟨q,fun i => T (y i),fun i => L i + (fun _ => c),a,?_,?_,?_⟩
  · exact TriStep.chain_lift (Equiv.prodPUnit I).symm (fun _ => T) (fun _ => 0)
      (fun _ => (add_zero _).symm) g
  · intro i r' σ
    simp only [Pi.add_apply, mul_add, Real.exp_add]
    exact hT _ _ _ (Real.exp_pos _).le (fun r => b _ r _) _
  · simp_rw [map_add, arch_const, mul_add, ← add_assoc]
    rw [add_div (τ*z), Real.exp_add, ← mul_assoc]
    simp_rw [add_div _ (τ*c), Real.exp_add, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right m (Real.exp_pos _).le

lemma OK.tensor (h : OK t K H τ ε x w z)
    {ε' z' : ℝ} {x' : I' → R' → F} {w' : I' → ℝ} (h' : OK t K H τ ε' x' w' z')
    {D : Type} (u : D → R) (v : D → R') :
    OK t K H τ (ε+ε')
      (fun (i : I × I') d => x i.1 (u d) * x' i.2 (v d))
      (fun i => w i.1 + w' i.2) (z+z') := by
  obtain ⟨q,y,L,a,g,b,m⟩ := h
  obtain ⟨q',y',L',a',g',b',m'⟩ := h'
  refine ⟨fun i => q i.1 + q' i.2, fun i d => y i.1 (u d) * y' i.2 (v d),
    fun i => L i.1 + L' i.2, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add (a _) (a' _))
  · let A (i : I') : (R → F) →ₗ[F] (D → F) :=
      { toFun z d := z (u d) * x' i (v d)
        map_add' := fun _ _ => funext fun _ => add_mul ..
        map_smul' := fun _ _ => funext fun _ => mul_assoc .. }
    let B (i : I) : (R' → F) →ₗ[F] (D → F) :=
      { toFun z d := y i (u d) * z (v d)
        map_add' := fun _ _ => funext fun _ => mul_add ..
        map_smul' := fun _ _ => funext fun _ => mul_left_comm .. }
    refine Relation.ReflTransGen.trans
      (TriStep.chain_lift (Equiv.refl _) A (fun i => -q' i) ?_ g)
      (TriStep.chain_lift (Equiv.prodComm ..) B (fun i => -q i) ?_ g') <;>
      intro <;> simp [add_comm]
  · intro i d σ
    simp only [map_mul, Pi.add_apply, mul_add, Real.exp_add]
    exact mul_le_mul (b ..) (b' ..) (σ.abs.nonneg _) (Real.exp_pos _).le
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [map_add, mul_add, add_add_add_comm (q _) (q' _) (τ * _),
      add_div, Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [mul_mul_mul_comm (∑ _, Real.exp (q _ / H)) _ (Real.exp (τ*z/H))]
    simp_rw [add_div,Real.exp_add] at m m'
    exact mul_le_mul m m' (by positivity) (by positivity)

lemma test {Λ : Type} (d : Table.Device F Λ) (hH : 0 < H) (hτ : 0 < τ)
    (h : OK t K H τ ε d.vectors d.p z) {Δ : ℝ}
    (hm : ∀ r r', d.m r - d.m r' ≤ Δ) :
    d.Test H K t ε (z + Δ / τ) := by
  obtain ⟨q,y,L,a,g,b,m⟩ := h
  refine ⟨q,y,L,Δ,τ,a,g,b,hm,hτ,?_⟩
  have hm := Real.log_le_log (by positivity) m
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at hm
  rw [mul_add, mul_div_cancel₀ _ hτ.ne']
  have ht := mul_le_mul_of_nonneg_left hm hH.le
  rw [mul_add, mul_div_cancel₀ _ hH.ne'] at ht
  unfold Table.Device.partition
  linarith

end Gauge

variable {Λ Λ' : Type} [Fintype Λ] [Fintype Λ']
variable {C C' R R' : Shape Temp}

/-- Archimedean gauge bound. At parameter J the column displacement magnitude is
`U J^4`; column scores are `U J^3 • p`. The charge `z` excludes row spread. -/
def GCap (U J : ℝ) (g : Mat R (Shape.const Λ * C) (𝓞 F)) (p : ∀ t, C t → ℝ) (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K, ∀ᶠ t : Temp in (uTemp : Filter Temp),
    Gauge.OK t K (U * J^4) (J^2) ε (fun i (x : Λ × R t) => (g t x.2 (x.1, i) : F))
      (fun i => U * J^3 * p t i) (z+ε)

namespace GCap

private lemma ev (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : Temp in (uTemp : Filter Temp), B ≤ Real.exp ((t:ℝ) * ε) :=
  (Real.tendsto_exp_atTop.comp (uTemp_real.atTop_mul_const he)).eventually (eventually_ge_atTop B)

lemma cheap (U J : ℝ) {g : Mat R (Shape.const Λ * C) (𝓞 F)} (p : ∀ t, C t → ℝ)
    (h : ∃ B, ∀ t r i (σ : IPlace F), σ.abs (g t r i) ≤ B) :
    GCap U J g p 0 := by
  obtain ⟨B,h⟩ := h
  intro ε he
  refine ⟨0, ?_⟩
  filter_upwards [ev B he] with t ht
  rw [zero_add]
  exact Gauge.cheap he.le (fun i r σ => (h ..).trans ht)

variable {U J z : ℝ} {g : Mat R (Shape.const Λ * C) (𝓞 F)} {p : ∀ t, C t → ℝ}

lemma post (h : GCap U J g p z) {f : Mat R' R (𝓞 F)}
    (hf : ∃ B, ∀ t s (σ : IPlace F), ∑ r, σ.abs (f t s r) ≤ B) :
    GCap U J (f ◆ g) p z := by
  obtain ⟨B,hf⟩ := hf
  intro ε he
  obtain ⟨K,h⟩ := h _ (half_pos he)
  refine ⟨K, ?_⟩
  filter_upwards [h, ev B (half_pos he)] with t ht hb
  let T : (Λ × R t → F) →ₗ[F] (Λ × R' t → F) :=
    { toFun := fun x s => ∑ r, (f t s.2 r : F) * x (s.1,r)
      map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_left_comm] }
  have hT : (fun i (s : Λ × R' t) => ((f ◆ g) t s.2 (s.1,i) : F)) =
      fun i => T (fun r => g t r.2 (r.1,i)) := by
    ext; simp [T, Matrix.mul_apply]
  rw [hT, show z + ε = z + ε / 2 + ε / 2 by ring]
  refine (ht.mono (by positivity) le_rfl (half_le_self he.le)).post T _ ?_
  intro x σ b h0 hx s
  calc
    _ ≤ ∑ r, σ.abs ((f t s.2 r : F) * x (s.1,r)) := σ.abs.sum_le ..
    _ ≤ ∑ r, σ.abs (f t s.2 r) * b := Finset.sum_le_sum fun _ _ => by
      rw [map_mul]; exact mul_le_mul_of_nonneg_left (hx _) (σ.abs.nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left ((hf ..).trans hb) h0

lemma tensor (h : GCap U J g p z)
    {g' : Mat R' (Shape.const Λ' * C') (𝓞 F)} {p' : ∀ t, C' t → ℝ} {z'}
    (h' : GCap U J g' p' z')
    {q : Mat (R * R') (Shape.const (Λ × Λ') * (C * C')) (𝓞 F)}
    (hq : ∀ t r a i, q t r (a,i) = g t r.1 (a.1,i.1) * g' t r.2 (a.2,i.2)) :
    GCap U J q (fun t i => p t i.1 + p' t i.2) (z+z') := by
  intro ε he
  obtain ⟨K,h⟩ := h _ (half_pos he)
  obtain ⟨K',h'⟩ := h' _ (half_pos he)
  refine ⟨max K K', ?_⟩
  filter_upwards [h,h'] with t ht ht'
  have tpos : 0 ≤ (t : ℝ) := by positivity
  simp only [hq,mul_add]
  rw [← add_halves ε, add_add_add_comm z z' _ _]
  exact (ht.mono tpos (le_max_left ..) le_rfl).tensor
    (ht'.mono tpos (le_max_right ..) le_rfl)
    (fun s : (Λ × Λ') × (R t × R' t) => (s.1.1, s.2.1))
    (fun s => (s.1.2, s.2.2))

end GCap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
