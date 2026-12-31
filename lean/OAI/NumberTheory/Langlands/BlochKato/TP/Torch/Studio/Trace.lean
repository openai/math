module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Tint

/-!
# Scalar and coefficient trace on literals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter MPoly MvPolynomial

variable {μ : Type} {u : Ultrafilter ℕ}

lemma raw_sum {ι : Type*} (s : Finset ι) (z : ι → ℕ → Poly μ) :
    ∑ i ∈ s, (↑(z i) : Raw μ u) = ↑(fun n => ∑ i ∈ s, z i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert i s hi ih => simp only [Finset.sum_insert hi, ih]; rfl

def gem (u : Ultrafilter ℕ) : K →+* Raw μ u :=
  (wick u).comp (Pi.constRingHom _ _)

lemma gem_ne {x : K} (hx : x ≠ 0) : (gem u x : Raw μ u) ≠ 0 := (map_ne_zero _).mpr hx

lemma gem_coe (x : K) : (gem u x : Raw μ u) = ↑(fun (_ : ℕ) => (C x : Poly μ)) := rfl

lemma gem_over {F : GField} {x} (hx : x ∈ F.subfield) : (gem u x : Raw μ u) ∈ over u F :=
  mem_over.mpr (Eventually.of_forall (fun _ => overAt_C hx))

lemma tint_gem (σ : AbsGal ℚ) (x : K) :
    tint u σ (gem u x : Raw μ u) = gem u (σ x) := by
  rw [gem_coe, tint_coe, gem_coe]
  simp only [tintP, map_C]
  rfl

namespace Mirror
variable {F E : GField} (M : Mirror F E)

def tr (u : Ultrafilter ℕ) (M : Mirror F E) : Raw μ u →+ Raw μ u :=
  ∑ j, (tint u (M.g j)).toAddMonoidHom

lemma tr_eq (z : Raw μ u) : M.tr u z = ∑ j, tint u (M.g j) z := by
  simp [tr]

lemma tr_coe (z : ℕ → Poly μ) : M.tr u (↑z : Raw μ u) = ↑(fun n => ∑ j, tintP (M.g j) (z n)) := by
  rw [tr_eq]
  simp only [tint_coe, raw_sum]

lemma tr_over : Sends (M.tr u) (over u E : Word μ u) (over u F) := by
  intro z
  induction z using Germ.inductionOn
  rw [tr_coe, mem_over, mem_over]
  intro hz
  filter_upwards [hz] with _ hn e
  simp only [coeff_sum, coeff_tintP]
  exact M.lower (hn e)

lemma tr_pull {x : Raw μ u} (hx : x ∈ over u F) (z : Raw μ u) :
    M.tr u (x*z) = x * M.tr u z := by
  rw [tr_eq, tr_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [map_mul, (M.fixed j).tint_eq hx])

lemma tr_book {p : Pin} (hp : p.Through F) (l h : μ → ℝ) :
    Sends (M.tr u) (book u E p l h) (book u F p l h) := by
  intro z hz
  refine mem_book.mpr ⟨M.tr_over (book_over hz), ?_, ?_⟩
  · rw [tr_eq]
    exact AddSubgroup.sum_mem _ (fun j _ => (M.fixed j).tint_bound hp (book_bound hz))
  · rw [tr_eq]
    exact AddSubgroup.sum_mem _ (fun _ _ => tint_rect (book_rect hz))

lemma tr_lit {p : Pin} (hp : p.Through F) (a : μ → ℝ) {d : Dial μ} (hd : d.Over F) (t : ℝ) :
    Sends (M.tr u) (d.lit u E p a t) (d.lit u F p a t) := by
  refine sends_lit (fun _ h => M.tr_book (hp.sub h) ..) ?_ hd _
  intro i x s hx z hz
  rw [tr_eq]
  exact AddSubgroup.sum_mem _ (fun j _ => (M.fixed j).tint_sprig hx hz)

def down (u : Ultrafilter ℕ) (M : Mirror F E) (i : Fin M.n) : Raw μ u →+ Raw μ u :=
  (M.tr u).comp (AddMonoidHom.mulLeft (gem u (M.c i)))

lemma down_eq (i) (z : Raw μ u) : M.down u i z = M.tr u (gem u (M.c i) * z) := rfl

lemma down_pull {x : Raw μ u} (hx : x ∈ over u F) (i z) :
    M.down u i (x*z) = x * M.down u i z := by
  rw [down_eq, mul_left_comm, tr_pull _ hx]; rfl

lemma down_basis (i k) :
    M.down u i (gem u (M.b k) : Raw μ u) = if i = k then 1 else 0 := by
  rw [down_eq, ← map_mul, tr_eq]
  simp only [tint_gem, ← map_sum, M.dual]
  split <;> simp

lemma down_up {z : Raw μ u} (hz : z ∈ over u F) (i k) :
    M.down u i (gem u (M.b k) * z) = if i = k then z else 0 := by
  rw [mul_comm, down_pull _ hz, down_basis]
  split <;> simp

lemma expand_word {z : Raw μ u} (hz : z ∈ over u E) :
    ∑ i, gem u (M.b i) * M.down u i z = z := by
  induction z using Germ.inductionOn
  simp only [down_eq, gem_coe, ← Germ.coe_mul, tr_coe, raw_sum, Germ.coe_eq]
  filter_upwards [mem_over.mp hz] with n hn
  ext e
  simp only [Pi.mul_apply, coeff_sum, coeff_C_mul, coeff_tintP]
  exact M.expand (hn e)

end Mirror

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
