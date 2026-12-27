module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RapidDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {W : C}

namespace Decays

variable {I J : Type*} {u v g g' p : I → ℝ} {a a' : ℝ}
  {f f' : I → End (Formal.of W)}

lemma pm (hf : Decays u a g f) :
    ∃ b c, a ≤ b ∧ 0 < c ∧
      PMWeight u (fun _ => a) (fun _ => b) (fun i => -c * g i) f := by
  obtain ⟨b, c, h, k, H⟩ := hf
  exact ⟨b, c, h, k, H c k.le le_rfl⟩

lemma pm_zero (hf : Decays u a g f) :
    ∃ b, a ≤ b ∧
      PMWeight u (fun _ => a) (fun _ => b) (fun _ => 0) f := by
  obtain ⟨b, c, h, k, H⟩ := hf
  exact ⟨b, h, (H 0 le_rfl k.le).of_le (by simp)⟩

lemma of_pm {b c : ℝ} (hg : ∀ i, 0 ≤ g i) (hc : 0 < c)
    (hf : PMWeight u (fun _ => a) (fun _ => b) (fun i => -c * g i) f) :
    Decays u a g f :=
  ⟨max a b, c, le_max_left .., hc, fun _ _ hd =>
    (hf.relax (fun _ => le_rfl) (fun _ => le_max_right ..)).of_le
      (fun i => mul_le_mul_of_nonneg_right (neg_le_neg hd) (hg i))⟩

lemma congr (hf : Decays u a g f) (h : ∀ i, f i = f' i) : Decays u a g f' :=
  funext h ▸ hf

lemma reindex (hf : Decays u a g f) (r : J → I) :
    Decays (fun j => u (r j)) a (fun j => g (r j)) (fun j => f (r j)) := by
  obtain ⟨b, c, h, k, H⟩ := hf
  exact ⟨b, c, h, k, fun _ hd hdc => (H _ hd hdc).reindex r⟩

lemma mono (hf : Decays u a g f) (hu : Poly v u) : Decays v a g f := by
  obtain ⟨b, c, h, k, H⟩ := hf
  exact ⟨b, c, h, k, fun _ hd hdc => (H _ hd hdc).mono hu⟩

lemma relax (hf : Decays u a g f) (ha : a' ≤ a) : Decays u a' g f := by
  obtain ⟨b, c, h, k, H⟩ := hf
  exact ⟨b, c, ha.trans h, k, fun _ hd hdc => (H _ hd hdc).relax (fun _ => ha) (fun _ => le_rfl)⟩

lemma of_le_add (hf : Decays u a g f) (hp : Poly u p) (hg : ∀ i, g' i ≤ g i + p i) :
    Decays u a g' f := by
  obtain ⟨b, c, h, k, H⟩ := hf
  refine ⟨b, c, h, k, fun d hd hdc => (H _ hd hdc).of_le_add ((Poly.const _ d).mul hp) fun i => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (hg i) hd]

lemma of_le (hf : Decays u a g f) (hg : ∀ i, g' i ≤ g i) : Decays u a g' f :=
  hf.of_le_add (Poly.const _ 0) (by simpa)

lemma gain_mul (hf : Decays u a g f) {r : ℝ} (hr : 0 < r) :
    Decays u a (fun i => r * g i) f := by
  obtain ⟨b, c, h, k, H⟩ := hf
  refine ⟨b, c / r, h, div_pos k hr, fun d hd hdc => ?_⟩
  exact (H (d * r) (mul_nonneg hd hr.le) ((le_div_iff₀ hr).mp hdc)).of_le (fun _ => by simp [mul_assoc])

lemma zero : Decays u a g (fun _ => 0 : I → End (Formal.of W)) :=
  ⟨a, 1, le_rfl, zero_lt_one, fun _ _ _ => PMWeight.zero⟩

lemma of_zero (h : ∀ i, f i = 0) : Decays u a g f :=
  zero.congr fun i => (h i).symm

lemma neg (hf : Decays u a g f) : Decays u a g (fun i => -f i) := by
  obtain ⟨b, c, h, k, H⟩ := hf
  exact ⟨b, c, h, k, fun _ hd hdc => (H _ hd hdc).neg⟩

lemma add (hf : Decays u a g f) (hf' : Decays u a g f') :
    Decays u a g (fun i => f i + f' i) := by
  obtain ⟨b, c, h, k, H⟩ := hf
  obtain ⟨b', c', h', k', H'⟩ := hf'
  refine ⟨max b b', min c c', le_max_of_le_left h, lt_min k k', fun d hd hdc => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.mp hdc
  exact ((H _ hd h1).relax (fun _ => le_rfl) (fun _ => le_max_left ..)).add
    ((H' _ hd h2).relax (fun _ => le_rfl) (fun _ => le_max_right ..))

lemma sub (hf : Decays u a g f) (hf' : Decays u a g f') :
    Decays u a g (fun i => f i - f' i) := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

lemma cases (q : I → Prop)
    (ht : Decays (fun i : Subtype q => u i) a (fun i => g i) (fun i => f i))
    (hf : Decays (fun i : {i // ¬ q i} => u i) a (fun i => g i) (fun i => f i)) :
    Decays u a g f := by
  obtain ⟨b, c, h, k, H⟩ := ht
  obtain ⟨b', c', h', k', H'⟩ := hf
  refine ⟨max b b', min c c', le_max_of_le_left h, lt_min k k', fun d hd hdc => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.mp hdc
  exact PMWeight.cases q
    ((H _ hd h1).relax (fun _ => le_rfl) (fun _ => le_max_left ..))
    ((H' _ hd h2).relax (fun _ => le_rfl) (fun _ => le_max_right ..))

lemma ite (q : I → Prop) [DecidablePred q]
    (hf : Decays u a g f) (hf' : Decays u a g f') :
    Decays u a g (fun i => if q i then f i else f' i) :=
  cases q
    ((hf.reindex Subtype.val).congr fun i => (_root_.ite_eq_left i.prop).symm)
    ((hf'.reindex Subtype.val).congr fun i => (_root_.ite_eq_right i.prop).symm)

lemma nz (h : Decays (fun i : {i // f i ≠ 0} => u i) a (fun i => g i) (fun i => f i)) :
    Decays u a g f :=
  cases (fun i => f i = 0) (of_zero fun i => i.prop) h

lemma of_le_nz (hf : Decays u a g f) (hg : ∀ i, f i ≠ 0 → g' i ≤ g i) :
    Decays u a g' f :=
  nz <| (hf.reindex Subtype.val).of_le fun i => hg _ i.prop

lemma gain_max (hf : Decays u a g f) (hf' : Decays u a g' f) :
    Decays u a (fun i => max (g i) (g' i)) f := by
  apply cases (fun i => g i < g' i)
  · exact (hf'.reindex Subtype.val).of_le fun i => max_le i.prop.le le_rfl
  · exact (hf.reindex Subtype.val).of_le fun i => max_le le_rfl (not_lt.mp i.prop)

lemma gain_add (hf : Decays u a g f) (hf' : Decays u a g' f) :
    Decays u a (fun i => g i + g' i) f :=
  ((hf.gain_max hf').gain_mul (show (0 : ℝ) < 2 from zero_lt_two)).of_le fun _ =>
    by rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..)

lemma gain_zero (hf : Decays u a g f) :
    Decays u a (fun _ => 0) f := by
  obtain ⟨b, h, H⟩ := hf.pm_zero
  exact ⟨b, 1, h, zero_lt_one, fun _ _ _ => H.of_le (by simp)⟩

lemma gain_nonneg (hf : Decays u a g f) :
    Decays u a (fun i => max (g i) 0) f :=
  hf.gain_max hf.gain_zero

lemma of_surjective {r : J → I} (hr : Function.Surjective r)
    (hf : Decays (fun j => u (r j)) a (fun j => g (r j)) (fun j => f (r j))) :
    Decays u a g f := by
  obtain ⟨b, c, h, k, H⟩ := hf
  exact ⟨b, c, h, k, fun _ hd hdc => PMWeight.of_surjective hr (H _ hd hdc)⟩

lemma sum {s : Finset J} {f : J → I → End (Formal.of W)} (hf : ∀ j ∈ s, Decays u a g (f j)) :
    Decays u a g (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert _ _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun j hj' => hf _ (Finset.mem_insert_of_mem hj'))

lemma sum_variable {J : I → Type*} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → End (Formal.of W)}
    (hc : Moderate u (fun i => Fintype.card (J i)))
    (hf : Decays (fun i : Sigma J => u i.1) a (fun i => g i.1) (fun i => f i.1 i.2)) :
    Decays u a g (fun i => ∑ j, f i j) := by
  obtain ⟨b, c, h, k, H⟩ := hf
  exact ⟨b, c, h, k, fun _ hd hdc => PMWeight.sum (F := f) hc (H _ hd hdc)⟩

variable [CostLinear ℝ C]

lemma mul (hf : Decays u a g f) (hf' : Decays u a' g' f') :
    Decays u (a + a') (fun i => g i + g' i) (fun i => f i * f' i) := by
  obtain ⟨b, c, h, k, H⟩ := hf
  obtain ⟨b', c', h', k', H'⟩ := hf'
  refine ⟨b + b', min c c', add_le_add h h', lt_min k k', fun d hd hdc => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.mp hdc
  exact ((H _ hd h1).mul (H' _ hd h2)).of_le (by simp [mul_add])

lemma const {x : End W} (hx : Tame x) :
    Decays u 0 (fun _ => 0) (fun _ => sconst x) :=
  ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => (PMWeight.const (hx.weight u)).of_le (by simp)⟩

lemma one : Decays u 0 (fun _ => 0) (fun _ => (1 : End (Formal.of W))) :=
  const Tame.one

lemma of_const {x : End W} (hx : Tame x) (M : ℝ)
    (h : ∀ i, f i ≠ 0 → f i = sconst x ∧ g i ≤ M) :
    Decays u 0 g f :=
  nz <| ((const hx).congr (fun i => (h _ i.prop).1.symm)).of_le_add
    (Poly.const _ M) (fun i => (h _ i.prop).2.trans (zero_add _).ge)

end Decays
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
