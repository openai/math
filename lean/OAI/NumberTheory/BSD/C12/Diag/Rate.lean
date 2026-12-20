module

public import OAI.NumberTheory.BSD.UltrafilterSum

@[expose] public section

open Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.CAT

namespace OAI.NumberTheory.BSD

variable {I : Type*}

/-- Convex bound and tiny error predicates, with diagonalization. -/
structure BareRate (u : Ultrafilter I) where
  Bounded : (I → ℝ) → Prop
  Tiny : (I → ℝ) → Prop
  const (c : ℝ) : Bounded fun _ => c
  b_add {f g} : Bounded f → Bounded g → Bounded fun i => f i + g i
  b_mul {f g} : Bounded f → Bounded g → Bounded fun i => f i * g i
  b_mono {f g} : Bounded f → (∀ᶠ i in (u : Filter I), |g i| ≤ |f i|) → Bounded g
  t_add {f g} : Tiny f → Tiny g → Tiny fun i => f i + g i
  t_mul {f g} : Tiny f → Bounded g → Tiny fun i => f i * g i
  t_mono {f g} : Tiny f → (∀ᶠ i in (u : Filter I), |g i| ≤ |f i|) → Tiny g
  t_tendsto {f} : Tiny f → Tendsto f u (𝓝 0)
  exists_pos : ∃ f, Tiny f ∧ ∀ i, 0 < f i
  diagonal {P : ℕ → I → Prop} {e : ℕ → I → ℝ} :
    (∀ n, ∀ᶠ i in (u : Filter I), P n i) → (∀ n, Tiny (e n)) →
    ∃ d : I → ℕ, Tendsto d u atTop ∧ (∀ᶠ i in (u : Filter I), P (d i) i) ∧ Tiny fun i => e (d i) i

namespace BareRate

variable {u : Ultrafilter I} {r : BareRate u} {f g : I → ℝ}

lemma tiny_zero (r : BareRate u) : r.Tiny fun _ => 0 := by
  obtain ⟨_, he, -⟩ := r.exists_pos
  exact r.t_mono he (Eventually.of_forall fun i => by simp)

lemma free (r : BareRate u) : UL.Free u := by
  obtain ⟨d, hd, -⟩ := r.diagonal (fun _ => eventually_true _) (fun _ => r.tiny_zero)
  exact ⟨d, hd⟩

namespace Bounded

lemma zero : r.Bounded fun _ => 0 := r.const 0

lemma add (hf : r.Bounded f) (hg : r.Bounded g) : r.Bounded fun i => f i + g i :=
  r.b_add hf hg

lemma mul (hf : r.Bounded f) (hg : r.Bounded g) : r.Bounded fun i => f i * g i :=
  r.b_mul hf hg

lemma mono (hf : r.Bounded f) (h : ∀ᶠ i in (u : Filter I), |g i| ≤ |f i|) :
    r.Bounded g :=
  r.b_mono hf h

lemma of_le (hf : r.Bounded f) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ᶠ i in (u : Filter I), g i ≤ f i) :
    r.Bounded g :=
  hf.mono <| h.mono fun i hi => by
    rw [abs_of_nonneg (hg i)]
    exact hi.trans (le_abs_self _)

lemma of_le' (hf : r.Bounded f) (hg : ∀ i, 0 ≤ g i) (h : ∀ i, g i ≤ f i) :
    r.Bounded g :=
  hf.of_le hg (Eventually.of_forall h)

lemma congr (hf : r.Bounded f) (h : f =ᶠ[(u : Filter I)] g) : r.Bounded g :=
  hf.mono <| h.mono fun _ hi => by rw [hi]

lemma abs (hf : r.Bounded f) : r.Bounded fun i => |f i| :=
  hf.mono (Eventually.of_forall fun _ => (abs_abs _).le)

lemma sum {κ : Type*} {s : Finset κ} {f : κ → I → ℝ}
    (hf : ∀ j ∈ s, r.Bounded (f j)) : r.Bounded fun i => ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self ..)).add <|
      ih (fun j' hj' => hf j' (Finset.mem_insert_of_mem hj'))

end Bounded

namespace Tiny

lemma zero : r.Tiny fun _ => 0 := r.tiny_zero

lemma add (hf : r.Tiny f) (hg : r.Tiny g) : r.Tiny fun i => f i + g i :=
  r.t_add hf hg

lemma mul (hf : r.Tiny f) (hg : r.Bounded g) : r.Tiny fun i => f i * g i :=
  r.t_mul hf hg

lemma mono (hf : r.Tiny f) (h : ∀ᶠ i in (u : Filter I), |g i| ≤ |f i|) :
    r.Tiny g :=
  r.t_mono hf h

lemma of_le (hf : r.Tiny f) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ᶠ i in (u : Filter I), g i ≤ f i) :
    r.Tiny g :=
  hf.mono <| h.mono fun i hi => by
    rw [abs_of_nonneg (hg i)]
    exact hi.trans (le_abs_self _)

lemma of_le' (hf : r.Tiny f) (hg : ∀ i, 0 ≤ g i) (h : ∀ i, g i ≤ f i) :
    r.Tiny g :=
  hf.of_le hg (Eventually.of_forall h)

lemma congr (hf : r.Tiny f) (h : f =ᶠ[(u : Filter I)] g) : r.Tiny g :=
  hf.mono <| h.mono fun _ hi => by rw [hi]

lemma abs (hf : r.Tiny f) : r.Tiny fun i => |f i| :=
  hf.mono (Eventually.of_forall fun _ => (abs_abs _).le)

lemma sum {κ : Type*} {s : Finset κ} {f : κ → I → ℝ}
    (hf : ∀ j ∈ s, r.Tiny (f j)) : r.Tiny fun i => ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self ..)).add <|
      ih (fun j' hj' => hf j' (Finset.mem_insert_of_mem hj'))

end Tiny

lemma Bounded.mul_tiny (hf : r.Bounded f) (hg : r.Tiny g) :
    r.Tiny fun i => f i * g i :=
  (hg.mul hf).congr (Eventually.of_forall fun _ => mul_comm ..)

lemma of_tendsto (r : BareRate u) {x : ℝ} (h : Tendsto f u (𝓝 x)) : r.Bounded f :=
  (r.const (|x| + 1)).mono <| (h.abs.eventually_lt_const (lt_add_one _)).mono
    fun _ hi => hi.le.trans (le_abs_self _)

lemma Tiny.tendsto (hf : r.Tiny f) : Tendsto f u (𝓝 0) :=
  r.t_tendsto hf

lemma Tiny.bounded (hf : r.Tiny f) : r.Bounded f :=
  r.of_tendsto hf.tendsto

/-- Ordinary boundedness and convergence to zero. -/
def base (u : Ultrafilter I) [UL.Free u] : BareRate u where
  Bounded f := ∃ C, ∀ᶠ i in (u : Filter I), |f i| ≤ C
  Tiny f := Tendsto f u (𝓝 0)
  const c := ⟨|c|, Eventually.of_forall fun _ => le_rfl⟩
  b_add := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, (ha.and hb).mono fun _ h =>
    (abs_add_le ..).trans (add_le_add h.1 h.2)⟩
  b_mul := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, (ha.and hb).mono fun _ h =>
    (abs_mul ..).le.trans (mul_le_mul h.1 h.2 (abs_nonneg _) ((abs_nonneg _).trans h.1))⟩
  b_mono := fun ⟨a, ha⟩ h => ⟨a, (h.and ha).mono fun _ hi => hi.1.trans hi.2⟩
  t_add := fun hf hg => by simpa using hf.add hg
  t_mul := by
    rintro f g hf ⟨a, ha⟩
    obtain ⟨x, -, hx⟩ :=
      (isCompact_Icc (a := -a) (b := a)).ultrafilter_le_nhds' (u.map g)
        (ha.mono fun _ hi => abs_le.mp hi)
    simpa using hf.mul (show Tendsto g u (𝓝 x) from hx)
  t_mono := fun hf h => (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h
      ((tendsto_zero_iff_abs_tendsto_zero _).mp hf))
  t_tendsto := id
  exists_pos := by
    obtain ⟨n, hn⟩ := UL.Free.exists_tendsto (U := u)
    exact ⟨fun i => 1 / (n i + 1), tendsto_one_div_add_atTop_nhds_zero_nat.comp hn,
      fun _ => by positivity⟩
  diagonal := by
    intro P e hP he
    obtain ⟨d, hd, h⟩ := UL.diagonal (U := u)
      (P := fun n i => P n i ∧ |e n i| ≤ 1 / (n + 1))
      (fun n => (hP n).and (((tendsto_zero_iff_abs_tendsto_zero _).mp
        (he n)).eventually_le_const (by positivity)))
    exact ⟨d, hd, h.mono fun _ hi => hi.1, (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
        (h.mono fun _ hi => hi.2) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd))⟩

lemma base_bounded [UL.Free u] :
    (base u).Bounded f ↔ ∃ C, ∀ᶠ i in (u : Filter I), |f i| ≤ C :=
  Iff.rfl

lemma base_tiny [UL.Free u] :
    (base u).Tiny f ↔ Tendsto f u (𝓝 0) :=
  Iff.rfl

variable {J : I → Type*} {v : ∀ i, Ultrafilter (J i)}

/-- Prepending another (countably incomplete) ultrafilter. -/
def sum (u : Ultrafilter I) [UL.Free u] (r : ∀ i, BareRate (v i)) :
    BareRate (uSum u v) where
  Bounded f := ∀ᶠ i in (u : Filter I), (r i).Bounded fun j => f ⟨i, j⟩
  Tiny f := ∀ᶠ i in (u : Filter I), (r i).Tiny fun j => f ⟨i, j⟩
  const c := Eventually.of_forall fun i => (r i).const c
  b_add := fun hf hg => (hf.and hg).mono fun _ h => h.1.add h.2
  b_mul := fun hf hg => (hf.and hg).mono fun _ h => h.1.mul h.2
  b_mono := fun hf hg => (hf.and (eventually_uSum.mp hg)).mono fun _ h => h.1.mono h.2
  t_add := fun hf hg => (hf.and hg).mono fun _ h => h.1.add h.2
  t_mul := fun hf hg => (hf.and hg).mono fun _ h => h.1.mul h.2
  t_mono := fun hf hg => (hf.and (eventually_uSum.mp hg)).mono fun _ h => h.1.mono h.2
  t_tendsto := fun hf => tendsto_uSum (hf.mono fun _ h => h.tendsto) tendsto_const_nhds
  exists_pos := by
    choose f hf hp using fun i => (r i).exists_pos
    exact ⟨fun x => f x.1 x.2, Eventually.of_forall hf, fun _ => hp ..⟩
  diagonal := by
    intro P e hP he
    obtain ⟨d, hd, h⟩ := UL.diagonal (U := u)
      (fun n => (eventually_uSum.mp (hP n)).and (he n))
    exact ⟨_, hd.comp tendsto_uSum_fst,
      eventually_uSum.mpr (h.mono fun _ hi => hi.1), h.mono fun _ hi => hi.2⟩

lemma sum_bounded [UL.Free u] {r : ∀ i, BareRate (v i)} {f} :
    (sum u r).Bounded f ↔ ∀ᶠ i in (u : Filter I), (r i).Bounded fun j => f ⟨i, j⟩ :=
  Iff.rfl

lemma sum_tiny [UL.Free u] {r : ∀ i, BareRate (v i)} {f} :
    (sum u r).Tiny f ↔ ∀ᶠ i in (u : Filter I), (r i).Tiny fun j => f ⟨i, j⟩ :=
  Iff.rfl

end BareRate
end OAI.NumberTheory.BSD
