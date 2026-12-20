module

public import OAI.NumberTheory.BSD.C11.C.GrLim.Defs

/-!
# Elementary consequences

Coordinate operations work elementwise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.GrLim

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open Filter
open scoped Topology

variable {C : ℕ → Stage} {D : Stage} {X : ∀ n, (C n).Obj} {W : D.Obj}
variable {G : GrLim X W} {ι κ : Type} [Finite ι] [Finite κ]
variable {a : ∀ n, ((C n).copies ι (X n)).Cut} {b : ∀ n, ((C n).copies κ (X n)).Cut}

lemma Stable.mem {e : W.End} (he : G.Stable e)
    {x : D.copies ι W} (hx : x ∈ G.cut a) :
    (fun i => e (x i)) ∈ G.cut a :=
  Hom.map_le.mp (he a) hx

namespace Good

variable {K : Type*} [Semiring K] {u : Ultrafilter ℕ}
variable {k₀ : ∀ n, (C n).Scalars K} {k : D.Scalars K}
variable (h : G.Good u k₀ k)
include h

lemma tendsto_vol : Tendsto (fun n => (X n).vol) u (𝓝 W.vol) := by
  have ht := h.tendsto_len (ι := Unit) (fun _ => ⊤)
  rw [h.top] at ht
  simpa [vol_pi] using ht

lemma len_eq {r : ℝ} (ha : ∀ n, len (a n) = r) :
    len (G.cut a) = r :=
  tendsto_nhds_unique (h.tendsto_len a) (by simp [ha])

lemma len_smul {r : ℝ} (ha : ∀ n, len (a n) = (X n).vol * r) :
    len (G.cut a) = W.vol * r :=
  tendsto_nhds_unique (h.tendsto_len a) (by simpa only [ha] using h.tendsto_vol.mul_const r)

lemma matrix_mem (M : Matrix κ ι K)
    (hab : ∀ n, ∀ x ∈ a n, (X n).matrix ((k₀ n).map _) M x ∈ b n) :
    ∀ x ∈ G.cut a, W.matrix (k.map _) M x ∈ G.cut b := by
  have hmap := h.matrix M (a := a) (b := b)
    (fun n => Hom.map_le.mpr fun x hx => hab n x hx)
  exact fun _ hx => Hom.map_le.mp hmap hx

lemma partial_mem (p : κ → Prop) [DecidablePred p] (f : ∀ j, p j → ι) (c : κ → K)
    (hab : ∀ n, ∀ x ∈ a n, (fun j =>
      if hj : p j then (k₀ n).map (X n) (c j) (x (f j hj)) else 0) ∈ b n) :
    ∀ x ∈ G.cut a, (fun j =>
      if hj : p j then k.map W (c j) (x (f j hj)) else 0) ∈ G.cut b := by
  classical
  let M : Matrix κ ι K := fun j i =>
    if hj : p j then (if f j hj = i then c j else 0) else 0
  have heq (D' : Stage) (V : D'.Obj) (k' : D'.Scalars K) (x : D'.copies ι V) :
      V.matrix (k'.map _) M x =
      (fun j => if hj : p j then k'.map V (c j) (x (f j hj)) else 0) := by
    cases nonempty_fintype ι
    funext j
    rw [matrix_apply]
    by_cases hj : p j
    · rw [Finset.sum_eq_single (f j hj)]
      · simp [M, hj]
      · intro i _ hi
        simp [M, hj, Ne.symm hi]
      · simp
    · simp [M, hj]
  simpa only [heq] using h.matrix_mem (a := a) (b := b) M (by simpa only [heq] using hab)

lemma smul_restrict_mem (f : κ → ι) (c : κ → K)
    (hab : ∀ n, ∀ x ∈ a n, (fun j => (k₀ n).map (X n) (c j) (x (f j))) ∈ b n) :
    ∀ x ∈ G.cut a, (fun j => k.map W (c j) (x (f j))) ∈ G.cut b := by
  simpa using h.partial_mem (a := a) (b := b) (fun _ => True)
    (fun j _ => f j) c (by simpa using hab)

lemma restrict_mem (f : κ → ι)
    (hab : ∀ n, ∀ x ∈ a n, (fun j => x (f j)) ∈ b n) :
    ∀ x ∈ G.cut a, (fun j => x (f j)) ∈ G.cut b := by
  simpa using h.smul_restrict_mem (a := a) (b := b) f (fun _ => 1) (by simpa using hab)

lemma mono {a' : ∀ n, ((C n).copies ι (X n)).Cut}
    (hab : ∀ n, a n ≤ a' n) :
    G.cut a ≤ G.cut a' :=
  fun x hx => h.restrict_mem (a := a) (b := a') id (fun n _ hy => hab n hy) x hx

omit h in
private lemma mem_of_eq {S : Stage} {Y : S.Obj} {x y : Y} {U : Y.Cut}
    (hy : y ∈ U) (hxy : x = y) : x ∈ U :=
  hxy ▸ hy

lemma mem_sigma {J : ι → Type} [∀ i, Finite (J i)]
    (a : ∀ i n, ((C n).copies (J i) (X n)).Cut) (e : (Σ i, J i) ≃ κ)
    (hab : ∀ n x, x ∈ b n ↔ ∀ i, (fun j => x (e ⟨i, j⟩)) ∈ a i n)
    (x : D.copies κ W) :
    x ∈ G.cut b ↔ ∀ i, (fun j => x (e ⟨i, j⟩)) ∈ G.cut (a i) := by
  classical
  constructor
  · intro hx i
    exact h.restrict_mem (a := b) (b := a i) _ (fun n y hy => (hab n y).mp hy i) x hx
  · intro hx
    cases nonempty_fintype ι
    let xi (i : ι) : D.copies κ W :=
      fun k => if (e.symm k).1 = i then x k else 0
    have sum : ∑ i, xi i = x := by
      funext j
      change eval _ j (∑ i, xi i) = _
      rw [map_sum]
      simp [xi]
    rw [← sum]
    apply (G.cut b).sg.sum_mem
    intro i _
    let f (j : κ) (h : (e.symm j).1 = i) : J i := h ▸ (e.symm j).2
    have he (j : κ) (h : (e.symm j).1 = i) : e ⟨i, f j h⟩ = j := by
      subst i
      exact e.apply_symm_apply j
    have pm := h.partial_mem (a := a i) (b := b) (fun j => (e.symm j).1 = i) f
      (fun _ => 1)
    simp only [map_one] at pm
    suffices ∀ n, ∀ y ∈ a i n,
        (fun j => if h : (e.symm j).1 = i then y (f j h) else 0) ∈ b n by
      refine mem_of_eq (pm this _ (hx i)) ?_
      funext j
      simp [xi]
      split
      · exact congrArg (fun u => x u) (he _ _).symm
      · rfl
    intro n y hy
    apply (hab _ _).mpr
    intro i'
    by_cases h' : i' = i
    · subst i'
      have hf (j : J i) (h) : f (e ⟨i, j⟩) h = j :=
        eq_of_heq (Sigma.mk.inj (e.injective (he _ h))).2
      refine mem_of_eq hy ?_
      funext j
      rw [dite_eq_left (by simp), hf]
    · refine mem_of_eq (a i' n).zero_mem ?_
      funext j
      rw [dite_eq_right (by simpa using h')]
      rfl

lemma map_eq [D.Strict] (M : Matrix κ ι K)
    (hM : Function.Injective (W.matrix (k.map _) M))
    (a : ∀ n, ((C n).copies ι (X n)).Cut) :
    G.cut (fun n => ((X n).matrix ((k₀ n).map _) M).map (a n)) =
      (W.matrix (k.map _) M).map (G.cut a) := by
  let b n := ((X n).matrix ((k₀ n).map _) M).map (a n)
  have hle := h.matrix M (a := a) (b := b) (fun _ => le_rfl)
  symm
  refine eq_of_len_eq hle (le_antisymm (len_mono hle) ?_)
  rw [Hom.len_map_of_injective hM]
  refine le_of_tendsto_of_tendsto' (h.tendsto_len b) (h.tendsto_len a) ?_
  intro n
  rw [← ((X n).matrix ((k₀ n).map _) M).rank (a n)]
  exact le_add_of_nonneg_right (Cut.len_nonneg _)

lemma range_eq [D.Strict] (M : Matrix κ ι K)
    (hM : Function.Injective (W.matrix (k.map _) M)) :
    G.cut (fun n => ((X n).matrix ((k₀ n).map _) M).range) =
      (W.matrix (k.map _) M).range := by
  rw [show (W.matrix (k.map _) M).range = (W.matrix (k.map _) M).map ⊤ from rfl,
    ← h.top, ← h.map_eq M hM]
  rfl

end BSD.C11.GrLim.Good
