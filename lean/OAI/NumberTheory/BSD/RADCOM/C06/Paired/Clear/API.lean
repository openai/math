module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Defs

import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Cheap families in a neutral ambient

Finite lattice closure for cheap and almost-cheap families. The
normalization factor is allowed to vary freely; no bound on rank
is required here.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Paired
open Filter Topology Sheet Coh OAI.NumberTheory.HeckeWeil.AR
variable {W : Coh} {L : Filter ℕ} {r : ℕ → ℝ} {A : ℕ → W.C.Ob}
variable {X Y : ℕ → W.G.Cut}

/-- A neutral ambient with positive normalizing factors. -/
structure Floor (L : Filter ℕ) (r : ℕ → ℝ) (A : ℕ → W.C.Ob) : Prop where
  pos : ∀ᶠ i in L, 0 < r i
  neutral : ∀ᶠ i in L, W.Neutral (A i)

lemma AlmostCheap.congr (h : AlmostCheap L r A X) (e : X =ᶠ[L] Y) :
    AlmostCheap L r A Y := by
  intro ε hε
  obtain ⟨Z,c,d⟩ := h ε hε
  refine ⟨Z,c,?_⟩
  filter_upwards [d,e] with i di ei
  rwa [← ei]

namespace Cheap

lemma congr (h : Cheap L r A X) (e : X =ᶠ[L] Y) :
    Cheap L r A Y where
  reg := by
    filter_upwards [h.reg,e] with i x ei
    rwa [← ei]
  tends := by
    apply h.tends.congr'
    filter_upwards [e] with i ei
    rw [ei]

lemma almost (h : Cheap L r A X) : AlmostCheap L r A X :=
  fun _ he => ⟨_, h, .of_forall fun _ => by simpa using he.le⟩

lemma of_lower (a : Floor L r A)
    {b : ℕ → ℝ} (t : Tendsto b L (𝓝 0))
    (h : ∀ᶠ i in L, W.Reg (A i) (X i) ∧ b i ≤ W.deg (A i) (X i) / r i) :
    Cheap L r A X where
  reg := h.mono fun _ h => h.1
  tends := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds
      (h.mono fun _ h => h.2) ?_
    filter_upwards [a.pos, a.neutral, h] with i p n x
    exact div_nonpos_of_nonpos_of_nonneg (n.le x.1) p.le

lemma bot (a : Floor L r A) : Cheap L r A (fun _ => ⊥) := by
  apply of_lower a tendsto_const_nhds
  filter_upwards [a.neutral] with i n
  exact ⟨n.bundle.reg_bot, by simp [n.bundle.deg_bot]⟩

lemma full (a : Floor L r A) : Cheap L r A (fun i => (W.η.ob (A i)).full) := by
  apply of_lower a tendsto_const_nhds
  filter_upwards [a.neutral] with i n
  exact ⟨n.bundle.reg_full, by simp [n.eq]⟩

lemma inf (x : Cheap L r A X) (y : Cheap L r A Y) (a : Floor L r A) :
    Cheap L r A (fun i => X i ⊓ Y i) := by
  have s := x.tends.add y.tends
  rw [add_zero] at s
  apply of_lower a s
  filter_upwards [x.reg, y.reg, a.pos, a.neutral] with i u v p n
  refine ⟨u.inf v, ?_⟩
  rw [← add_div]
  gcongr
  exact (W.supermod u v).trans (add_le_of_nonpos_right (n.le (u.sup v)))

lemma sup (x : Cheap L r A X) (y : Cheap L r A Y) (a : Floor L r A) :
    Cheap L r A (fun i => X i ⊔ Y i) := by
  have s := x.tends.add y.tends
  rw [add_zero] at s
  apply of_lower a s
  filter_upwards [x.reg, y.reg, a.pos, a.neutral] with i u v p n
  refine ⟨u.sup v, ?_⟩
  rw [← add_div]
  gcongr
  exact (W.supermod u v).trans (add_le_of_nonpos_left (n.le (u.inf v)))

lemma finset_inf' (a : Floor L r A)
    {ι : Type*} {s : Finset ι} {Z : ι → ℕ → W.G.Cut} (hne : s.Nonempty)
    (h : ∀ j ∈ s, Cheap L r A (Z j)) :
    Cheap L r A (fun i => s.inf' hne (fun j => Z j i)) := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton j =>
    simpa using h j (by simp)
  | cons j s hj hs ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at h
    simp only [Finset.inf'_cons hs]
    exact h.1.inf (ih h.2) a

end Cheap

namespace AlmostCheap

private lemma both (f : W.G.Cut → W.G.Cut → W.G.Cut)
    (lip : ∀ x y z w, dist (f x y) (f z w) ≤ dist x z + dist y w)
    (op : ∀ {X Y}, Cheap L r A X → Cheap L r A Y → Floor L r A →
      Cheap L r A (fun i => f (X i) (Y i)))
    (x : AlmostCheap L r A X) (y : AlmostCheap L r A Y) (a : Floor L r A) :
    AlmostCheap L r A (fun i => f (X i) (Y i)) := by
  intro ε he
  obtain ⟨Z,c,d⟩ := x (ε/2) (by positivity)
  obtain ⟨V,c',d'⟩ := y (ε/2) (by positivity)
  refine ⟨_, op c c' a, ?_⟩
  filter_upwards [a.pos,d,d'] with i p l m
  apply le_trans (div_le_div_of_nonneg_right (lip ..) p.le)
  rw [add_div]
  exact (add_le_add l m).trans (add_halves ε).le

lemma inf (x : AlmostCheap L r A X) (y : AlmostCheap L r A Y) (a : Floor L r A) :
    AlmostCheap L r A (fun i => X i ⊓ Y i) :=
  both (· ⊓ ·) dist_inf_le Cheap.inf x y a

lemma sup (x : AlmostCheap L r A X) (y : AlmostCheap L r A Y) (a : Floor L r A) :
    AlmostCheap L r A (fun i => X i ⊔ Y i) :=
  both (· ⊔ ·) dist_sup_le Cheap.sup x y a

lemma finset_sup (a : Floor L r A)
    {ι : Type*} {s : Finset ι} {Z : ι → ℕ → W.G.Cut}
    (h : ∀ j ∈ s, AlmostCheap L r A (Z j)) :
    AlmostCheap L r A (fun i => s.sup (fun j => Z j i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Cheap.bot a).almost
  | insert j s hj ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    simp only [Finset.sup_insert]
    exact h.1.sup (ih h.2) a

end AlmostCheap
end OAI.NumberTheory.BSD.RADCOM.Paired
