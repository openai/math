module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Endpoint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Iso

/-!
Port reconfigurations and kernel transformations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

namespace Caps

def pull (c : Caps) (g : Var → Var) : Caps := (c.1 ∘ g, c.2 ∘ g)

def merge (S : Finset Var) (a b : Caps) : Caps :=
  (S.piecewise a.1 b.1, S.piecewise a.2 b.2)

lemma surjective_pull (e : Equiv.Perm Var) :
    Function.Surjective (fun c : Caps ↦ pull c e) := by
  exact fun c ↦ ⟨pull c e.symm, by ext; all_goals simp [pull]⟩

end Caps

namespace Frame

variable (f : Frame s)
variable (M : Osc p L) (d : Penalty) (c : Caps)

lemma kernel_empty (l : L) (i : s.ι)
    (y : f.Indices ∅ c.2 i) (x : f.Indices ∅ c.1 i) (P : Poly p Var) :
    f.kernel .empty c l i y x P = P.coeff 0 := by
  have hy : f.foot ∅ c.2 i y = 0 := On.eq_zero (by simpa using f.foot_on ∅ c.2 i y)
  have hx : f.foot ∅ c.1 i x = 0 := On.eq_zero (by simpa using f.foot_on ∅ c.1 i x)
  change Osc.empty.extract l (f.foot ∅ c.2 i y) (f.foot ∅ c.1 i x) P = _
  rw [hy, hx, Osc.extract_zero]

lemma kernel_shift (t : ℝ) (l : L) :
    f.kernel (M.shift t) c l = f.kernel M c l := by
  funext i y x
  unfold kernel
  rw [Osc.shift_extract]
  rfl

lemma kernel_rename (e : Equiv.Perm Var) :
    ∃ (u : Iso (f.lhs (M.rename e) d c) (f.lhs M (d ∘ e) (c.pull e)))
      (v : Iso (f.rhs (M.rename e) d c) (f.rhs M (d ∘ e) (c.pull e))),
      ∀ l i y x (P : Poly p Var),
      f.kernel (M.rename e) c l i y x (MvPolynomial.rename e P) =
        f.kernel M (c.pull e) l i (v.row i y) (u.row i x) P := by
  refine ⟨f.renameIso M d c.1 true e, f.renameIso M d c.2 false e, ?_⟩
  intro l i y x P
  unfold kernel
  rw [f.foot_rename M d c.2 false e i y, f.foot_rename M d c.1 true e i x,
    Osc.rename_extract]
  rfl

def capIso (low : Bool) {n n' : Var → ℕ} (he : ∀ o ∈ M.dom, n o = n' o) :
    Iso (f.ports M d n low) (f.ports M d n' low) :=
  mkIso _ _ (.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun i j ↦ finCongr (congrArg (fun k ↦ k * f.k i + 1) (he _ j.2)))
    (fun _ _ _ ↦ rfl)

lemma foot_capIso (low : Bool) {n n' : Var → ℕ} (he : ∀ o ∈ M.dom, n o = n' o)
    (i : s.ι) (x : f.Indices M.dom n i) :
    f.foot M.dom n i x = f.foot M.dom n' i ((f.capIso M d low he).row i x) := by
  ext
  rw [foot_apply, foot_apply]
  split <;> rfl

variable {M} {M' : Osc p L}

lemma union_ports (hd : Disjoint M.dom M'.dom) (low : Bool)
    {n n₁ n₂ : Var → ℕ}
    (h₁ : ∀ o ∈ M.dom, n o = n₁ o)
    (h₂ : ∀ o ∈ M'.dom, n o = n₂ o) :
    ∃ u : Iso (f.ports (M.union M') d n low)
        (f.ports M d n₁ low ⊗ᵦ f.ports M' d n₂ low),
      ∀ i x, f.foot (M.union M').dom n i x =
        f.foot M.dom n₁ i (u.row i x).1 + f.foot M'.dom n₂ i (u.row i x).2 := by
  refine ⟨(f.unionIso M d n low M' hd).trans
    ((f.capIso M d low h₁).pair (f.capIso M' d low h₂)), ?_⟩
  intro i x
  rw [f.foot_union M d n low M' hd,
    f.foot_capIso M d low h₁, f.foot_capIso M' d low h₂]
  rfl

end Frame

namespace Caps

structure Agrees (S : Finset Var) (a b : Caps) : Prop where
  fst : ∀ o ∈ S, a.1 o = b.1 o
  snd : ∀ o ∈ S, a.2 o = b.2 o

lemma Agrees.refl {S : Finset Var} {a : Caps} : Agrees S a a :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma merge_left {S : Finset Var} {a b : Caps} : Agrees S (merge S a b) a :=
  ⟨fun _ h ↦ by simp [merge, h], fun _ h ↦ by simp [merge, h]⟩

lemma merge_right {S T : Finset Var} (h : Disjoint S T) {a b : Caps} :
    Agrees T (merge S a b) b :=
  ⟨fun _ ho ↦ by simp [merge, Finset.disjoint_right.mp h ho],
    fun _ ho ↦ by simp [merge, Finset.disjoint_right.mp h ho]⟩

end Caps

namespace Frame

variable (f : Frame s) (d : Penalty)
variable {M M' : Osc p L}

/-- Exact product kernel for disjoint union, up to row isomorphisms.
Use with common caps, or `Caps.merge` any two caps to get the union caps. -/
lemma kernel_union
    (hm : M.Valid) (hm' : M'.Valid) (hd : Disjoint M.dom M'.dom)
    {c a b : Caps} (h₁ : Caps.Agrees M.dom c a) (h₂ : Caps.Agrees M'.dom c b) :
    ∃ (u : Iso (f.lhs (M.union M') d c) (f.lhs M d a ⊗ᵦ f.lhs M' d b))
      (v : Iso (f.rhs (M.union M') d c) (f.rhs M d a ⊗ᵦ f.rhs M' d b)),
      ∀ l i y x (P Q : Poly p Var), Uses P M.dom → Uses Q M'.dom →
      f.kernel (M.union M') c l i y x (P * Q) =
        f.kernel M a l i (v.row i y).1 (u.row i x).1 P *
        f.kernel M' b l i (v.row i y).2 (u.row i x).2 Q := by
  obtain ⟨u, hu⟩ := f.union_ports d hd true h₁.fst h₂.fst
  obtain ⟨v, hv⟩ := f.union_ports d hd false h₁.snd h₂.snd
  refine ⟨u, v, ?_⟩
  intro l i y x P Q hp hq
  unfold kernel
  rw [hv, hu]
  exact Osc.extract_union l hm hm' hd hp hq (f.foot_on ..) (f.foot_on ..)
    (f.foot_on ..) (f.foot_on ..)

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
