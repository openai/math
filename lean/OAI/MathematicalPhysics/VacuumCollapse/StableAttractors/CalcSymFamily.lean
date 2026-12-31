module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

/-!
# Parametrized symbol estimates

Symbol estimates (`Sym`, `Drift`) in parameters × fiber with a mask restricting
**just the parameter directions**: the mask `M` on parameter axes lifts to
`M.left` (ignore all fiber indices in a differentiation word). For example,
to count at most one derivative in a particular costly parameter direction.
Pullback by fiber maps thus costs no restriction of mask:

* `extra`: add dummy fiber variables;
* `graph`: restrict to graph of a function of the parameters;
* `fiber`: substitute fiber variables by a function of parameters and
  new fiber variables;
* `pd_fiber`: vertical partial derivative;
* `insert`: dummy variables between parameters and fiber.

Substitutions must satisfy the corresponding `Fits` hypothesis to respect
costs. For the mask we use `comp_mask`, tagging the axes of the parameters
and noting that our maps all satisfy `Tied` since they fix the parameters.

Cf. `liftLeft`: an alternative to `extra`, using axis-aligned
maps rather than the general composition results; here we derive the simple
special case together with the other parameter results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

variable {ι κ μ γ : Type}

namespace Mask

abbrev base : (ι ⊕ κ) → Option ι := Sum.elim some (fun _ => none)

lemma via_some (m : Mask ι) : m.via some = m := ext fun _ => by simp [mem_via]

set_option backward.isDefEq.respectTransparency.types false in
lemma snoc_left {m : Mask ι} (w : List (ι ⊕ κ)) (j : κ) :
    (w ++ [.inr j]) ∈ m.left ↔ w ∈ m.left := by
  simp [left, mem_via, List.filterMap_append]

lemma via_left (m : Mask γ) (a : ι → Option γ) :
    (m.via a).left = m.via (Sum.elim a (fun _ : κ => none)) := by
  ext w
  simp only [left, mem_via, List.filterMap_filterMap]
  apply eq_iff_iff.mp
  congr 2
  funext i
  cases i <;> rfl

end Mask

namespace Gauge

open Mask

variable {P X Y E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X κ]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℋ P} {x : ℋ X} {z : ℋ (P × X)}

namespace Tied

variable {a : ι → Option γ} {b : κ → Option γ} {d : μ → Option γ}
  {f : ℋ (P → X)} {g : ℋ (P → Y)}

-- Pull a zero component back through a projection, even without
-- differentiability (we state `Tied.prodMk` without UC assumptions).

private lemma zero_pd (L : E →L[ℝ] X) (u : P → E) {q : P} {i : ι} {j : κ}
    (h : Axes.coord j (pd i (L ∘ u) q) = 0) :
    Axes.coord j (L (pd i u q)) = 0 := by
  by_cases hd : DifferentiableAt ℝ u q
  · rw [← pd_clm i _ hd]
    exact h
  · simp [pd, fderiv_zero_of_not_differentiableAt hd]

lemma prodMk (hf : Tied a b f p) (hg : Tied a d g p) :
    Tied a (Sum.elim b d) (fun q => (f q, g q)) p := by
  rintro i (j | j) hn he
  · evt [hf i j hn he] with h
    exact h.mono fun _ hq => zero_pd (.fst ℝ X Y) (fun q => (f q, g q)) hq
  · evt [hg i j hn he] with h
    exact h.mono fun _ hq => zero_pd (.snd ℝ X Y) (fun q => (f q, g q)) hq

lemma untagged : Tied a (fun _ => none) f p := fun _ _ h => (h rfl).elim

lemma linear (L : P →L[ℝ] X)
    (h : ∀ i j, b j ≠ none → a i ≠ b j → Axes.coord j (L (axis P i)) = 0) :
    Tied a b L p := by
  intro i j hj he
  evt []
  simp [pd, h i j hj he]

-- Special case: the linear map just picks components.

private lemma projection (j : κ → ι) (L : P →L[ℝ] X)
    (h : ∀ t q, Axes.coord t (L q) = Axes.coord (j t) q) :
    Tied a (a ∘ j) L p :=
  linear L fun i t _ e => by
    classical
    have hne : j t ≠ i := fun he => e (congrArg _ he.symm)
    rw [h]
    simp [hne]

lemma id : Tied a a (fun q => q) p :=
  projection (fun i => i) (.id ℝ P) (fun _ _ => rfl)

lemma fst : Tied (Sum.elim a b) a Prod.fst z :=
  projection Sum.inl (.fst ℝ P X) (fun _ _ => rfl)

lemma snd : Tied (Sum.elim a b) b Prod.snd z :=
  projection Sum.inr (.snd ℝ P X) (fun _ _ => rfl)

lemma fst_fst {z : ℋ ((P × X) × Y)} :
    Tied (Sum.elim (Sum.elim a b) d) a (fun q => q.1.1) z :=
  projection (Sum.inl ∘ Sum.inl)
    ((ContinuousLinearMap.fst ℝ P X).comp (.fst ℝ _ Y)) (fun _ _ => rfl)

end Tied

variable {G : Gauge} {k l : ℕ∞} {M : Mask ι} {M' : Mask (ι ⊕ κ)}
  {c : ℋ (ι → ℝ)} {d : ℋ (κ → ℝ)} {e : ℋ (μ → ℝ)}
  {s : ℋ ℝ}

namespace Fits

lemma fst_proj : G.Fits k Prod.fst z (Sum.elim c d) c M' := by
  have h : G.Fits k (fun q => q) z (Sum.elim c d) (Sum.elim c d) M' := id
  exact of_scaled (h.uc.clm (.fst ℝ P X)) fun j => h.scaled (.inl j)

lemma snd_proj : G.Fits k Prod.snd z (Sum.elim c d) d M' := by
  have h : G.Fits k (fun q => q) z (Sum.elim c d) (Sum.elim c d) M' := id
  exact of_scaled (h.uc.clm (.snd ℝ P X)) fun j => h.scaled (.inr j)

end Fits

namespace Drift

lemma extra [Fintype ι] {f : ℋ (P → E)}
    (hf : G.Drift k f p c s M) (x : ℋ X) (d : ℋ (κ → ℝ)) :
    G.Drift k (fun z => f z.1) (p, x) (Sum.elim c d) s M.left := by
  rw [← M.via_some] at hf
  exact comp_mask (f := Prod.fst) (a := base) hf Fits.fst_proj Tied.fst

lemma graph [Fintype ι] [Fintype κ] {f : ℋ (P × X → E)} {g : ℋ (P → X)}
    (hf : G.Drift k f (p, g p) (Sum.elim c d) s M.left)
    (hg : G.Fits k g p c d M) :
    G.Drift k (fun q => f (q, g q)) p c s M := by
  rw [← M.via_some] at hg ⊢
  exact comp_mask (f := fun q => (q, g q)) hf (Fits.id.prodMk hg) (Tied.id.prodMk Tied.untagged)

lemma fiber [Fintype ι] [Fintype μ] {f : ℋ (P × Y → E)} {g : ℋ (P × X → Y)}
    (hf : G.Drift k f (p, g (p, x)) (Sum.elim c e) s M.left)
    (hg : G.Fits k g (p, x) (Sum.elim c d) e M.left) :
    G.Drift k (fun z => f (z.1, g z)) (p, x) (Sum.elim c d) s M.left :=
  comp_mask (f := fun z : P × X => (z.1, g z)) hf (Fits.fst_proj.prodMk hg)
    (Tied.fst.prodMk Tied.untagged)

lemma pd_fiber {f : ℋ (P × X → E)}
    (hf : G.Drift k f (p, x) (Sum.elim c d) s M.left)
    (j : κ) (hl : l + 1 ≤ k) :
    G.Sym l (fun z => StableAttractors.pd j (fun y => f (z.1, y)) z.2) (p, x) (Sum.elim c d) (s * d j) M.left := by
  refine (hf.pd_mask (.inr j) hl (fun w hw => (snoc_left _ _).mpr hw)).congr ?_
  evt [hf.uc.ev_one (le_add_self.trans hl)] with h
  filter_upwards [h.ev_nat] with z hz
  exact (pd_inr j hz.diff1).symm

lemma insert [Fintype ι] [Fintype κ] [Fintype μ] {f : ℋ (P × Y → E)} {y : ℋ Y}
    (hf : G.Drift k f (p, y) (Sum.elim c e) s M.left)
    (x : ℋ X) (d : ℋ (κ → ℝ)) :
    G.Drift k (fun q => f (q.1.1, q.2)) ((p, x), y) (Sum.elim (Sum.elim c d) e) s M.left.left := by
  rw [via_left]
  exact comp_mask (f := fun q : (P × X) × Y => (q.1.1, q.2)) hf
    ((Fits.fst_proj.comp Fits.fst_proj).prodMk Fits.snd_proj) (Tied.fst_fst.prodMk Tied.untagged)

end Drift

namespace Sym

lemma extra [Fintype ι] {f : ℋ (P → E)}
    (hf : G.Sym k f p c s M) (x : ℋ X) (d : ℋ (κ → ℝ)) :
    G.Sym k (fun z => f z.1) (p, x) (Sum.elim c d) s M.left :=
  (hf.drift.extra x d).sym hf.val

lemma graph [Fintype ι] [Fintype κ] {f : ℋ (P × X → E)} {g : ℋ (P → X)}
    (hf : G.Sym k f (p, g p) (Sum.elim c d) s M.left)
    (hg : G.Fits k g p c d M) :
    G.Sym k (fun q => f (q, g q)) p c s M :=
  (hf.drift.graph hg).sym hf.val

lemma fiber [Fintype ι] [Fintype μ] {f : ℋ (P × Y → E)} {g : ℋ (P × X → Y)}
    (hf : G.Sym k f (p, g (p, x)) (Sum.elim c e) s M.left)
    (hg : G.Fits k g (p, x) (Sum.elim c d) e M.left) :
    G.Sym k (fun z => f (z.1, g z)) (p, x) (Sum.elim c d) s M.left :=
  (hf.drift.fiber hg).sym hf.val

lemma pd_fiber {f : ℋ (P × X → E)}
    (hf : G.Sym k f (p, x) (Sum.elim c d) s M.left)
    (j : κ) (hl : l + 1 ≤ k) :
    G.Sym l (fun z => StableAttractors.pd j (fun y => f (z.1, y)) z.2) (p, x) (Sum.elim c d) (s * d j) M.left :=
  hf.drift.pd_fiber j hl

lemma insert [Fintype ι] [Fintype κ] [Fintype μ] {f : ℋ (P × Y → E)} {y : ℋ Y}
    (hf : G.Sym k f (p, y) (Sum.elim c e) s M.left)
    (x : ℋ X) (d : ℋ (κ → ℝ)) :
    G.Sym k (fun q => f (q.1.1, q.2)) ((p, x), y) (Sum.elim (Sum.elim c d) e) s M.left.left :=
  (hf.drift.insert x d).sym hf.val

end Sym

end Gauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
