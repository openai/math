module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Lovasz

/-!
Subadditivity of the Lovász extension for submodular costs, and the convolution layer formula for valuations.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
open Set Filter Topology MeasureTheory

variable {L : Type*} [Lattice L] [BoundedOrder L]
variable (f g : SimpleScore L) {a b : ℝ}

variable (D : L → ℝ) {s : Finset ℝ}

structure ClosedPred (p : L → Prop) : Prop where
  bot : p ⊥
  top : p ⊤
  inf {x y} : p x → p y → p (x ⊓ y)
  sup {x y} : p x → p y → p (x ⊔ y)

@[expose] def All (p : L → Prop) : Prop := ∀ a, p (f.level a)

namespace All

variable {f g} {p : L → Prop}

theorem strict (hf : f.All p) (a) : p (f.strict a) := by
  obtain ⟨b,hb⟩ := (f.right a).exists
  exact hb ▸ hf b

theorem bot (hf : f.All p) : p ⊥ :=
  let ⟨a,ha⟩ := f.separates; ha ▸ hf a

theorem top (hf : f.All p) : p ⊤ :=
  let ⟨a,ha⟩ := f.exhaustive; ha ▸ hf a

theorem inf (hp : ClosedPred p) (hf : f.All p) (hg : g.All p) : (f ⊓ g).All p :=
  fun _ => hp.inf (hf _) (hg _)

theorem sup (hp : ClosedPred p) (hf : f.All p) (hg : g.All p) : (f ⊔ g).All p :=
  fun _ => hp.sup (hf _) (hg _)

theorem add (hp : ClosedPred p) (hf : f.All p) (hg : g.All p) : (f + g).All p :=
  fun _ => level_add_induction p hp.bot (fun _ _ => hp.sup)
    (fun _ _ _ => hp.inf (hf _) (hg _))

end All

/-- Contraction of D across a layer, by differencing restrictions. -/
@[expose] def slab (a : ℝ) (x : L) := D (x ⊓ f.level a) - D (x ⊓ f.strict a)

@[simp] theorem slab_bot (a) : f.slab D a ⊥ = 0 := by simp [slab]

@[simp] theorem slab_top (a) : f.slab D a ⊤ = f.jump D a := by simp [slab,jump]

theorem sum_slab (hs : f.Grid s) (x : L) :
    ∑ a ∈ s, f.slab D a x = D x - D ⊥ := by
  simpa [slab,jump] using f.sum_jump (fun y => D (x ⊓ y)) hs

theorem sum_lovasz_slab (hs : f.Grid s) :
    ∑ a ∈ s, g.lovasz (f.slab D a) = g.lovasz D := by
  rw [← lovasz_sum_fn]
  simp_rw [sum_slab _ _ hs]
  simp [lovasz_sub_fn]

variable [IsModularLattice L]

section Submodular

omit [IsModularLattice L] in
private theorem level_split {a b t : ℝ} (h : a+b=t) :
    let F := f.level a
    let G := g.strict b
    let H := (f+g).level t
    let M := (f+g).strict t
    F ⊓ G ≤ M ∧ (H ⊓ F) ⊔ (H ⊓ G) = H ∧ (M ⊓ F) ⊔ (M ⊓ G) = M := by
  intro F G H M
  have hor (c d) (hcd : t ≤ c+d) :
      f.level c ≤ F ∨ g.level d ≤ G := by
    rcases le_or_gt a c with ha|ha
    · exact Or.inl (f.antitone ha)
    · exact Or.inr (g.level_le_strict (by linarith))
  have bound (W : L) (c d) (hcd : t ≤ c+d) (hW : f.level c ⊓ g.level d ≤ W) :
      f.level c ⊓ g.level d ≤ (W ⊓ F) ⊔ (W ⊓ G) := by
    rcases hor c d hcd with hF|hG
    · exact (le_inf hW (inf_le_left.trans hF)).trans le_sup_left
    · exact (le_inf hW (inf_le_right.trans hG)).trans le_sup_right
  exact ⟨inf_strict_right_le h.ge,
    le_antisymm (sup_le inf_le_left inf_le_left) (level_add_le_iff.mpr fun c d hcd =>
      bound H c d hcd (inf_le_level_add hcd)),
    le_antisymm (sup_le inf_le_left inf_le_left) (strict_add_le_iff.mpr fun c d hcd =>
      bound M c d hcd.le (inf_le_strict_add hcd))⟩

variable {p : L → Prop} (hp : ClosedPred p)
variable (hD : ∀ x y, p x → p y → D (x ⊓ y) + D (x ⊔ y) ≤ D x + D y)

include hp hD

private theorem split_cost {F G H M : L} (hMH : M ≤ H) (hfg : F ⊓ G ≤ M)
    (hsH : (H ⊓ F) ⊔ (H ⊓ G) = H) (hsM : (M ⊓ F) ⊔ (M ⊓ G) = M)
    (hF : p F) (hG : p G) (hH : p H) (hM : p M) :
    D H - D M ≤ (D (F ⊓ H) - D (F ⊓ M)) + (D (G ⊓ H) - D (G ⊓ M)) := by
  have h₁ := hD _ _ hM (hp.inf hH hF)
  rw [← inf_assoc,inf_eq_left.mpr hMH] at h₁
  have he : (M ⊔ (H ⊓ F)) ⊓ (H ⊓ G) = M ⊓ G := by
    have hs : M ⊔ (H ⊓ F) = (M ⊓ G) ⊔ (H ⊓ F) := by
      conv => lhs; lhs; rw [← hsM]
      rw [sup_comm (M ⊓ F),sup_assoc,sup_eq_right.mpr (inf_le_inf_right _ hMH)]
    rw [hs,sup_inf_assoc_of_le _ (inf_le_inf_right _ hMH)]
    exact sup_eq_left.mpr (le_inf ((inf_le_inf inf_le_right inf_le_right).trans hfg)
      (inf_le_right.trans inf_le_right))
  have h₂ := hD _ _ (hp.sup hM (hp.inf hH hF)) (hp.inf hH hG)
  rw [he,sup_assoc,hsH,sup_eq_right.mpr hMH] at h₂
  rw [inf_comm F,inf_comm F,inf_comm G,inf_comm G]
  linarith

theorem weighted_jump_le (hf : f.All p) (hg : g.All p) (t) :
    t * (f+g).jump D t ≤ f.lovasz ((f+g).slab D t) + g.lovasz ((f+g).slab D t) := by
  let K := (f+g).jump D t
  let E := (f+g).slab D t
  let E' (x : Lᵒᵈ) := E (OrderDual.ofDual x)
  have eb : E ⊥ = 0 := slab_bot ..
  have et : E ⊤ = K := slab_top ..
  have h : (g.op.shift t).lovasz (fun x => K - E' x) ≤ f.lovasz E := by
    refine lovasz_le ?_ ?_ fun a => ?_
    · change K - E ⊤ = _; rw [et,eb,sub_self]
    · change K - E ⊥ = _; rw [et,eb,sub_zero]
    rw [level_shift,level_op,sub_le_iff_le_add]
    obtain ⟨hfg,hsH,hsM⟩ := level_split f g (show a + -(a-t) = t by ring)
    exact split_cost D hp hD ((f+g).strict_le_level _) hfg hsH hsM
      (hf _) (hg.strict _) (hf.add hp hg _) ((hf.add hp hg).strict _)
  rw [lovasz_sub_fn,lovasz_const_fn,lovasz_shift,
    show E' ⊤ = 0 from eb,show E' ⊥ = K from et,
    show g.op.lovasz E' = _ from g.lovasz_op E] at h
  change t * K ≤ f.lovasz E + g.lovasz E
  linarith

theorem lovasz_add_le_on (hf : f.All p) (hg : g.All p) :
    (f+g).lovasz D ≤ f.lovasz D + g.lovasz D := by
  obtain ⟨s,hs⟩ := (f+g).exists_grid
  rw [← sum_weighted_jump _ _ hs, ← sum_lovasz_slab _ f _ hs,
    ← sum_lovasz_slab _ g _ hs, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => weighted_jump_le _ _ _ hp hD hf hg _

end Submodular

theorem lovasz_add_le (hD : ∀ x y, D (x ⊓ y) + D (x ⊔ y) ≤ D x + D y) :
    (f+g).lovasz D ≤ f.lovasz D + g.lovasz D :=
  lovasz_add_le_on f g D (p := fun _ => True) (by constructor <;> simp)
    (fun x y _ _ => hD x y) (fun _ => trivial) (fun _ => trivial)

section Modular
variable (hD : ∀ x y, D (x ⊓ y) + D (x ⊔ y) = D x + D y)
include hD

theorem lovasz_add : (f+g).lovasz D = f.lovasz D + g.lovasz D := by
  refine le_antisymm (lovasz_add_le f g D fun _ _ => (hD ..).le) ?_
  have h := lovasz_add_le f g (fun x => -D x) fun x y => by linarith [hD x y]
  rw [lovasz_neg_fn,lovasz_neg_fn,lovasz_neg_fn] at h
  linarith

omit hD [IsModularLattice L] in
theorem level_add_le_sup_strict_left {t} (hs : a+b ≤ t) :
    (f+g).level t ≤ f.strict a ⊔ g.level b :=
  level_add_le_iff.mpr fun c d hcd => by
    rcases lt_or_ge a c with ha|ha
    · exact inf_le_left.trans ((f.level_le_strict ha).trans le_sup_left)
    · exact inf_le_right.trans ((g.antitone (by linarith)).trans le_sup_right)

omit hD in
theorem layer_add (a t) :
    f.strict a ⊔ ((f+g).level t ⊓ f.level a) =
      f.strict a ⊔ (g.level (t-a) ⊓ f.level a) := by
  have he : a + (t-a) = t := by ring
  refine le_antisymm ?_ (sup_le_sup_left (le_inf ?_ inf_le_right) _)
  · rw [← sup_inf_assoc_of_le _ (f.strict_le_level a),
      ← sup_inf_assoc_of_le _ (f.strict_le_level a)]
    exact inf_le_inf (sup_le le_sup_left (level_add_le_sup_strict_left f g he.le)) le_rfl
  · rw [inf_comm]; exact inf_le_level_add he.ge

omit [IsModularLattice L] in
theorem slab_eq (a) (x) :
    f.slab D a x = D (f.strict a ⊔ (x ⊓ f.level a)) - D (f.strict a) := by
  have h := hD (f.strict a) (x ⊓ f.level a)
  rw [inf_left_comm,inf_eq_left.mpr (f.strict_le_level _)] at h
  unfold slab
  linarith

theorem slab_level_add (a t) :
    f.slab D a ((f+g).level t) = f.slab D a (g.level (t-a)) := by
  rw [slab_eq _ _ hD,slab_eq _ _ hD,layer_add]

theorem convolution (hs : f.Grid s) (t) :
    D ((f+g).level t) - D ⊥ = ∑ a ∈ s, f.slab D a (g.level (t-a)) := by
  rw [← sum_slab f D hs]
  exact Finset.sum_congr rfl fun _ _ => slab_level_add f g D hD _ _

end Modular
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
