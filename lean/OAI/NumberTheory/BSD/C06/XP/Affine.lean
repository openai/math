module

public import OAI.NumberTheory.BSD.C06.XP.Parts
public import OAI.NumberTheory.BSD.C06.Lex.WidthAffine

/-!
# Block sums of affine substitutions

`WidthAffine.IsSum c d`, `WidthAffine.IsAdd c₁ c₂ d`:
compatibility required for change of variables on external products.

For families of substitutions structured on partitions, this asks
that the total substitution `d` agree with the pieces: its matrix
is the sum, and so is its offset. On invalid weights there are no
requirements.

The partitions themselves are included as fields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

variable {ι : Type*} [Fintype ι]

namespace FParts

variable {s s' : ι → Scope} {t t' : Scope} {A : ι → Width}

theorem sumRealSubst (h : FParts s t) (hA : ∀ i, RealSubst (A i))
    (hr : ∀ i, (A i).Rows (s i)) :
    RealSubst (∑ i, A i) := by
  refine .glue fun x => ?_
  by_cases hx : x ∈ t
  · obtain ⟨i, hi⟩ := (h.mem _).mp hx
    exact ⟨_, hA i, h.sumRows_apply hr hi⟩
  · exact ⟨0, .zero, fun _ => h.sumRows hr hx⟩

theorem sumRoundSubst (h : FParts s t) (h' : FParts s' t')
    (hA : ∀ i, RoundSubst (A i)) (hs : ∀ i, (A i).On (s i) (s' i)) :
    RoundSubst (∑ i, A i) where
  toGoodSubst := h.sumGoodSubst (fun i => (hA i).toGoodSubst) (fun i => (hs i).1)
  adj := by
    rw [star_sum]
    exact h'.sumRealSubst (fun i => (hA i).adj) (fun i => (hs i).2.adj)
  norm := by
    intro x y dy hn
    have hr : ∀ i, (A i).Rows (s i) := fun i => (hs i).1
    have hx : x ∈ t := by_contradiction fun e => hn (h.sumRows hr e)
    obtain ⟨i, hi⟩ := (h.mem _).mp hx
    rw [h.sumRows_apply hr hi] at hn ⊢
    exact (hA i).norm dy hn

theorem sum_graph (h : FParts s t) (f : Axis → Axis) :
    (∑ i, graphW (s i) f) = graphW t f :=
  h.union ▸ (Finset.sum_biUnion (fun _ _ _ _ ne => h.disj ne)).symm

end FParts

namespace FParts₂

variable {s₁ s₂ s₁' s₂' t t' : Scope} {A₁ A₂ : Width}

theorem addRoundSubst (h : FParts₂ s₁ s₂ t) (h' : FParts₂ s₁' s₂' t')
    (hA₁ : RoundSubst A₁) (hA₂ : RoundSubst A₂)
    (hs₁ : A₁.On s₁ s₁') (hs₂ : A₂.On s₂ s₂') :
    RoundSubst (A₁ + A₂) := by
  have p : FParts (Bool.rec s₂ s₁) t := bool_iff.mpr h.swap
  have q : FParts (Bool.rec s₂' s₁') t' := bool_iff.mpr h'.swap
  have g := p.sumRoundSubst (A := Bool.rec A₂ A₁) q
    (by rintro (_|_) <;> assumption) (by rintro (_|_) <;> assumption)
  rw [Fintype.sum_bool] at g
  exact g

theorem add_graph (h : FParts₂ s₁ s₂ t) (f : Axis → Axis) :
    graphW s₁ f + graphW s₂ f = graphW t f :=
  h.union ▸ (Finset.sum_union h.disj).symm

end FParts₂

namespace WidthAffine

section Nary

variable {s : ι → Scope} {s' : ι → Scope} {t t' : Scope}
variable {c : ∀ i, WidthAffine (s i) (s' i)} {d : WidthAffine t t'}

variable (c) (d) in
/-- Compatibility of affine substitutions on a partition. -/
structure IsSum : Prop where
  src : FParts s t
  tgt : FParts s' t'
  A : d.A = ∑ i, (c i).A
  T : d.T = ∑ i, (c i).T

theorem IsSum.pull (e : IsSum c d) {W : ι → Width}
    (hW : ∀ i, (W i).In (s i)) :
    pullW d.A (∑ i, W i) = ∑ i, pullW (c i).A (W i) := by
  rw [e.A, e.src.sum_pullW (fun i => (c i).shape.1) hW]

theorem IsSum.wt (e : IsSum c d) {W : ι → Width}
    (hW : ∀ i, GoodWidthIn (s i) (W i)) :
    d.wt (∑ i, W i) = ∑ i, (c i).wt (W i) := by
  rw [d.wt_eq (e.src.sumGoodWidthIn hW), e.pull (fun i => (hW i).2), e.T, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => ((c i).wt_eq (hW i)).symm

theorem IsSum.trans (e : IsSum c d) {s'' : ι → Scope} {t'' : Scope}
    {c' : ∀ i, WidthAffine (s' i) (s'' i)} {d' : WidthAffine t' t''}
    (e' : IsSum c' d') :
    IsSum (fun i => (c i).trans (c' i)) (d.trans d') where
  src := e.src
  tgt := e'.tgt
  A := by
    simp only [trans_A, e.A, e'.A]
    exact (e.tgt.sum_mul_block (fun i => (c i).shape.2) (fun i => (c' i).shape.1)).symm
  T := by
    simp only [trans_T, e.T, e'.T]
    rw [e'.pull (fun i => (c i).valid.2), Finset.sum_add_distrib]

theorem IsSum.id (h : FParts s t) :
    IsSum (fun i => WidthAffine.id (s i)) (WidthAffine.id t) :=
  ⟨h, h, h.sum_proj.symm, by simp⟩

theorem IsSum.shift (h : FParts s t) {T : ι → Width}
    (hT : ∀ i, GoodWidthIn (s i) (T i)) :
    IsSum (fun i => WidthAffine.shift (hT i)) (WidthAffine.shift (h.sumGoodWidthIn hT)) :=
  ⟨h, h, h.sum_proj.symm, rfl⟩

theorem IsSum.linear (h : FParts s t) (h' : FParts s' t') {A : ι → Width}
    (hA : ∀ i, RoundSubst (A i)) (hs : ∀ i, (A i).On (s i) (s' i)) :
    IsSum (fun i => linear (hA i) (hs i))
      (linear (h.sumRoundSubst h' hA hs) (h.sumOn h' hs)) :=
  ⟨h, h', rfl, by simp⟩

theorem IsSum.rename (h : FParts s t) {f : Axis → Axis} (hf : Renames t f) :
    IsSum (fun i => rename (hf.mono (h.sub i))) (rename hf) :=
  ⟨h, h.image hf.inj, (h.sum_graph f).symm, by simp⟩

theorem IsSum.incl (h : FParts s t) (h' : FParts s' t')
    (hs : ∀ i, s i ⊆ s' i) (ht : t ⊆ t') :
    IsSum (fun i => incl (hs i)) (incl ht) :=
  ⟨h, h', h.sum_proj.symm, by simp⟩

theorem IsSum.proj (h : FParts s t) (h' : FParts s' t')
    (hs : ∀ i, s' i ⊆ s i) (ht : t' ⊆ t) :
    IsSum (fun i => proj (hs i)) (proj ht) :=
  ⟨h, h', h'.sum_proj.symm, by simp⟩

variable (c)

/-- A default affine substitution on the product, if one does not
need control outside the valid weights. -/
@[implicit_reducible] def blockSum (h : FParts s t) (h' : FParts s' t') :
    WidthAffine t t' :=
  ofAffine (h.sumGoodSubst (fun i => (c i).subst) (fun i => (c i).shape.1))
    (h.sumOn h' (fun i => (c i).shape)) (h'.sumGoodWidthIn (fun i => (c i).valid))

theorem isSum_blockSum (h : FParts s t) (h' : FParts s' t') :
    IsSum c (blockSum c h h') :=
  ⟨h, h', rfl, rfl⟩

end Nary

section Binary

variable {s₁ : Scope} {s₂ : Scope} {s₁' : Scope} {s₂' : Scope} {t t' : Scope}
variable {c₁ : WidthAffine s₁ s₁'} {c₂ : WidthAffine s₂ s₂'} {d : WidthAffine t t'}

variable (c₁ c₂) (d) in
/-- Compatibility of affine substitutions on a partition. -/
structure IsAdd : Prop where
  src : FParts₂ s₁ s₂ t
  tgt : FParts₂ s₁' s₂' t'
  A : d.A = c₁.A + c₂.A
  T : d.T = c₁.T + c₂.T

theorem IsAdd.pull (e : IsAdd c₁ c₂ d) {W₁ : Width} {W₂ : Width}
    (hW₁ : W₁.In s₁) (hW₂ : W₂.In s₂) :
    pullW d.A (W₁ + W₂) = pullW c₁.A W₁ + pullW c₂.A W₂ := by
  rw [e.A, e.src.add_pullW c₁.shape.1 c₂.shape.1 hW₁ hW₂]

theorem IsAdd.wt (e : IsAdd c₁ c₂ d) {W₁ : Width} {W₂ : Width}
    (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂) :
    d.wt (W₁ + W₂) = c₁.wt W₁ + c₂.wt W₂ := by
  rw [d.wt_eq (e.src.addGoodWidthIn hW₁ hW₂), e.pull hW₁.2 hW₂.2, e.T, c₁.wt_eq hW₁, c₂.wt_eq hW₂,
    add_add_add_comm]

theorem IsAdd.trans (e : IsAdd c₁ c₂ d) {s₁'' : Scope} {s₂'' : Scope} {t'' : Scope}
    {c₁' : WidthAffine s₁' s₁''} {c₂' : WidthAffine s₂' s₂''} {d' : WidthAffine t' t''}
    (e' : IsAdd c₁' c₂' d') :
    IsAdd (c₁.trans c₁') (c₂.trans c₂') (d.trans d') where
  src := e.src
  tgt := e'.tgt
  A := by
    simp only [trans_A, e.A, e'.A]
    exact (e.tgt.add_mul_block c₁.shape.2 c₂.shape.2 c₁'.shape.1 c₂'.shape.1).symm
  T := by
    simp only [trans_T, e.T, e'.T]
    rw [e'.pull c₁.valid.2 c₂.valid.2, add_add_add_comm]

theorem IsAdd.id (h : FParts₂ s₁ s₂ t) :
    IsAdd (WidthAffine.id s₁) (WidthAffine.id s₂) (WidthAffine.id t) :=
  ⟨h, h, h.add_proj.symm, by simp⟩

theorem IsAdd.shift (h : FParts₂ s₁ s₂ t) {T₁ : Width} {T₂ : Width}
    (hT₁ : GoodWidthIn s₁ T₁) (hT₂ : GoodWidthIn s₂ T₂) :
    IsAdd (WidthAffine.shift hT₁) (WidthAffine.shift hT₂) (WidthAffine.shift (h.addGoodWidthIn hT₁ hT₂)) :=
  ⟨h, h, h.add_proj.symm, rfl⟩

theorem IsAdd.linear (h : FParts₂ s₁ s₂ t) (h' : FParts₂ s₁' s₂' t') {A₁ : Width} {A₂ : Width}
    (hA₁ : RoundSubst A₁) (hA₂ : RoundSubst A₂) (hs₁ : A₁.On s₁ s₁') (hs₂ : A₂.On s₂ s₂') :
    IsAdd (linear hA₁ hs₁) (linear hA₂ hs₂)
      (linear (h.addRoundSubst h' hA₁ hA₂ hs₁ hs₂) (h.addOn h' hs₁ hs₂)) :=
  ⟨h, h', rfl, by simp⟩

theorem IsAdd.rename (h : FParts₂ s₁ s₂ t) {f : Axis → Axis} (hf : Renames t f) :
    IsAdd (rename (hf.mono h.left)) (rename (hf.mono h.right)) (rename hf) :=
  ⟨h, h.image hf.inj, (h.add_graph f).symm, by simp⟩

theorem IsAdd.incl (h : FParts₂ s₁ s₂ t) (h' : FParts₂ s₁' s₂' t')
    (hs₁ : s₁ ⊆ s₁') (hs₂ : s₂ ⊆ s₂') (ht : t ⊆ t') :
    IsAdd (incl hs₁) (incl hs₂) (incl ht) :=
  ⟨h, h', h.add_proj.symm, by simp⟩

theorem IsAdd.proj (h : FParts₂ s₁ s₂ t) (h' : FParts₂ s₁' s₂' t')
    (hs₁ : s₁' ⊆ s₁) (hs₂ : s₂' ⊆ s₂) (ht : t' ⊆ t) :
    IsAdd (proj hs₁) (proj hs₂) (proj ht) :=
  ⟨h, h', h'.add_proj.symm, by simp⟩

variable (c₁ c₂)

/-- A default affine substitution on the product, if one does not
need control outside the valid weights. -/
@[implicit_reducible] def blockAdd (h : FParts₂ s₁ s₂ t) (h' : FParts₂ s₁' s₂' t') :
    WidthAffine t t' :=
  ofAffine (h.addGoodSubst c₁.subst c₂.subst c₁.shape.1 c₂.shape.1)
    (h.addOn h' c₁.shape c₂.shape) (h'.addGoodWidthIn c₁.valid c₂.valid)

theorem isAdd_blockAdd (h : FParts₂ s₁ s₂ t) (h' : FParts₂ s₁' s₂' t') :
    IsAdd c₁ c₂ (blockAdd c₁ c₂ h h') :=
  ⟨h, h', rfl, rfl⟩

end Binary
end WidthAffine
end OAI.NumberTheory.BSD
