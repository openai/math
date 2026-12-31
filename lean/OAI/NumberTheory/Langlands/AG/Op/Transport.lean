module

public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.Op.Leads
public import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-!
# Model invariance of refined operations
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space
attribute [local instance] ChowModelAPI.zariski

variable {k : Type} [Field k]
variable {X Z X₀ Z₀ : Space k}
variable {i : Z ⟶ X} {i₀ : Z₀ ⟶ X₀} {h : X ⟶ X₀} {l : Z ⟶ Z₀}
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p]

variable [PerfectRing k p] [BM (Space k)] [Biv (Space k)] [ChowModelAPI k]
variable [Good X] [Good Z] [Good X₀] [Good Z₀]

/-- For a commuting square of branches differing by perfect equivalence,
a compatible identification of operations.

```
     Z   ---- l --->  Z₀
     |                |
     i                i₀
     ↓                ↓
     X   ---- h --->  X₀
```

The identification preserves *actions* with homology transported by
proper push: given tests Y → X, Y₀ → X₀ with compatible PE Y → Y₀, the
induced map W → W₀ on pullbacks is a PE too, and actions
`CH Y → CH W` and `CH Y₀ → CH W₀` match. Thus operations on a perfection
are literally operations on a model (and compatible with action on
arbitrary model tests). -/
lemma Op.equivalence_of_pe
    [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
    (hh : PerfectEquiv p h) (hl : PerfectEquiv p l) (e : i ≫ h = l ≫ i₀) :
    ∃ E : Op i ≃ₗ[ℚ] Op i₀, (∀ α d, E (α.part d) = (E α).part d) ∧
      ∀ {Y Y₀ W W₀ : Space k} [Good Y] [Good Y₀]
        {f : Y ⟶ X} {f₀ : Y₀ ⟶ X₀}
        {a : W ⟶ Z} {b : W ⟶ Y} {a₀ : W₀ ⟶ Z₀} {b₀ : W₀ ⟶ Y₀}
        (q : IsPullback a b i f) (q₀ : IsPullback a₀ b₀ i₀ f₀)
        {g : Y ⟶ Y₀} {d : W ⟶ W₀},
        PerfectEquiv p g → g ≫ f₀ = f ≫ h → d ≫ a₀ = a ≫ l → d ≫ b₀ = b ≫ g →
        PerfectEquiv p d ∧ ∀ α y, (E α).act q₀ (push g y) = push d (α.act q y) := by
  obtain ⟨P,v,j,s⟩ := obtain_pb i₀ h
  have := BRep.of_good i₀ s
  obtain ⟨t,tv,tj⟩ := s.exists_lift l i e.symm
  have ht : PerfectEquiv p t := (show PerfectEquiv p (t ≫ v) from tv.symm ▸ hl).of_comp_right
    (hh.base s.flip)
  have r := BRep.of_good j
  let U := LinearEquiv.ofBijective (postₗ t tj) (post_bijective r ht.bequiv tj)
  let B := LinearEquiv.ofBijective (baseₗ s)
    (hh.homotopy.bhomotopy.bijective (.of_good _) s)
  let E := U.trans B.symm
  have eq (α : Op i) : (E α).base s = α.post t tj :=
    B.apply_symm_apply (U α)
  refine ⟨E, fun α d => B.injective ?_, ?_⟩
  · change (E _).base s = ((E α).part d).base s
    rw [part_base (E α) (.of_good _),eq,eq, part_post α ht.bequiv.proper r]
  intro Y Y₀ W W₀ _ _ f f₀ a b a₀ b₀ q q₀ g d hg hf ea eb
  have := BRep.of_good i q
  have := BRep.of_good i₀ q₀
  obtain ⟨V,r₁,r₂,c⟩ := obtain_pb j f
  have := r c
  obtain ⟨m,m₁,m₂⟩ := c.exists_lift (a ≫ t) b (by rw [Category.assoc,tj,q.w])
  have mc : IsPullback a m t r₁ :=
    .of_bot (by rw [m₂,tj]; exact q) m₁.symm c
  have out := c.paste_horiz s
  obtain ⟨n,n₁,n₂⟩ := q₀.exists_lift (r₁ ≫ v) (r₂ ≫ g) (by
    rw [out.w,Category.assoc,hf])
  have nc : IsPullback n r₂ b₀ g :=
    .of_right (by rw [n₁,hf]; exact out) n₂ q₀
  have de : m ≫ n = d := by
    apply q₀.hom_ext
    · rw [ea, Category.assoc,n₁,← Category.assoc, m₁, Category.assoc, tv]
    · rw [eb, Category.assoc,n₂,← Category.assoc,m₂]
  have hm := ht.base mc
  have hn := hg.base nc.flip
  rw [← de]
  refine ⟨hm.comp hn,fun α y => ?_⟩
  rw [(E α).natural out q₀ hg.bequiv.proper hf n₁ n₂,
    ← base_act (E α) s c, eq, post_act α ht.bequiv.proper r c mc m₂ q,
    push_comp hm.bequiv.proper hn.bequiv.proper]

end OAI.NumberTheory.Langlands.AG
