module

public import OAI.NumberTheory.Langlands.AG.ChowChart

/-! # Local charts, tower rule -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.ChartAt
open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [Good (pt k)] [LocalDegreeAPI k]
variable {X Y S T : Space k} [Good X] [Good Y] [Good S] [Good T]
variable {f : X ⟶ Y} {g : S ⟶ T} {p : X ⟶ S} {q : Y ⟶ T}
variable {a : Op S.toPt} {b : Op T.toPt} {x : pt k ⟶ X} {m n : ℤ}

omit [Orientation k] [LocalDegreeAPI k] in
private lemma cross (s : IsPullback p f g q) (t : Op g) (e : b.thenAs t (end_pt _) = a)
    (β : Op q) :
    (b.thenAs β (end_pt _)).thenAs (t.base s) (end_pt _) =
    a.thenAs (β.base s.flip) (end_pt _) := by
  rw [← e,
    Op.assoc _ _ _ (.of_good _) (.of_good _) (.of_good _) _ _ rfl (end_pt _),
    Op.interchange t β (.of_good _) (.of_good _) s s.w rfl]
  exact (Op.assoc _ _ _ (.of_good _) (.of_good _) (.of_good _) ..).symm

lemma base (s : IsPullback p f g q) (h : ChartAt g (x ≫ p) a b) (β : Op q) :
    ChartAt f x (a.thenAs (β.base s.flip) (end_pt _)) (b.thenAs β (end_pt _)) := by
  obtain ⟨t,e,c⟩ := h
  exact ⟨_, cross s t e β, (Op.cleanAt_base s t x).mpr c⟩

lemma base_iff (s : IsPullback p f g q) {β : Op q} (hb : b.Strong m) (hq : β.Strong n) :
    ChartAt f x (a.thenAs (β.base s.flip) (end_pt _)) (b.thenAs β (end_pt _)) ↔
      ChartAt g (x ≫ p) a b := by
  obtain ⟨t,e,-⟩ := hb.exists_divide (.of_good g) (end_pt _) a
  rw [chartAt_iff (hb.thenAs hq _) (cross s t e β),chartAt_iff hb e,Op.cleanAt_base]

variable {X₀ Y₀ : Space k} [Good X₀] [Good Y₀]
    {u : X₀ ⟶ X} {v : Y₀ ⟶ Y} {f₀ : X₀ ⟶ Y₀}
    {w : pt k ⟶ S}

private lemma ladder {W : Space k} [Good W] {i : X ⟶ W} {j : W ⟶ Y} {r : W ⟶ S}
    (e : i ≫ j = f) (d : i ≫ r = p)
    (s : IsPullback r j g q) (α : Op p) {β : Op q}
    (hb : b.Strong m) (hq : β.Strong n)
    (sx : IsPullback u X₀.toPt p w)
    (sy : IsPullback v Y₀.toPt q (w ≫ g))
    (e₀ : u ≫ f = f₀ ≫ v)
    (c : ChartAt g w a b) (x : pt k ⟶ X₀) :
    ChartAt f (x ≫ u) (a.thenAs α (end_pt _)) (b.thenAs β (end_pt _)) ↔
      ChartAt f₀ x (α.base sx) (β.base sy) := by
  obtain ⟨v₀,hv₀,hv⟩ := s.exists_lift (Y₀.toPt ≫ w) v
    (by rw [Category.assoc]; exact sy.w.symm)
  subst v
  have s₀ : IsPullback v₀ Y₀.toPt r w := .of_right sy hv₀ s.flip
  have t₀ : IsPullback u f₀ i v₀ := by
    refine .of_bot (by rw [d,end_pt]; exact sx) ?_ s₀
    apply s.hom_ext
    · rw [Category.assoc, d, sx.w, Category.assoc, hv₀, ← Category.assoc, end_pt]
    · rw [Category.assoc, e, e₀, Category.assoc]
  obtain ⟨z,hz,cz⟩ := c
  obtain ⟨γ,hγ,-⟩ := (hq.base s.flip).exists_divide (.of_good _) d α
  have r₁ :
      (b.thenAs β (end_pt _)).thenAs ((z.base s).thenAs γ e) (end_pt _) =
        a.thenAs α (end_pt _) := by
    rw [← Op.assoc _ _ _ (.of_good _) (.of_good _) (.of_good _) (end_pt _) (end_pt _),
        cross s z hz β,
        Op.assoc _ _ _ (.of_good _) (.of_good _) (.of_good _) _ _ d (end_pt _), hγ]
  have r₂ : (β.base sy).thenAs (γ.base t₀) (end_pt _) = α.base sx := by
    rw [← hγ, Op.thenAs_base _ _ (.of_good _) (.of_good _) s₀ t₀ (end_pt _), Op.base_base]
  have ct : (z.base s).CleanAt ((x ≫ u) ≫ i) := by
    rw [Op.cleanAt_base,Category.assoc (x ≫ u),d,Category.assoc,sx.w,
      ← Category.assoc,show x ≫ X₀.toPt = 𝟙 _ from rfl,Category.id_comp]
    exact cz
  rw [chartAt_iff (hb.thenAs hq _) r₁,chartAt_iff (hq.base sy) r₂]
  rw [ct.precede, Op.cleanAt_base]

/-- In a tower over a degree-one local chart, a map is a chart iff
its restriction to the fiber is one. Orientations obtained by composing
with relative orientations (`α`, `β`) for total spaces; on fibers by base
change thereof. -/
lemma tower (e : p ≫ g = f ≫ q) (α : Op p) {β : Op q}
    (hb : b.Strong m) (hq : β.Strong n)
    (sx : IsPullback u X₀.toPt p w)
    (sy : IsPullback v Y₀.toPt q (w ≫ g))
    (e₀ : u ≫ f = f₀ ≫ v)
    (c : ChartAt g w a b) (x : pt k ⟶ X₀) :
    ChartAt f (x ≫ u) (a.thenAs α (end_pt _)) (b.thenAs β (end_pt _)) ↔
      ChartAt f₀ x (α.base sx) (β.base sy) := by
  have s := pb.isPullback g q
  have := BRep.of_good g s
  exact ladder (i := pb.lift p f e) rfl rfl s α hb hq sx sy e₀ c x

end OAI.NumberTheory.Langlands.AG.ChartAt
