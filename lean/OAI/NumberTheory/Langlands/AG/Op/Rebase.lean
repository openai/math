module

public import OAI.NumberTheory.Langlands.AG.BivBasic
import OAI.NumberTheory.Langlands.AG.Glue

/-!
# Restrictions of operations functorial on a slice; descent of bijectivity
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace OAI.NumberTheory.Langlands.AG.Op

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]
  {X Y T U T' U' T'' U'' : C} {f : Y ⟶ X}
  {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
  {u' : T' ⟶ X} {v' : U' ⟶ Y} {p' : U' ⟶ T'}
  {u'' : T'' ⟶ X} {v'' : U'' ⟶ Y} {p'' : U'' ⟶ T''}
  (s : IsPullback v p f u) (s' : IsPullback v' p' f u') (s'' : IsPullback v'' p'' f u'')

/-- Restriction between base changes from a common root, suppressing one arrow
of the square. -/
def rebase {a : T ⟶ T'} (e : a ≫ u' = u) : Op p' →ₗ[ℚ] Op p :=
  baseₗ (map_pb s s' e).choose_spec.1

lemma rebase_eq {a : T ⟶ T'} (e : a ≫ u' = u)
    {b : U ⟶ U'} (t : IsPullback b p p' a) (eb : b ≫ v' = v) :
    rebase s s' e = baseₗ t := by
  have : b = (map_pb s s' e).choose := s'.hom_ext
    (eb.trans (map_pb s s' e).choose_spec.2.symm)
    (t.w.trans (map_pb s s' e).choose_spec.1.w.symm)
  subst b
  rfl


@[simp]
lemma rebase_id (α : Op p) :
    rebase s s (Category.id_comp _) α = α := by
  rw [rebase_eq _ _ _ (.id_horiz p) (Category.id_comp _), baseₗ_apply, base_id]

lemma rebase_rebase {a : T ⟶ T'} (e : a ≫ u' = u) {b : T' ⟶ T''} (e' : b ≫ u'' = u')
    (α : Op p'') :
    rebase s s' e (rebase s' s'' e' α) =
      rebase s s'' (a := a ≫ b) (by rw [Category.assoc, e', e]) α := by
  obtain ⟨_, t, h⟩ := map_pb s s' e
  obtain ⟨_, t', h'⟩ := map_pb s' s'' e'
  rw [rebase_eq _ _ _ t h, rebase_eq _ _ _ t' h',
    rebase_eq _ _ _ (t.paste_horiz t') (by rw [Category.assoc, h', h])]
  exact base_base ..

@[simp]
lemma rebase_base {a : T ⟶ T'} (e : a ≫ u' = u) (α : Op f) :
    rebase s s' e (α.base s') = α.base s := by
  obtain ⟨_, t, h⟩ := map_pb s s' e
  rw [rebase_eq _ _ _ t h, baseₗ_apply]
  simp only [base_base, e, h]

lemma HasDegree.rebase {α : Op p'} {i} (h : α.HasDegree i) {a : T ⟶ T'} (e : a ≫ u' = u) :
    (Op.rebase s s' e α).HasDegree i := h.base _


/-- Operations homogeneous of every listed degree. Typically no degree or one. -/
@[expose] def piece (f : Y ⟶ X) (d : Set ℤ) : Set (Op f) := {α | ∀ i ∈ d, α.HasDegree i}

@[simp] lemma piece_empty : piece f ∅ = Set.univ := by ext; simp [piece]

@[simp] lemma mem_piece_singleton {α : Op f} {i} : α ∈ piece f {i} ↔ α.HasDegree i := by
  simp [piece]

lemma mapsTo_base (d) : Set.MapsTo (baseₗ s) (piece f d) (piece p d) :=
  fun _ h i hi => (h i hi).base s

lemma mapsTo_rebase {a : T ⟶ T'} (e : a ≫ u' = u) (d) :
    Set.MapsTo (rebase s s' e) (piece p' d) (piece p d) :=
  mapsTo_base ..

/-- Restriction bijective on a piece. -/
@[expose] def BijBase (s : IsPullback v p f u) (d : Set ℤ) : Prop :=
  Set.BijOn (baseₗ s) (piece f d) (piece p d)

/-- Agreement on intersections. -/
@[expose] def Match (s : IsPullback v p f u) (α : Op p)
    (s' : IsPullback v' p' f u') (α' : Op p') : Prop :=
  ∀ ⦃T₁ U₁ : C⦄ ⦃u₁ : T₁ ⟶ X⦄ ⦃v₁ : U₁ ⟶ Y⦄ ⦃p₁ : U₁ ⟶ T₁⦄

    (s₁ : IsPullback v₁ p₁ f u₁)
    ⦃a : T₁ ⟶ T⦄ ⦃b : T₁ ⟶ T'⦄ (ea : a ≫ u = u₁) (eb : b ≫ u' = u₁),
    rebase s₁ s ea α = rebase s₁ s' eb α'

lemma match_iff {a : T'' ⟶ T} {b : T'' ⟶ T'} (h : IsPullback a b u u')
    (ea : a ≫ u = u'') (eb : b ≫ u' = u'') (α : Op p) (α' : Op p') :
    Match s α s' α' ↔ rebase s'' s ea α = rebase s'' s' eb α' := by
  refine ⟨fun hm => hm _ _ _, ?_⟩
  intro e T₁ U₁ u₁ v₁ p₁ s₁ i j ei ej
  obtain ⟨k, ki, kj⟩ := h.exists_lift i j (ei.trans ej.symm)
  subst i; subst j
  have ek : k ≫ u'' = u₁ := by rw [← ea, ← Category.assoc]; exact ei
  rw [← rebase_rebase s₁ s'' s ek ea, ← rebase_rebase s₁ s'' s' ek eb, e]

variable {s s' s''}

lemma Match.restrict {α : Op p} {α' : Op p'} (h : Match s α s' α')
    (s'' : IsPullback v'' p'' f u'') {b : T'' ⟶ T'} (eb : b ≫ u' = u'') :
    Match s α s'' (rebase s'' s' eb α') := by
  intro _ _ _ _ _ s₁ i j ei ej
  rw [rebase_rebase]
  exact h _ _ _


variable (s s' s'')

lemma lift_unique_of_match (d : Set ℤ) (α : Op p)
    (h : ∀ ⦃T' U' : C⦄ [Good T'] ⦃u' : T' ⟶ X⦄ ⦃v' : U' ⟶ Y⦄ ⦃p' : U' ⟶ T'⦄
      (s' : IsPullback v' p' f u'), ∃! β, β ∈ piece p' d ∧ Match s α s' β) :
    ∃! γ, γ ∈ piece f d ∧ base γ s = α := by
  choose F hF hU using h
  change Op.Family f at F
  have coh : F.Coherent := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ s' t
    symm
    apply hU
    refine ⟨mapsTo_base t d (hF s').1, ?_⟩
    convert (hF s').2.restrict (t.paste_horiz s') rfl using 1
    rw [rebase_eq _ _ _ t rfl]; rfl
  refine ⟨F.glue, ⟨?_, ?_⟩, ?_⟩
  · intro i hi _ _ _ _ _ _ s' _ _ hx
    rw [← base_eval, coh.glue_base]
    exact ((hF s').1 i hi).eval hx
  · apply Op.ext
    intro _ _ _ _ _ _ t x
    rw [← base_eval, base_base, coh.glue_base, ← base_eval]
    have e := (hF (t.paste_horiz s)).2 (t.paste_horiz s) rfl (Category.id_comp _)
    rw [rebase_id, rebase_eq _ _ _ t rfl] at e
    rw [← e]; rfl

  · rintro γ ⟨hγ, rfl⟩
    apply Op.ext
    intro _ _ _ _ _ _ s' x
    rw [← base_eval, ← F.glue.base_eval, coh.glue_base, ← hU s' (γ.base s') ⟨_, _⟩]
    · exact mapsTo_base s' d hγ
    · unfold Match; intros; simp

/-- If restriction is bijective over every test, it's bijective. -/
lemma bijBase_of_test [HasPullbacks C] (d : Set ℤ)
    (h : ∀ ⦃T' U' T'' U'' : C⦄ [Good T']
      ⦃u' : T' ⟶ X⦄ ⦃v' : U' ⟶ Y⦄ ⦃p' : U' ⟶ T'⦄, IsPullback v' p' f u' →
      ∀ ⦃a : T'' ⟶ T⦄ ⦃b : T'' ⟶ T'⦄, IsPullback a b u u' →
      ∀ ⦃c : U'' ⟶ U'⦄ ⦃p'' : U'' ⟶ T''⦄ (t : IsPullback c p'' p' b), BijBase t d) :
    BijBase s d := by
  have lift α (ha : α ∈ piece p d) : ∃! γ, γ ∈ piece f d ∧ base γ s = α := by
    apply lift_unique_of_match
    intro T' U' _ u' v' p' s'
    obtain ⟨_, a, b, t⟩ := obtain_pb u u'
    obtain ⟨_, _, _, r⟩ := obtain_pb p' b
    have bij := h s' t r
    simp only [match_iff s s' (r.paste_horiz s') t t.w rfl, rebase_eq _ _ _ r rfl]

    obtain ⟨β,hb,e⟩ := bij.2.2 (mapsTo_rebase (r.paste_horiz s') s t.w d ha)
    exact ⟨β, ⟨hb,e.symm⟩, fun β' h => bij.2.1 h.1 hb (h.2.symm.trans e.symm)⟩
  exact ⟨mapsTo_base .., fun _ ha _ hb e =>
    (lift _ (mapsTo_base s d hb)).unique ⟨ha,e⟩ ⟨hb,rfl⟩, fun _ ha => (lift _ ha).exists⟩


section

variable {s} {a : T' ⟶ T} {b : U' ⟶ U} {t : IsPullback b p' p a} {d : Set ℤ}

lemma BijBase.hcomp (ht : BijBase t d) (hs : BijBase s d) :
    BijBase (t.paste_horiz s) d :=
  (Set.BijOn.comp ht hs).congr (fun α _ => base_base α s t)

lemma BijBase.of_hcomp (ht : BijBase t d) (h : BijBase (t.paste_horiz s) d) :
    BijBase s d := by
  have e (α) : baseₗ (t.paste_horiz s) α = baseₗ t (baseₗ s α) :=
    (base_base α s t).symm
  refine ⟨mapsTo_base .., fun _ ha _ hb eq => h.2.1 ha hb (by rw [e, e, eq]), ?_⟩
  intro β hb
  obtain ⟨α,ha,he⟩ := h.2.2 (ht.1 hb)
  exact ⟨α,ha, ht.2.1 (mapsTo_base _ _ ha) hb ((e _).symm.trans he)⟩

/-- Descent via base-change of the base arrow along another arrow.
If `u` becomes op-bijective along an op-bijective arrow and its
base change, `u` is too. -/
lemma bijBase_of_square {s' : IsPullback v' p' f u'}
    {a : T'' ⟶ T} {a' : T'' ⟶ T'} {b' : U'' ⟶ U'}
    (e : a ≫ u = a' ≫ u') {t' : IsPullback b' p'' p' a'}
    (hs' : BijBase s' d) (ht' : BijBase t' d)
    (ha : ∀ (b : U'' ⟶ U) (t : IsPullback b p'' p a), BijBase t d) :
    BijBase s d := by
  obtain ⟨b,t,eb⟩ := map_pb (t'.paste_horiz s') s e
  apply (ha _ t).of_hcomp
  simp only [eb,e]
  exact ht'.hcomp hs'

lemma bijBase_of_iso (s : IsPullback v p f u) [IsIso u] (d : Set ℤ) : BijBase s d := by
  let s₀ := IsPullback.id_horiz f
  refine ⟨mapsTo_base .., ?_, ?_⟩
  · intro α _ β _ e
    apply_fun rebase s₀ s (IsIso.inv_hom_id u) at e
    simpa [s₀] using e
  · intro β hb
    refine ⟨_, mapsTo_rebase s₀ s (IsIso.inv_hom_id u) _ hb, ?_⟩
    have : rebase s s₀ (Category.comp_id u) = baseₗ s :=
      rebase_eq _ _ _ s (Category.comp_id _)
    rw [← this]
    simp only [rebase_rebase, IsIso.hom_inv_id, rebase_id]

end

end OAI.NumberTheory.Langlands.AG.Op
