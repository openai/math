module

public import OAI.NumberTheory.Langlands.AG.Units

/-!
# Strong orientations

A simple criterion for relative bivariant Poincaré duality. An operation
`α` over `f : Y ⟶ X` is called strong (of cohomological degree `d`) if,
after any base change, each section admits an operation left inverse to `α`.

Then composition (apply `α` first) identifies operations over `g : Z ⟶ Y`
with operations over `g ≫ f`. For surjectivity, given `γ` over `g ≫ f`,
apply its base change along `f`, then impose equality between the two points
of `Y` over `X` using the hypothesis for the graph section. Injectivity by
a similar argument on test classes. Both use interchange.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [HasPullbacks C]
  {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y}

lemma BRep.of_comp [BMLaws C] (hf : BRep f) (h : BRep (g ≫ f)) : BRep g := by
  intro T S _ i j r e
  obtain ⟨U, v, p, s⟩ := obtain_pb f (i ≫ f)
  obtain ⟨V, w, q, t⟩ := obtain_pb g v
  obtain ⟨a, ea, -⟩ := s.exists_lift i (𝟙 T) (Category.id_comp _).symm
  obtain ⟨b, R, -⟩ := map_pb e t ea
  have := hf s
  have := h (t.paste_vert s)
  exact BRep.of_good q R

lemma BRep.of_section [BMLaws C] (hf : BRep f) {k : X ⟶ Y} (e : k ≫ f = 𝟙 X) :
    BRep k := hf.of_comp (e.symm ▸ .id _)

namespace Op

variable [Biv C]

/-- Strong orientation of cohomological degree `d`. -/
structure Strong (α : Op f) (d : ℤ) : Prop where
  rep : BRep f
  degree : α.HasDegree d
  section_split : ∀ ⦃T U : C⦄ ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃p : U ⟶ T⦄
    (s : IsPullback v p f u) ⦃k : T ⟶ U⦄ (e : k ≫ p = 𝟙 T),
    ∃ δ : Op k, δ.HasDegree (-d) ∧ (α.base s).thenAs δ e = unit T

variable {α : Op f} {d : ℤ} {h : Z ⟶ X}

namespace Strong

lemma base (ha : α.Strong d)
    {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u) : (α.base s).Strong d where
  rep := ha.rep.base s
  degree := ha.degree.base s
  section_split := by
    intro _ _ _ _ _ t k e
    rw [base_base]
    exact ha.section_split _ e

lemma injective (ha : α.Strong d) (hg : BRep g) (e : g ≫ f = h) :
    Function.Injective (fun β => α.thenAs β e) := by
  subst h
  intro β β' eq
  change α.thenOp β = α.thenOp β' at eq
  apply ext
  intro T S _ i j r l x
  obtain ⟨U, v, p, s⟩ := obtain_pb f (i ≫ f)
  obtain ⟨V, w, q, t⟩ := obtain_pb g v
  obtain ⟨k, ek, kp⟩ := s.exists_lift i (𝟙 T) (Category.id_comp _).symm
  obtain ⟨b, R, eb⟩ := map_pb l t ek
  obtain ⟨δ, -, ed⟩ := ha.section_split s kp
  have := ha.rep s
  have := hg t
  have rk := (ha.rep.base s).of_section kp
  have cut : δ.act (.id_horiz k) (α.act s x) = x := by
    have := thenAs_eval (α.base s) δ kp rk x
    rw [ed, base_eval, unit_eval] at this
    exact this.symm
  have form (γ : Op g) :
      γ.act l x = δ.act R.flip ((α.thenOp γ).act (t.paste_vert s) x) := by
    have ic := γ.comm δ rk t (.id_horiz k) R (α.act s x)
    rw [cut] at ic
    rw [thenOp_act _ _ ha.rep hg s t]
    simpa only [ek, eb, Category.comp_id] using ic
  rw [form β, form β', eq]

lemma exists_divide (ha : α.Strong d) (hg : BRep g) (e : g ≫ f = h) (γ : Op h) :
    ∃ β, α.thenAs β e = γ ∧
      ∀ i, γ.HasDegree i → β.HasDegree (i - d) := by
  obtain ⟨U, v, p, s⟩ := obtain_pb f h
  obtain ⟨k, kv, kp⟩ := s.exists_lift g (𝟙 Z) (e.trans (Category.id_comp _).symm)
  obtain ⟨δ, hd, ed⟩ := ha.section_split s kp
  have rh : BRep h := e ▸ hg.comp ha.rep
  have rk := (ha.rep.base s).of_section kp
  have kvf : k ≫ v ≫ f = h := by rw [← Category.assoc, kv, e]
  refine ⟨(γ.base s.flip).thenAs δ kv, ?_, fun i hi => ?_⟩
  · rw [← assoc _ _ _ ha.rep (rh.base s.flip) rk rfl kvf,
      ← interchange _ _ ha.rep rh s rfl s.w.symm,
      assoc _ _ _ rh (ha.rep.base s) rk _ _ kp (Category.id_comp _),
      ed, thenAs_unit _ rh]
  · rw [sub_eq_add_neg]
    exact (hi.base s.flip).thenAs hd _

lemma bijective (ha : α.Strong d) (hg : BRep g) (e : g ≫ f = h) :
    Function.Bijective (fun β => α.thenAs β e) :=
  ⟨ha.injective hg e, fun γ => (ha.exists_divide hg e γ).imp fun _ w => w.1⟩

lemma reflect_degree (ha : α.Strong d) (hg : BRep g) {e : g ≫ f = h}
    {β : Op g} {i : ℤ} (hi : (α.thenAs β e).HasDegree i) :
    β.HasDegree (i - d) := by
  obtain ⟨β', e', h⟩ := ha.exists_divide hg e (α.thenAs β e)
  exact (ha.injective hg e e') ▸ h i hi

lemma thenAs (ha : α.Strong d) {β : Op g} {d' : ℤ} (hb : β.Strong d')
    (e : g ≫ f = h) : (α.thenAs β e).Strong (d + d') := by
  subst h
  refine ⟨hb.rep.comp ha.rep, ha.degree.thenAs hb.degree _, ?_⟩
  intro T V u w r l k e
  obtain ⟨U, v, p, s⟩ := obtain_pb f u
  obtain ⟨q, t, rfl⟩ := split_pb l s
  have hA := ha.base s
  have hB := hb.base t
  have rk := (hB.rep.comp hA.rep).of_section e
  have e' : (k ≫ q) ≫ p = 𝟙 T := (Category.assoc _ _ _).trans e
  obtain ⟨γ, eg, hg⟩ := hA.exists_divide (rk.comp hB.rep) e' (unit T)
  obtain ⟨δ, ed, hd⟩ := hB.exists_divide rk rfl γ
  refine ⟨δ, ?_, ?_⟩
  · rw [← zero_sub, ← sub_sub]
    exact hd _ (hg _ (unit_degree T))
  · rw [thenAs_base _ _ ha.rep hb.rep s t rfl,
      assoc _ _ _ hA.rep hB.rep rk _ _ rfl e', ed, eg]

end Strong

open Classical in
/-- Divide on the left (input side) by `α`. -/
def divide (α : Op f) (e : g ≫ f = h) : Op h →ₗ[ℚ] Op g :=
  if b : Function.Bijective (thenAsₗ e α) then
    (LinearEquiv.ofBijective _ b).symm.toLinearMap
  else 0

namespace Strong

lemma then_divide (ha : α.Strong d) (hg : BRep g) (e : g ≫ f = h) (γ : Op h) :
    α.thenAs (α.divide e γ) e = γ := by
  have b : Function.Bijective (thenAsₗ e α) := ha.bijective hg e
  rw [divide, dite_eq_left b]
  exact (LinearEquiv.ofBijective _ b).apply_symm_apply γ

lemma divide_then (ha : α.Strong d) (hg : BRep g) (e : g ≫ f = h) (β : Op g) :
    α.divide e (α.thenAs β e) = β :=
  ha.injective hg e (ha.then_divide hg e _)

lemma divide_degree (ha : α.Strong d) (hg : BRep g) (e : g ≫ f = h)
    {γ : Op h} {i : ℤ} (hi : γ.HasDegree i) :
    (α.divide e γ).HasDegree (i - d) :=
  ha.reflect_degree hg (e := e) (by rw [ha.then_divide hg]; exact hi)

lemma cancel (ha : α.Strong d) (hg : BRep g) (e : g ≫ f = h) {β β' : Op g}
    (h : α.thenAs β e = α.thenAs β' e) : β = β' :=
  ha.injective hg e h

lemma divide_base (ha : α.Strong d) (hg : BRep g) (e : g ≫ f = h)
    {T U V : C} {u : T ⟶ X} {v : U ⟶ Y} {w : V ⟶ Z}
    {p : U ⟶ T} {q : V ⟶ U} {r : V ⟶ T}
    (s : IsPullback v p f u) (t : IsPullback w q g v) (hr : q ≫ p = r)
    (l : IsPullback w r h u) (γ : Op h) :
    (α.divide e γ).base t = (α.base s).divide hr (γ.base l) := by
  apply (ha.base s).cancel (hg.base t) hr
  rw [(ha.base s).then_divide (hg.base t),
    ← thenAs_base _ _ (e := e) ha.rep hg s t hr l,
    ha.then_divide hg]

/-- To split all sections, it suffices to split the diagonal. -/
lemma of_diagonal (rf : BRep f) (ha : α.HasDegree d)
    {p₁ p₂ : Z ⟶ Y} (s : IsPullback p₁ p₂ f f)
    {diag : Y ⟶ Z} (e₁ : diag ≫ p₁ = 𝟙 Y) (e₂ : diag ≫ p₂ = 𝟙 Y)
    {δ : Op diag} (hd : δ.HasDegree (-d))
    (eq : (α.base s).thenAs δ e₂ = Op.unit Y) :
    α.Strong d := by
  refine ⟨rf, ha, ?_⟩
  intro T U u v p t k e
  have eu : (k ≫ v) ≫ f = u := by
    rw [Category.assoc, t.w, ← Category.assoc, e, Category.id_comp]
  obtain ⟨b, S, ev⟩ := map_pb t s eu
  have Q : IsPullback (k ≫ v) k diag b := by
    refine .of_bot (by rw [e, e₂]; exact .id_vert _) ?_ S
    apply s.hom_ext
    · rw [Category.assoc, e₁, Category.comp_id, Category.assoc, ev]
    · rw [Category.assoc, e₂, Category.comp_id, Category.assoc, S.w,
        ← Category.assoc k p, e, Category.id_comp]
  refine ⟨δ.base Q, hd.base Q, ?_⟩
  have h := congrArg (fun c : Op (𝟙 Y) => c.base (.id_vert (k ≫ v))) eq
  rw [thenAs_base _ _ (rf.base s) ((rf.base s).of_section e₂) S Q e,
    unit_base, base_base] at h
  simpa only [eu, ev] using h

lemma unit (X : C) : (Op.unit X).Strong 0 :=
  of_diagonal (.id _) (unit_degree _) (.id_horiz _)
    (Category.id_comp _) (Category.id_comp _)
    (δ := Op.unit X) (by rw [neg_zero]; exact unit_degree X)
    (by rw [base_id, unit_thenAs _ (.id _)])

end Strong
end Op
end OAI.NumberTheory.Langlands.AG
