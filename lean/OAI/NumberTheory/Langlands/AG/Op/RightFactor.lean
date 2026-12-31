module

public import OAI.NumberTheory.Langlands.AG.BivHomotopy
public import OAI.NumberTheory.Langlands.AG.Op.Post

/-!
# Cancellation in duality
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [HasPullbacks C]
variable {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}

namespace Op
namespace UniversalIso

variable {α : Op f} {β : Op g} {i j : ℤ} {e : g ≫ f = h}

lemma of_thenAs (hb : β.UniversalIso) (rf : BRep f) (rg : BRep g)
    (ha : (α.thenAs β e).UniversalIso) :
    α.UniversalIso := by
  subst h
  intro T U _ u v p s
  obtain ⟨_,_,_,t⟩ := obtain_pb g v
  have := rf s
  rw [← Function.Bijective.of_comp_iff' (hb t), Function.comp_def]
  simp_rw [← thenOp_act α β rf rg s t]
  exact ha _

variable [GradeLaw C]

omit [HasPullbacks C] in
lemma reflect (hb : β.UniversalIso) (rg : BRep g) (db : β.HasDegree j)
    {T U : C} [Good T] {u : T ⟶ Y} {v : U ⟶ Z} {p : U ⟶ T}
    (s : IsPullback v p g u)
    {x : CH T} (h : β.act s x ∈ grade U (i-j)) :
    x ∈ grade T i := by
  have := rg s
  have e := (GradeLaw.split T).map_proj' (GradeLaw.split U) _ (· - j)
    (by intro a b h; dsimp at h; omega) (db s) i x
  rw [(GradeLaw.split U).proj_self h] at e
  rw [← (hb s).1 e]
  exact (GradeLaw.split T).proj_mem _ _

lemma reflect_degree (hb : β.UniversalIso) (rf : BRep f) (rg : BRep g) (db : β.HasDegree j)
    (ha : (α.thenAs β e).HasDegree (i+j)) :
    α.HasDegree i := by
  subst h
  intro T U _ u v p s n x hx
  obtain ⟨_,_,_,t⟩ := obtain_pb g v
  have := rf s
  apply hb.reflect rg db t
  rw [← thenOp_act α β rf rg s t, show n-i-j = n-(i+j) by omega]
  exact ha _ hx

private lemma section_of_thenAs (hb : β.UniversalIso) (rf : BRep f) (rg : BRep g)
    (db : β.HasDegree j) (ha : (α.thenOp β).Strong (i+j))
    {k : X ⟶ Y} (w : k ≫ f = 𝟙 X) :
    ∃ δ : Op k, δ.HasDegree (-i) ∧ α.thenAs δ w = unit X := by
  have rk := rf.of_section w
  obtain ⟨T,l,q,s⟩ := obtain_pb g k
  have eq : q ≫ 𝟙 X = q := Category.comp_id _
  have ek : (q ≫ k) ≫ f = q := by rw [Category.assoc,w,eq]
  have el : l ≫ g ≫ f = q := by rw [← Category.assoc, s.w, ek]
  have rl := rk.base s.flip
  have rq := rg.base s
  obtain ⟨γ,e₁,d₁⟩ := ha.exists_divide rl el (β.base s)
  obtain ⟨δ,e₂⟩ := ((hb.base s).right_bijective rk rq rfl).2 (β.thenAs γ s.w)
  change δ.thenAs (β.base s) rfl = _ at e₂
  refine ⟨δ,(hb.base s).reflect_degree rk rq (db.base s) (e := rfl) ?_,?_⟩
  · rw [e₂,show -i + j = j + (j - (i+j)) by omega]
    exact db.thenAs (d₁ _ (db.base s)) _
  · apply (hb.base s).right_injective (.id _) rq eq
    dsimp only
    rw [unit_thenAs _ rq, assoc _ _ _ rf rk rq _ eq rfl ek,
      e₂, ← assoc _ _ _ rf rg rl rfl el]
    exact e₁

lemma strong_of_thenAs (hb : β.UniversalIso) (rf : BRep f) (rg : BRep g)
    (db : β.HasDegree j) (ha : (α.thenAs β e).Strong (i+j)) :
    α.Strong i := by
  subst h
  refine ⟨rf, hb.reflect_degree rf rg db ha.degree, ?_⟩
  intro T U u v p s k w
  obtain ⟨_,_,_,t⟩ := obtain_pb g v
  have h := ha.base (t.paste_vert s)
  rw [thenAs_base _ _ rf rg s t rfl] at h
  exact section_of_thenAs (hb.base t) (rf.base s) (rg.base t) (db.base t) h w

lemma homotopy_of_thenAs (hb : β.UniversalIso) (rf : BRep f) (rg : BRep g)
    (db : β.HasDegree j) (ha : (α.thenAs β e).Homotopy (i+j)) :
    α.Homotopy i :=
  ⟨hb.strong_of_thenAs rf rg db ha.toStrong, hb.of_thenAs rf rg ha.bijective⟩

end UniversalIso

variable {α : Op f} {β : Op g} {γ : Op h} {i j : ℤ} {e : g ≫ f = h}

lemma post_thenEquiv (rf : BRep f) (hg : BEquiv g) (γ : Op h) (e : g ≫ f = h) :
    (γ.post g e).thenAs hg.op e = γ := by
  subst h
  apply ext_comp rf
  intro T U V _ _ u v w p q s t x
  rw [thenAs_act _ _ rf hg.proper.rep s t rfl, post_act _ hg.proper rf s t rfl, BEquiv.op_push]

lemma thenEquiv_post (rf : BRep f) (hg : BEquiv g) (α : Op f) (e : g ≫ f = h) :
    (α.thenAs hg.op e).post g e = α :=
  (equiv_universal hg).right_injective rf hg.proper.rep e (post_thenEquiv rf hg _ e)

lemma post_bijective (rf : BRep f) (hg : BEquiv g) (e : g ≫ f = h) :
    Function.Bijective (fun γ : Op h => γ.post g e) :=
  ⟨Function.LeftInverse.injective (g := fun α => α.thenAs hg.op e)
    (fun γ => post_thenEquiv rf hg γ e), fun _ => ⟨_,thenEquiv_post rf hg _ e⟩⟩

section
variable [GradeLaw C]

lemma Strong.post (hc : γ.Strong i) (rf : BRep f) (hg : BEquiv g)
    (e : g ≫ f = h) : (γ.post g e).Strong i := by
  refine (equiv_universal hg).strong_of_thenAs rf hg.proper.rep hg.op_degree (e := e) ?_
  rwa [post_thenEquiv rf, add_zero]

lemma Homotopy.post (hc : γ.Homotopy i) (rf : BRep f) (hg : BEquiv g)
    (e : g ≫ f = h) : (γ.post g e).Homotopy i := by
  refine (equiv_universal hg).homotopy_of_thenAs rf hg.proper.rep hg.op_degree (e := e) ?_
  rwa [post_thenEquiv rf, add_zero]

lemma Homotopy.strong_iff (hb : β.Homotopy j) (rf : BRep f) (e : g ≫ f = h) :
    (α.thenAs β e).Strong (i+j) ↔ α.Strong i :=
  ⟨hb.bijective.strong_of_thenAs rf hb.rep hb.degree, fun ha => ha.thenAs hb.toStrong e⟩

lemma Homotopy.homotopy_iff (hb : β.Homotopy j) (rf : BRep f) (e : g ≫ f = h) :
    (α.thenAs β e).Homotopy (i+j) ↔ α.Homotopy i :=
  ⟨hb.bijective.homotopy_of_thenAs rf hb.rep hb.degree, fun ha => ha.thenAs hb e⟩

end

open Classical in
/-- Right divide by an operation acting invertibly in homology. -/
def rdivide (β : Op g) (e : g ≫ f = h) : Op h →ₗ[ℚ] Op f :=
  if b : Function.Bijective ((thenAsₗ e).flip β) then
    (LinearEquiv.ofBijective _ b).symm.toLinearMap
  else 0

lemma UniversalIso.rcancel (hb : β.UniversalIso) (rf : BRep f) (rg : BRep g)
    (e : g ≫ f = h) {α α' : Op f} (h : α.thenAs β e = α'.thenAs β e) :
    α = α' := hb.right_injective rf rg e h

lemma UniversalIso.rdivide_then (hb : β.UniversalIso) (rf : BRep f) (rg : BRep g)
    (e : g ≫ f = h) (γ : Op h) :
    (β.rdivide e γ).thenAs β e = γ := by
  have b : Function.Bijective ((thenAsₗ e).flip β) := hb.right_bijective rf rg e
  rw [rdivide, dite_eq_left b]
  exact (LinearEquiv.ofBijective _ b).apply_symm_apply _

lemma UniversalIso.then_rdivide (hb : β.UniversalIso) (rf : BRep f) (rg : BRep g)
    (e : g ≫ f = h) (α : Op f) :
    β.rdivide e (α.thenAs β e) = α :=
  hb.rcancel rf rg e (hb.rdivide_then rf rg e _)

lemma UniversalIso.rdivide_base (hb : β.UniversalIso) (rf : BRep f) (rg : BRep g)
    {T U V : C} {u : T ⟶ X} {v : U ⟶ Y} {w : V ⟶ Z}
    {p : U ⟶ T} {q : V ⟶ U} {r : V ⟶ T}
    (s : IsPullback v p f u) (t : IsPullback w q g v)
    (hr : q ≫ p = r) (l : IsPullback w r h u) :
    (β.rdivide e γ).base s = (β.base t).rdivide hr (γ.base l) := by
  apply (hb.base t).rcancel (rf.base s) (rg.base t) hr
  rw [← thenAs_base _ _ (e := e) rf rg s t hr l, hb.rdivide_then rf rg e,
    (hb.base t).rdivide_then (rf.base s) (rg.base t)]

variable [GradeLaw C]

lemma UniversalIso.rdivide_degree (hb : β.UniversalIso) (rf : BRep f) (rg : BRep g)
    (db : β.HasDegree j) (e : g ≫ f = h) (dc : γ.HasDegree i) :
    (β.rdivide e γ).HasDegree (i-j) := by
  apply hb.reflect_degree rf rg db (e := e)
  rw [hb.rdivide_then rf rg e, sub_add_cancel]
  exact dc

lemma UniversalIso.rdivide_strong (hb : β.UniversalIso) (rf : BRep f) (rg : BRep g)
    (db : β.HasDegree j) (e : g ≫ f = h) (hc : γ.Strong i) :
    (β.rdivide e γ).Strong (i-j) := by
  apply hb.strong_of_thenAs rf rg db (e := e)
  rw [hb.rdivide_then rf rg e, sub_add_cancel]
  exact hc

lemma UniversalIso.rdivide_homotopy (hb : β.UniversalIso) (rf : BRep f) (rg : BRep g)
    (db : β.HasDegree j) (e : g ≫ f = h) (hc : γ.Homotopy i) :
    (β.rdivide e γ).Homotopy (i-j) := by
  apply hb.homotopy_of_thenAs rf rg db (e := e)
  rw [hb.rdivide_then rf rg e, sub_add_cancel]
  exact hc

end Op
end OAI.NumberTheory.Langlands.AG
