module

public import OAI.NumberTheory.Langlands.AG.Op.HomogeneousPart
public import OAI.NumberTheory.Langlands.AG.Op.Post

/-!
# Leading operation under composition
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Op
open GradeLaw

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]
variable {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y}

structure Leads (x : Op f) (i : ℤ) (a : Op f) : Prop where
  lower : ∀ j < i, x.part j = 0
  part : x.part i = a

variable [GradeLaw C] [HomogeneousSeeds C]
variable {x a : Op f} {y b : Op g} {i j : ℤ}

lemma Leads.filtered (h : Leads x i a) (hf : BRep f)
    {T U : C} [Good T] {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} (s : IsPullback v p f u) :
    FiltMap (grade T) (grade U) i (x.act s) := by
  have := hf s
  refine filtMap_mk fun d z hz => (split U).le_iff.mpr fun k hk => ?_
  rw [show k = d - (d - k) by omega, ← part_action _ hf _ s hz, h.lower _ (by omega),zero_act]
  rfl

variable [HasPullbacks C]

lemma Leads.thenOp (hx : Leads x i a) (hy : Leads y j b)
    (hf : BRep f) (hg : BRep g) :
    Leads (x.thenOp y) (i+j) (a.thenOp b) where
  lower k hk := by
    apply ext
    intro T V _ u w r l z
    obtain ⟨U,v,p,s⟩ := obtain_pb f u
    obtain ⟨q,t,rfl⟩ := split_pb l s
    have := hf s
    have := hg t
    have e : (x.thenOp y).act l = (y.act t).comp (x.act s) :=
      LinearMap.ext (thenOp_act x y hf hg s t)
    rw [part_act _ (hg.comp hf),e,
      ((hy.filtered hg t).comp (hx.filtered hf s)).part_zero (split T) (split V) hk, zero_act]
  part := by
    apply ext
    intro T V _ u w r l z
    obtain ⟨U,v,p,s⟩ := obtain_pb f u
    obtain ⟨q,t,rfl⟩ := split_pb l s
    have := hf s
    have := hg t
    have e : (x.thenOp y).act l = (y.act t).comp (x.act s) :=
      LinearMap.ext (thenOp_act x y hf hg s t)
    rw [part_act _ (hg.comp hf), e,
      ← (hy.filtered hg t).leading_comp (hx.filtered hf s) (split T) (split U) (split V),
      ← part_act _ hf, ← part_act _ hg, hx.part, hy.part]
    exact (thenOp_act a b hf hg s t z).symm

variable {k : Z ⟶ X}

lemma part_post (x : Op k) (hg : BProper g) (hf : BRep f) (e : g ≫ f = k) (i : ℤ) :
    (x.post g e).part i = (x.part i).post g e := by
  subst k
  apply ext
  intro T U _ u v p s z
  obtain ⟨V,w,q,t⟩ := obtain_pb g v
  have := hf s
  have := hg.rep t
  have l := t.paste_vert s
  have a : (x.post g rfl).act s = (push q).comp (x.act l) :=
    LinearMap.ext (post_act x hg hf s t rfl l)
  have d : DegMap (grade V) (grade U) 0 (push q) := by
    intro r z hz; rw [sub_zero]; exact push_grade (hg.base t) hz
  have c := d.comp_part (split T) (split V) (split U) i (x.act l)
  rw [add_zero] at c
  rw [part_act _ hf,a,← c,← part_act _ (hg.rep.comp hf),post_act _ hg hf s t rfl l]
  rfl

lemma Leads.post {x a : Op k} (h : Leads x i a) (hg : BProper g) (hf : BRep f)
    (e : g ≫ f = k) :
    Leads (x.post g e) i (a.post g e) where
  lower j hj := by
    rw [part_post _ hg hf, h.lower j hj]
    exact map_zero (postₗ _ _)
  part := by rw [part_post _ hg hf,h.part]

end Op
end OAI.NumberTheory.Langlands.AG

