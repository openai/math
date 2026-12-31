module

public import OAI.NumberTheory.Langlands.AG.Op.Post
public import OAI.NumberTheory.Langlands.AG.Cohomology
public import OAI.NumberTheory.Langlands.AG.Triangular

/-!
# Projective bundle law in bivariant theory

An interface to the projective bundle formula, usable also for more
general towers with the same Chow behavior. A triangular basis at the
level of homology on all tests gives one on operations too.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
  {X Y Z : C} {f : Y ⟶ X}

namespace Op

section

variable {T U : C} [Good T] [Good U] {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}

/-- Add the bundle and cap with a power. -/
def projPut (o : Op f) (ξ : A Y) (s : IsPullback v p f u) (j : ℕ) :
    CH T →ₗ[ℚ] CH U :=
  (A.cap v (ξ^j)).comp (o.act s)

/-- Cap with a power and push down. -/
def projGet (ξ : A Y) (_ : IsPullback v p f u) (i : ℕ) :
    CH U →ₗ[ℚ] CH T :=
  (push p).comp (A.cap v (ξ^i))

end

/-- Projective law, with rank `r`.
No grading requirements in this definition. -/
structure ProjLaw (o : Op f) (ξ : A Y) (r : ℕ) : Prop where
  proper : BProper f
  basis {T U : C} [Good T] [Good U]
      {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} (s : IsPullback v p f u) :
    TriangularBasis r (projPut o ξ s) (projGet ξ s)

variable {o : Op f} {ξ : A Y} {r : ℕ}

lemma ProjLaw.base {X' Y' : C} {a : X' ⟶ X} {b : Y' ⟶ Y} {f' : Y' ⟶ X'}
    (h : ProjLaw o ξ r) (s : IsPullback b f' f a) :
    ProjLaw (o.base s) (A.pull b ξ) r := by
  refine ⟨h.proper.base s, ?_⟩
  intro T U _ _ u v p t
  have ep : projPut (o.base s) (A.pull b ξ) t = projPut o ξ (t.paste_horiz s) := by
    funext i
    simp only [projPut, ← map_pow, A.cap_pull, base_act]
  have eg : projGet (A.pull b ξ) t = projGet ξ (t.paste_horiz s) := by
    funext i
    simp only [projGet, ← map_pow, A.cap_pull]
  rw [ep, eg]
  exact h.basis _

variable {g : X ⟶ Z} {k : Y ⟶ Z}

/-- Cap on the output space. -/
def capOut (ξ : A Y) (k : Y ⟶ Z) : Op k →ₗ[ℚ] Op k :=
  (thenAsₗ (Category.id_comp k)).flip ξ

lemma capOut_act (ξ : A Y) (hk : BRep k) (β : Op k)
    {T U : C} [Good T] [Good U] {u : T ⟶ Z} {w : U ⟶ Y} {q : U ⟶ T}
    (s : IsPullback w q k u) (x : CH T) :
    (capOut ξ k β).act s x = A.cap w ξ (β.act s x) :=
  thenAs_act β ξ hk (.id _) s (.id_vert w) (Category.id_comp _) s x

/-- Op insertion: add bundle at output, cap with power. -/
def bundlePut (o : Op f) (ξ : A Y) (e : f ≫ g = k) (j : ℕ) :
    Op g →ₗ[ℚ] Op k :=
  (capOut (ξ^j) k).comp ((thenAsₗ e).flip o)

/-- Op moment: cap with power on output, push down. -/
def bundleGet (ξ : A Y) (e : f ≫ g = k) (i : ℕ) : Op k →ₗ[ℚ] Op g :=
  (postₗ f e).comp (capOut (ξ^i) k)

section

variable {T U V : C} [Good T] [Good U] [Good V]
  {u : T ⟶ Z} {v : U ⟶ X} {w : V ⟶ Y}
  {p : U ⟶ T} {q : V ⟶ U} {m : V ⟶ T}
  {e : f ≫ g = k}

lemma bundlePut_act (o : Op f) (ξ : A Y) (hf : BRep f) (hg : BRep g) (j : ℕ) (β : Op g)
    (s : IsPullback v p g u) (t : IsPullback w q f v)
    (em : q ≫ p = m) (l : IsPullback w m k u) (x : CH T) :
    (bundlePut o ξ e j β).act l x = projPut o ξ t j (β.act s x) := by
  subst k
  change (capOut _ _ (β.thenAs o _)).act _ _ = _
  rw [capOut_act _ (hf.comp hg), thenAs_act β o hg hf s t em]
  rfl

omit [Good U] in
lemma bundleGet_act (ξ : A Y) (hf : BProper f) (hg : BRep g) (i : ℕ) (γ : Op k)
    (s : IsPullback v p g u) (t : IsPullback w q f v)
    (em : q ≫ p = m) (l : IsPullback w m k u) (x : CH T) :
    (bundleGet ξ e i γ).act s x = projGet ξ t i (γ.act l x) := by
  subst k
  simp only [bundleGet, LinearMap.comp_apply, postₗ_apply]
  rw [post_act _ hf hg s t em l, capOut_act _ (hf.rep.comp hg)]
  rfl

end

lemma ProjLaw.ops (h : ProjLaw o ξ r) (hg : BRep g) (e : f ≫ g = k) :
    TriangularBasis r (bundlePut o ξ e) (bundleGet ξ e) := by
  subst k
  refine Triangular.basis_of_detect ⟨?_⟩ ?_
  · intro i j hij β
    apply Op.ext
    intro T U _ u v p s x
    have := hg s
    obtain ⟨V,w,q,t⟩ := obtain_pb f v
    have := h.proper.rep t
    rw [bundleGet_act ξ h.proper hg _ _ s t rfl (t.paste_vert s),
      bundlePut_act _ _ h.proper.rep hg _ _ s t rfl, (h.basis t).pair hij]
    split
    · rfl
    · simp
  · intro γ γ' he
    apply Op.ext
    intro T V _ u w m l x
    obtain ⟨U,v,p,s⟩ := obtain_pb g u
    obtain ⟨q,t,em⟩ := split_pb l s
    have := hg s
    have := h.proper.rep t
    refine (h.basis t).detect (fun i hi => ?_)
    rw [← bundleGet_act (e := rfl) _ h.proper hg _ _ s t em l, he i hi,
      bundleGet_act _ h.proper hg _ _ s t em l]

/-- Splitting principle for operational classes. -/
lemma ProjLaw.pull_injective (h : ProjLaw o ξ (r+1)) :
    Function.Injective (A.pull f) := by
  intro α β e
  apply A.ext
  intro T _ u x
  obtain ⟨U,v,p,s⟩ := obtain_pb f u
  have := h.proper.rep s
  have surj : Function.Surjective (push p) := by
    intro y
    have t := (h.basis s).pair (i := r) (j := 0) (by omega) y
    rw [ite_eq_left (by omega)] at t
    exact ⟨_, t⟩
  obtain ⟨y, rfl⟩ := surj x
  rw [A.cap_push (h.proper.base s), A.cap_push (h.proper.base s), ← s.w,
    ← A.cap_pull, e, A.cap_pull]

lemma HasDegree.capOut {β : Op k} {i j : ℤ} (hb : β.HasDegree i) (hx : ξ.HasDegree j) :
    (Op.capOut ξ k β).HasDegree (i+j) :=
  hb.thenAs hx _

lemma HasDegree.bundlePut {β : Op g} {i d : ℤ} (hb : β.HasDegree i)
    (ho : o.HasDegree d) (hx : ξ.HasDegree 1) (e : f ≫ g = k) (j : ℕ) :
    (Op.bundlePut o ξ e j β).HasDegree (i+d+j) :=
  (hb.thenAs ho e).capOut (by simpa using hx.pow j)

lemma HasDegree.bundleGet {γ : Op k} {i : ℤ} (hc : γ.HasDegree i)
    (hx : ξ.HasDegree 1) (e : f ≫ g = k) (j : ℕ) :
    (Op.bundleGet ξ e j γ).HasDegree (i+j) := by
  simp only [Op.bundleGet, LinearMap.comp_apply, postₗ_apply]
  exact (hc.capOut (by simpa using hx.pow j)).post _

lemma ProjLaw.coeff_degree (h : ProjLaw o ξ r)
    (ho : o.HasDegree (1-r)) (hx : ξ.HasDegree 1)
    (hg : BRep g) (e : f ≫ g = k) (a : ℕ → Op g) {d : ℤ}
    (ha : (∑ j ∈ Finset.range r, bundlePut o ξ e j (a j)).HasDegree d) :
    ∀ j < r, (a j).HasDegree (d + (r-j-1 : ℤ)) := by
  refine (h.ops hg e).toTriangular.coeff_mem (graded k d)
    (fun j => graded g (d + (r-j-1 : ℤ))) ?_ ?_ le_rfl a ha
  · intro j hj β hb
    rw [mem_graded] at hb ⊢
    convert hb.bundlePut ho hx e j using 1
    omega
  · intro i j hij γ hc
    rw [mem_graded] at hc ⊢
    convert hc.bundleGet hx e i using 1
    omega

end Op
end OAI.NumberTheory.Langlands.AG
