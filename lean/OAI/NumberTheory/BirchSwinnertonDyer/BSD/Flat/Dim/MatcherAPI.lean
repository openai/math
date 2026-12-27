module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Width
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Matcher.Signals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Covers

/-!
# Static mask matchers

A fixed choice of involutive permutation matching two masks (of equal
weight) on any finite set. We can check its action on payload arrays
for linear cost
```
 matchConst * n * (w + n.log2 + 1)
```
where n is the size of the set, w signal width of payload.

Greedy swaps along expander edges leave only a sparse set of unmatched
positions. Peel these positions into ⌊n/2⌋ slots and match them there
recursively. Local checks determine the peeling times uniquely.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

private theorem aux :
    ∃ C : ℕ, ∀ (I : Type) [Fintype I], ∃ m : (I → Bool) → (I → Bool) → Equiv.Perm I,
      (∀ a b, Function.Involutive (m a b)) ∧
      (∀ a b : I → Bool, (∑ i, (a i).toNat) = ∑ i, (b i).toNat →
        ∀ i, a i = b (m a b i)) ∧
      (∀ (K : Type) [Fintype K] (Ω : Type) (a b : Ω → I → Bool) (x : Ω → I → K → Bool),
        Honors (C * Fintype.card I * (Fintype.card K + (Fintype.card I).log2 + 1))
          (fun ω ↦ (a ω,b ω,x ω))
          (fun u i ↦ u.2.2 (m u.1 u.2.1 i))) := by exact Matcher.exists_matcher

public section

/-- Absolute constant controlling the size for matching. -/
noncomputable def matchConst := aux.choose

variable {I : Type} [Fintype I]

/-- Matcher on an arbitrary finite set. No specification of which
matching, nor (in the unbalanced case) how many are moved, just a low
cost certificate for its action on arrays. -/
noncomputable def matchMasks : (I → Bool) → (I → Bool) → Equiv.Perm I :=
  (aux.choose_spec I).choose

lemma involutive_matchMasks (a b : I → Bool) : Function.Involutive (matchMasks a b) :=
  (aux.choose_spec I).choose_spec.1 _ _

@[simp] lemma matchMasks_apply_apply (a b : I → Bool) (i : I) :
    matchMasks a b (matchMasks a b i) = i := involutive_matchMasks a b i

@[simp] lemma symm_matchMasks (a b : I → Bool) : (matchMasks a b).symm = matchMasks a b :=
  Equiv.ext fun i ↦ (matchMasks a b).injective (by simp)

lemma matchMasks_spec (a b : I → Bool) (h : (∑ i, (a i).toNat) = ∑ i, (b i).toNat) (i : I) :
    a i = b (matchMasks a b i) :=
  (aux.choose_spec I).choose_spec.2.1 _ _ h i

variable {α Ω : Type} [View α] {w : ℕ}

/-- A fake observes that the permuted payload is exactly the permutation
of the payload (permutation according to its reading of masks), even
if the payload isn't genuinely decodable. -/
@[expose] def MatchMasksLaw (a b : Ω → I → Bool) (x : Ω → I → α) (f : Fake Ω) : Prop :=
  ∀ (i : I) (s : α → Bool), Obs s →
    f (fun ω ↦ s (x ω (matchMasks (a ω) (b ω) i))) =
    f (fun ω ↦ s (x ω
      (matchMasks (fun j ↦ f (fun ω ↦ a ω j)) (fun j ↦ f (fun ω ↦ b ω j)) i)))

lemma checks_matchMasks (a b : Ω → I → Bool) (x : Ω → I → α)
    (hx : Fits w (Function.uncurry x)) :
    Checks (matchConst * Fintype.card I * (w + (Fintype.card I).log2 + 1))
      (fun f g ↦ MatchMasksLaw a b x f ∧ MatchMasksLaw a b x g)
      (fun f g ↦ f.Same g a ∧ f.Same g b ∧ f.Same g x) := by
  obtain ⟨e,we,c⟩ := hx.encode
  let y ω i := e (x ω i)
  obtain ⟨t,size,h⟩ := (aux.choose_spec I).choose_spec.2.2 (Fin w) Ω a b y
  have key (f) (hf : t.pass f) : MatchMasksLaw a b x f := by
    intro i s hs
    obtain ⟨p,wp,k⟩ := c s hs
    simp_rw [show ∀ ω j, s (x ω j) = p (y ω j) from fun ω j ↦ k _ (.actual _ (ω,j))]
    have inp (j) : f.Sees (fun ω ↦ y ω j) (fun k ↦ f (fun ω ↦ y ω j k)) := by simp
    have sees := (h f f hf hf).1.1
      ((fun j ↦ f (fun ω ↦ a ω j)), (fun j ↦ f (fun ω ↦ b ω j)),
        fun j k ↦ f (fun ω ↦ y ω j k)) (by simp)
    exact ((sees.app i).map wp id rfl).trans ((inp _).map wp id rfl).symm
  rw [Fintype.card_fin] at size
  refine ⟨t,size,fun f g hf hg ↦
    ⟨⟨key f hf,key g hg⟩,fun k ↦ (h f g hf hg).2 ?_⟩⟩
  simp only [Fake.same_prod]
  exact ⟨k.1,k.2.1,k.2.2.map (.pi fun i ↦ we.comp (Wired.id.app i))⟩

lemma tests_matchMasks (a b : Ω → I → Bool) (x : Ω → I → α)
    (hx : Fits w (Function.uncurry x)) :
    Tests (matchConst * Fintype.card I * (w + (Fintype.card I).log2 + 1))
      (MatchMasksLaw a b x)
      (fun f ω ↦ f.Sees a (a ω) ∧ f.Sees b (b ω) ∧ f.Sees x (x ω)) := by
  obtain ⟨t,size,h⟩ := checks_matchMasks a b x hx
  exact ⟨t,size,fun f hf ↦ ⟨(h f f hf hf).1.1,fun ω ↦ (h f _ hf (t.actual ω)).2⟩⟩

namespace MatchMasksLaw
variable {a b : Ω → I → Bool} {x : Ω → I → α} {f g : Fake Ω}

lemma sees (lf : MatchMasksLaw a b x f)
    {u v : I → Bool} {t : I → α} (ha : f.Sees a u) (hb : f.Sees b v) (hx : f.Sees x t) :
    f.Sees (fun ω i ↦ x ω (matchMasks (a ω) (b ω) i)) (fun i ↦ t (matchMasks u v i)) := by
  rw [Fake.sees_pi]
  simp only [Fake.sees_pi,Fake.sees_bool] at ha hb
  intro i s hs
  simp only
  rw [lf i s hs, funext ha, funext hb]
  exact hx.app _ s hs

lemma same (lf : MatchMasksLaw a b x f) (lg : MatchMasksLaw a b x g)
    (ha : f.Same g a) (hb : f.Same g b) (hx : f.Same g x) :
    f.Same g (fun ω i ↦ x ω (matchMasks (a ω) (b ω) i)) := by
  rw [Fake.same_pi]
  simp only [Fake.same_pi,Fake.same_bool] at ha hb
  intro i s hs
  simp only
  rw [lf i s hs, lg i s hs, funext ha, funext hb]
  exact hx.app _ s hs

end MatchMasksLaw

lemma honors_matchMasks (a b : Ω → I → Bool) (x : Ω → I → α)
    (hx : Fits w (Function.uncurry x)) :
    Honors (matchConst * Fintype.card I * (w + (Fintype.card I).log2 + 1))
      (fun ω ↦ (a ω,b ω,x ω))
      (fun u i ↦ u.2.2 (matchMasks u.1 u.2.1 i)) := by
  refine (checks_matchMasks a b x hx).weaken ?_
  rintro f g ⟨lf,lg⟩
  simp only [Fake.sees_prod, Fake.same_prod]
  exact ⟨⟨fun t h ↦ lf.sees h.1 h.2.1 h.2.2,fun h ↦ lf.same lg h.1 h.2.1 h.2.2⟩,id⟩

lemma runs_matchMasks (h : Thin w α) :
    Runs (matchConst * Fintype.card I * (w + (Fintype.card I).log2 + 1))
      (fun u : (I → Bool) × (I → Bool) × (I → α) ↦
        fun i ↦ u.2.2 (matchMasks u.1 u.2.1 i)) :=
  (honors_matchMasks (Ω := (I → Bool) × (I → Bool) × (I → α))
    Prod.fst (·.2.1) (·.2.2) (h.fits _)).reads

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
