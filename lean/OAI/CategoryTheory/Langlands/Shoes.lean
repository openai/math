module

public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Putting shoes on arrows

An assignment on arrows preserved by composition, identity, addition,
between indexed families of objects in two additive categories.

To construct such an assignment, start with values on some arrows (a
multiplicative additive system). Require that any arrow can be made
such by precomposition with an invertible endomorphism in the system
with invertible value. We can then use this denominator trick for
checking any naturality identities of the resulting extensions.

Intended e.g. at one window or for through matrices. Typically, values
are given explicitly on an initial category (raw operations) even
when the resulting stepped window has more arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

universe u v w
variable {ι : Type u} {C : Ac.{v}} {D : Ac.{w}}

/-- Assignment on arrows. -/
structure Shoes (X : ι → C) (Y : ι → D) where
  send {i j : ι} : Mor (X i) (X j) → Mor (Y i) (Y j)
  send_aid (i) : send (aid (X i)) = aid (Y i)
  send_seq {i j k : ι} (f : Mor (X i) (X j)) (g : Mor (X j) (X k)) :
    send (f ≫ₐ g) = send f ≫ₐ send g
  send_add {i j : ι} (f g : Mor (X i) (X j)) :
    send (f+g) = send f + send g

namespace Shoes

variable {X : ι → C} {Y : ι → D} {i j k : ι}

attribute [simp] send_seq send_aid send_add

def isoA (S : Shoes X Y) (e : IsoA (X i) (X j)) : IsoA (Y i) (Y j) where
  hom := S.send e.hom
  inv := S.send e.inv
  hom_inv := by rw [← send_seq, e.hom_inv, send_aid]
  inv_hom := by rw [← send_seq, e.inv_hom, send_aid]

lemma sends_iso (S : Shoes X Y) {f : Mor (X i) (X j)} (h : f.IsIso) :
    (S.send f).IsIso :=
  (S.isoA h.iso).hom_isIso

variable {E : Ac} {Z : ι → E}

def comp (S : Shoes X Y) (T : Shoes Y Z) : Shoes X Z where
  send f := T.send (S.send f)
  send_aid _ := by simp
  send_seq _ _ := by simp
  send_add _ _ := by simp

def id (X : ι → C) : Shoes X X where
  send f := f
  send_aid _ := rfl
  send_seq _ _ := rfl
  send_add _ _ := rfl

def reindex {κ : Type*} (S : Shoes X Y) (r : κ → ι) :
    Shoes (fun i => X (r i)) (fun i => Y (r i)) where
  send f := S.send f
  send_aid _ := S.send_aid _
  send_seq := S.send_seq
  send_add := S.send_add

/-- Clearing denominators. -/
def Clears (R : ∀ ⦃i j : ι⦄, Mor (X i) (X j) → Prop) : Prop :=
  ∀ ⦃i j⦄ (f : Mor (X i) (X j)), ∃ a : Mor (X i) (X i),
    a.IsIso ∧ R a ∧ R (a ≫ₐ f)

theorem square {R : ∀ ⦃i j : ι⦄, Mor (X i) (X j) → Prop} (cl : Clears @R)
    {Y' : ι → D} (S : Shoes X Y) (T : Shoes X Y') (c : ∀ i, Mor (Y i) (Y' i))
    (h : ∀ ⦃i j⦄ (f : Mor (X i) (X j)), R f → S.send f ≫ₐ c j = c i ≫ₐ T.send f)
    (f : Mor (X i) (X j)) : S.send f ≫ₐ c j = c i ≫ₐ T.send f := by
  obtain ⟨a,ha,h₁,h₂⟩ := cl f
  rw [← (S.sends_iso ha).cancel_left, ← Mor.seq_assoc, ← S.send_seq, h _ h₂,
    T.send_seq, ← Mor.seq_assoc, ← h a h₁, Mor.seq_assoc]

theorem same {R : ∀ ⦃i j : ι⦄, Mor (X i) (X j) → Prop} (cl : Clears @R)
    (S T : Shoes X Y)
    (h : ∀ ⦃i j⦄ (f : Mor (X i) (X j)), R f → S.send f = T.send f)
    (f : Mor (X i) (X j)) : S.send f = T.send f := by
  simpa only [Mor.seq_aid, Mor.aid_seq] using square cl S T (fun i => aid _)
    (fun _ _ f hf => by rw [Mor.seq_aid, Mor.aid_seq, h f hf]) f

/-- Raw values, given by a multiplicative additive relation on arrows. -/
structure Ground (X : ι → C) (Y : ι → D) where
  Val {i j : ι} (f : Mor (X i) (X j)) (g : Mor (Y i) (Y j)) : Prop
  one (i : ι) : Val (aid (X i)) (aid (Y i))
  seq {i j k : ι} {f : Mor (X i) (X j)} {g : Mor (X j) (X k)} {f' g'} :
    Val f f' → Val g g' → Val (f ≫ₐ g) (f' ≫ₐ g')
  add {i j : ι} {f g : Mor (X i) (X j)} {f' g'} : Val f f' → Val g g' → Val (f+g) (f'+g')
  uniq {i j : ι} {f : Mor (X i) (X j)} {g g'} : Val f g → Val f g' → g = g'
  clears {i j : ι} (f : Mor (X i) (X j)) :
    ∃ (a : Mor (X i) (X i)), ∃ a' b', Val a a' ∧ a.IsIso ∧ a'.IsIso ∧ Val (a ≫ₐ f) b'

namespace Ground

variable (R : Ground X Y)

/-- Characterization by precompositions. -/
def Pass (f : Mor (X i) (X j)) (f' : Mor (Y i) (Y j)) : Prop :=
  ∀ ⦃k⦄ {a : Mor (X k) (X i)} {a' b'}, R.Val a a' → R.Val (a ≫ₐ f) b' → a' ≫ₐ f' = b'

lemma exists_pass (f : Mor (X i) (X j)) : ∃ f', R.Pass f f' := by
  obtain ⟨a,a',b',v,ia,ia',w⟩ := R.clears f
  refine ⟨ia'.iso.inv ≫ₐ b', ?_⟩
  intro k p p' q' x y
  -- Make p factor over a.
  obtain ⟨d,d',e',z,-,id',h⟩ := R.clears (p ≫ₐ ia.iso.inv)
  have eq : (d ≫ₐ p ≫ₐ ia.iso.inv) ≫ₐ a = d ≫ₐ p := by
    change _ ≫ₐ ia.iso.hom = _
    simp only [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  have ea := R.seq h v
  rw [eq] at ea
  have eb := R.seq h w
  rw [← Mor.seq_assoc, eq, Mor.seq_assoc] at eb
  rw [← id'.cancel_left, ← Mor.seq_assoc, R.uniq (R.seq z x) ea, Mor.seq_assoc]
  change e' ≫ₐ ia'.iso.hom ≫ₐ _ = _
  rw [← Mor.seq_assoc _ ia'.iso.inv, IsoA.hom_inv, Mor.aid_seq]
  exact R.uniq eb (R.seq z y)

def send (f : Mor (X i) (X j)) : Mor (Y i) (Y j) :=
  (R.exists_pass f).choose

theorem pass (f : Mor (X i) (X j)) : R.Pass f (R.send f) :=
  (R.exists_pass f).choose_spec

theorem sent {f : Mor (X i) (X j)} {f'} (h : R.Val f f') : R.send f = f' := by
  rw [← Mor.aid_seq (R.send f)]
  exact R.pass f (R.one i) (by rwa [Mor.aid_seq])

theorem clears₂ (f : Mor (X i) (X j)) (g : Mor (X i) (X k)) :
    ∃ (a : Mor (X i) (X i)), ∃ a' b' c',
      R.Val a a' ∧ a'.IsIso ∧ R.Val (a ≫ₐ f) b' ∧ R.Val (a ≫ₐ g) c' := by
  obtain ⟨a,a',b',v,-,ia',w⟩ := R.clears f
  obtain ⟨p,p',q',x,-,ip',y⟩ := R.clears (a ≫ₐ g)
  exact ⟨_, _, p' ≫ₐ b', q', R.seq x v, ip'.seq ia',
    by rw [Mor.seq_assoc]; exact R.seq x w, by rwa [Mor.seq_assoc]⟩

/-- Extension to all arrows. -/
def shoes : Shoes X Y where
  send := R.send
  send_aid i := R.sent (R.one i)
  send_seq f g := by
    obtain ⟨a,a',b',c',h,ia,x,y⟩ := R.clears₂ f (f ≫ₐ g)
    rw [← ia.cancel_left, R.pass _ h y, ← Mor.seq_assoc, R.pass _ h x]
    exact (R.pass _ x (by rwa [Mor.seq_assoc])).symm
  send_add f g := by
    obtain ⟨a,a',b',c',h,ia,x,y⟩ := R.clears₂ f g
    rw [← ia.cancel_left, Mor.seq_add, R.pass _ h x, R.pass _ h y]
    exact R.pass _ h (by rw [Mor.seq_add]; exact R.add x y)

lemma extend {f : Mor (X i) (X j)} {f'} (h : R.Val f f') : R.shoes.send f = f' :=
  R.sent h

end Ground
end Shoes
end OAI.CategoryTheory.Langlands
