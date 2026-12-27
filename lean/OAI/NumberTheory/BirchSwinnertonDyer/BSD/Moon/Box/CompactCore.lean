module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftDerived

/-!
# Compact pushforward

Object and arrow. Mirrors the API of `DerivedPush.lean`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Moon.Box

variable {X Y : Land} (f : X ⟶ Y) {A B C : Box X} {i : ℤ}

structure KChoice (f : X ⟶ Y) where
  D : Land
  j : X ⟶ D
  q : D ⟶ Y
  hj : Op j
  hq : Compact f → Proper q
  w : j ≫ q = f

opaque kChoice (f : X ⟶ Y) : KChoice f := Classical.choice (by
  by_cases h : Compact f
  · obtain ⟨D,j,q,hj,hq,w⟩ := h
    exact ⟨D,j,q,hj,fun _ => hq,w⟩
  · exact ⟨_,𝟙 _,f,.id _,fun hf => (h hf).elim,rfl⟩)

/-- Compact pushforward along a compactifiable map.
(Defined for all maps; for noncompactifiable maps there is no guarantee.) -/
def K! (A : Box X) : Box Y :=
  R (kChoice f).q (left (kChoice f).hj.et A)

def km : (A ⟶ B) →+ (K! f A ⟶ K! f B) :=
  (rm (kChoice f).q).comp (lm (kChoice f).hj.et)

@[simp] theorem km_id (A : Box X) : km f (𝟙 A) = 𝟙 _ := by
  unfold km K!
  simp

@[reassoc, simp] theorem km_comp (a : A ⟶ B) (b : B ⟶ C) :
    km f (a ≫ b) = km f a ≫ km f b := by
  unfold km K!
  simp

@[simp] theorem km_eqToHom (e : A = B) :
    km f (eqToHom e) = eqToHom (congrArg (K! f) e) := by
  subst e; exact km_id ..

instance (a : A ⟶ B) [IsIso a] : IsIso (km f a) :=
  ⟨km f (inv a), by rw [← km_comp]; simp, by rw [← km_comp]; simp⟩

@[simp] theorem km_inv (a : A ⟶ B) [IsIso a] :
    km f (inv a) = inv (km f a) := by
  rw [← cancel_epi (km f a), ← km_comp]
  simp

theorem Deg.km {a : A ⟶ B} (d : Deg i a) : Deg i (km f a) :=
  (d.lm _).rm _

@[simp] theorem part_km (k) (a : A ⟶ B) :
    part k (km f a) = km f (part k a) := by
  unfold km K!
  simp

@[simp] theorem par_km (k) (a : A ⟶ B) :
    par k (km f a) = km f (par k a) := by
  unfold km K!
  simp

@[simp] theorem odd_km (a : A ⟶ B) :
    odd (km f a) = km f (odd a) :=
  par_km f 1 a

variable {f} {g h : X ⟶ Y}

@[instance_reducible]
def keq (e : f = g) (A : Box X) : K! f A ⟶ K! g A :=
  eqToHom (congrArg (fun k => K! k A) e)

@[simp] theorem keq_refl (f : X ⟶ Y) (A : Box X) :
    keq (rfl : f = f) A = 𝟙 _ := rfl

instance (e : f = g) (A : Box X) : IsIso (keq e A) := by
  subst e; rw [keq_refl]; infer_instance

@[simp] theorem deg_keq (e : f = g) (A : Box X) : Deg 0 (keq e A) :=
  deg_eqToHom _

@[simp] theorem inv_keq (e : f = g) (A : Box X) :
    inv (keq e A) = keq e.symm A := by
  subst e; simp

@[reassoc (attr := simp)] theorem keq_trans (e : f = g) (w : g = h) (A : Box X) :
    keq e A ≫ keq w A = keq (e.trans w) A := by
  subst e; subst w; simp

@[reassoc] theorem keq_nat (e : f = g) (a : A ⟶ B) :
    km f a ≫ keq e B = keq e A ≫ km g a := by
  subst e; simp

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
