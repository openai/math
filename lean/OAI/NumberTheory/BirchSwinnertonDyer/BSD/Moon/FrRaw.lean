module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Frob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RawOps

/-!
# Absolute Frobenius on boxes

The arrow from Frobenius pullback, inducing **geometric** Frobenius.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon

variable {X Y Z : Land}

section
variable {x y : X.Pt}

@[expose, instance_reducible]
def Jet.flip (t : Jet x y) (h : IsLocalHom t.right) : Jet y x :=
  ⟨t.test, t.scm, t.right, t.left, t.right_eq, t.left_eq, h⟩

theorem Box.fly_flip_cancel (A : Box X) (t : Jet x y) (h : IsLocalHom t.right) (α) :
    A.fly (t.flip h) (A.fly t α) = α := by
  let r : Jet x x := ⟨t.test, t.scm, t.left, t.left, t.left_eq, t.left_eq, t.isLocal⟩
  have i : Spec.map (CommRingCat.ofHom (.id t.R)) ≫ r.scm = t.scm := by
    simp [r]
  rw [A.fly_comp_apply t (t.flip h) r (.id t.R) (.id t.R) i i rfl rfl rfl,
    ← A.fly_refine (.refl x) r t.left t.left_eq rfl rfl, fly_refl]
  rfl

theorem Box.fly_flip (A : Box X) (t : Jet x y) (h : IsLocalHom t.right) (β) :
    A.fly t (A.fly (t.flip h) β) = β :=
  A.fly_flip_cancel (t.flip h) t.isLocal β

end

variable {k : Type} [Field k] [Finite k]

section

variable (f : X ⟶ spec k) {a b : X ⟶ Y} (e : Frob f ≫ a = b)

def powAt (x : X.Pt) : Ω x.color →+* Ω x.color :=
  (Frob (x.asArrow ≫ f)).ring

theorem powAt_apply (x : X.Pt) (u) : powAt f x u = u ^ Nat.card k :=
  Frob_ring _ u

open Land

private def arJet (x : X.Pt) : Jet (a x) (b x) :=
  Jet.ofField (Ω x.color) (a x).scm (.id _) (powAt f x) (by simp)
    (by rw [apply_scm, apply_scm, ← Category.assoc, ← Frob_test f x.scm _ (powAt_apply f x),
            Category.assoc, ← comp_scm, e])

private theorem arJet_loc (x : X.Pt) : IsLocalHom (arJet f e x).right :=
  inferInstanceAs (IsLocalHom (powAt f x))

/-- Geometric path, legs arithmetic and identity. -/
def frJet (x : X.Pt) : Jet (b x) (a x) :=
  (arJet f e x).flip (arJet_loc f e x)

private theorem arJet_map (g : Y ⟶ Z) (x : X.Pt)
    (e' : Frob f ≫ a ≫ g = b ≫ g) :
    (arJet f e x).map g = arJet f e' x := by
  simp [arJet, Jet.map, Jet.ofField, apply_scm]

theorem frJet_map (g : Y ⟶ Z) (x : X.Pt)
    (e' : Frob f ≫ a ≫ g = b ≫ g) :
    (frJet f e x).map g = frJet f e' x := by
  simp [frJet, Jet.flip, arJet, Jet.map, Jet.ofField, apply_scm]

theorem frJet_pull (g : Z ⟶ X) (z : Z.Pt)
    (e' : Frob (g ≫ f) ≫ g ≫ a = g ≫ b) :
    frJet f e (g z) = frJet _ e' z := by rfl

namespace Box

variable (A : Box Y)

private theorem arJet_gl {s} (hs : A.Gl a s) :
    A.Gl b (fun x => A.fly (arJet f e x) (s x)) := by
  cases e
  refine (hs.res (Frob f)).congr fun x => ?_
  have e : Frob f ≫ 𝟙 X = Frob f := rfl
  have h := hs.fly (arJet f e x)
  rw [arJet_map f e a x rfl] at h
  exact h.symm

private theorem passes_ar :
    Passes (pull a A) (pull b A) (fun x => A.fly (arJet f e x)) := by
  intro Z g s hs
  have e' : Frob (g ≫ f) ≫ g ≫ a = g ≫ b := by
    rw [← Category.assoc, Frob_nat _ f, Category.assoc, e]
  exact arJet_gl (g ≫ f) e' A hs

private theorem passes_fr :
    Passes (pull b A) (pull a A) (fun x => A.fly (frJet f e x)) := by
  let u := raw.ofHom _ (passes_ar f e A)
  have m : u.Monic := fun x =>
    Function.LeftInverse.injective (A.fly_flip_cancel _ (arJet_loc f e x))
  intro Z g s hs
  apply m.gl
  exact hs.congr (fun z => (A.fly_flip _ (arJet_loc f e (g z)) _).symm)

/-- Frobenius on pullbacks, from b = F≫a to a. -/
def frMove : (pull b A).raw (pull a A) :=
  raw.ofHom _ (passes_fr f e A)

theorem frMove_apply (x α) : frMove f e A x α = A.fly (frJet f e x) α := by rfl

theorem closed_frMove : (frMove f e A).Closed 0 := raw.closed_ofHom ..

theorem bij_frMove : (frMove f e A).Bij :=
  fun x =>
    ⟨Function.LeftInverse.injective (A.fly_flip _ (arJet_loc f e x)),
      Function.RightInverse.surjective (A.fly_flip_cancel _ (arJet_loc f e x))⟩

theorem rp_frMove (g : Z ⟶ X) (e' : Frob (g ≫ f) ≫ g ≫ a = g ≫ b) :
    rp g (frMove f e A) = frMove _ e' A := by
  ext
  rfl

variable {A}

theorem frMove_nat {B : Box Y} (u : A.raw B) :
    (rp a u).comp (frMove f e A) = (frMove f e B).comp (rp b u) :=
  raw.ext' fun x α => (u.fly (frJet f e x) α).symm

theorem frMove_pull (g : Y ⟶ Z) (C : Box Z) (e' : Frob f ≫ a ≫ g = b ≫ g) :
    frMove f e (pull g C) = frMove f e' C := by
  ext
  erw [frMove_apply f e (pull g C), frMove_apply f e' C, ← C.fly_map, frJet_map _ _ _ _ e']
  rfl

end Box
end

namespace Box

/-- From Frobenius pullback. -/
@[expose]
def frRaw (f : X ⟶ spec k) (A : Box X) : (pull (Frob f) A).raw A :=
  frMove f (Category.comp_id _) A

/-- Over the finite field. -/
@[expose]
def frEndRaw (A : Box (spec k)) : A.raw A :=
  frMove (𝟙 _) (Frob_over (𝟙 _)) A

theorem closed_frRaw (f : X ⟶ spec k) (A : Box X) : (frRaw f A).Closed 0 :=
  closed_frMove ..

theorem bij_frRaw (f : X ⟶ spec k) (A : Box X) : (frRaw f A).Bij :=
  bij_frMove _ _ _

theorem frRaw_nat (f : X ⟶ spec k) {A B : Box X} (u : A.raw B) :
    u.comp (frRaw f A) = (frRaw f B).comp (rp (Frob f) u) :=
  frMove_nat f (Category.comp_id _) u

theorem frRaw_pull {f : X ⟶ spec k} {a b : X ⟶ Y}
    (e : Frob f ≫ a = b) (A : Box Y) :
    frRaw f (pull a A) = (frMove f e A).comp (rebase e A) := by
  cases e
  exact frMove_pull f (Category.comp_id _) a A rfl

variable (A : Box (spec k))

theorem closed_frEndRaw : A.frEndRaw.Closed 0 := closed_frMove ..

theorem bij_frEndRaw : A.frEndRaw.Bij := bij_frMove _ _ _

theorem frRaw_base (f : X ⟶ spec k) :
    frRaw f (pull f A) = (rp f A.frEndRaw).comp (rebase (Frob_over f) A) := by
  exact frRaw_pull (Frob_over f) A

theorem frEndRaw_apply (p : Pin k) (α) :
    A.frEndRaw p.pt α = A.gal p (fr k) α := by
  erw [frEndRaw, frMove_apply _ (Frob_over (𝟙 (spec k))) A p.pt α, gal]
  let i := p.root.comp (fr k).toRingEquiv.toRingHom
  refine DFunLike.congr_fun (A.fly_refine _ _ i ?_ ?_ rfl) _
  · have hi : i.comp (algebraMap _ _) = p.pt.ring := by
      ext r
      change p.root (fr k _) = _
      rw [(fr k).commutes, Pin.root_algebraMap]
    rw [← (p.jet p (fr k)).ring_scm, Pin.jet_ring, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact (congrArg (fun j => Spec.map (CommRingCat.ofHom j)) hi).trans (pt_ring_scm p.pt)
  · exact RingHom.ext fun a => (powAt_apply _ _ (p.root (fr k a))).trans
      (by rw [← map_pow, fr_apply_pow]; rfl)

theorem frEndRaw_nat {A B : Box (spec k)} (u : A.raw B) :
    u.comp A.frEndRaw = B.frEndRaw.comp u :=
  frMove_nat _ (Frob_over (𝟙 _)) u

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
