module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Activation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Skinny

/-!
# Bands and zones for sharp estimates

A zone specifies the place and the two endpoints of a band.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Ribbon

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P5

structure Zone where
  v : Place ℚ
  k : ℝ
  l : ℝ

abbrev bandObj (X : Ribbon) (C : Context) (z : Zone) :=
  ((X.wide C).band z.v).B z.k z.l

variable {C : Context} {X Y Z : Ribbon}

structure StrictLink (C : Context) (X Y : Ribbon) (v : Place ℚ) : Prop
    extends Link C X Y where
  strict : ((res C X Y).localMap v).Fits 1

/-- Restriction at the same endpoints (junk default). -/
def bandRes (C : Context) (X Y : Ribbon) (z : Zone) :
    X.bandObj C z ⟶ Y.bandObj C z := by
  classical
  exact if h : StrictLink C X Y z.v then
    ((res C X Y).localMap z.v).app (h.strict.refl z.k) (h.strict.refl z.l)
  else 0

namespace StrictLink

variable {v : Place ℚ}

lemma bandRes_eq (z : Zone) (h : StrictLink C X Y z.v) :
    bandRes C X Y z = ((res C X Y).localMap z.v).app (h.strict.refl z.k) (h.strict.refl z.l) := by
  rw [bandRes,dite_eq_left h]

lemma trans (h : StrictLink C X Y v) (j : StrictLink C Y Z v) : StrictLink C X Z v :=
  ⟨h.toLink.trans j.toLink, by
    rw [← h.toLink.band_comp j.toLink]
    exact h.strict.trans j.strict⟩


@[reassoc]
lemma comp (z : Zone) (h : StrictLink C X Y z.v) (j : StrictLink C Y Z z.v) :
    bandRes C X Y z ≫ bandRes C Y Z z = bandRes C X Z z := by
  rw [h.bandRes_eq, j.bandRes_eq, (h.trans j).bandRes_eq, Wide.Band.Hom.app_app,
    Wide.Band.Hom.congr_app (h.toLink.band_comp j.toLink z.v)]

@[reassoc]
lemma comm (z : Zone) {W}
    (h : StrictLink C X Y z.v) (j : StrictLink C Y W z.v)
    (k : StrictLink C X Z z.v) (l : StrictLink C Z W z.v) :
    bandRes C X Y z ≫ bandRes C Y W z =
      bandRes C X Z z ≫ bandRes C Z W z := by
  rw [h.comp z j, k.comp z l]

end StrictLink

/-- Restriction inducing literal equality on bands. -/
structure Coincide (C : Context) (X Y : Ribbon) (v : Place ℚ) : Prop extends Link C X Y where
  strict : ((res C X Y).localMap v).StrictEq

namespace Coincide
variable {v : Place ℚ}

lemma of_mirror (h : Link C X Y) (eq : X.mirror v = Y.mirror v) : Coincide C X Y v :=
  ⟨h, h.strictEq v eq⟩

lemma refl (hx : X.Valid C) (v) : Coincide C X X v :=
  of_mirror (.refl hx) rfl

lemma tight (h : Coincide C X Y v) : StrictLink C X Y v :=
  ⟨h.toLink,h.strict.fits⟩

lemma obj (z : Zone) (h : Coincide C X Y z.v) : X.bandObj C z = Y.bandObj C z :=
  h.strict.B _ _

lemma eq (z : Zone) (h : Coincide C X Y z.v) :
    bandRes C X Y z = eqToHom (h.obj z) := by
  rw [h.tight.bandRes_eq]; exact h.strict.app _ _

lemma iso (z : Zone) (h : Coincide C X Y z.v) :
    IsIso (bandRes C X Y z) := by rw [h.eq]; infer_instance

end Coincide

lemma bandRes_self (hx : X.Valid C) (z : Zone) :
    bandRes C X X z = 𝟙 _ :=
  (Coincide.refl hx _).eq z

lemma Valid.mirror_coincide (hx : X.Valid C) (v) : Coincide C (X.mirror v) X v :=
  ⟨hx.mirror_link v,hx.mirror_eq v⟩

lemma Valid.ghost_coincide (hx : X.Valid C) (v) (s) : Coincide C (X.ghost v s) X v :=
  ⟨hx.ghost_link v s,hx.ghost_eq v s⟩

lemma Reset.coincide {v : Place ℚ} (h : X.Reset Y v.spare)
    (hx : X.Valid C) (hy : Y.Valid C) : Coincide C X Y v :=
  ⟨h.link hx hy,h.spare_eq hx hy⟩

lemma Restrict.tight (h : X.Restrict Y)
    (hx : X.Valid C) (hy : Y.Valid C) (v) : StrictLink C X Y v :=
  ⟨h.link hx hy,h.fits hx hy v⟩

lemma StrictLink.refl (hx : X.Valid C) (v) : StrictLink C X X v :=
  (Coincide.refl hx v).tight

variable {I J : Type} {u : I → ℝ}

structure Zone.Small (u : I → ℝ) (z : I → Zone) : Prop where
  size : ExpLin u (fun i => (z i).v.size)
  k : ExpLin u (fun i => (z i).k)
  l : ExpLin u (fun i => (z i).l)

variable {z : I → Zone}

lemma Zone.Small.mono (h : Small u z) {w} (e : Lin w u) : Small w z :=
  ⟨h.size.mono e,h.k.mono e,h.l.mono e⟩

lemma Zone.Small.comp (h : Small u z) (f : J → I) : Small (u ∘ f) (z ∘ f) :=
  ⟨h.size.comp f,h.k.comp f,h.l.comp f⟩

end BSD.P4.Ribbon

namespace BSD.P5.Affordable

variable {I : Type*} {u : I → ℝ} {R : Rate}

section
variable {C : Type*} [Category* C] [Preadditive C] [Price C]
variable {X Y X' Y' : I → C}

lemma along_eq (e : ∀ i, X i = Y i) :
    Affordable R u (fun i => CategoryTheory.eqToHom (e i)) := by
  have := funext e
  subst Y; exact .id X

lemma of_eq_square (sx : ∀ i, X i = X' i) (sy : ∀ i, Y i = Y' i)
    {f : ∀ i, X i ⟶ Y i} {g : ∀ i, X' i ⟶ Y' i}
    (h : Affordable R u f)
    (e : ∀ i, f i ≫ CategoryTheory.eqToHom (sy i) = CategoryTheory.eqToHom (sx i) ≫ g i) :
    Affordable R u g := by
  have : X = X' := funext sx
  subst X'
  have : Y = Y' := funext sy
  subst Y'
  exact h.congr (fun i => by simpa using e i)

end

open P4 P4.Ribbon
variable {C : Context} {X Y X' Y' : I → Ribbon} {z w : I → Zone}

lemma coincide (c : ∀ i, Coincide C (X i) (Y i) (z i).v) :
    Affordable R u (fun i => bandRes C (X i) (Y i) (z i)) :=
  (along_eq (fun i => (c i).obj (z i))).congr (fun i => ((c i).eq _).symm)

lemma shift_band
    {f : ∀ i, (X i).bandObj C (z i) ⟶ (Y i).bandObj C (w i)}
    {g : ∀ i, (X' i).bandObj C (z i) ⟶ (Y' i).bandObj C (w i)}
    (h : Affordable R u f)
    (x : ∀ i, Coincide C (X i) (X' i) (z i).v)
    (y : ∀ i, Coincide C (Y i) (Y' i) (w i).v)
    (e : ∀ i, f i ≫ bandRes C (Y i) (Y' i) (w i) =
      bandRes C (X i) (X' i) (z i) ≫ g i) :
    Affordable R u g :=
  h.of_eq_square (fun i => (x i).obj _) (fun i => (y i).obj _)
    (fun i => by rw [← (x i).eq, ← (y i).eq]; exact e i)

lemma shift_res
    (h : Affordable R u (fun i => bandRes C (X i) (Y i) (z i)))
    (x : ∀ i, Coincide C (X i) (X' i) (z i).v)
    (y : ∀ i, Coincide C (Y i) (Y' i) (z i).v)
    (xy : ∀ i, StrictLink C (X i) (Y i) (z i).v)
    (xy' : ∀ i, StrictLink C (X' i) (Y' i) (z i).v) :
    Affordable R u (fun i => bandRes C (X' i) (Y' i) (z i)) :=
  h.shift_band x y (fun i => (xy i).comm _ (y i).tight (x i).tight (xy' i))

end BSD.P5.Affordable

end OAI.NumberTheory.BirchSwinnertonDyer
