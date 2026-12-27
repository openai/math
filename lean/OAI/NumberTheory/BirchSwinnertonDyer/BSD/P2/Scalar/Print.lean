module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BaseScalar

/-!
# Repacking scalar comparisons

With arbitrary plots, a comparison isomorphism of scalar
diagrams only depends on the table of raw objects, maps
and product matrices. We use this little lemma as a way to
make small definitional equalities suffice for transporting
a comparison between two presentations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P2.Scalar
open Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}
variable {G : Layout A P S r} {M : Support A R}


/-- Raw data. -/
structure Print (card : ∀ {D}, G.Good D → Raw R) where
  arrow : ∀ {D E} (d : G.Good D) (e : G.Good E), D ≤ E → (card d ⟶ card e)
  unit : ∀ {D} (d : G.Good D), Twist.base r ≤ D → Matrix (card d).shape (1 : Shape) R
  product : ∀ {D E} (d : G.Good D) (e : G.Good E),
    Disjoint (D.live r) (E.live r) → ∀ {F} (f : G.Good F),
    D.boxplus r E ≤ F → Matrix (card f).shape ((card d).shape * (card e).shape : Shape) R

variable {c v : ∀ {D}, G.Good D → Raw R}

structure Print.Match (M : Support A R) (U : Print c) (V : Print v) where
  atD : ∀ {D} (d : G.Good D), c d ⟶ v d
  invD : ∀ {D} (d : G.Good D), v d ⟶ c d
  li : ∀ {D} (d : G.Good D), atD d ≫ invD d = 𝟙 _
  ri : ∀ {D} (d : G.Good D), invD d ≫ atD d = 𝟙 _
  over : ∀ {s D} (d : G.On s D), (atD d.good).over (M s) ∧ (invD d.good).over (M s)
  natural : ∀ {D E} (d : G.Good D) (e : G.Good E) h,
    U.arrow d e h ≫ atD e = atD d ≫ V.arrow d e h
  unit : ∀ {s D} (d : G.On s D) h, (atD d.good).matrix * U.unit d.good h = V.unit d.good h
  prod : ∀ {s t w} (x : Forked s t w) {D E F}
    (d : G.On s D) (e : G.On t E) (f : G.On w F) h,
    (atD f.good).matrix * U.product d.good e.good (d.disjoint e x) f.good h =
    V.product d.good e.good (d.disjoint e x) f.good h *
      mkron (atD d.good).matrix (atD e.good).matrix

variable {X Y : Scalar G (Plot.any R) M}

variable {L : Plot R}

def sheet (X : Scalar G L M) : Print (fun d => X.raw d) where
  arrow := X.rawMap
  unit d h := (X.rawUnit d h).matrix
  product d e hd _ f h := (X.rawMul d e hd f h).matrix

def imprint (u : X.Eqv Y) : Print.Match M X.sheet Y.sheet where
  atD := u.rawApp
  invD := u.symm.rawApp
  li d := IsIso.hom_inv_id (u.rawApp d)
  ri d := IsIso.inv_hom_id (u.rawApp d)
  over d := ⟨(u.hereApp d).raw_over,(u.symm.hereApp d).raw_over⟩
  natural := u.naturality
  unit d h := congrArg Proj.Hom.matrix (congrArg Proj.Hom.raw (u.app_unit d h))
  prod x _ _ _ d e f h :=
    congrArg Proj.Hom.matrix (congrArg Proj.Hom.raw (u.app_mul x d e f h))

def extrude (u : Print.Match M X.sheet Y.sheet) : X.Eqv Y where
  rawApp := u.atD
  naturality := u.natural
  lift_app d := by
    let v : X.obj d ⟶ Y.obj d :=
      ⟨fun i => u.atD _, fun i => (u.over (d.on i)).1,VP.good_any _⟩
    let w : Y.obj d ⟶ X.obj d :=
      ⟨fun i => u.invD _, fun i => (u.over (d.on i)).2,VP.good_any _⟩
    exact v.liftWith ⟨w,by ext i : 1; exact u.li _,by ext i : 1; exact u.ri _⟩
  app_unit d h := Proj.Hom.raw_ext (Proj.Hom.ext_matrix (u.unit d h))
  app_mul x _ _ _ d e f h := Proj.Hom.raw_ext (Proj.Hom.ext_matrix (u.prod x d e f h))


def Print.Match.move {U U' : Print c} {V V' : Print v}
    (h : U = U') (k : V = V') (w : Match M U V) : Match M U' V' where
  atD := w.atD
  invD := w.invD
  li := w.li
  ri := w.ri
  over := w.over
  natural := by subst U'; subst V'; exact w.natural
  unit := by subst U'; subst V'; exact w.unit
  prod := by subst U'; subst V'; exact w.prod

variable {H : Layout A P S r}

def Print.sub (U : Print c) (h : H ≤ G) : Print (fun d => c (h.good d)) where
  arrow d e := U.arrow (h.good d) (h.good e)
  unit d := U.unit (h.good d)
  product d e hd _ f := U.product (h.good d) (h.good e) hd (h.good f)

theorem sheet_restrict (W : Scalar G L M) (h : H ≤ G) :
    (W.restrict h).sheet = W.sheet.sub h := rfl

variable {A' P' S' : Type*} [AddCommGroup P'] [PartialOrder P']
variable [AddCommGroup S'] [PartialOrder S'] [SeamFlip S']
variable {r' : P'} {G' : Layout A' P' S' r'}

def Print.rename (U : Print c) (ρ : Layout.Rename G' G) : Print (fun d => c (ρ.good d)) where
  arrow d e h := U.arrow (ρ.good d) (ρ.good e) (ρ.mono d e h)
  unit d h := U.unit (ρ.good d) (ρ.base_le d h)
  product d e hd _ f h :=
    U.product (ρ.good d) (ρ.good e) (ρ.disjoint hd) (ρ.good f) (ρ.box_le d e hd f h)

theorem sheet_rename (W : Scalar G L M) (ρ : Layout.Rename G' G) {M' : Support A' R}
    (p : ρ.Admits M' M) :
    (W.rename ρ p).sheet = W.sheet.rename ρ := rfl

variable {S₂ : Type*} [Ring S₂]

def Print.bc (U : Print c) (f : R →+* S₂) :
    Print (fun d => (Raw.baseChange f).obj (c d)) where
  arrow d e h := (Raw.baseChange f).map (U.arrow d e h)
  unit d h := (U.unit d h).map f
  product d e hd _ g h := (U.product d e hd g h).map f

theorem sheet_bc (W : Scalar G L M) {L' : Plot S₂} (F : PlotHom L L')
    {M' : Support A S₂} (p : F.Supported M M') :
    (W.baseChange F p).sheet = W.sheet.bc F.f := rfl

end BSD.P2.Scalar

end OAI.NumberTheory.BirchSwinnertonDyer
