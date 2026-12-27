module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Ferry
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
open _root_.CategoryTheory CategoryTheory Limits Category Subobject
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open P3.Paired Splice
variable {C : Type*} [Category* C] [Abelian C]

/-- A local depth condition. -/
structure Cove (H : Pair C ℤ) where
  lan (i : ℤ) : Subobject (H.R i)
  stable : Stable H lan

namespace Cove

variable {H H' H'' : Pair C ℤ}

abbrev full (u : Cove H) : CochainComplex C ℤ := u.stable.isSub.complex

/-- As in `Splice.air`, shift down one. -/
abbrev cx (u : Cove H) : CochainComplex C ℤ := down.obj u.full

def emb (u : Cove H) : u.cx ⟶ (air C).obj H := down.map u.stable.isSub.ι

instance (u : Cove H) : Mono u.emb := by unfold emb; infer_instance

def Maps (u : Cove H) (u' : Cove H') (f : H ⟶ H') : Prop :=
  ∀ i, MapsTo (f.f i) (u.lan i) (u'.lan i)

namespace Maps
variable {u : Cove H} {v : Cove H'} {w : Cove H''}
variable {f : H ⟶ H'}

def full (h : Maps u v f) : u.full ⟶ v.full :=
  u.stable.isSub.restrict v.stable.isSub ((Pair.complexFunctor _ _).map f)
    (Pair.totals_map h)

def cx (h : Maps u v f) : u.cx ⟶ v.cx := down.map h.full

@[reassoc]
lemma square (h : Maps u v f) :
    h.cx ≫ v.emb = u.emb ≫ (air C).map f := by
  rw [cx, emb, emb, ← down.map_comp, full, IsSub.restrict_ι, down.map_comp]; rfl

end Maps

def inc {u v : Cove H} (h : u.lan ≤ v.lan) : u.cx ⟶ v.cx :=
  down.map (u.stable.isSub.ofLE v.stable.isSub (H.totals_mono h))

@[reassoc]
lemma inc_emb {u v : Cove H} (h : u.lan ≤ v.lan) :
    inc h ≫ v.emb = u.emb := by
  rw [inc, emb, emb, ← down.map_comp, IsSub.ofLE_ι]

instance {u v : Cove H} (h : u.lan ≤ v.lan) : Mono (inc h) :=
  mono_of_mono_fac (inc_emb h)

end Cove

variable {I : Type} [Finite I]

/-- Depth and residue datum over the localization diagram, at `v`. -/
structure Wedge (v : I) (A : Lines I C) where
  c (q : I) : Cove (A.L q)
  o (q : I) : Cove (A.L q)
  le (q : I) : (c q).lan ≤ (o q).lan
  fill (j : ℤ) : Ferries (fun q => (A.fin q).f j) (fun q => (c q).lan j)
  R : CochainComplex C ℤ
  residue : (o v).full ⟶ R

namespace Wedge
variable {v : I} {A A' A'' : Lines I C}

structure Hom (Y : Wedge v A) (E : Wedge v A') where
  G : A.G ⟶ A'.G
  B : A.B ⟶ A'.B
  L (q : I) : A.L q ⟶ A'.L q
  arch : G ≫ A'.arch = A.arch ≫ B
  fin (q : I) : G ≫ A'.fin q = A.fin q ≫ L q
  compact (q : I) : Cove.Maps (Y.c q) (E.c q) (L q)
  wide (q : I) : Cove.Maps (Y.o q) (E.o q) (L q)
  R : Y.R ⟶ E.R
  residue : (wide v).full ≫ E.residue = Y.residue ≫ R

variable {Y : Wedge v A} {E : Wedge v A'} {U : Wedge v A''}

structure SES (i : Hom Y E) (p : Hom E U) : Prop where
  G : IsSES i.G p.G
  B : IsSES i.B p.B
  L (q : I) : IsSES (i.L q) (p.L q)
  compact (q : I) : IsSES (i.compact q).cx (p.compact q).cx
  wide (q : I) : IsSES (i.wide q).cx (p.wide q).cx
  R : IsSES i.R p.R

variable (Y)

abbrev inc (q : I) : (Y.c q).cx ⟶ (Y.o q).cx := Cove.inc (Y.le q)
abbrev head (q : I) := cokernel (Y.inc q)
abbrev printHead (q : I) : (Y.o q).cx ⟶ Y.head q := cokernel.π _

abbrev strip (q : I) := cokernel (Y.c q).emb
abbrev width (q : I) : (air C).obj (A.L q) ⟶ Y.strip q := cokernel.π _

variable (q : I)

lemma head_ses : IsSES (Y.inc q) (Y.printHead q) := IsSES.cokernel _
lemma strip_ses : IsSES (Y.c q).emb (Y.width q) := IsSES.cokernel _

def view : Y.head q ⟶ Y.strip q :=
  cokernel.map _ _ (𝟙 _) (Y.o q).emb (by rw [inc, Cove.inc_emb, id_comp])

@[reassoc] lemma printHead_view : Y.printHead q ≫ Y.view q = (Y.o q).emb ≫ Y.width q :=
  cokernel.π_desc ..

instance : Mono (Y.view q) := by
  have t : ExactPair (Y.printHead q) (cokernel.π _) :=
    .cokernel _
  have z := t.epi_iff.mp (Y.head_ses q).epi
  rw [z] at t
  exact t.four_mono' (k' := 0) (Y.strip_ses q).toExactPair (Y.head_ses q).zero
    (𝟙 _) (Y.o q).emb (Y.view q) (𝟙 _) (by rw [id_comp, inc, Cove.inc_emb])
    (Y.printHead_view q).symm (by simp) inferInstance inferInstance inferInstance

namespace Hom
variable {Y} (f : Hom Y E)

lemma inc :
    Y.inc q ≫ (f.wide q).cx = (f.compact q).cx ≫ E.inc q := by
  rw [← cancel_mono (E.o q).emb, assoc, assoc, (f.wide q).square, Wedge.inc,
    Wedge.inc, Cove.inc_emb_assoc, Cove.inc_emb, (f.compact q).square]

def head : Y.head q ⟶ E.head q := cokernel.map _ _ _ _ (f.inc q)

@[reassoc] lemma printHead_head :
    Y.printHead q ≫ f.head q = (f.wide q).cx ≫ E.printHead q :=
  cokernel.π_desc ..

def strip : Y.strip q ⟶ E.strip q := cokernel.map _ _ _ _ (f.compact q).square.symm

@[reassoc] lemma width_strip :
    Y.width q ≫ f.strip q = (air C).map (f.L q) ≫ E.width q :=
  cokernel.π_desc ..

lemma head_view : f.head q ≫ E.view q = Y.view q ≫ f.strip q := by
  rw [← cancel_epi (Y.printHead q), printHead_head_assoc, printHead_view_assoc,
    printHead_view, width_strip, (f.wide q).square_assoc]
  rfl

end Hom

variable {Y} {i : Hom Y E} {p : Hom E U}

lemma SES.head (h : SES i p) : IsSES (i.head q) (p.head q) :=
  IsSES.nine_right (Y.head_ses q) (E.head_ses q) (U.head_ses q)
    (h.compact q) (h.wide q)
    (i.inc q) (i.printHead_head q)
    (p.inc q) (p.printHead_head q)

lemma SES.strip (h : SES i p) : IsSES (i.strip q) (p.strip q) :=
  IsSES.nine_right (Y.strip_ses q) (E.strip_ses q) (U.strip_ses q)
    (h.compact q) ((h.L q).map (air C))
    (i.compact q).square.symm (i.width_strip q)
    (p.compact q).square.symm (p.width_strip q)

end Wedge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
