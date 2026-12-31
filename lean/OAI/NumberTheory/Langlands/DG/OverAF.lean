module

public import OAI.NumberTheory.Langlands.DG.DGPlay
public import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.DG.Pointwise

/-!
# Enhancements of additive functors

Index by the underlying AF, with definitionally equal values on objects.
An additive natural transformation admits enhancement if it is induced
by a morphism of the enhancements; this predicate is closed under
composition and whiskering.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open _root_.CategoryTheory
open scoped Ac
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

namespace Shape

variable {K : Shape} {D : DGCat}

structure Over (obj : K.Obj → D.Obj) where
  tau : K.Co D obj obj
  deg : Deg 1 tau
  eqn : (K.Co D _ _).d tau + conv tau tau = 0
  point (i) : val tau (K.point i) = 0
  mark {i j} (x : K.edge i j) (hx : K.marked x) :
    ∃ a : D.Z (obj i) (obj j), a.1 = val tau x ∧ IsIso (D.π a)

variable {obj : K.Obj → D.Obj}

@[instance_reducible]
def Over.diag (s : Over obj) : Diag K D :=
  { s with obj }

def Over.mkDiag (s : K.MC D) : Over s.obj :=
  ⟨s.tau, s.deg, s.eqn, s.point, s.mark⟩

lemma Over.ext {s t : Over obj} (h : s.diag = t.diag) : s = t := by
  rcases s with ⟨⟩
  rcases t with ⟨⟩
  cases h
  rfl

end Shape

variable {C D E N : DGCat.{0}}
  [Stable C] [Stable D] [Stable E] [Stable N]

set_option backward.isDefEq.respectTransparency.types false in
structure OverAF (f : AF C.triCat.ac D.triCat.ac) where
  data : @Shape.Over C.bar D f.obj
  map_eq {X Y : C.triCat.ac} (u : Mor X Y) :
    (@acFunctor C D _ _ data.diag.h _).map u = f.map u

namespace OverAF

variable {f g k : AF C.triCat.ac D.triCat.ac}
  {j : AF D.triCat.ac E.triCat.ac}

@[instance_reducible]
def enh (p : OverAF f) : Enh C D :=
  p.data.diag

lemma ext {p q : OverAF f} (h : p.enh = q.enh) : p = q := by
  cases p; cases q
  exact OverAF.mk.injEq .. |>.mpr (Shape.Over.ext h)

lemma act (p : OverAF f) {X Y : C.triCat.ac} (u : Mor X Y) :
    p.enh.h.map (show C.triCat.unpack X ⟶ C.triCat.unpack Y from u) = f.map u :=
  p.map_eq u

def basic (F : Enh C D) : OverAF (acFunctor F.h) :=
  ⟨.mkDiag F, fun _ => rfl⟩

def id (C : DGCat.{0}) [Stable C] : OverAF (AF.id C.triCat.ac) :=
  ⟨.mkDiag C.eta, fun {X Y} u => @DGCat.eta_h_map C X Y u⟩

def seq (p : OverAF f) (q : OverAF j) : OverAF (f.seq j) where
  data := .mkDiag (q.enh.comp p.enh)
  map_eq {X Y} u := by
    refine (@DGCat.Obj.comp_h_map _ _ _ q.enh p.enh X Y u).trans ?_
    exact (congrArg q.enh.h.map (p.act u)).trans (q.act _)


lemma basic_enh (F : Enh C D) : (basic F).enh = F := rfl
lemma seq_enh (p : OverAF f) (q : OverAF j) : (p.seq q).enh = q.enh.comp p.enh := rfl
lemma id_enh : (id C).enh = C.eta := rfl

lemma id_seq (p : OverAF f) : (id C).seq p = p :=
  ext (by rw [seq_enh,id_enh,DGCat.Obj.comp_eta])
lemma seq_id (p : OverAF f) : p.seq (id D) = p :=
  ext (by rw [seq_enh,id_enh,DGCat.Obj.eta_comp])
lemma seq_assoc (p : OverAF f) (q : OverAF j) {l : AF E.triCat.ac N.triCat.ac} (r : OverAF l) :
    (p.seq q).seq r = p.seq (q.seq r) :=
  ext (by rw [seq_enh,seq_enh,seq_enh,seq_enh,DGCat.Obj.comp_assoc])

variable (p : OverAF f) (q : OverAF g)

def under (a : p.enh ⟶ q.enh) : AT f g where
  app X := atV a X
  natural {X Y} t := by
    rw [← p.map_eq, ← q.map_eq]
    exact @atV_nat _ _ _ _ a X Y t

def promoted (t : AT f g) : Prop :=
  ∃ a, p.under q a = t

def underIso (a : p.enh ≅ q.enh) : AI f g where
  app X := ⟨(p.under q a.hom).app X, (q.under p a.inv).app X,
    atV_hom_inv_id a X, atV_inv_hom_id a X⟩
  natural := (p.under q a.hom).natural

lemma promoted_under (a) : p.promoted q (p.under q a) :=
  ⟨_, rfl⟩

lemma promoted_underIso (a) : p.promoted q (p.underIso q a).hom :=
  ⟨a.hom, rfl⟩

lemma promoted_id : p.promoted p (.id f) :=
  ⟨𝟙 _, AT.ext fun X => atV_id p.enh X⟩

variable {p q} {r : OverAF k}

lemma under_seq (a : p.enh ⟶ q.enh) (b : q.enh ⟶ r.enh) :
    p.under r (a ≫ b) = (p.under q a).seq (q.under r b) :=
  AT.ext fun X => atV_comp a b X

lemma under_add (a b : p.enh ⟶ q.enh) :
    p.under q (a+b) = p.under q a + p.under q b :=
  AT.ext fun X => atV_add a b X

lemma promoted_iso {t : AI f g} (h : p.promoted q t.hom) :
    ∃ a, p.underIso q a = t := by
  obtain ⟨a, ha⟩ := h
  have e (X : C.triCat.ac) :
      atV a X = (t.app X).untri.hom := congrArg (·.app X) ha
  have iso : IsIso a :=
    isIso_of_atV a fun X => by erw [e]; exact Iso.isIso_hom _
  exact ⟨asIso a, AI.ext e⟩

lemma promoted.inv {t : AI f g} (h : p.promoted q t.hom) : q.promoted p t.inv := by
  obtain ⟨a, rfl⟩ := promoted_iso h
  exact ⟨a.inv, rfl⟩

lemma promoted.seq {t : AT f g} {u : AT g k}
    (h : p.promoted q t) (i : q.promoted r u) : p.promoted r (t.seq u) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := i
  exact ⟨_, under_seq a b⟩

lemma promoted.add {t u : AT f g} (h : p.promoted q t) (i : p.promoted q u) :
    p.promoted q (t+u) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := i
  exact ⟨_, under_add a b⟩

lemma promoted_of {t : AT f g} {F G : Enh C D} (a : F ⟶ G)
    (ef : p.enh = F) (eg : q.enh = G)
    (e : ∀ X : C.triCat.ac, Aligned
      (atV a X)
      (show D.triCat.unpack (f X) ⟶ D.triCat.unpack (g X) from t.app X)) :
    p.promoted q t := by
  subst F G
  exact ⟨a, AT.ext fun X => (e X).eq⟩

lemma promoted.post {t : AT f g} (h : p.promoted q t) (e : OverAF j) :
    (p.seq e).promoted (q.seq e) (t.post j) := by
  obtain ⟨a,rfl⟩ := h
  exact promoted_of (postMap e.enh a) (seq_enh ..) (seq_enh ..)
    fun X => .of_eq ((atV_postMap _ a X).trans (e.act ((p.under q a).app X)))

lemma promoted.pre {t : AT f g} (h : p.promoted q t)
    {i : AF E.triCat.ac C.triCat.ac} (e : OverAF i) :
    (e.seq p).promoted (e.seq q) (t.pre i) := by
  obtain ⟨a,rfl⟩ := h
  exact promoted_of (preMap e.enh a) (seq_enh ..) (seq_enh ..)
    fun X => (Aligned.of_eq (atV_preMap e.enh a X)).trans .refl

end OverAF
end OAI.NumberTheory.Langlands.DG
