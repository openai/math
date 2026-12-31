module

public import OAI.NumberTheory.Langlands.AG.EQC.BShort
public import OAI.NumberTheory.Langlands.AG.ELine.Line
public import OAI.NumberTheory.Langlands.AG.QC.BShortScheme

/-!
# Rank-tagged isomorphism classes
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}


/-- A rank tag lets us work even over empty spaces. -/
structure Bundle (G : GD X) where
  obj : EQC G
  rank : ℕ
  has : obj.val.HasRank rank

namespace Bundle

variable (A : Bundle G)

def bund : EQC.Bund G := ⟨A.obj, A.has.isBundle⟩

def dual : Bundle G := ⟨EQC.dual A.bund, A.rank, A.has.dual⟩

def pull {f : Y ⟶ X} (g : GD.Map H G f) : Bundle H :=
  ⟨(EQC.pull g).obj A.obj, _, A.has.pull _⟩

def ofLine (L : ELine G) : Bundle G := ⟨L.sheaf, 1, L.isLine⟩

def asLine (h : A.rank = 1) : ELine G := ⟨A.obj, by simpa [h] using A.has⟩

def setoid (G : GD X) : Setoid (Bundle G) where
  r A B := A.rank = B.rank ∧ Nonempty (A.obj ≅ B.obj)
  iseqv :=
    ⟨fun _ => ⟨rfl,⟨.refl _⟩⟩,
      fun ⟨e,⟨i⟩⟩ => ⟨e.symm,⟨i.symm⟩⟩,
      fun ⟨e,⟨i⟩⟩ ⟨f,⟨j⟩⟩ => ⟨e.trans f, ⟨i ≪≫ j⟩⟩⟩

end Bundle

def Vec (G : GD X) := Quotient (Bundle.setoid G)

def Bundle.vec (A : Bundle G) : Vec G := Quotient.mk _ A

lemma vec_eq {A B : Bundle G} :
    A.vec = B.vec ↔ A.rank = B.rank ∧ Nonempty (A.obj ≅ B.obj) :=
  ⟨Quotient.exact, @Quotient.sound _ (Bundle.setoid G) _ _⟩

namespace Vec

def lift {α : Sort*} (f : Bundle G → α)
    (h : ∀ A B : Bundle G, A.rank = B.rank → (A.obj ≅ B.obj) → f A = f B) :
    Vec G → α :=
  Quotient.lift f (fun A B ⟨e,⟨i⟩⟩ => h A B e i)

@[induction_eliminator, elab_as_elim]
lemma inductionOn {motive : Vec G → Prop} (A : Vec G) (vec : ∀ A : Bundle G, motive A.vec) :
    motive A := Quotient.inductionOn A vec

def rank : Vec G → ℕ := lift Bundle.rank (fun _ _ e _ => e)

def dual : Vec G → Vec G :=
  lift (fun A => A.dual.vec) (fun A B e i =>
    vec_eq.mpr ⟨e, ⟨EQC.dualIso A.bund B.bund i⟩⟩)

def pull {f : Y ⟶ X} (g : GD.Map H G f) : Vec G → Vec H :=
  lift (fun A => (A.pull g).vec) (fun _ _ e i =>
    vec_eq.mpr ⟨e, ⟨(EQC.pull g).mapIso i⟩⟩)

def ofLine (L : ELine G) := (Bundle.ofLine L).vec

variable (A : Vec G) {f : Y ⟶ X} (g : GD.Map H G f)

@[simp] lemma rank_dual : A.dual.rank = A.rank := by induction A; rfl
@[simp] lemma rank_pull : (A.pull g).rank = A.rank := by induction A; rfl
@[simp] lemma rank_ofLine (L : ELine G) : (ofLine L).rank = 1 := rfl
@[simp] lemma pull_dual : A.dual.pull g = (A.pull g).dual := by induction A; rfl
@[simp] lemma pull_ofLine (L : ELine G) : (ofLine L).pull g = ofLine (L.pull g) := rfl
@[simp] lemma dual_ofLine (L : ELine G) : (ofLine L).dual = ofLine L.dual := rfl

@[simp] lemma dual_dual : A.dual.dual = A := by
  induction A with
  | vec A =>
    change A.dual.dual.vec = A.vec
    exact vec_eq.mpr ⟨rfl,⟨(EQC.bidualIso A.bund).symm⟩⟩

lemma exists_line (h : A.rank = 1) : ∃ L, A = ofLine L := by
  induction A with
  | vec A =>
    refine ⟨A.asLine h, ?_⟩
    exact vec_eq.mpr ⟨h,⟨.refl _⟩⟩

end Vec

namespace Vec

inductive SES : Vec G → Vec G → Vec G → Prop where
  | vec {A B C : Bundle G} {i : A.obj ⟶ C.obj} {p : C.obj ⟶ B.obj} :
      A.rank + B.rank = C.rank → EQC.BShort i p → SES A.vec B.vec C.vec

variable {A B C D E : Vec G}

namespace SES

lemma ranks (h : SES A B C) : A.rank + B.rank = C.rank := by cases h with | vec e _ => exact e

lemma witness {A B C : Bundle G} (h : SES A.vec B.vec C.vec) :
    ∃ (i : A.obj ⟶ C.obj) (p : C.obj ⟶ B.obj), EQC.BShort i p := by
  generalize ea : A.vec = a at h
  generalize eb : B.vec = b at h
  generalize ec : C.vec = c at h
  cases h with
  | @vec _ _ _ i p _ h =>
    obtain ⟨u⟩ := (vec_eq.mp ea.symm).2
    obtain ⟨v⟩ := (vec_eq.mp eb.symm).2
    obtain ⟨w⟩ := (vec_eq.mp ec.symm).2
    exact ⟨u.inv ≫ i ≫ w.hom, w.inv ≫ p ≫ v.hom,
      h.of_iso u w v (by simp) (by simp)⟩

lemma dual (h : SES A B C) : SES B.dual A.dual C.dual := by
  cases h with
  | @vec A B C _ _ e h =>
    change SES B.dual.vec A.dual.vec C.dual.vec
    exact .vec ((add_comm ..).trans e) h.dual

lemma pull (h : SES A B C) {f : Y ⟶ X} (g : GD.Map H G f) :
    SES (A.pull g) (B.pull g) (C.pull g) := by
  cases h with
  | @vec A B C _ _ e h =>
    change SES (A.pull g).vec (B.pull g).vec (C.pull g).vec
    exact .vec e (h.pull g)

lemma eq_right (h : SES A B C) (ha : A.rank = 0) : B = C := by
  cases h with
  | @vec A B C i p e h =>
    change A.rank = 0 at ha
    rw [ha, zero_add] at e
    have : IsIso ((EQC.forget G).map p) :=
      (QC.isIso_iff_surjective_rank p.hom h.mid h.right).mpr
        ⟨h.surjective, fun t => by rw [C.has.fiberRank, B.has.fiberRank, e]⟩
    have := isIso_of_reflects_iso p (EQC.forget G)
    exact vec_eq.mpr ⟨e,⟨(asIso p).symm⟩⟩

lemma eq_left (h : SES A B C) (hb : B.rank = 0) : A = C := by
  have := h.dual.eq_right (by simpa using hb)
  rw [← dual_dual A, this, dual_dual]

lemma zero_left (B : Vec G) : ∃ A, A.rank = 0 ∧ SES A B B := by
  induction B with
  | vec B =>
    obtain ⟨F,i,h⟩ := EQC.exists_kernel (p := 𝟙 B.obj) (fun _ _ x => ⟨x,rfl⟩)
      B.has.isBundle B.has.isBundle
    have h0 : F.val.HasRank 0 := (h.left.hasRank_iff _).mpr (fun t => by
      have := h.hom.fiberRank t
      omega)
    exact ⟨(Bundle.mk F 0 h0).vec, rfl, .vec (zero_add _) h⟩

lemma zero_right (A : Vec G) : ∃ B, B.rank = 0 ∧ SES A B A := by
  obtain ⟨B,hb,h⟩ := zero_left A.dual
  exact ⟨B.dual, (rank_dual _).trans hb, by simpa using h.dual⟩

lemma assoc_left (h : SES B C D) (h' : SES A D E) :
    ∃ F, SES A B F ∧ SES F C E := by
  cases h with
  | @vec B C D _ _ e h =>
    induction A with | vec A =>
    induction E with | vec E =>
    obtain ⟨_,_,hy⟩ := h'.witness
    obtain ⟨F,_,_,_,ha,hb,_⟩ := hy.surj_comp h
    have hr : F.val.HasRank (A.rank + B.rank) :=
      (hb.mid.hasRank_iff _).mpr fun t => by
        rw [hb.hom.fiberRank, A.has.fiberRank, B.has.fiberRank]
    refine ⟨(Bundle.mk F _ hr).vec, .vec rfl hb, .vec ?_ ha⟩
    exact (add_assoc A.rank B.rank C.rank).trans (by rw [e]; exact h'.ranks)

lemma assoc_right (h : SES A B D) (h' : SES D C E) :
    ∃ F, SES B C F ∧ SES A F E := by
  obtain ⟨F,u,v⟩ := h.dual.assoc_left h'.dual
  exact ⟨F.dual, by simpa using u.dual, by simpa using v.dual⟩

end SES

def Seq : Bool → Vec G → Vec G → Vec G → Prop
  | false => SES
  | true => fun A B => SES B A

variable {b : Bool}

namespace Seq

lemma swap (h : Seq b A B C) : Seq (!b) B A C := by cases b <;> exact h

lemma ranks (h : Seq b A B C) : A.rank + B.rank = C.rank := by
  cases b
  · exact SES.ranks h
  · exact (add_comm ..).trans (SES.ranks h)

lemma assoc (h : Seq b A B D) (h' : Seq b D C E) :
    ∃ F, Seq b B C F ∧ Seq b A F E := by
  cases b
  · exact SES.assoc_right h h'
  · exact SES.assoc_left h h'

lemma eq (h : Seq b A B C) (hb : B.rank = 0) : A = C := by
  cases b
  · exact SES.eq_left h hb
  · exact SES.eq_right h hb

lemma dual (h : Seq b A B C) : Seq (!b) A.dual B.dual C.dual := by
  cases b <;> exact SES.dual h

lemma pull (h : Seq b A B C) {f : Y ⟶ X} (g : GD.Map H G f) :
    Seq b (A.pull g) (B.pull g) (C.pull g) := by
  cases b <;> exact SES.pull h g

end Seq

lemma seq_zero (b) (A : Vec G) : ∃ O, O.rank = 0 ∧ Seq b A O A := by
  cases b
  · exact SES.zero_right A
  · exact SES.zero_left A

end Vec

end OAI.NumberTheory.Langlands.AG.Tangent
