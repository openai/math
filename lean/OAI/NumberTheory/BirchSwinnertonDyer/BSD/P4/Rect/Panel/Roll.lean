module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PIP
public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rect.Panel

section
variable {C : Type*} [Category C] [Preadditive C]


open SharedCat Opposite
variable (P : Panel C)

/-- Prefixes, inverse system. -/
@[instance_reducible]
def short (a : ℝ) : ℝᵒᵖ ⥤ C where
  obj u := P.K ⟨a,u.unop⟩
  map f := P.proj ⟨le_rfl,f.unop.le⟩
  map_id _ := P.proj_id _
  map_comp _ _ := (P.proj_proj ..).symm

/-- Prefixes, direct system. -/
@[instance_reducible]
def tall (a : ℝ) : ℝ ⥤ C where
  obj u := P.K ⟨a,u⟩
  map f := P.pad ⟨le_rfl,f.le⟩
  map_id _ := P.pad_id _
  map_comp _ _ := (P.pad_pad ..).symm

variable {P} {a b : ℝ} {T : C}

@[instance_reducible]
def Packet.cone (m : P.Packet a T) : Cone (P.short a) where
  pt := T
  π := {
    app := fun _ => m.row le_rfl
    naturality := fun _ _ _ => (id_comp _).trans (m.narrow ..).symm
  }

/-- If a packet is a limit on prefixes, then it admits lifting of arbitrary packets. -/
noncomputable def Packet.lift (m : P.Packet a T) (h : IsLimit m.cone)
    {X} (x : P.Packet a X) : X ⟶ T := h.lift x.cone

@[reassoc]
lemma Packet.lift_row (m : P.Packet a T) (h : IsLimit m.cone)
    {X} (x : P.Packet a X) {I : Slab} (ha : a ≤ I.lo) :
    m.lift h x ≫ m.row ha = x.row ha := by
  have e : (⟨a,I.hi⟩ : Slab) ≤ I := ⟨ha,le_rfl⟩
  rw [← m.narrow le_rfl e, ← x.narrow le_rfl e,← assoc]
  exact (h.fac x.cone (op I.hi) =≫ _)

namespace Roll
variable (S : P.Roll)

@[instance_reducible]
def cocone (a : ℝ) : Cocone (P.tall a) where
  pt := S.obj a
  ι := {
    app := fun _ => S.put a _
    naturality := fun _ _ _ => (S.pad_put ..).trans (comp_id _).symm
  }

abbrev cone (a) := (S.packet a).cone
end Roll

section Full
variable (P) [HasLimitsOfShape ℝᵒᵖ C]

def fullPacket (a : ℝ) : P.Packet a (limit (P.short a)) where
  row {I} h := limit.π _ (op I.hi) ≫ P.proj ⟨h, le_rfl⟩
  narrow {I J} h ij := by
    rw [assoc,P.proj_proj]
    erw [← limit.w_assoc (P.short a) (homOfLE ij.2).op]
    exact (congrArg (fun x => _ ≫ x) (P.proj_proj ..).symm)

lemma fullPacket_π (a) (u : ℝᵒᵖ) :
    (P.fullPacket a).cone.π.app u = limit.π _ u := by
  change _ ≫ P.proj (le_refl _) = _
  rw [P.proj_id,comp_id]

def fullIsLimit (a) : IsLimit (P.fullPacket a).cone where
  lift := limit.lift _
  fac _ _ := by rw [fullPacket_π,limit.lift_π]
  uniq _ _ h := limit.hom_ext (by intro i; rw [limit.lift_π,← fullPacket_π,h])

/-- Compatible tail products. -/
@[instance_reducible]
def full : P.Roll where
  obj a := limit (P.short a)
  packet a := P.fullPacket a
  put a I := (P.fullPacket a).lift (P.fullIsLimit a) (P.singleton a I)
  jump a b := (P.fullPacket b).lift (P.fullIsLimit b) ((P.fullPacket a).grow b)
  detect h := (P.fullIsLimit _).hom_ext (fun _ => h le_rfl)
  read_put _ _ {_} h := Packet.lift_row _ _ _ h
  read_jump _ _ {_} h := Packet.lift_row _ _ _ h

def fullLimit (a) : IsLimit (P.full.cone a) := P.fullIsLimit a

end Full

/-- Reading after put on a sum. -/
def sumRead (P : Panel C) (a) (I : Slab) : Cocone (P.tall a) where
  pt := P.K I
  ι := {
    app := fun _ => P.move _ _
    naturality := fun _ _ _ => (P.pad_move ..).trans (comp_id _).symm
  }

variable (P) [HasColimitsOfShape ℝ C]

def sumPacket (a) : P.Packet a (colimit (P.tall a)) where
  row {I} _ := colimit.desc _ (P.sumRead a I)
  narrow _ _ := colimit.hom_ext (by
    intro i
    erw [colimit.ι_desc_assoc, colimit.ι_desc]
    exact P.move_proj ..)

@[reassoc]
lemma ι_sum_row (b) {I : Slab} (h : a ≤ I.lo) :
    colimit.ι _ b ≫ (P.sumPacket a).row h = P.move ⟨a,b⟩ I :=
  colimit.ι_desc (P.sumRead a I) b

@[reassoc]
lemma ι_sum_row_id (a b) :
    colimit.ι _ b ≫ (P.sumPacket a).row (I := ⟨a,b⟩) le_rfl = 𝟙 _ :=
  (P.ι_sum_row ..).trans (P.move_self _)

end
open SharedCat Opposite
universe v
variable {C : Type*} [Category.{v} C] [Abelian C]


variable {P : Panel (Ind C)} {a b : ℝ} {T : Ind C}

def Packet.Sparse (m : P.Packet a T) : Prop :=
  ∀ ⦃Z⦄ (z : Ind.yoneda.obj Z ⟶ T), (m.pre z).Finite

lemma Packet.Finite.sparse {m : P.Packet a T} (h : m.Finite) : m.Sparse :=
  fun _ _ => h.pre _

lemma Packet.Sparse.grow {m : P.Packet a T} (h : m.Sparse) (b) :
    (m.grow b).Sparse := by
  intro Z z
  obtain ⟨c,hc⟩ := h z
  refine ⟨max c a, fun {I} i k => ?_⟩
  obtain ⟨kc,ka⟩ := max_le_iff.mp k
  rw [Packet.pre_row,m.grow_same i ka]
  exact hc _ kc

lemma sumPacket_sparse (P : Panel (Ind C)) (a) : (P.sumPacket a).Sparse := by
  intro Z z
  obtain ⟨c,f,rfl⟩ := Ind.stage (colimit.isColimit _) z
  refine ⟨c, fun {I} _ h => ?_⟩
  erw [Packet.pre_row,assoc,ι_sum_row,P.move_zero (.inl h),comp_zero]

lemma sumPacket_ext {z w : T ⟶ colimit (P.tall a)}
    (h : ∀ {I : Slab} (i : a ≤ I.lo),
      z ≫ (P.sumPacket a).row i = w ≫ (P.sumPacket a).row i) : z = w := by
  rw [← sub_eq_zero]
  apply T.presentationIsColimit.hom_ext
  intro i
  let u := T.presentationCocone.ι.app i
  change u ≫ (z-w) = _
  obtain ⟨c,f,e⟩ := Ind.stage (colimit.isColimit _) (u ≫ (z-w))
  have x := e =≫ (P.sumPacket a).row (I := ⟨a,c⟩) le_rfl
  erw [assoc,ι_sum_row_id,comp_id,assoc,sub_comp,h,sub_self,comp_zero] at x
  erw [← e,x,zero_comp,comp_zero]

lemma Packet.Finite.lift {m : P.Packet a T} (h : m.Finite) :
    ∃ z : T ⟶ colimit (P.tall a), ∀ {I : Slab} (i : a ≤ I.lo),
      z ≫ (P.sumPacket a).row i = m.row i := by
  obtain ⟨b,hb⟩ := h
  refine ⟨m.row (I := ⟨a,b⟩) le_rfl ≫ colimit.ι (P.tall a) b, fun {_} i => ?_⟩
  rw [assoc,ι_sum_row]
  exact Below.one hb i

lemma Packet.Sparse.lift {m : P.Packet a T} (h : m.Sparse) :
    ∃ z : T ⟶ colimit (P.tall a), ∀ {I : Slab} (i : a ≤ I.lo),
      z ≫ (P.sumPacket a).row i = m.row i := by
  choose z hz using fun j => (h (T.presentationCocone.ι.app j)).lift
  let c : Cocone (T.presentation.F ⋙ Ind.yoneda) := Cocone.mk _ {
    app := z
    naturality := by
      intro i j f
      erw [comp_id]
      apply sumPacket_ext
      intro I hi
      erw [assoc,hz,hz,Packet.pre_row,Packet.pre_row]
      exact T.presentationCocone.w_assoc _ _
  }
  exact ⟨_,fun {_} k => T.presentationIsColimit.hom_ext (fun j =>
    (T.presentationIsColimit.fac_assoc c j _).trans (hz j k))⟩

variable (P)

/-- Direct sum in Ind. -/
@[instance_reducible]
def finite : P.Roll where
  obj a := colimit (P.tall a)
  packet a := P.sumPacket a
  put _ _ := Packet.finite_singleton.lift.choose
  jump a b := ((sumPacket_sparse P a).grow b).lift.choose
  detect := sumPacket_ext
  read_put _ _ {_} h := Packet.finite_singleton.lift.choose_spec h
  read_jump _ _ {_} h := ((sumPacket_sparse P _).grow _).lift.choose_spec h

lemma finite_put (a b) : P.finite.put a ⟨a,b⟩ = colimit.ι (P.tall a) b :=
  P.finite.ext (fun h => (P.finite.put_get _ h).trans (ι_sum_row ..).symm)

def finiteColimit (a) : IsColimit (P.finite.cocone a) where
  desc := colimit.desc _
  fac d i := (P.finite_put a i =≫ _).trans (colimit.ι_desc d i)
  uniq d m h := (colimit.isColimit _).uniq d m (fun i =>
    ((P.finite_put a i).symm =≫ m).trans (h i))

lemma finite_sparse (a) : (P.finite.packet a).Sparse := sumPacket_sparse P a

variable {P}

def Packet.into (m : P.Packet a T) (h : m.Sparse) :
    T ⟶ P.finite.obj a := h.lift.choose

@[reassoc]
lemma Packet.into_get (m : P.Packet a T) (h : m.Sparse)
    {I : Slab} (i : a ≤ I.lo) :
    m.into h ≫ P.finite.get i = m.row i := h.lift.choose_spec i

end BSD.P4.Rect.Panel

end OAI.NumberTheory.BirchSwinnertonDyer
