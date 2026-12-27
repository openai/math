module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelRig
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Readability

For several operations constructed in categories of diagrams of sensed sections,
we need to lift the induced operations on readings, even when not lifting the
operation itself. We use the following simple language to bookkeep this
requirement. A scene includes a family of tests; each test scans the category
by an exact functor (e.g. one component) and knows a notion of lift.
A lens for one object gives a reading from that object and a rig for the
reading target (shade), at each test. An arrow is readable if it computes
on the readings by liftable arrows on shades.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Short

universe v u w x y z t

structure Scene (C : Type u) [Category.{v} C] where
  Test : Type t
  S : Test → Type w
  [cat : ∀ i, Category.{x} (S i)]
  [ab : ∀ i, Abelian (S i)]
  scan : ∀ i, C ⥤ S i
  [left : ∀ i, PreservesFiniteLimits (scan i)]
  [right : ∀ i, PreservesFiniteColimits (scan i)]
  V : Test → Type y
  [catV : ∀ i, Category.{z} (V i)]
  showV : ∀ i, V i ⥤ S i

attribute [instance] Scene.cat Scene.ab Scene.left Scene.right Scene.catV

variable {C : Type*} [Category* C]

structure Lens (s : Scene C) (a : C) where
  shade : ∀ i, s.S i
  read : ∀ i, (s.scan i).obj a ⟶ shade i
  rig : ∀ i, Rig (s.showV i) (shade i)


namespace Lens

variable {s : Scene C} {a b c : C}

def Covers (u : Lens s a) (v : Lens s b) (f : a ⟶ b)
    {i} (g : u.shade i ⟶ v.shade i) : Prop :=
  u.read i ≫ g = (s.scan i).map f ≫ v.read i

def Reads (u : Lens s a) (v : Lens s b) (f : a ⟶ b) : Prop :=
  ∀ i, ∃ g, (u.rig i).Lift (v.rig i) g ∧ u.Covers v f g

def Strong (u : Lens s a) (v : Lens s b) (f : a ⟶ b) : Prop :=
  ∀ i, ∃ g, (u.rig i).LSM (v.rig i) g ∧ u.Covers v f g

structure Both (u : Lens s a) (v : Lens s b) (e : a ≅ b) : Prop where
  hom : u.Reads v e.hom
  inv : v.Reads u e.inv

variable {u : Lens s a} {v : Lens s b} {w : Lens s c} {f : a ⟶ b} {g : b ⟶ c}

@[reassoc] theorem Covers.comm {i} {k : u.shade i ⟶ v.shade i} (h : u.Covers v f k) :
    u.read i ≫ k = (s.scan i).map f ≫ v.read i := h

theorem Covers.comp {i} {k l} (hf : u.Covers v f (i := i) k) (hg : v.Covers w g (i := i) l) :
    u.Covers w (f ≫ g) (k ≫ l) := by
  unfold Covers
  rw [hf.comm_assoc,hg.comm,Functor.map_comp,Category.assoc]


theorem Strong.reads (h : u.Strong v f) : u.Reads v f := by
  intro i
  obtain ⟨k,hk,c⟩ := h i
  exact ⟨_,hk.lift,c⟩

theorem strong_id (u : Lens s a) : u.Strong u (𝟙 _) :=
  fun i => ⟨𝟙 _,(u.rig i).lIso_refl.lsm,by simp [Covers]⟩

theorem reads_id (u : Lens s a) : u.Reads u (𝟙 _) := u.strong_id.reads

theorem Reads.congr {f'} (h : u.Reads v f) (e : f = f') : u.Reads v f' := e ▸ h

theorem Reads.comp (hf : u.Reads v f) (hg : v.Reads w g) : u.Reads w (f ≫ g) :=
  fun i =>
    let ⟨_,lx,ex⟩ := hf i
    let ⟨_,ly,ey⟩ := hg i
    ⟨_, lx.comp ly, ex.comp ey⟩

theorem Strong.comp (hf : u.Strong v f) (hg : v.Strong w g) : u.Strong w (f ≫ g) :=
  fun i =>
    let ⟨_,lx,ex⟩ := hf i
    let ⟨_,ly,ey⟩ := hg i
    ⟨_, lx.comp ly, ex.comp ey⟩

theorem Strong.cancel (hg : v.Strong w g) (h : u.Reads w (f ≫ g)) :
    u.Reads v f := by
  intro i
  obtain ⟨k,hk,ck⟩ := hg i
  obtain ⟨j,hj,kj⟩ := hk.exists_ret
  obtain ⟨l,hl,cl⟩ := h i
  refine ⟨_,hl.comp hj,?_⟩
  unfold Covers
  rw [cl.comm_assoc,Functor.map_comp,Category.assoc,← ck.comm_assoc,kj,Category.comp_id]


theorem both_refl (u : Lens s a) : u.Both u (.refl _) := ⟨u.reads_id,u.reads_id⟩

variable {e : a ≅ b} {e' : b ≅ c}

theorem Both.symm (h : u.Both v e) : v.Both u e.symm := ⟨h.inv,h.hom⟩

theorem Both.trans (h : u.Both v e) (h' : v.Both w e') :
    u.Both w (e ≪≫ e') := ⟨h.hom.comp h'.hom,h'.inv.comp h.inv⟩

theorem Strong.both (h : u.Strong v e.hom) : u.Both v e :=
  ⟨h.reads,h.cancel (by rw [e.inv_hom_id]; exact v.reads_id)⟩

/-- Read through an arrow. -/
@[simps]
def pre (v : Lens s b) (f : a ⟶ b) : Lens s a where
  shade := v.shade
  read i := (s.scan i).map f ≫ v.read i
  rig := v.rig

theorem strong_pre (v : Lens s b) (f : a ⟶ b) :
    (v.pre f).Strong v f := fun i =>
  ⟨𝟙 _,(v.rig i).lIso_refl.lsm,Category.comp_id _⟩

theorem reads_pre (v : Lens s b) (f : a ⟶ b) :
    (v.pre f).Reads v f := (v.strong_pre f).reads

theorem reads_pre_iff : u.Reads (w.pre g) f ↔ u.Reads w (f ≫ g) :=
  ⟨fun h => h.comp (w.reads_pre g), fun h => (w.strong_pre g).cancel h⟩


end Lens

/-!
# Windows

To keep track of compatibilities between various marker lengths
during the edge move we package them as a single window.
-/

/-- Marker profile. -/
structure Window (s : Scene C) (K : Type*) [LE K] where
  wire : C
  mark : K → C
  read : ∀ i, wire ⟶ mark i
  cut : ∀ {i j}, i ≤ j → (mark j ⟶ mark i)
  lens : ∀ i, Lens s (mark i)

namespace Window

variable {s : Scene C} {K : Type*} [LE K]

@[ext]
structure Hom (A B : Window s K) where
  wire : A.wire ⟶ B.wire
  mark : ∀ i, A.mark i ⟶ B.mark i
  read : ∀ i, A.read i ≫ mark i = wire ≫ B.read i
  cut : ∀ {i j} (h : i ≤ j), A.cut h ≫ mark i = mark j ≫ B.cut h
  reads : ∀ i, (A.lens i).Reads (B.lens i) (mark i)

attribute [reassoc] Hom.read Hom.cut


instance : Category (Window s K) where
  Hom := Hom
  id A := ⟨𝟙 _,fun _ => 𝟙 _, by simp, by simp, fun i => (A.lens i).reads_id⟩
  comp f g :=
    ⟨f.wire ≫ g.wire,fun i => f.mark i ≫ g.mark i,
      by simp [f.read_assoc,g.read],
      by simp [f.cut_assoc,g.cut],
      fun i => (f.reads i).comp (g.reads i)⟩
  id_comp := by intros; ext <;> simp
  comp_id := by intros; ext <;> simp
  assoc := by intros; ext <;> simp

variable {A B D : Window s K}

@[ext] theorem hom_ext {f g : A ⟶ B}
    (hw : f.wire = g.wire) (hm : ∀ i, f.mark i = g.mark i) : f = g :=
  Hom.ext hw (funext hm)

@[simp] lemma id_wire : Hom.wire (𝟙 A) = 𝟙 _ := rfl
@[simp] lemma id_mark (i) : Hom.mark (𝟙 A) i = 𝟙 _ := rfl

@[simp] lemma comp_wire (f : A ⟶ B) (g : B ⟶ D) : (f ≫ g).wire = f.wire ≫ g.wire := rfl

@[simp] lemma comp_mark (f : A ⟶ B) (g : B ⟶ D) (i) :
    (f ≫ g).mark i = f.mark i ≫ g.mark i := rfl

theorem mono (f : A ⟶ B) (hw : Mono f.wire) (hm : ∀ i, Mono (f.mark i)) : Mono f :=
  ⟨fun _ _ e => hom_ext
    ((cancel_mono f.wire).mp (congrArg Hom.wire e))
    (fun i => (cancel_mono (f.mark i)).mp (congrArg (Hom.mark · i) e))⟩


@[reassoc (attr := simp)]
lemma hom_inv_wire (e : A ≅ B) : e.hom.wire ≫ e.inv.wire = 𝟙 _ :=
  congrArg Hom.wire e.hom_inv_id
@[reassoc (attr := simp)]
lemma inv_hom_wire (e : A ≅ B) : e.inv.wire ≫ e.hom.wire = 𝟙 _ :=
  hom_inv_wire e.symm
@[reassoc (attr := simp)]
lemma hom_inv_mark (e : A ≅ B) (i) : e.hom.mark i ≫ e.inv.mark i = 𝟙 _ :=
  congrArg (Hom.mark · i) e.hom_inv_id
@[reassoc (attr := simp)]
lemma inv_hom_mark (e : A ≅ B) (i) : e.inv.mark i ≫ e.hom.mark i = 𝟙 _ :=
  hom_inv_mark e.symm i

@[simps]
def wireIso (e : A ≅ B) : A.wire ≅ B.wire where
  hom := e.hom.wire
  inv := e.inv.wire

lemma isIso (f : A ⟶ B) (hw : IsIso f.wire) (hm : ∀ i, IsIso (f.mark i))
    (h : ∀ i, (B.lens i).Reads (A.lens i) (inv (f.mark i))) : IsIso f := by
  let g : B ⟶ A :=
    ⟨inv f.wire,fun i => inv (f.mark i),
      fun i => by rw [← cancel_mono (f.mark i)]; simp [f.read],
      fun {i j} _ => by rw [← cancel_mono (f.mark i)]; simp [f.cut],
      h⟩
  exact ⟨g,by ext <;> simp [g],by ext <;> simp [g]⟩


lemma isIso_strong (f : A ⟶ B) (hw : IsIso f.wire) (hm : ∀ i, IsIso (f.mark i))
    (h : ∀ i, (A.lens i).Strong (B.lens i) (f.mark i)) : IsIso f :=
  isIso f hw hm fun i => (h i).cancel (by simp; exact (B.lens i).reads_id)

/-- Lens on wire, by reading the marker. -/
@[simps!]
def look (A : Window s K) (i : K) : Lens s A.wire :=
  (A.lens i).pre (A.read i)

lemma wire_reads (f : A ⟶ B) (i) :
    (A.look i).Reads (B.look i) f.wire := by
  apply Lens.reads_pre_iff.mpr
  rw [← f.read]
  exact ((A.lens i).reads_pre (A.read i)).comp (f.reads i)

lemma wire_both (e : A ≅ B) (i) :
    (A.look i).Both (B.look i) (wireIso e) :=
  ⟨wire_reads e.hom i, wire_reads e.inv i⟩

structure Reel (A : Window s K) {i j : K} (h : i ≤ j) (k : K) where
  pull : A.mark j ⟶ A.wire
  retract : A.read j ≫ pull = 𝟙 _
  short : pull ≫ A.read i = A.cut h
  reads : (A.lens j).Reads (A.look k) pull

attribute [reassoc] Reel.retract Reel.short

def Reel.change {i j k : K} {h : i ≤ j} (r : B.Reel h k) (e : A ≅ B) : A.Reel h k where
  pull := e.hom.mark j ≫ r.pull ≫ e.inv.wire
  retract := by rw [e.hom.read_assoc,r.retract_assoc,hom_inv_wire]
  short := by rw [Category.assoc,Category.assoc,← e.inv.read,r.short_assoc,
      ← e.hom.cut_assoc,hom_inv_mark,Category.comp_id]
  reads := (e.hom.reads _).comp (r.reads.comp (wire_reads _ _))


variable [Abelian C] {A₀ B₀ : Window s K}

/-- Earlier window sitting as kernel of the first reading. -/
structure Tail (a : K) (A₀ A : Window s K) where
  inc : A₀ ⟶ A
  bottom : ∀ i, a ≤ i
  [monoWire : Mono inc.wire]
  [monoMark : ∀ i, Mono (inc.mark i)]
  wire : ExactPair inc.wire (A.read a)
  mark : ∀ i, ExactPair (inc.mark i) (A.cut (bottom i))
  strong : ∀ i, (A₀.lens i).Strong (A.lens i) (inc.mark i)

namespace Tail

attribute [instance] monoWire monoMark

variable {a : K} (u : Tail a A₀ A) (v : Tail a B₀ B)

instance : Mono u.inc := mono u.inc u.monoWire u.monoMark

def restrictWire (f : A ⟶ B) : A₀.wire ⟶ B₀.wire :=
  v.wire.lift (u.inc.wire ≫ f.wire) (by
    rw [Category.assoc,← f.read,u.wire.zero_assoc,zero_comp])

def restrictMark (f : A ⟶ B) (i : K) : A₀.mark i ⟶ B₀.mark i :=
  (v.mark i).lift (u.inc.mark i ≫ f.mark i) (by
    rw [Category.assoc,← f.cut,(u.mark i).zero_assoc,zero_comp])

@[reassoc] lemma wire_comm (f : A ⟶ B) :
    u.restrictWire v f ≫ v.inc.wire = u.inc.wire ≫ f.wire :=
  v.wire.lift_f ..

@[reassoc] lemma mark_comm (f : A ⟶ B) (i) :
    u.restrictMark v f i ≫ v.inc.mark i = u.inc.mark i ≫ f.mark i :=
  (v.mark i).lift_f ..


def restrict (f : A ⟶ B) : A₀ ⟶ B₀ :=
  ⟨u.restrictWire v f, u.restrictMark v f,
    fun i => by
      rw [← cancel_mono (v.inc.mark i), Category.assoc, Category.assoc, mark_comm,
        u.inc.read_assoc,f.read,v.inc.read,wire_comm_assoc],
    fun {i j} _ => by
      rw [← cancel_mono (v.inc.mark i), Category.assoc, Category.assoc, mark_comm,
        u.inc.cut_assoc,f.cut,v.inc.cut,mark_comm_assoc],
    fun i => (v.strong i).cancel (by rw [mark_comm]; exact (u.inc.reads i).comp (f.reads i))⟩

@[reassoc] lemma restrict_comm (f : A ⟶ B) :
    u.restrict v f ≫ v.inc = u.inc ≫ f :=
  hom_ext (wire_comm u v f) (mark_comm u v f)

def restrictIso (e : A ≅ B) : A₀ ≅ B₀ where
  hom := u.restrict v e.hom
  inv := v.restrict u e.inv
  hom_inv_id := by
    rw [← cancel_mono u.inc,Category.assoc,restrict_comm,
      restrict_comm_assoc,e.hom_inv_id,Category.comp_id,Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono v.inc,Category.assoc,restrict_comm,
      restrict_comm_assoc,e.inv_hom_id,Category.comp_id,Category.id_comp]

@[reassoc] lemma restrictIso_wire (e : A ≅ B) :
    (u.restrictIso v e).hom.wire ≫ v.inc.wire = u.inc.wire ≫ e.hom.wire :=
  wire_comm u v e.hom

end Tail

end Window
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
