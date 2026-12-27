module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Map

/-!
# Lifting depth arrows preserving flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol.FlagBan

open Probe Probe.RAb

open Depth

variable {𝕜 : Type} [RCLike 𝕜] {P : Probe} [P.Saturated]

section

variable {X Y Z : PropCat (FlagBan 𝕜 P)}

/-- Entrywise flag preservation for arrows of `PropCat`. -/
def PropPres (X Y : PropCat (FlagBan 𝕜 P)) (f : (propU 𝕜 P).obj X ⟶ (propU 𝕜 P).obj Y) : Prop :=
  ∀ i j, (X.seq.obj j).Pres (Y.seq.obj i) (f i j)

theorem propPres_map (g : X ⟶ Y) : PropPres X Y ((propU 𝕜 P).map g) :=
  fun i j => (g i j).pres

variable {f f' : (propU 𝕜 P).obj X ⟶ (propU 𝕜 P).obj Y}

def PropPres.lift (h : PropPres X Y f) : X ⟶ Y where
  mat := ⟨fun i j => (h i j).lift⟩
  good := (U_reflects 𝕜 P).propagator f.good

@[simp] theorem PropPres.map_lift (h : PropPres X Y f) : (propU 𝕜 P).map h.lift = f := rfl

theorem propPres_iff :
    PropPres X Y f ↔ ∃ g : X ⟶ Y, (propU 𝕜 P).map g = f :=
  ⟨fun h => ⟨h.lift, rfl⟩, by rintro ⟨g,rfl⟩; exact propPres_map g⟩

theorem propPres_id : PropPres X X (𝟙 _) :=
  propPres_iff.mpr ⟨_, CategoryTheory.Functor.map_id _ X⟩

theorem PropPres.comp {g : (propU 𝕜 P).obj Y ⟶ (propU 𝕜 P).obj Z}
    (hf : PropPres X Y f) (hg : PropPres Y Z g) :
    PropPres X Z (f ≫ g) :=
  propPres_iff.mpr ⟨_, Functor.map_comp _ hf.lift hg.lift⟩

theorem propPres_zero : PropPres X Y 0 :=
  propPres_map (0 : X ⟶ Y)

theorem PropPres.add (h : PropPres X Y f) (h' : PropPres X Y f') : PropPres X Y (f + f') :=
  propPres_map (h.lift + h'.lift)

theorem PropPres.sub (h : PropPres X Y f) (h' : PropPres X Y f') : PropPres X Y (f - f') :=
  propPres_map (h.lift - h'.lift)

theorem PropPres.neg (h : PropPres X Y f) : PropPres X Y (-f) :=
  propPres_map (-h.lift)

theorem PropPres.smul (a : 𝕜) (h : PropPres X Y f) : PropPres X Y (a • f) :=
  propPres_map (a • h.lift)

theorem propPres_sum {ι : Type*} (s : Finset ι) {g : ι → ((propU 𝕜 P).obj X ⟶ (propU 𝕜 P).obj Y)}
    (h : ∀ i ∈ s, PropPres X Y (g i)) : PropPres X Y (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact propPres_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem propQ_triv {S T : PropCat (Ban 𝕜 P)}
    (f : (propTriv 𝕜 P).obj S ⟶ (propTriv 𝕜 P).obj T) :
    (propQ 𝕜 P).map f = (propU 𝕜 P).map f := by
  have h : f = (propTriv 𝕜 P).map ((propU 𝕜 P).map f) := (propU 𝕜 P).map_injective rfl
  rw [h]; rfl

end

section

variable {X Y Z : EntCat (FlagBan 𝕜 P)}

/-- Entrywise flag preservation for arrows of `EntCat`. -/
def EntPres (X Y : EntCat (FlagBan 𝕜 P)) (f : (entU 𝕜 P).obj X ⟶ (entU 𝕜 P).obj Y) : Prop :=
  ∀ i j n, (X.seq.obj j).base.Pres (Y.seq.obj i).base (f i j n)

theorem entPres_map (g : X ⟶ Y) : EntPres X Y ((entU 𝕜 P).map g) :=
  fun i j n => (g i j n).pres

variable {f f' : (entU 𝕜 P).obj X ⟶ (entU 𝕜 P).obj Y}

def EntPres.lift (h : EntPres X Y f) : X ⟶ Y where
  mat := ⟨fun i j n => (h i j n).lift⟩
  good := (entU_reflects 𝕜 P).propagator f.good

@[simp] theorem EntPres.map_lift (h : EntPres X Y f) : (entU 𝕜 P).map h.lift = f := rfl

theorem entPres_iff :
    EntPres X Y f ↔ ∃ g : X ⟶ Y, (entU 𝕜 P).map g = f :=
  ⟨fun h => ⟨h.lift, rfl⟩, by rintro ⟨g,rfl⟩; exact entPres_map g⟩

theorem entPres_id : EntPres X X (𝟙 _) :=
  entPres_iff.mpr ⟨_, CategoryTheory.Functor.map_id _ X⟩

theorem EntPres.comp {g : (entU 𝕜 P).obj Y ⟶ (entU 𝕜 P).obj Z}
    (hf : EntPres X Y f) (hg : EntPres Y Z g) :
    EntPres X Z (f ≫ g) :=
  entPres_iff.mpr ⟨_, Functor.map_comp _ hf.lift hg.lift⟩

theorem entPres_zero : EntPres X Y 0 :=
  entPres_map (0 : X ⟶ Y)

theorem EntPres.add (h : EntPres X Y f) (h' : EntPres X Y f') : EntPres X Y (f + f') :=
  entPres_map (h.lift + h'.lift)

theorem EntPres.sub (h : EntPres X Y f) (h' : EntPres X Y f') : EntPres X Y (f - f') :=
  entPres_map (h.lift - h'.lift)

theorem EntPres.neg (h : EntPres X Y f) : EntPres X Y (-f) :=
  entPres_map (-h.lift)

theorem EntPres.smul (a : 𝕜) (h : EntPres X Y f) : EntPres X Y (a • f) :=
  entPres_map (a • h.lift)

theorem entPres_sum {ι : Type*} (s : Finset ι) {g : ι → ((entU 𝕜 P).obj X ⟶ (entU 𝕜 P).obj Y)}
    (h : ∀ i ∈ s, EntPres X Y (g i)) : EntPres X Y (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact entPres_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem entQ_triv {S T : EntCat (Ban 𝕜 P)}
    (f : (entTriv 𝕜 P).obj S ⟶ (entTriv 𝕜 P).obj T) :
    (entQ 𝕜 P).map f = (entU 𝕜 P).map f := by
  have h : f = (entTriv 𝕜 P).map ((entU 𝕜 P).map f) := (entU 𝕜 P).map_injective rfl
  rw [h]; rfl

end

section

variable {X Y Z : PMCat (FlagBan 𝕜 P)}

/-- Entrywise flag preservation for arrows of `PMCat`. -/
def PMPres (X Y : PMCat (FlagBan 𝕜 P)) (f : (pmU 𝕜 P).obj X ⟶ (pmU 𝕜 P).obj Y) : Prop :=
  ∀ i j n, (X.seq.obj j).base.Pres (Y.seq.obj i).base (f i j n)

theorem pmPres_map (g : X ⟶ Y) : PMPres X Y ((pmU 𝕜 P).map g) :=
  fun i j n => (g i j n).pres

variable {f f' : (pmU 𝕜 P).obj X ⟶ (pmU 𝕜 P).obj Y}

def PMPres.lift (h : PMPres X Y f) : X ⟶ Y where
  mat := ⟨fun i j n => (h i j n).lift⟩
  good := (pmU_reflects 𝕜 P).propagator f.good

@[simp] theorem PMPres.map_lift (h : PMPres X Y f) : (pmU 𝕜 P).map h.lift = f := rfl

theorem pmPres_iff :
    PMPres X Y f ↔ ∃ g : X ⟶ Y, (pmU 𝕜 P).map g = f :=
  ⟨fun h => ⟨h.lift, rfl⟩, by rintro ⟨g,rfl⟩; exact pmPres_map g⟩

theorem pmPres_id : PMPres X X (𝟙 _) :=
  pmPres_iff.mpr ⟨_, CategoryTheory.Functor.map_id _ X⟩

theorem PMPres.comp {g : (pmU 𝕜 P).obj Y ⟶ (pmU 𝕜 P).obj Z}
    (hf : PMPres X Y f) (hg : PMPres Y Z g) :
    PMPres X Z (f ≫ g) :=
  pmPres_iff.mpr ⟨_, Functor.map_comp _ hf.lift hg.lift⟩

theorem pmPres_zero : PMPres X Y 0 :=
  pmPres_map (0 : X ⟶ Y)

theorem PMPres.add (h : PMPres X Y f) (h' : PMPres X Y f') : PMPres X Y (f + f') :=
  pmPres_map (h.lift + h'.lift)

theorem PMPres.sub (h : PMPres X Y f) (h' : PMPres X Y f') : PMPres X Y (f - f') :=
  pmPres_map (h.lift - h'.lift)

theorem PMPres.neg (h : PMPres X Y f) : PMPres X Y (-f) :=
  pmPres_map (-h.lift)

theorem PMPres.smul (a : 𝕜) (h : PMPres X Y f) : PMPres X Y (a • f) :=
  pmPres_map (a • h.lift)

theorem pmPres_sum {ι : Type*} (s : Finset ι) {g : ι → ((pmU 𝕜 P).obj X ⟶ (pmU 𝕜 P).obj Y)}
    (h : ∀ i ∈ s, PMPres X Y (g i)) : PMPres X Y (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact pmPres_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem pmQ_triv {S T : PMCat (Ban 𝕜 P)}
    (f : (pmTriv 𝕜 P).obj S ⟶ (pmTriv 𝕜 P).obj T) :
    (pmQ 𝕜 P).map f = (pmU 𝕜 P).map f := by
  have h : f = (pmTriv 𝕜 P).map ((pmU 𝕜 P).map f) := (pmU 𝕜 P).map_injective rfl
  rw [h]; rfl

end

end BSD.P3.Vol.FlagBan

end OAI.NumberTheory.BirchSwinnertonDyer
