module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bare
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh

universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Strict]
variable (F : W.Strong V) (L : Joint U V D)

/-- Realization criterion. -/
structure Flavor (Z : Type*) where
  valid : (ι → ℝ) → Pack F L → (Z → D.C.Ob) → Prop

/-- Pack with a family of realizations and arrows (intended
isomorphisms from realizations to pencil objects). -/
structure Lens (Z : Type*) where
  pack : Pack F L
  obj : Z → D.C.Ob
  i : Z → D.C.Arr

def horiz : Flavor F L PUnit.{u+1} where
  valid _ P B := ∀ z, B z = P.tgt

variable {F L} {G : QGroup} {Φ : CoreAction W G} {T : Tower}

def Rig.vert (M : Rig F L Φ) : Flavor F L (ZSeq G ι) where
  valid := M.Ready

variable {Z : Type*}

namespace Lens

variable (x y : Lens F L Z)

structure Fits (S : Flavor F L Z) (c : ι → ℝ) (B : Z → D.C.Ob) : Prop where
  valid : S.valid c x.pack x.obj
  on (z) : x.i z :ₒ x.obj z ⟶ B z
  iso (z) : (x.i z).Iso

/-- Relabel actual arrows as arrows between realizations. -/
def see (f : Z → D.C.Arr) (z : Z) : D.C.Arr :=
  (y.i z).inv ⊚ (f z ⊚ x.i z)

structure Witness (f : Z → D.C.Arr) : Prop where
  seen : ∃ g, x.pack.Graph y.pack g ∧ ∀ z, D.η.arr (x.see y f z) = g

end Lens

variable (S : Flavor F L Z) (H : Z → Pen T D.C)

/-- Compatible lenses on some widths of a family. -/
structure BakedOn (c : ι → ℝ) (d : Set (HMat ℕ)) (b : HMat ℕ → Lens F L Z) : Prop where
  fits {u} : u ∈ d → (b u).Fits S c (fun z => (H z).obj u)
  witness {u v s} : u ∈ d → v ∈ d → s ∈ T.H (v-u) →
    (b u).Witness (b v) (fun z => (H z).map u v s)

/-- Bake: can choose compatible lenses for all widths.
Same support and domain across the family. -/
structure Bake [One Z] : Prop where
  supp (z) : (H z).supp = (H 1).supp
  dom (z) : (H z).dom = (H 1).dom
  lenses : ∃ c b, BakedOn S H c (H 1).dom b

abbrev BakeH (F : W.Strong V) (L : Joint U V D) (h : Pen T D.C) :=
  Bake (horiz F L) (fun _ => h)

abbrev BakeV (M : Rig F L Φ) (h : ZSeq G ι → Pen T D.C) :=
  Bake M.vert h

variable {S H}

/-- Introduction when realizations are the literal pencil objects. -/
theorem Bake.make [One Z] (c : ι → ℝ) (P : HMat ℕ → Pack F L)
    (supp : ∀ z, (H z).supp = (H 1).supp)
    (dom : ∀ z, (H z).dom = (H 1).dom)
    (valid : ∀ {u}, u ∈ (H 1).dom → S.valid c (P u) (fun z => (H z).obj u))
    (wit : ∀ {u v s}, u ∈ (H 1).dom → v ∈ (H 1).dom → s ∈ T.H (v-u) →
      ∃ g, (P u).Graph (P v) g ∧ ∀ z, D.η.arr ((H z).map u v s) = g) :
    Bake S H := by
  refine ⟨supp,dom,c,
    fun u => ⟨P u, fun z => (H z).obj u, fun z => ((H z).obj u).id⟩, ?_, ?_⟩
  · intro u hu
    exact ⟨valid hu, fun _ => ⟨rfl,rfl⟩, fun _ => Ob.iso_id _⟩
  · intro u v s hu hv hs
    obtain ⟨g,hg,eq⟩ := wit hu hv hs
    refine ⟨g,hg,fun z => ?_⟩
    have inv (X : D.C.Ob) : X.id.inv = X.id :=
      X.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)
    dsimp [Lens.see]
    rw [inv, Arr.comp_id ((H z).src_map ..), Arr.id_comp ((H z).tgt_map ..), eq]

theorem BakeH.make {h : Pen T D.C} (P : HMat ℕ → Pack F L)
    (tgt : ∀ {u}, u ∈ h.dom → (P u).tgt = h.obj u)
    (wit : ∀ {u v s}, u ∈ h.dom → v ∈ h.dom → s ∈ T.H (v-u) →
      (P u).Graph (P v) (D.η.arr (h.map u v s))) :
    BakeH F L h :=
  Bake.make 0 P (fun _ => rfl) (fun _ => rfl)
    (fun hu _ => (tgt hu).symm)
    (fun hu hv hs => ⟨_,wit hu hv hs,fun _ => rfl⟩)

theorem BakeV.make {M : Rig F L Φ} {h : ZSeq G ι → Pen T D.C}
    (c : ι → ℝ) (P : HMat ℕ → Pack F L)
    (supp : ∀ z, (h z).supp = (h 1).supp)
    (dom : ∀ z, (h z).dom = (h 1).dom)
    (ready : ∀ {u}, u ∈ (h 1).dom → M.Ready c (P u) (fun z => (h z).obj u))
    (wit : ∀ {u v s}, u ∈ (h 1).dom → v ∈ (h 1).dom → s ∈ T.H (v-u) →
      ∃ g, (P u).Graph (P v) g ∧ ∀ z, D.η.arr ((h z).map u v s) = g) :
    BakeV M h :=
  Bake.make c P supp dom ready wit

end OAI.NumberTheory.BSD.RADCOM.Diag
