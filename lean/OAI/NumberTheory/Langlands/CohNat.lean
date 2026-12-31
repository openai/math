module

public import OAI.NumberTheory.Langlands.Ctx.Coherence
public import OAI.NumberTheory.Langlands.TensorFold
import OAI.NumberTheory.Langlands.SGBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AcBasic

/-! Naturality of coherence and compatibility with tensor functors. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac SG

variable {α : Type*} {X Y : Ctx α}
variable {G H : SG} {C D : Ac} [Tensor C] [Tensor D]

namespace Ctx

open Iso

section
variable {L M : α → G}

def gmap (X : Ctx α) (f : ∀ a, GA (L a) (M a)) :
    GA (X.geval L) (X.geval M) :=
  X.shape.gmap (fun i => f (X.lab i))

theorem gmap_pair (X Y : Ctx α) (f : ∀ a, GA (L a) (M a)) :
    (X.pair Y).gmap f = X.gmap f ⊗₉ Y.gmap f := rfl

theorem Iso.gcoh_nat (e : Iso X Y) (f : ∀ a, GA (L a) (M a)) :
    X.gmap f ≫₉ e.gcoh M = e.gcoh L ≫₉ Y.gmap f := by
  induction e using Iso.induction with
  | refl => rw [gcoh_refl, gcoh_refl, GA.seq_id, GA.id_seq]
  | trans _ _ p q =>
    rw [gcoh_trans, gcoh_trans, ra₉% p, q, GA.seq_assoc]
  | symm _ p =>
    rw [gcoh_symm, gcoh_symm, GA.seq_inv_eq, GA.seq_assoc, p, GA.inv_seq_assoc]
  | pair _ _ p q =>
    rw [gcoh_pair, gcoh_pair, gmap_pair, gmap_pair, ← GA.tensor_seq, p, q, GA.tensor_seq]
  | assoc X Y Z =>
    rw [gcoh_assoc, gcoh_assoc]
    exact GA.assoc_nat (X.gmap f) (Y.gmap f) (Z.gmap f)
  | braid X Y =>
    rw [gcoh_braid, gcoh_braid]
    exact GA.braid_nat (X.gmap f) (Y.gmap f)
  | lunit X =>
    rw [gcoh_lunit, gcoh_lunit]
    exact GA.lUnit_nat (X.gmap f)
  | runit X =>
    rw [gcoh_runit, gcoh_runit]
    exact GA.rUnit_nat (X.gmap f)

/-- Decorate positions, e.g. tracking one arrow for each position occurrence. -/
abbrev decorate (X : Ctx α) {P : α → Type*} (x : ∀ i, P (X.lab i)) :
    Ctx (Sigma P) :=
  ⟨X.shape, fun i => ⟨X.lab i, x i⟩⟩

def Iso.decorate (e : Iso X Y) {P : α → Type*}
    (x : ∀ i, P (X.lab i)) (y : ∀ i, P (Y.lab i))
    (h : ∀ i, HEq (y (e i)) (x i)) : Iso (X.decorate x) (Y.decorate y) :=
  ⟨e.equiv, fun i => Sigma.ext (e.lab i) (h i)⟩

theorem Iso.gcoh_nat_pos (e : Iso X Y)
    (f : ∀ i, GA (L (X.lab i)) (M (X.lab i)))
    (g : ∀ i, GA (L (Y.lab i)) (M (Y.lab i)))
    (h : ∀ i, HEq (g (e i)) (f i)) :
    X.shape.gmap f ≫₉ e.gcoh M = e.gcoh L ≫₉ Y.shape.gmap g := by
  have u := (e.decorate (P := fun a => GA (L a) (M a)) f g h).gcoh_nat
    (L := fun a => L a.1) (M := fun a => M a.1) (fun a => a.2)
  rw [← gcoh_relabel _ Sigma.fst M, ← gcoh_relabel _ Sigma.fst L] at u
  exact u

end

variable {L M : α → C}

def map (X : Ctx α) (f : ∀ a, Mor (L a) (M a)) :
    Mor (X.eval L) (X.eval M) :=
  X.shape.map (fun i => f (X.lab i))

theorem map_pair (X Y : Ctx α) (f : ∀ a, Mor (L a) (M a)) :
    (X.pair Y).map f = X.map f ⊗ₐ Y.map f := rfl

theorem Iso.coh_nat (e : Iso X Y) (f : ∀ a, Mor (L a) (M a)) :
    X.map f ≫ₐ (e.coh M).hom = (e.coh L).hom ≫ₐ Y.map f := by
  induction e using Iso.induction with
  | refl => rw [coh_refl, coh_refl, IsoA.refl_hom, IsoA.refl_hom, Mor.seq_aid, Mor.aid_seq]
  | trans _ _ p q =>
    rw [coh_trans, coh_trans, IsoA.trans_hom, IsoA.trans_hom, raₐ% p, q, Mor.seq_assoc]
  | symm _ p =>
    rw [coh_symm, coh_symm, IsoA.seq_hom_eq_iff, Mor.seq_assoc,
      IsoA.symm_inv, IsoA.symm_hom, p, IsoA.inv_hom_seq]
  | pair _ _ p q =>
    rw [coh_pair, coh_pair, map_pair, map_pair, IsoA.tensor_hom,
      IsoA.tensor_hom, ← tMap_seq, p, q, tMap_seq]
  | assoc X Y Z =>
    rw [coh_assoc, coh_assoc]
    exact tAssoc_nat (X.map f) (Y.map f) (Z.map f)
  | braid X Y =>
    rw [coh_braid, coh_braid]
    exact tBraid_nat (X.map f) (Y.map f)
  | lunit X =>
    rw [coh_lunit, coh_lunit]
    exact tLUnit_nat (X.map f)
  | runit X =>
    rw [coh_runit, coh_runit]
    exact tRUnit_nat (X.map f)

theorem Iso.coh_nat_pos (e : Iso X Y)
    (f : ∀ i, Mor (L (X.lab i)) (M (X.lab i)))
    (g : ∀ i, Mor (L (Y.lab i)) (M (Y.lab i)))
    (h : ∀ i, HEq (g (e i)) (f i)) :
    X.shape.map f ≫ₐ (e.coh M).hom = (e.coh L).hom ≫ₐ Y.shape.map g := by
  have u := (e.decorate (P := fun a => Mor (L a) (M a)) f g h).coh_nat
    (L := fun a => L a.1) (M := fun a => M a.1) (fun a => a.2)
  rw [← coh_relabel _ Sigma.fst M, ← coh_relabel _ Sigma.fst L] at u
  exact u

end Ctx

open Ctx Ctx.Iso

namespace SGFun

variable (F : SGFun G H)

def fit (X : Ctx α) (L : α → G) :
    GA (X.geval (fun a => F (L a))) (F (X.geval L)) :=
  F.fold X.shape (fun i => L (X.lab i))

variable (L : α → G)

theorem fit_one : F.fit .one L = F.unit := rfl

theorem fit_leaf (a : α) : F.fit (.leaf a) L = GA.id (F (L a)) := rfl

theorem fit_pair (X Y : Ctx α) :
    F.fit (X.pair Y) L = F.fit X L ⊗₉ F.fit Y L ≫₉ F.mul _ _ := rfl

theorem fit_gcoh (e : Iso X Y) :
    F.fit X L ≫₉ F.map (e.gcoh L) =
    e.gcoh (fun a => F (L a)) ≫₉ F.fit Y L := by
  induction e using Iso.induction with
  | refl => rw [gcoh_refl, gcoh_refl, map_id, GA.seq_id, GA.id_seq]
  | trans _ _ p q =>
    rw [gcoh_trans, gcoh_trans, map_seq, ra₉% p, q, GA.seq_assoc]
  | symm _ p =>
    rw [gcoh_symm, gcoh_symm, map_inv, GA.seq_inv_eq, GA.seq_assoc, p, GA.inv_seq_assoc]
  | pair _ _ p q =>
    rw [gcoh_pair, gcoh_pair, fit_pair, fit_pair, GA.seq_assoc, ← mul_nat,
      ← ra₉% GA.tensor_seq, p, q, ra₉% GA.tensor_seq]
  | assoc =>
    rw [gcoh_assoc, gcoh_assoc, fit_pair, fit_pair, fit_pair, fit_pair, GA.seq_assoc,
      ra₉% GA.tensor_seq _ _ _ (GA.id _), F.assoc, ra₉% GA.assoc_nat,
      ← ra₉% GA.tensor_seq, GA.seq_id]
  | braid =>
    rw [gcoh_braid, gcoh_braid, fit_pair, fit_pair, GA.seq_assoc, F.braid, ra₉% GA.braid_nat]
  | lunit =>
    rw [gcoh_lunit, gcoh_lunit, fit_pair, fit_one, GA.seq_assoc,
      ra₉% GA.tensor_seq (GA.id _) F.unit _ (GA.id _), F.lunit, GA.lUnit_nat]
  | runit =>
    rw [gcoh_runit, gcoh_runit, fit_pair, fit_one, GA.seq_assoc,
      ra₉% GA.tensor_seq _ (GA.id _) (GA.id _) F.unit, F.runit, GA.rUnit_nat]

end SGFun

namespace TFun

variable (F : TFun C D)

def fit (X : Ctx α) (L : α → C) :
    IsoA (X.eval (fun a => F (L a))) (F (X.eval L)) :=
  F.fold X.shape (fun i => L (X.lab i))

variable (L : α → C)

theorem fit_one : F.fit .one L = F.unit := rfl

theorem fit_leaf (a : α) : F.fit (.leaf a) L = IsoA.refl (F (L a)) := rfl

theorem fit_pair (X Y : Ctx α) :
    F.fit (X.pair Y) L =
      ((F.fit X L).tensor (F.fit Y L)).trans (F.mul _ _) := rfl

theorem fit_coh_iso (e : Iso X Y) :
    (F.fit X L).trans (F.iso (e.coh L)) =
    (e.coh (fun a => F (L a))).trans (F.fit Y L) :=
  F.core.fit_gcoh L e

theorem fit_coh (e : Iso X Y) :
    (F.fit X L).hom ≫ₐ F.map (e.coh L).hom =
    (e.coh (fun a => F (L a))).hom ≫ₐ (F.fit Y L).hom :=
  congrArg IsoA.hom (F.fit_coh_iso L e)

end TFun
end OAI.NumberTheory.Langlands
