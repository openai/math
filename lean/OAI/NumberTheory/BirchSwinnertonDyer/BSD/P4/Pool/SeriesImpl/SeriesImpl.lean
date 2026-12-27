module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Parts

/-!
# Construction of a series by packing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.SeriesImpl
open Pack Log _root_.CategoryTheory CategoryTheory

variable (C : Context)

abbrev fam := Bead.family C C.horiz

def axes : Pool C × ℕ → C.model.axes := fun j => j.1.root j.2

def D (V : Primary) :
    BlockData C.R.W.plotA C.R.palette.live (win (C := C)) (fun P n => (P.trial n).D V) :=
  (creates C).block _ (((fam C).word_concrete (Bead.plus V C.horiz.hi) 1 0).shows.reindex (axes C))

def F (V : Primary) :
    BlockData C.R.W.plotA C.R.palette.live (win (C := C)) (fun P n => (P.trial n).F V) :=
  (creates C).block _ (((fam C).F_concrete V).shows.reindex (axes C))

def J (V : Primary) :
    BlockData C.R.W.plotA C.R.palette.live (win (C := C)) (fun P n => (P.trial n).J V) :=
  (creates C).block _ (((fam C).J_concrete V).shows.reindex (axes C))

def N (V : Primary) :
    BlockData C.R.W.plotA C.R.palette.live (win (C := C)) (fun P n => (P.trial n).N V) :=
  (creates C).block _ (((fam C).word_concrete (Bead.minus V C.horiz.hi) 1 0).shows.reindex (axes C))

variable (V W : Primary) (f : Coeff.GeoMap V.obj W.obj)

lemma trial_incF :
    TrialGood C.R.W.plotA C.R.palette.live (fun P : Pool C => fun n =>
      (P.trial n).incF V) :=
  (((fam C).incF V).shows
    ((fam C).F_concrete V)
    ((fam C).word_concrete (Bead.plus V C.horiz.hi) 1 0)).reindex (axes C)

def incF (P : Pool C) : (F C V).obj P ⟶ (D C V).obj P :=
  ((F C V).patch P).pack ((D C V).patch P) (fun n => (P.trial n).incF V)

lemma has_incF (P) :
    ((F C V).patch P).Has ((D C V).patch P)
      (fun n => (P.trial n).incF V) (incF C V P) :=
  (armed C).has (F C V).aligned (D C V).aligned (trial_incF C V) P

lemma trial_projF :
    TrialGood C.R.W.plotA C.R.palette.live (fun P : Pool C => fun n =>
      (P.trial n).projF V) :=
  (((fam C).projF V).shows
    ((fam C).word_concrete (Bead.plus V C.horiz.hi) 1 0)
    ((fam C).F_concrete V)).reindex (axes C)

def projF (P : Pool C) : (D C V).obj P ⟶ (F C V).obj P :=
  ((D C V).patch P).pack ((F C V).patch P) (fun n => (P.trial n).projF V)

lemma has_projF (P) :
    ((D C V).patch P).Has ((F C V).patch P)
      (fun n => (P.trial n).projF V) (projF C V P) :=
  (armed C).has (D C V).aligned (F C V).aligned (trial_projF C V) P

lemma trial_incJ :
    TrialGood C.R.W.plotA C.R.palette.live (fun P : Pool C => fun n =>
      (P.trial n).incJ V) :=
  (((fam C).incJ V).shows
    ((fam C).J_concrete V)
    ((fam C).word_concrete (Bead.plus V C.horiz.hi) 1 0)).reindex (axes C)

def incJ (P : Pool C) : (J C V).obj P ⟶ (D C V).obj P :=
  ((J C V).patch P).pack ((D C V).patch P) (fun n => (P.trial n).incJ V)

lemma has_incJ (P) :
    ((J C V).patch P).Has ((D C V).patch P)
      (fun n => (P.trial n).incJ V) (incJ C V P) :=
  (armed C).has (J C V).aligned (D C V).aligned (trial_incJ C V) P

lemma trial_projJ :
    TrialGood C.R.W.plotA C.R.palette.live (fun P : Pool C => fun n =>
      (P.trial n).projJ V) :=
  (((fam C).projJ V).shows
    ((fam C).word_concrete (Bead.plus V C.horiz.hi) 1 0)
    ((fam C).J_concrete V)).reindex (axes C)

def projJ (P : Pool C) : (D C V).obj P ⟶ (J C V).obj P :=
  ((D C V).patch P).pack ((J C V).patch P) (fun n => (P.trial n).projJ V)

lemma has_projJ (P) :
    ((D C V).patch P).Has ((J C V).patch P)
      (fun n => (P.trial n).projJ V) (projJ C V P) :=
  (armed C).has (D C V).aligned (J C V).aligned (trial_projJ C V) P

lemma trial_dmap :
    TrialGood C.R.W.plotA C.R.palette.live (fun P : Pool C => fun n =>
      (P.trial n).dmap V W f) :=
  (((fam C).pmap V W f C.horiz.hi 1).shows
    ((fam C).word_concrete (Bead.plus V C.horiz.hi) 1 0)
    ((fam C).word_concrete (Bead.plus W C.horiz.hi) 1 0)).reindex (axes C)

def dmap (P : Pool C) : (D C V).obj P ⟶ (D C W).obj P :=
  ((D C V).patch P).pack ((D C W).patch P) (fun n => (P.trial n).dmap V W f)

lemma has_dmap (P) :
    ((D C V).patch P).Has ((D C W).patch P)
      (fun n => (P.trial n).dmap V W f) (dmap C V W f P) :=
  (armed C).has (D C V).aligned (D C W).aligned (trial_dmap C V W f) P

def split (P) : Wide.Splitting (incF C V P) (projJ C V P) where
  r := projF C V P
  s := incJ C V P
  zero := ((has_incF C V P).comp (has_projJ C V P)).eq_of_eq
    ((armed C).sep P) .zero (fun n => ((P.trial n).bipro V).ip)
  i_r := ((has_incF C V P).comp (has_projF C V P)).eq_of_eq
    ((armed C).sep P) (.id _) (fun n => ((P.trial n).bipro V).ir)
  s_p := ((has_incJ C V P).comp (has_projJ C V P)).eq_of_eq
    ((armed C).sep P) (.id _) (fun n => ((P.trial n).bipro V).jp)
  total := (((has_projF C V P).comp (has_incF C V P)).add
    ((has_projJ C V P).comp (has_incJ C V P))).eq_of_eq
    ((armed C).sep P) (.id _) (fun n => ((P.trial n).bipro V).sum)

lemma dmap_add (g) (P) :
    dmap C V W (f+g) P = dmap C V W f P + dmap C V W g P :=
  (has_dmap C V W (f+g) P).eq_of_eq ((armed C).sep P)
    ((has_dmap C V W f P).add (has_dmap C V W g P)) fun _ => Bead.pmap_add ..

def dadd (P) :
    Coeff.GeoMap V.obj W.obj →+ ((D C V).obj P ⟶ (D C W).obj P) where
  toFun f := dmap C V W f P
  map_add' _ _ := dmap_add ..
  map_zero' := by simpa using dmap_add C V W 0 0 P

def bundleImpl : Series C where
  D P V := (D C V).obj P
  showsD V := (D C V).aligned.glob
  F P V := (F C V).obj P
  showsF V := (F C V).aligned.glob
  J P V := (J C V).obj P
  showsJ V := (J C V).aligned.glob
  N P V := (N C V).obj P
  showsN V := (N C V).aligned.glob
  incF P V := incF C V P
  projJ P V := projJ C V P
  split P V := split C V P
  dmap P V W := dadd C V W P
  d_id P V := (has_dmap C V V (.id _) P).eq_of_eq ((armed C).sep P)
    (.id _) fun _ => Bead.pmap_id ..
  d_comp P V W T f g := (has_dmap C V T _ P).eq_of_eq ((armed C).sep P)
    ((has_dmap C V W f P).comp (has_dmap C W T g P)) fun _ => Bead.pmap_comp ..
  filtered P V W f := ((has_incF C V P).comp
    ((has_dmap C V W f P).comp (has_projJ C W P))).eq_of_eq ((armed C).sep P)
    .zero fun n => by
      rw [← Bead.fmap_inc_assoc, ((P.trial n).bipro W).ip, Limits.comp_zero]
  shows_incF V := (armed C).shows (F C V).aligned (D C V).aligned (trial_incF C V)
  shows_projF V := (armed C).shows (D C V).aligned (F C V).aligned (trial_projF C V)
  shows_incJ V := (armed C).shows (J C V).aligned (D C V).aligned (trial_incJ C V)
  shows_projJ V := (armed C).shows (D C V).aligned (J C V).aligned (trial_projJ C V)
  shows_dmap V W f := (armed C).shows (D C V).aligned (D C W).aligned (trial_dmap C V W f)

def partsImpl : Parts (bundleImpl C) where
  patchD P V := (D C V).patch P
  alignD V := (D C V).aligned
  patchF P V := (F C V).patch P
  alignF V := (F C V).aligned
  patchJ P V := (J C V).patch P
  alignJ V := (J C V).aligned
  patchN P V := (N C V).patch P
  alignN V := (N C V).aligned
  has_incF P V := has_incF C V P
  has_projF P V := has_projF C V P
  has_incJ P V := has_incJ C V P
  has_projJ P V := has_projJ C V P
  has_dmap P V W f := has_dmap C V W f P

structure Payload where
  bundle : Series C
  parts : Parts bundle
  recipe : (⟨bundle,parts⟩ : Σ s : Series C, Parts s) = ⟨bundleImpl C,partsImpl C⟩

/-- Opaque payload, so the series never delta-reduces into the packing algorithm. -/
opaque payload : Payload C := ⟨bundleImpl C,partsImpl C,rfl⟩

def bundle : Series C := (payload C).bundle
def parts : Parts (bundle C) := (payload C).parts

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.SeriesImpl
