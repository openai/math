module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Parts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.RawAccess

/-!
# Packing formulas for the horizontal constants
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Pack Log _root_.CategoryTheory CategoryTheory

noncomputable def parts (C : Context) : Parts (series C) := by
  rw [series_eq]
  exact SeriesImpl.parts C

@[expose] section

variable {C : Context}

def patchD (P : Pool C) (V : Primary) :
    Patch P.win (fun n => (P.trial n).D V) (P.D V) :=
  (parts C).patchD P V

theorem alignD (C : Context) (V : Primary) :
    Aligned C.R.W.plotA C.R.palette.live win
      (fun P n => (P.trial n).D V) (fun P => P.D V) (fun P => P.patchD V) :=
  (parts C).alignD V

def patchF (P : Pool C) (V : Primary) :
    Patch P.win (fun n => (P.trial n).F V) (P.F V) :=
  (parts C).patchF P V

theorem alignF (C : Context) (V : Primary) :
    Aligned C.R.W.plotA C.R.palette.live win
      (fun P n => (P.trial n).F V) (fun P => P.F V) (fun P => P.patchF V) :=
  (parts C).alignF V

def patchJ (P : Pool C) (V : Primary) :
    Patch P.win (fun n => (P.trial n).J V) (P.J V) :=
  (parts C).patchJ P V

theorem alignJ (C : Context) (V : Primary) :
    Aligned C.R.W.plotA C.R.palette.live win
      (fun P n => (P.trial n).J V) (fun P => P.J V) (fun P => P.patchJ V) :=
  (parts C).alignJ V

def patchN (P : Pool C) (V : Primary) :
    Patch P.win (fun n => (P.trial n).N V) (P.N V) :=
  (parts C).patchN P V

theorem alignN (C : Context) (V : Primary) :
    Aligned C.R.W.plotA C.R.palette.live win
      (fun P n => (P.trial n).N V) (fun P => P.N V) (fun P => P.patchN V) :=
  (parts C).alignN V

variable (P : Pool C) (V W : Primary) (f : Coeff.GeoMap V.obj W.obj)

theorem has_incF :
    (P.patchF V).Has (P.patchD V)
      (fun n => (P.trial n).incF V) (P.incF V) :=
  (parts C).has_incF P V

theorem has_projF :
    (P.patchD V).Has (P.patchF V)
      (fun n => (P.trial n).projF V) (P.projF V) :=
  (parts C).has_projF P V

theorem has_incJ :
    (P.patchJ V).Has (P.patchD V)
      (fun n => (P.trial n).incJ V) (P.incJ V) :=
  (parts C).has_incJ P V

theorem has_projJ :
    (P.patchD V).Has (P.patchJ V)
      (fun n => (P.trial n).projJ V) (P.projJ V) :=
  (parts C).has_projJ P V

theorem has_dmap :
    (P.patchD V).Has (P.patchD W)
      (fun n => (P.trial n).dmap V W f) (P.dmap V W f) :=
  (parts C).has_dmap P V W f

theorem has_fmap :
    (P.patchF V).Has (P.patchF W)
      (fun n => (P.trial n).fmap V W f) (P.fmap V W f) := by
  rw [fmap_def]
  exact ((P.has_incF V).comp ((P.has_dmap V W f).comp (P.has_projF W))).congr fun n => by
    rw [← Bead.fmap_inc_assoc, ((P.trial n).bipro W).ir, Category.comp_id]

theorem has_jmap :
    (P.patchJ V).Has (P.patchJ W)
      (fun n => (P.trial n).jmap V W f) (P.jmap V W f) :=
  (P.has_incJ V).comp ((P.has_dmap V W f).comp (P.has_projJ W))

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
