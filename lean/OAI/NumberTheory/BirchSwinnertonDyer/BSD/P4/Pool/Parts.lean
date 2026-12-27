module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Series

/-!
# Patches for a series
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Pack Log _root_.CategoryTheory CategoryTheory

variable {C : Context}

structure Parts (s : Series C) where
  patchD P V : Patch (win P) (fun n => (trial P n).D V) (s.D P V)
  alignD V : Aligned C.R.W.plotA C.R.palette.live win
    (fun P n => (P.trial n).D V) (fun P => s.D P V)
    (fun P => patchD P V)
  patchF P V : Patch (win P) (fun n => (trial P n).F V) (s.F P V)
  alignF V : Aligned C.R.W.plotA C.R.palette.live win
    (fun P n => (P.trial n).F V) (fun P => s.F P V)
    (fun P => patchF P V)
  patchJ P V : Patch (win P) (fun n => (trial P n).J V) (s.J P V)
  alignJ V : Aligned C.R.W.plotA C.R.palette.live win
    (fun P n => (P.trial n).J V) (fun P => s.J P V)
    (fun P => patchJ P V)
  patchN P V : Patch (win P) (fun n => (trial P n).N V) (s.N P V)
  alignN V : Aligned C.R.W.plotA C.R.palette.live win
    (fun P n => (P.trial n).N V) (fun P => s.N P V)
    (fun P => patchN P V)
  has_incF P V : (patchF P V).Has (patchD P V)
    (fun n => (P.trial n).incF V) (s.incF P V)
  has_projF P V : (patchD P V).Has (patchF P V)
    (fun n => (P.trial n).projF V) ((s.split P V).r)
  has_incJ P V : (patchJ P V).Has (patchD P V)
    (fun n => (P.trial n).incJ V) ((s.split P V).s)
  has_projJ P V : (patchD P V).Has (patchJ P V)
    (fun n => (P.trial n).projJ V) (s.projJ P V)
  has_dmap P V W f : (patchD P V).Has (patchD P W)
    (fun n => (P.trial n).dmap V W f) (s.dmap P V W f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
