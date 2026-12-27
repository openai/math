module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Constants
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OverFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Coords
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetAccess

/-!
# Packing formulas for jet coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Pack Log _root_.CategoryTheory CategoryTheory

private theorem packedJets (C : Context) (p : Nat.Primes) :
    PackedJets C p (fun P => P.jets p) := by
  rw [jets_eq]
  exact (JetImpl.payload C p).property

theorem has_jetD {C : Context} (P : Pool C) (V : Primary) (p : Nat.Primes) :
    (P.patchS.finite p).HasColumns ((P.patchD V).finite p)
      (fun n => (P.trial n).jetD V p) (P.jetD V p) :=
  ((packedJets C p).jetD V).has P

theorem shows_jetD (C : Context) (V : Primary) (p : Nat.Primes) :
    (C.R.plotF p).ShowsColumns (.basic 0) (fun P => (C.R.paletteFPlus p).live P.supp)
      (fun P : Pool C => P.jetD V p) :=
  ((packedJets C p).jetD V).shows

theorem jetD_over {C : Context} (P : Pool C) (V : Primary) (p : Nat.Primes) :
    (P.jetD V p).Over ((C.R.paletteFPlus p).live P.supp) :=
  (shows_jetD C V p).over P

theorem has_jetF {C : Context} (P : Pool C) (V : Primary) (p : Nat.Primes) :
    (P.patchS.finite p).HasColumns ((P.patchF V).finite p)
      (fun n => (P.trial n).jetF V p) (P.jetF V p) :=
  ((packedJets C p).jetF V).has P

theorem shows_jetF (C : Context) (V : Primary) (p : Nat.Primes) :
    (C.R.plotF p).ShowsColumns (.basic 0) (fun P => (C.R.paletteFPlus p).live P.supp)
      (fun P : Pool C => P.jetF V p) :=
  ((packedJets C p).jetF V).shows

theorem jetF_over {C : Context} (P : Pool C) (V : Primary) (p : Nat.Primes) :
    (P.jetF V p).Over ((C.R.paletteFPlus p).live P.supp) :=
  (shows_jetF C V p).over P

theorem has_jetJ {C : Context} (P : Pool C) (V : Primary) (p : Nat.Primes) :
    (P.patchS.finite p).HasColumns ((P.patchJ V).finite p)
      (fun n => (P.trial n).jetJ V p) (P.jetJ V p) :=
  ((packedJets C p).jetJ V).has P

theorem shows_jetJ (C : Context) (V : Primary) (p : Nat.Primes) :
    (C.R.plotF p).ShowsColumns (.basic 0) (fun P => (C.R.paletteFPlus p).live P.supp)
      (fun P : Pool C => P.jetJ V p) :=
  ((packedJets C p).jetJ V).shows

theorem jetJ_over {C : Context} (P : Pool C) (V : Primary) (p : Nat.Primes) :
    (P.jetJ V p).Over ((C.R.paletteFPlus p).live P.supp) :=
  (shows_jetJ C V p).over P

theorem has_jetN {C : Context} (P : Pool C) (V : Primary) (p : Nat.Primes) :
    (P.patchS.finite p).HasColumns ((P.patchN V).finite p)
      (fun n => (P.trial n).jetN V p) (P.jetN V p) :=
  ((packedJets C p).jetN V).has P

theorem shows_jetN (C : Context) (V : Primary) (p : Nat.Primes) :
    (C.R.plotF p).ShowsColumns (.basic 0) (fun P => (C.R.paletteFPlus p).live P.supp)
      (fun P : Pool C => P.jetN V p) :=
  ((packedJets C p).jetN V).shows

theorem jetN_over {C : Context} (P : Pool C) (V : Primary) (p : Nat.Primes) :
    (P.jetN V p).Over ((C.R.paletteFPlus p).live P.supp) :=
  (shows_jetN C V p).over P

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
