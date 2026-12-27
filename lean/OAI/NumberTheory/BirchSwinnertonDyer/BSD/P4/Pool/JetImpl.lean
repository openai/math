module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Constants
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OverFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.FocusData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Coords
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws

/-!
# Packing jet coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Pack Log _root_.CategoryTheory CategoryTheory

structure PackedJets (C : Context) (p : Nat.Primes)
    (d : ∀ P : Pool C, Jets P p) : Prop where
  jetD (V : Primary) :
    Packed (C.R.plotF p) (C.R.paletteFPlus p).live
      (fun P => P.patchS.finite p) (fun P => (P.patchD V).finite p)
      (fun P n => (P.trial n).jetD V p) (fun P : Pool C => (d P).cD V)
  jetF (V : Primary) :
    Packed (C.R.plotF p) (C.R.paletteFPlus p).live
      (fun P => P.patchS.finite p) (fun P => (P.patchF V).finite p)
      (fun P n => (P.trial n).jetF V p) (fun P : Pool C => (d P).cF V)
  jetJ (V : Primary) :
    Packed (C.R.plotF p) (C.R.paletteFPlus p).live
      (fun P => P.patchS.finite p) (fun P => (P.patchJ V).finite p)
      (fun P n => (P.trial n).jetJ V p) (fun P : Pool C => (d P).cJ V)
  jetN (V : Primary) :
    Packed (C.R.plotF p) (C.R.paletteFPlus p).live
      (fun P => P.patchS.finite p) (fun P => (P.patchN V).finite p)
      (fun P n => (P.trial n).jetN V p) (fun P : Pool C => (d P).cN V)

namespace JetImpl

theorem exists_packed (C : Context) (p : Nat.Primes) :
    ∃ d, PackedJets C p d := by
  let L := C.R.plotF p
  let M := (C.R.paletteFPlus p).live
  have s := (alignS C).finite p
  have h := armedFinite C p
  have exD (V : Primary) :
      ∃ d, Packed L M (fun P : Pool C => P.patchS.finite p)
        (fun P => (P.patchD V).finite p) (fun P n => (P.trial n).jetD V p) d := by
    apply h.packed s ((alignD C V).finite p)
    exact (C.horiz.shows_jetD C V p).reindex (fun j : Pool C × ℕ => j.1.root j.2)
  choose cD hD using exD
  have exF (V : Primary) :
      ∃ d, Packed L M (fun P : Pool C => P.patchS.finite p)
        (fun P => (P.patchF V).finite p) (fun P n => (P.trial n).jetF V p) d := by
    apply h.packed s ((alignF C V).finite p)
    exact (C.horiz.shows_jetF C V p).reindex (fun j : Pool C × ℕ => j.1.root j.2)
  choose cF hF using exF
  have exJ (V : Primary) :
      ∃ d, Packed L M (fun P : Pool C => P.patchS.finite p)
        (fun P => (P.patchJ V).finite p) (fun P n => (P.trial n).jetJ V p) d := by
    apply h.packed s ((alignJ C V).finite p)
    exact (C.horiz.shows_jetJ C V p).reindex (fun j : Pool C × ℕ => j.1.root j.2)
  choose cJ hJ using exJ
  have exN (V : Primary) :
      ∃ d, Packed L M (fun P : Pool C => P.patchS.finite p)
        (fun P => (P.patchN V).finite p) (fun P n => (P.trial n).jetN V p) d := by
    apply h.packed s ((alignN C V).finite p)
    exact (C.horiz.shows_jetN C V p).reindex (fun j : Pool C × ℕ => j.1.root j.2)
  choose cN hN using exN
  refine ⟨fun P => ⟨fun V => cD V P, fun V => cF V P, fun V => cJ V P, fun V => cN V P,
    ?_, ?_, ?_⟩, hD, hF, hJ, hN⟩
  · intro V x
    apply (((hF V).has P).col x |>.comp ((P.has_incF V).finite p)).eq_of_eq
      (h.sep P) (((hD V).has P).col _)
    intro n
    exact (P.trial n).jetF_incF ..
  · intro V x
    apply (((hD V).has P).col x |>.comp ((P.has_projJ V).finite p)).eq_of_eq
      (h.sep P) (((hJ V).has P).col _)
    intro n
    exact (P.trial n).jetD_projJ ..
  · intro V W f x
    apply (((hD V).has P).col x |>.comp ((P.has_dmap V W f.hom.geo).finite p)).eq_of_eq
      (h.sep P) (((hD W).has P).col _)
    intro n
    exact (P.trial n).jetD_dmap_eq p f x

opaque payload (C : Context) (p : Nat.Primes) :
    {d // PackedJets C p d} :=
  ⟨(exists_packed C p).choose, (exists_packed C p).choose_spec⟩

end JetImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
