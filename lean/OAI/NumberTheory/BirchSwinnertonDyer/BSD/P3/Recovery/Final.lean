module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Statements
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Polish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Bow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Single
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.StableAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Negative

/-!
# Finishing the recovery reductions
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Raw P4 Common Stable

variable {C : Context}

variable {J : Finset ℝ}
open _root_.CategoryTheory CategoryTheory

private abbrev block (hr : Ready C J) : Block C :=
  ⟨J, hr.live, (show 3 ≤ 5 by decide).trans hr.size⟩

private lemma size (hr : Ready C J) : 4 ≤ (block hr).J.card :=
  (show 4 ≤ 5 by decide).trans hr.size

public theorem low (C : Context) : Local C where
  low D _ hr M v :=
    ⟨laurent_zero D _ (size hr) M v,
      mono_laurent v (fun _ N => laurent_zero D _ (size hr) N v)⟩
  regular D _ hr M v i _ := local_regular _ (size hr) D M v i

public theorem start (o : Output C) : Start C where
  toOutput := o
  base D _ hr M hm :=
    ⟨(rational_partitions _).isIso_alpha_nonpos D _ M le_rfl,
      mono_compact_one D (block hr) hm.admissible⟩
  one {_ S} D _ hr M _ :=
    let ⟨_,k,s⟩ := ((compact_one_big D _ (size hr) M).and (Filter.eventually_ge_atTop S)).exists
    ⟨_,s,k s⟩
  seed D _ hr M hm := seed D _ (size hr) M hm.two hm.mem

/-- Compact comparison, in the trivial case, already by the seed method. -/
public theorem compact_trivial {S : Finset Nat.Primes} (D : Sheet C) {J : Finset ℝ} (M : FRep (GalS ℚ S))
    (live : ↑J ⊆ C.model.axes)
    (hd : dyad ∈ S) (hm : Admissible S M.obj)
    (triv : ∀ g x, M.obj.ρ g x = x) :
    Attains J.card ((rational S).alpha D J M) :=
  (start (Stable.output C)).trivial D live hd hm triv

variable {S : Finset Nat.Primes} {p : Nat.Primes}
  {M : FRep (GalS ℚ S)} {D : Sheet C}

public theorem low_of_compact (cc : ForImage D J p) (hr : Ready C J)
    (hm : Admissible {p} M.obj) (v : Place ℚ) :
    IsIso ((rational S).laurentAlpha D J M v 1) ∧
      Mono ((rational S).laurentAlpha D J M v 2) :=
  cc.primary (polish D _ (size hr)) hm v (fun _ N => ((low C).low D hr N v).1)

public theorem low_dyadic (D : Sheet C) (hr : Ready C J)
    (hm : Admissible {dyad} M.obj) (v : Place ℚ) :
    IsIso ((rational S).laurentAlpha D J M v 1) ∧
      Mono ((rational S).laurentAlpha D J M v 2) :=
  low_of_compact ((start (Stable.output C)).two.forImage D hr) hr hm v

public theorem results (o : Output C) : Results C :=
  (start o).results (low C) (fun D _ hr => polish D _ (size hr))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
