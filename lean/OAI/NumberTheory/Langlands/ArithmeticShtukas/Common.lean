module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Crosswalk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Returns.Return

/-!
# One-packet agreement by recurrence
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

namespace Lander

lemma Path.good {x y : Lander g K s I} {v} (hx : Path S U x y v) :
    x.d.p ∉ g.S₀ := hx.primary.visit.good

lemma compares_refl (x : Lander g K s I) (U : UFrame I) :
    x.Compares x U 1 := by
  simp [Compares]

end Lander

namespace Crosswalk

variable {G : Galaxy g K} {X : Type*} {Y : Donor K → X → ℂ}
variable [HasDonors g K] {act : X → ((Stage.first g.N_pos).Packet → TimeGroup K) → X}

open Lander

private lemma paths (hS : g.S₀ ⊆ S) {d d' : Donor K}
    (hd : d.p ∉ S) (hd' : d'.p ∉ S) (s : Stage g.d.N) :
    ∃ (x z y : Lander g K s Returns.I) (v : Returns.I → Vista g K),
      x.d = d ∧ z.d = d' ∧
      Path S Returns.frame x y v ∧ (∀ i, (v i).r = x.lag i) ∧
      Path S Returns.frame z y v ∧ x.Compares z Returns.frame 1 := by
  classical
  obtain ⟨e, he, _, hs⟩ := HasDonors.exists g K 1 (insert d.p (insert d'.p S)) 0
  simp only [Finset.mem_insert, not_or] at he
  let x := Returns.land g s d 0
  let z := Returns.land g s d' 0
  let y := Returns.land g s e 0
  have hx : x.Meets y Returns.frame :=
    Returns.meets g s (fun h => hd (hS h)) (fun h => he.2.2 (hS h)) hs (Ne.symm he.1)
  have hz : z.Meets y Returns.frame :=
    Returns.meets g s (fun h => hd' (hS h)) (fun h => he.2.2 (hS h)) hs (Ne.symm he.2.1)
  obtain ⟨_, _, _, _, hr⟩ := hx.offset
  obtain ⟨v, heq, hv⟩ := exists_parks Returns.frame {x,z} (y := y)
    (by simpa using And.intro hx hz) x.lag ⟨_, hr⟩
  exact ⟨x, z, y, v, rfl, rfl, ⟨hv x (by simp), hd, he.2.2⟩, heq,
    ⟨hv z (by simp), hd', he.2.2⟩, Returns.close g s d d'⟩

lemma common (h : Crosswalk G S (Stage.first g.N_pos) Y act) (hS : g.S₀ ⊆ S)
    {d d' : Donor K} (hd : d.p ∉ S) (hd' : d'.p ∉ S) (a : X) :
    Y d a = Y d' a := by
  obtain ⟨x, z, y, v, rfl, rfl, hx, hv, hz, cmp⟩ :=
    paths hS hd hd' (Stage.first g.N_pos)
  obtain ⟨J, V, r, m, hm, ht⟩ := h.play hx hv a
  have test (w) (hw : Path S Returns.frame w y v) (c : x.Compares w Returns.frame 1) :
      Tendsto (fun j => m j w.d hw.good (G.orbit w.d hw.good).z)
        V.f (𝓝 (Y w.d a)) := by
    have t := ht w hw 1 .one c hw.good
    rw [Config.lag_one, Config.amp_zero, Complex.ofReal_one, one_mul, h.one _ hw.prime] at t
    refine t.congr fun j => ?_
    have he : w.turns (r j) = fun _ => w.k (r j) (Stage.first g.N_pos).tail := by
      funext i
      simp [turns, Stage.pack_first]
    rw [he, Galaxy.refund, DetOrbit.refund_const]
  exact tendsto_nhds_unique
    ((test x hx (compares_refl ..)).congr' (hm.mono fun _ hm => hm _ hx.good _ hz.good))
    (test z hz cmp)

end Crosswalk
end OAI.NumberTheory.Langlands.ArithmeticShtukas
