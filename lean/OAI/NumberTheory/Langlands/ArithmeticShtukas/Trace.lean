module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Common
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BlockIdentity
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Returns.Return

/-!
# Block identity from covariance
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

variable (x : Lander g K s I)

lemma minus_zero : x.minus 0 = x := by
  apply Lander.ext
  · rfl
  · simp [minus]

lemma compares_minus (c : s.Packet → ℤ) :
    x.Compares (x.minus c) U (x.d.frobs c) := by
  refine tendsto_const_nhds.congr fun i => ?_
  have e : x.motion i = x.d.frobs c * (x.minus c).motion i := by
    simp [motion, minus, ← Donor.frobs_add]
  rw [e, mul_inv_cancel_right]

end Lander

open Lander

private lemma paths [HasDonors g K] (hS : g.S₀ ⊆ S)
    {d : Donor K} (hd : d.p ∉ S)
    (D : Finset (s.Packet → ℤ)) (h0 : 0 ∈ D)
    (hD : ∀ c ∈ D, g.Stabilizes s (d.frobs c)) :
    ∃ (x y : Lander g K s Returns.I) (v : Returns.I → Vista g K),
      x.d = d ∧ Path S Returns.frame x y v ∧ (∀ i, (v i).r = x.lag i) ∧
      ∀ c ∈ D, Path S Returns.frame (x.minus c) y v := by
  classical
  obtain ⟨m, e, he, h⟩ := Returns.exists_buffer g s (fun h => hd (hS h)) D hD S
  let x := Returns.land g s d m
  let y := Returns.land g s e 0
  have hx : x.Meets y Returns.frame := by simpa [minus_zero] using h 0 h0
  obtain ⟨_, _, _, _, hr⟩ := hx.offset
  obtain ⟨v, hv, hp⟩ := exists_parks Returns.frame (D.image x.minus) (y := y)
    (fun z hz => by obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz; exact h c hc)
    x.lag ⟨_, hr⟩
  have p (c) (hc : c ∈ D) : Path S Returns.frame (x.minus c) y v :=
    ⟨hp _ (Finset.mem_image_of_mem _ hc), hd, he⟩
  exact ⟨x, y, v, rfl, by simpa [minus_zero] using p 0 h0, hv, p⟩

omit [Evaluators K] in
lemma Config.stabilizes_last (z : g.d.High → TimeGroup K) :
    g.Stabilizes (Stage.last g.N_pos) z ↔ g.Fixes z := by
  unfold Stabilizes
  rw [show ((Stage.last g.N_pos).pack : g.d.High → g.d.High) = id from
    funext (Stage.pack_last _)]
  rfl

omit [Evaluators K] [GalCompact K] [Group K] [TopologicalSpace K] in
lemma Config.lag_last (z : g.d.High → TimeGroup K) :
    g.lag (Stage.last g.N_pos) z = g.highLag z := by
  unfold lag
  rw [show ((Stage.last g.N_pos).pack : g.d.High → g.d.High) = id from
    funext (Stage.pack_last _)]
  rfl

lemma Lander.turns_minus_last (x : Lander g K (Stage.last g.N_pos) I)
    (w : g.d.High → ℤ) (i) :
    (x.minus w).turns i = x.turns i - w := by
  funext j
  simp [turns, minus, Stage.pack_last]

variable {G : Galaxy g K} {X : Type*} {Y : Donor K → X → ℂ}

private lemma sum_trace (d : Donor K) (hd : d.p ∉ g.S₀)
    (b : g.d.Block) (a : ℤ)
    (l : (G.orbit d hd).V →ₗ[ℂ] ℂ) (z : (G.orbit d hd).V) :
    ∑ i : Fin g.n, l ((G.orbit d hd).move (Pi.single (g.d.pos (b,i)) a) z) =
      g.powerSum G.roots d b a * l z := by
  rw [← map_sum, ← LinearMap.sum_apply, DetOrbit.trace,
    LinearMap.smul_apply, map_smul]
  rfl

lemma Crosswalk.trace [HasDonors g K]
    {act : X → (g.d.High → TimeGroup K) → X}
    (h : Crosswalk G S (Stage.last g.N_pos) Y act)
    (hS : g.S₀ ⊆ S)
    (y : X → ℂ) (hy : ∀ d : Donor K, d.p ∉ S → Y d = y) :
    BlockIdentity g S G.roots y act := by
  classical
  intro d hd A b a
  let c (d : Donor K) (i) := g.turnsAt d (Pi.single (g.d.pos (b, i)) a)
  have hc (d : Donor K) (i) : g.Stabilizes (Stage.last g.N_pos) (d.frobs (c d i)) :=
    (Config.stabilizes_last _).mpr (g.fixes_turnsAt _ _)
  let D d := insert 0 (Finset.univ.image (c d))
  have hD (w) (hw : w ∈ D d) : g.Stabilizes (Stage.last g.N_pos) (d.frobs w) := by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simpa only [Donor.frobs_zero] using Config.Stabilizes.one
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact hc d i
  obtain ⟨x, w, v, rfl, hx, hv, hm⟩ :=
    paths (s := Stage.last g.N_pos) hS hd (D d) (Finset.mem_insert_self ..) hD
  obtain ⟨J, V, r, m, _, ht⟩ := h.play hx hv A
  let z j := G.refund x.d hx.good (x.turns (r j))
  let l j := m j x.d hx.good
  have ref : Tendsto (fun j => l j (z j)) V.f (𝓝 (y A)) := by
    have t := ht x hx 1 .one (compares_refl ..) hx.good
    rw [Config.lag_one, Config.amp_zero, Complex.ofReal_one, one_mul, h.one _ hd, hy _ hd] at t
    exact t
  have lag (i) :
      Tendsto
        (fun j => l j ((G.orbit x.d hx.good).move (Pi.single (g.d.pos (b,i)) a) (z j))) V.f
        (𝓝 ((g.amp (g.highLag (x.d.frobs (c x.d i)))) * y (act A (x.d.frobs (c x.d i))))) := by
    have p := hm (c x.d i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have t := ht _ p _ (hc x.d i) (compares_minus ..) p.good
    rw [hy _ p.prime, Config.lag_last] at t
    refine t.congr fun j => ?_
    rw [turns_minus_last]
    exact congrArg (l j) (DetOrbit.refund_sub ..)
  exact tendsto_nhds_unique (tendsto_finsetSum _ (fun i _ => lag i))
    ((ref.const_mul _).congr fun j => (sum_trace ..).symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
