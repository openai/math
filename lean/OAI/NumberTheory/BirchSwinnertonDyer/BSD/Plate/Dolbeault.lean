module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Holo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Wheel

/-! # Dolbeault lemma

See `Stage.Good.dolbeault`.

Proof. In Euclidean space, kill anti-direction contractions by subtracting
delbar terms, one coordinate at a time. Indeed on a closed form α, if
the contraction in a given minus direction vanishes, so does the derivative
in the same direction. We solve

    ∂_v η = α

in a new minus direction v while retaining the vanishings in the old directions
(both contractions and derivatives). Thus

    α − delbar i_v η = i_v delbar η,

which kills the new contraction as well as the old ones (they vanish already
on delbar η).

The [solver](Wheel.lean) is the Cauchy transform on complex lines,
truncated at a small fixed radius, after multiplying by a cutoff depending on
this coordinate only. Its derivative formula follows by polar coordinates
and the fundamental theorem of calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter
open scoped Topology

namespace BSD.Plate
namespace Stage

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

local notation "S" => Salon E
local notation "J" => Turn.std E

section

variable {x : E} {α : (Salon E).Form}

private def Killed (x : E) (α : (S).Form) (u : E) : Prop :=
  ∀ᶠ y in 𝓝 x, Blade.contract ((J).minus u) (α y) = 0

private theorem cartan {u : E} (ha : (S).Good α x) (h : Killed x α u) :
    Blade.contract ((J).minus u) ((S).delbar α x) =
    (Room E).cdv (F := Blade E) α x ((J).minus u) := by
  have k : (S).Agree x (fun y => Blade.contract ((J).minus u) (α y)) 0 := h
  change (Room E).Good α x at ha
  rw [← ha.contract_delbar_minus ((J).minus_mem u), (S).delbar_congr k,
    map_zero, Pi.zero_apply, add_zero]

private theorem killed_derivative {u : E} (ha : (S).Good α x)
    (hc : (S).Agree x ((S).delbar α) 0) (h : Killed x α u) :
    ∀ᶠ y in 𝓝 x, (Room E).cdv (F := Blade E) α y ((J).minus u) = 0 := by
  unfold Killed at h
  filter_upwards [ha.eventually, hc, h.eventually_nhds] with y hy e k
  rw [← cartan hy k, e, Pi.zero_apply, map_zero]

variable {ι : Type} [DecidableEq ι]

private theorem kill_one (ha : (S).Good α x)
    (hc : (S).Agree x ((S).delbar α) 0)
    (b : Module.Basis ι ℂ E) (s : Finset ι)
    (hk : ∀ i ∈ s, Killed x α (b i)) {j} (hj : j ∉ s) :
    ∃ β, (S).Good β x ∧ ∀ i ∈ insert j s, Killed x (α - (S).delbar β) (b i) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ s,
      Blade.contract ((J).minus (b i)) (α y) = 0 ∧
      (Room E).cdv (F := Blade E) α y ((J).minus (b i)) = 0 :=
    (eventually_all_finset s).mpr (fun i hi =>
      Eventually.and (hk i hi) (killed_derivative ha hc (hk i hi)))
  change (Room E).Good α x at ha
  obtain ⟨η, hη, k⟩ := ha.smooth.solve_minus (show b.coord j (b j) = 1 by simp) h
  have g := good_room_iff.mpr hη
  have old (i : ι) (hi : i ∈ s) : Killed x ((S).delbar η) (b i) := by
    have h0 : Killed x η (b i) :=
      k.mono (fun _ hy => hy.2.2 _ (fun _ hz => (hz i hi).1))
    unfold Killed at h0 ⊢
    have hij : i ≠ j := by rintro rfl; contradiction
    filter_upwards [g.eventually, h0.eventually_nhds, k] with y gy hy ky
    rw [cartan gy hy]
    exact ky.2.1 _ (by simp [hij.symm]) (fun _ hz => (hz i hi).2)
  let v := (J).minus (b j)
  let β : (S).Form := fun y => Blade.contract v (η y)
  have e : (S).Agree x (α - (S).delbar β) (fun y => Blade.contract v ((S).delbar η y)) := by
    filter_upwards [g.eventually, k] with y gy ky
    exact sub_eq_iff_eq_add.mpr
      (((gy.contract_delbar_minus ((J).minus_mem _)).trans ky.1).symm)
  refine ⟨β, g.contract_const v, fun i hi => ?_⟩
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact e.mono fun _ he => (congrArg (Blade.contract v) he).trans (Blade.contract_contract ..)
  · unfold Killed
    filter_upwards [e, old i hi] with y he ho
    rw [he, Blade.contract_swap, ho, map_zero, neg_zero]

private theorem kill_set (ha : (S).Good α x)
    (hc : (S).Agree x ((S).delbar α) 0)
    (b : Module.Basis ι ℂ E) (s : Finset ι) :
    ∃ β, (S).Good β x ∧ ∀ i ∈ s, Killed x (α - (S).delbar β) (b i) := by
  induction s using Finset.induction with
  | empty => exact ⟨0, (S).good_zero, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨β, hβ, k⟩ := ih
    have h : (S).Agree x ((S).delbar (α - (S).delbar β)) 0 := by
      rw [map_sub]
      simpa only [sub_zero] using hc.sub hβ.agree_delbar_delbar
    obtain ⟨γ, hγ, k'⟩ := kill_one (ha.sub hβ.delbar) h b s k hj
    exact ⟨_, hβ.add hγ, by rw [map_add, ← sub_sub]; exact k'⟩

private theorem dolbeault_room (ha : (S).Good α x)
    (hc : (S).Agree x ((S).delbar α) 0) :
    ∃ β, (S).Good β x ∧ (S).Agree x α ((S).right 0 α + (S).delbar β) := by
  let b := Module.finBasis ℂ E
  obtain ⟨β, hβ, k⟩ := kill_set ha hc b Finset.univ
  unfold Killed at k
  have e : (S).Agree x ((S).right 0 (α - (S).delbar β)) (α - (S).delbar β) := by
    filter_upwards [eventually_all.mpr fun i => k i (Finset.mem_univ i)] with y hy
    apply ((J).right_iff_minus.mpr ?_).eq
    intro v
    rw [← b.sum_repr v, map_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Wheel.minus_smul, map_smul, LinearMap.smul_apply, hy, smul_zero]
  have z : (S).right (0-1) β = 0 :=
    ((S).rightTint.deg_part _ _).eq_zero_of_neg (by decide)
  rw [map_sub, Scene.right_delbar, z, map_zero, sub_zero] at e
  exact ⟨_, hβ, e.mono fun _ he => (sub_eq_iff_eq_add.mp he.symm)⟩

end

variable {X : Type} [TopologicalSpace X] {C : Scene X} {x : X} {α : C.Form}

theorem Good.holo_right_zero (ha : C.Good α x) (hc : C.Agree x (C.delbar α) 0) :
    C.Holo (C.right 0 α) x :=
  Scene.holo_right_zero ha hc

/-- Local Dolbeault lemma: up to delbar exact, a closed form is its component
of right-degree zero (holomorphic by `holo_right_zero`). -/
theorem Good.dolbeault (ha : C.Good α x) (hc : C.Agree x (C.delbar α) 0) :
    ∃ β, C.Good β x ∧ C.Agree x α (C.right 0 α + C.delbar β) := by
  obtain ⟨c, p, h, -⟩ := C.exists_chart x
  have k := h.good_inv_iff.mpr ha
  rw [← h.eq] at ha hc
  obtain ⟨β, hβ, e⟩ := dolbeault_room k
    ((ha.agree_delbar_pull h.hol_inv).trans (by simpa only [map_zero] using hc.pull h.smooth_inv))
  refine ⟨_, hβ.pull h.smooth, (h.agree_left α).symm.trans ((e.pull h.smooth).trans ?_)⟩
  rw [map_add]
  exact ((h.hol.agree_pull_right _ _).trans ((h.agree_left α).right 0)).add
    (hβ.agree_delbar_pull h.hol).symm

end Stage

namespace Scene

variable {X : Type} [TopologicalSpace X]
variable {C : Scene X} {x : X} {α β : C.Form} {p : ℤ}

variable (C) in
theorem right_zero_delbar (β : C.Form) : C.right 0 (C.delbar β) = 0 := by
  have z : C.right (0-1) β = 0 :=
    (C.rightTint.deg_part _ _).eq_zero_of_neg (by decide)
  rw [right_delbar, z, map_zero]

theorem Holo.zero_of_delbar (ha : C.Holo α x) (h : C.Agree x α (C.delbar β)) :
    C.Agree x α 0 :=
  ha.agree_right.symm.trans (by simpa only [right_zero_delbar] using h.right 0)

end Scene

namespace Stage.Good

variable {X : Type} [TopologicalSpace X]
variable {C : Scene X} {x : X} {α β : C.Form} {p : ℤ}

open Scene

/-- Dolbeault lemma in one column; the solution may be taken in the same column. -/
theorem dolbeault_left (ha : C.Good α x) (hl : C.Left p α)
    (hc : C.Agree x (C.delbar α) 0) :
    ∃ β, C.Good β x ∧ C.Left p β ∧ C.Agree x α (C.right 0 α + C.delbar β) := by
  obtain ⟨β, hβ, e⟩ := ha.dolbeault hc
  refine ⟨_, hβ.left p, C.leftTint.deg_part .., ?_⟩
  have e' := e.left p
  rw [map_add, left_right, (C.left_iff.mp hl), ← delbar_left] at e'
  exact e'

theorem agree_left_d (ha : C.Good α x)
    (hf : ∀ᶠ y in 𝓝 x, (C.J y).High p (α y)) :
    C.Agree x (C.left p (C.d α)) (C.delbar (C.left p α)) := by
  filter_upwards [ha.eventually, hf.eventually_nhds] with y ha hf
  exact ha.left_d_high hf

theorem closed_left (ha : C.Good α x)
    (hf : ∀ᶠ y in 𝓝 x, (C.J y).High p (α y)) (hd : C.Holo (C.d α) x) :
    C.Agree x (C.delbar (C.left p α)) 0 :=
  (ha.agree_left_d hf).symm.trans ((hd.left p).zero_of_delbar (ha.agree_left_d hf))

private theorem high_step (ha : C.Good α x)
    (hf : ∀ᶠ y in 𝓝 x, (C.J y).High p (α y)) (hd : C.Holo (C.d α) x) :
    ∃ β γ, C.Good β x ∧ C.High p β ∧ C.Holo γ x ∧
      ∀ᶠ y in 𝓝 x, (C.J y).High (p + 1) ((α - C.d β - γ) y) := by
  have hl : C.Left p (C.left p α) := C.leftTint.deg_part ..
  have hc := ha.closed_left hf hd
  obtain ⟨β, hβ, hp, e⟩ := (ha.left p).dolbeault_left hl hc
  let γ := C.right 0 (C.left p α)
  have hl' : C.Left p γ := by
    rw [left_iff]
    exact (C.left_right ..).trans (congrArg _ hl.eq)
  refine ⟨β, γ, hβ, hp.high, (ha.left p).holo_right_zero hc, ?_⟩
  have bv : ∀ᶠ y in 𝓝 x, (C.J y).High p (β y) :=
    Eventually.of_forall fun y => (hp.apply y).high
  have eq : C.Agree x (C.left p (C.d β)) (C.delbar β) := by
    simpa only [C.left_iff.mp hp] using hβ.agree_left_d bv
  filter_upwards [hf, hβ.eventually, bv.eventually_nhds, e, eq] with y hy hβ bv e eq
  apply ((hy.sub (hβ.d_high bv)).sub (hl'.apply y).high).succ
  change C.left p (α - C.d β - γ) y = 0
  rw [map_sub, map_sub, C.left_iff.mp hl', Pi.sub_apply, Pi.sub_apply,
    e, eq, Pi.add_apply, add_sub_cancel_right]
  exact sub_self _

/-- Local comparison of filtered holomorphic forms into filtered smooth forms:
the quotient is acyclic. -/
theorem high_compare (ha : C.Good α x)
    (hf : ∀ᶠ y in 𝓝 x, (C.J y).High p (α y)) (hd : C.Holo (C.d α) x) :
    ∃ β, C.Good β x ∧ C.High p β ∧ C.Holo (α - C.d β) x := by
  obtain ⟨n, hn⟩ := C.cdim_bound
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (n:ℤ) < p + k := ⟨((n:ℤ)+1-p).toNat, by omega⟩
  induction k generalizing p α with
  | zero =>
    refine ⟨0, C.good_zero, C.leftTint.high_zero _, ?_⟩
    rw [map_zero, sub_zero]
    refine C.holo_zero.congr (hf.mono fun y hy => Eq.symm ((C.J y).zero_of_high hy ?_))
    exact lt_of_le_of_lt (Int.ofNat_le.mpr (hn y)) (by omega)
  | succ k ih =>
    obtain ⟨β, γ, hβ, hp, hγ, hf'⟩ := ha.high_step hf hd
    have hd' : C.Holo (C.d (α - C.d β - γ)) x := by
      rw [map_sub, map_sub]
      exact (hd.sub (C.holo_zero.congr hβ.agree_d_d.symm)).sub hγ.d
    obtain ⟨δ, hδ, hp', h⟩ := ih ((ha.sub hβ.d).sub hγ.good) hf' hd' (by omega)
    refine ⟨_, hβ.add hδ, hp.add (hp'.mono (by omega)), ?_⟩
    rw [map_add, show α - (C.d β + C.d δ) = α - C.d β - γ - C.d δ + γ by abel]
    exact h.add hγ

end Stage.Good

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
