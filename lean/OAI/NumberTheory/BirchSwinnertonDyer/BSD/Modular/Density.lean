module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Density.Density

/-!
# Frobenius density inputs

The chosen arithmetic Frobenius elements have dense union of conjugacy
classes even ignoring any finite set of primes. In particular, traces
on them determine continuous characters. And the residual datum guarantees
a non-Eisenstein test on arbitrarily large split primes.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common Filter Topology

/-- Approximate a given element in G_ℚ by conjugates of Frobenius at
arbitrarily large primes, controlling also their congruence class. -/
theorem frequent_frob_mod (n : ℕ) [NeZero n] {g : Gℚ} {P : Gℚ → Prop}
    (h : ∀ᶠ x in 𝓝 g, P x) :
    ∃ᶠ q in cofinite, (q.val : ZMod n) = cycMod ℚ n g ∧ ∃ u, P (u * Frob q * u⁻¹) := by
  exact P1.Density.frequent_mod n h

theorem frequent_frob {g : Gℚ} {P : Gℚ → Prop} (h : ∀ᶠ x in 𝓝 g, P x) :
    ∃ᶠ q in cofinite, ∃ u, P (u * Frob q * u⁻¹) :=
  (frequent_frob_mod 1 h).mono fun _ => And.right

theorem of_frob {P : Gℚ → Prop} (hcl : IsClosed {g | P g})
    (h : ∀ᶠ q in cofinite, ∀ u, P (u * Frob q * u⁻¹)) (g : Gℚ) : P g := by
  by_contra hn
  have h' : ∀ᶠ x in 𝓝 g, ¬P x := hcl.isOpen_compl.mem_nhds hn
  obtain ⟨q,⟨u,hu⟩,hq⟩ := ((frequent_frob h').and_eventually h).exists
  exact hu (hq u)

namespace GRep

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {R : Type*} [CommRing R] [TopologicalSpace R]

theorem tr_conj (ρ : GRep G R) (u g : G) :
    ρ.tr (u * g * u⁻¹) = ρ.tr g := by rw [tr_mul_comm, inv_mul_cancel_left]

theorem tr_eq_of_frob [ContinuousAdd R] [T2Space R] {ρ σ : GRep Gℚ R}
    (h : ∀ᶠ q in cofinite, ρ.tr (Frob q) = σ.tr (Frob q)) (g : Gℚ) :
    ρ.tr g = σ.tr g :=
  of_frob (isClosed_eq ρ.continuous_tr σ.continuous_tr)
    (h.mono fun q hq u => by simp only [tr_conj, hq]) g

end GRep

namespace Start

variable {p : Nat.Primes}

theorem exists_comm (X : Start p) :
    ∃ x y, X.r.tr (x * y * (y * x)⁻¹) ≠ 2 := by
  obtain ⟨x,y,hx,hy,he⟩ := X.big
  let g := x * y * (y * x)⁻¹
  have hg : X.r g * (X.r y * X.r x) = X.r x * X.r y := by
    simp only [← map_mul, g, inv_mul_cancel_right]
  have hd : (X.r g).det = 1 := by
    simpa only [Matrix.det_mul, hx, hy, mul_one] using congrArg Matrix.det hg
  refine ⟨x, y, fun (h : (X.r g).trace = 2) => he ?_⟩
  have hd' : (X.r g - 1).det = (X.r g).det - (X.r g).trace + 1 := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]
    ring
  rw [← hg, ← sub_one_mul, Matrix.det_mul, hd', hd, h, show (1 : ZMod p)-2+1=0 by ring,
    zero_mul]

/-- Non-Eisenstein test on split primes. -/
theorem nonEis (X : Start p) {n : ℕ} (hn : 0 < n) :
    ∃ᶠ q : Nat.Primes in cofinite, q.val ≡ 1 [MOD n] ∧
      (q.val : ZMod p) = 1 ∧ (X.eigen q : ZMod p) ≠ 2 := by
  obtain ⟨x,y,hxy⟩ := X.exists_comm
  let g := x * y * (y * x)⁻¹
  have hg : ∀ᶠ z in 𝓝 g, X.r.tr z ≠ 2 :=
    X.r.continuous_tr.continuousAt (isOpen_ne_fun (f := id) continuous_id continuous_const
      |>.mem_nhds hxy)
  let m := n * p
  let : NeZero m := ⟨(Nat.mul_pos hn p.prop.pos).ne'⟩
  have hc : cycMod ℚ m g = 1 := by
    unfold g
    rw [map_mul, map_inv, map_mul, map_mul,
      mul_comm (cycMod ℚ m x), mul_inv_cancel]
  apply (frequent_frob_mod m hg).mono
  rintro q ⟨hq,u,hu⟩
  have hm : q.val ≡ 1 [MOD m] := by
    simpa only [← ZMod.natCast_eq_natCast_iff, Nat.cast_one] using
      (show (q.val : ZMod m) = 1 from hq.trans (congrArg Units.val hc))
  refine ⟨hm.of_dvd (dvd_mul_right ..), ?_, ?_⟩
  · rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hm.of_dvd (dvd_mul_left ..)
  · rwa [X.cast_eigen, ← X.r.tr_conj u]

end Start

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
