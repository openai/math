module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Detect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Limit

/-!
A pilot: a singular Frobenius at a returning tape.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Common Function
open Nat (Primes)
variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

open Brand IsLocalRing
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {S : Finset Primes} {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p}
    {P : Primes → Polynomial ℤ_[p]}
    {D : Screen (Λ p) (Γ × ι)} {i j : ι}

/-- Frobenius geometry at a returning tape.
`F` (resp. `T`) is a Frobenius with trivial dial (resp. the rotor),
both conjugated by `u`. -/
structure Pilot (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) (i j : ι) where
  w : Tape
  ret : Returning p w
  u : G
  raw : G
  frob : Frob w raw
  dial_zero : dial p w raw = 0
  stroke : Stroke (lead ρ τ (blur (MulAut.conj u raw))) i j

namespace Pilot

variable (c : Pilot ρ τ i j)
def F := MulAut.conj c.u c.raw
def T := MulAut.conj c.u (Patch.tau p c.w)
def f : G × ι := (c.F,j)
def t : G × ι := (c.T,i)

theorem mob : Mobile p {c.w} := Mobile.singleton c.ret


theorem exists_of {g : Γ} (hg : κ p g = 1) (s : Stroke (lead ρ τ g) i j) :
    ∃ b : Pilot ρ τ i j, blur b.F = g := by
  have cyc : cycG p (still g) = 1 := by rw [cycG_apply,blur_still]; exact hg
  obtain ⟨w,ret,-,u,hu⟩ := returning_frob cyc (fine_blur (still g)) ∅
  obtain ⟨v,hv,hd⟩ := ret.dial_full (-dial p w (Patch.frob w))
  have e : blur (MulAut.conj u (v*Patch.frob w)) = g := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_mul,hv.blur_eq_one ret.moving,
      one_mul,← map_mul,← map_mul,hu,blur_still]
  exact ⟨⟨w,ret,u,_, by rw [Frob,mul_inv_cancel_right]; exact hv,
    by rw [dial_mul,hd,neg_add_cancel], by rw [e]; exact s⟩, e⟩

theorem blur_frob :
    blur (MulAut.conj c.u (Patch.frob c.w)) = blur c.F := by
  have e := c.frob.inertia_left.blur_eq_one c.ret.moving
  rw [map_mul,map_inv,inv_mul_eq_one] at e
  simp [F,MulAut.conj_apply,e]

theorem stroke_sail : Stroke (sail ρ τ {c.w} c.F) i j := by
  have eq : sail ρ τ {c.w} c.F =
      MvPowerSeries.C.mapMatrix (lead ρ τ (blur c.F)) := by
    rw [sail_apply, coat_base τ (by
      simp [F,MulAut.conj_apply,dial_conj,c.dial_zero])]
    ext
    simp [lead_apply, wind_apply, board_alg]
  rw [eq]
  exact c.stroke.map _

abbrev X := key p {c.w} c.w

theorem tame_raw :
    sail ρ τ {c.w} (tau p c.w) = (1 + c.X) • 1 :=
  c.mob.sail_tau _ τ (Finset.mem_singleton_self _)

theorem tame : sail ρ τ {c.w} c.T = (1 + c.X) • 1 :=
  scalar_conj c.tame_raw _

variable {z : Γ → ι → Λ p} (e : Euler S ρ τ z)

theorem singular_derivative (ready : Ready S ρ) (mem : p ∈ S) :
    ∃ b, e.seed {c.w} c.T i = c.X * b ∧ trimTo p {c.w} b = -z (blur c.F) j := by
  obtain ⟨b,hb,hd⟩ := e.derivative ready mem c.ret c.u i
  rw [c.blur_frob] at hd
  refine ⟨b,hb,?_⟩
  rw [hd]
  exact congrArg Neg.neg (c.stroke.act_adj _)

theorem trim_seed (ready : Ready S ρ) (g : G) (k : ι) :
    trimTo p {c.w} (e.seed {c.w} g k) = 0 := by
  rw [← trimTo_dropTo p (Finset.empty_subset {c.w}), e.dropTo_seed c.mob ready.continuous,
    Finset.sdiff_empty, Finset.prod_singleton, map_mul, c.ret.cost_eq, RingHom.map_det,
    map_sub, map_one]
  apply mul_eq_zero_of_left
  change (1 - pushM (trimTo p ∅) (sail ρ τ ∅) _).det = 0
  rw [trimTo_sail, ← det_conj _ c.u, blurM_apply, c.blur_frob]
  exact c.stroke.det

end Pilot

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
