module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Ticket

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Playhouse
variable (z : Playhouse)

lemma nv : 1 ≺ₐ[Ceiling.v] (z.n : ℝˢ) := by trop [z.facts.2.1]
lemma np : 0 < (z.n : ℝˢ) := by trop [z.facts.2.1]

lemma coeff_eq : z.coeff = z.K0 / 100000000 := by pstd; rfl
lemma coefficient : z.coeff ≼ 1 := by trop [z.coeff_eq,z.facts.2.2.2]

variable (s : Slot)

lemma order_pos : 0 < s.m z.n := by
  have m : (0 : ℝˢ) < s.m z.n := by trop only [s.m_bounds z.n,z.np]
  standardize with m; exact_mod_cast m

@[internal] def dep := (s.m z.n : ℝˢ) / z.n

lemma dep_eq : dep z s =ₐ[Ceiling.v] s.t := by
  have m := s.m_bounds z.n
  have a : s.t ≤ dep z s := (le_div_iff₀' z.np).mpr m.1
  have b := (div_le_div_of_nonneg_right m.2.le z.np.le)
  rw [add_div,mul_div_cancel_left₀ _ z.np.ne'] at b
  change dep z s ≤ _ at b
  trop only [a,b,z.nv]

variable [z.OffBook]

lemma wax : 1 ≤ z.fader ∧ Ceiling.Tiny (z.fader^6 / z.n) := by
  trop only [z.fader_eq,z.facts.2.1]

lemma glitter_decay : Ceiling.Tiny (z.k.dg * hexp (-z.fader)) := by
  have dg := z.k.dg_ge
  have ld : hlog z.k.dg ≤ z.fader / 2 := by trop [z.size.log_dg,z.fader_eq]
  have hp : 1 ≤ z.fader := z.wax.1
  have : 0 ≤ z.k.dg * hexp (-z.fader) ∧ z.k.dg * hexp (-z.fader) ≤ (z.fader/2)⁻¹ := by
    constructor <;> lcash only [dg,ld,hp]
  trop only [this,z.fader_eq]

@[internal] def tax (D : ℝˢ) :=
  (s.m z.n : ℝˢ) * s.ell + D * s.m z.n * hexp (-z.fader)

lemma tax_value (hs : s.Mod Ceiling) {D} (hD : |D| ≤ z.k.dg) :
    tax z s D / z.n =ₐ[Ceiling.v] s.mu := by
  rw [show tax z s D / z.n =
    dep z s * s.ell + dep z s * (D * hexp (-z.fader)) by unfold tax dep; ring]
  trop [glitter_decay z,dep_eq z s,
    (dep_eq z s).mul_right (z := s.ell) (by trop)]

@[internal] def amp := s.a⁻¹ - s.b⁻¹
@[internal] def trouble := hlog (2 / s.ell)

lemma amp_mod (hs : s.Mod Ceiling) :
    Ceiling.Mod (amp s) ∧ Ceiling.Mod (amp s / s.ell) ∧ Ceiling.Mod (amp s * trouble s) := by
  have nu := s.nu_bounds
  have cost := s.self_bounds
  rw [Slot.self] at cost
  rw [Slot.nu] at nu cost
  unfold amp trouble
  trop

@[internal] def due (w d : ℝˢ) :=
  (s.m z.n : ℝˢ) * amp s *
    (w + s.m z.n * (d + z.coeff * trouble s) + z.coeff * (z.fader)^6 / s.ell)

lemma due_value (hs : s.Mod Ceiling) {d} (md : Ceiling.Mod d)
    {w y} (my : Ceiling.Mod y) (h : w / z.n =ₐ[Ceiling.v] y) :
    due z s w d / (z.n : ℝˢ)^2 =ₐ[Ceiling.v]
      y*s.nu + z.coeff*s.self + s.t*s.nu*d := by
  let k := amp s*d + amp s*trouble s*z.coeff
  have m := amp_mod s hs
  have mt : Ceiling.Mod s.t := by trop
  have l := dep_eq z s
  have ml : Ceiling.Mod (dep z s) := by trop only [mt,l]
  have mk : Ceiling.Mod k := by unfold k; trop only [md,m,z.coefficient]
  have small : (amp s / s.ell)*z.coeff*((z.fader)^6/z.n) =ₐ[Ceiling.v] 0 := by trop only [m,z.coefficient,z.wax]
  rw [show due z s w d / (z.n : ℝˢ)^2 = dep z s * ((w/z.n)*amp s + dep z s*k +
        (amp s / s.ell)*z.coeff*((z.fader)^6/z.n)) by unfold k due dep; ring,
    show y*s.nu + z.coeff*s.self + s.t*s.nu*d =
      s.t * (y*amp s + s.t*k + 0) by unfold k trouble amp Slot.self Slot.nu; ring]
  exact l.mul (((h.mul_right m.1).add (l.mul_right mk)).add small) ml (by trop only [my,h,m,mk,ml,small])

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
