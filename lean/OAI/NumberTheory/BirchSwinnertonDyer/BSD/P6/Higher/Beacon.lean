module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Polar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Twin.Neon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Finale

/-!
# Same extension at the sample and for period variation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module Common Esis Ell Extension P4
open Nat (Primes)
open scoped _root_.Topology _root_.Matrix

/-- A common extension. Here `n = m-1`. -/
structure Beacon (E : EC ℚ) (n : ℕ) where
  pos : 0 < n
  T : OneTwin E.qp (n+1)
  source : T.seq.cls ∈ PathMark.backlot E (n+1)
  neon : T.Neon (kernel E (n+1))
  L : T.Link
  y : E.cofShape → ℤ
  vane : E.Vane ((-1)^n) y
  S : Finset Primes
  dues_ne : E.dues S (-(n : ℤ)) ≠ 0
  signed : E.Signed y n S (L.mark (E.coordinates n))
  bk : (L.mark (E.coordinates n)).BK

namespace Beacon

variable {E : EC ℚ} {n : ℕ} (b : Beacon E n)

abbrev ext := b.neon.extension
abbrev mark := b.L.mark (E.coordinates n)
abbrev column : ℂ ⊗[ℚ] V E := b.ext.column b.L.lift

theorem column_eq : b.column = b.L.col.arch := by
  apply b.ext.i_injective
  rw [column, b.ext.column_spec b.L.above, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add]
  apply b.ext.eq_center (kernel_f _ (by have := b.pos; omega))
  · show _ ∈ b.neon.S.H.F 0
    rw [b.neon.coupled.H]
    exact b.L.arch
  · simp [Extension.p]
    simp [Twin.Neon.extension, b.L.above]

theorem arch_eq : b.mark.arch = (E.coordinates n).send ℂ b.column := by
  rw [column_eq]; rfl

theorem lift_fixed :
    b.ext.M.X.rhoC qbarConj (emb ℂ b.L.lift) = emb ℂ b.L.lift := by
  change b.neon.S.rhoC _ _ = _
  erw [b.neon.coupled.real.rhoC, baseChange_emb, b.L.real]

/-- Split vector. It extends to a basis paired with the regulator column. -/
abbrev v : V E := (E.coordinates n).coord.symm (fun i => b.y i)

theorem send_axis (K : Type) [Field K] [CharZero K] :
    (E.coordinates n).send K (emb K b.v) = fun i => (b.y i : K) := by
  funext i; simp [v]

theorem axis_ne : b.v ≠ 0 := by
  exact (map_ne_zero_iff _ (E.coordinates n).coord.symm.injective).mpr (b.vane.cast_ne_zero ℚ)

theorem fixed_iff (x : ℂ ⊗[ℚ] V E) :
    (kernel E (n+1)).rhoC qbarConj x = x ↔
      E.brace (fun i => (b.y i : ℂ)) ((E.coordinates n).send ℂ x) = 0 := by
  have hc := b.neon.coupled.of_injective b.T.seq.left b.neon.incl b.ext.injective
  erw [hc.real.rhoC, ← ((E.coordinates n).send ℂ).injective.eq_iff,
    Cord.Coordinates.send_real _ hc.honest, b.vane.fixed_shift]

theorem axis_fixed :
    (kernel E (n+1)).rhoC qbarConj (emb ℂ b.v) = emb ℂ b.v := by
  erw [b.fixed_iff, b.send_axis, E.brace_self]

theorem backed : b.mark.Backed := b.signed.backed

variable (p : Polar E n)

theorem stamp_ne' : (stamp E n b.S : ℂ) ≠ 0 := by
  exact_mod_cast stamp_ne E n b.S b.dues_ne

section

variable {w : b.ext.M.V} (hw : b.ext.proj w = 1)
  (hs : b.ext.M.X.rhoC qbarConj (emb ℂ w) = emb ℂ w)
include hw hs

theorem fixed_column_diff :
    let x := b.ext.column w - b.column
    (kernel E (n+1)).rhoC qbarConj x = x := by
  dsimp only
  apply b.ext.i_injective
  erw [i_rhoC, map_sub, column, b.ext.column_spec hw, b.ext.column_spec b.L.above,
    sub_sub_sub_cancel_right, map_sub, hs, b.lift_fixed]
  rfl

/-- The precise value-column relation, for any plus Betti lift `w`.
We will use it twice. -/
theorem det :
    detD p.d (emb ℂ b.v) (b.ext.column w) = stamp E n b.S * E.L (n+1 : ℕ) := by
  have hc := (b.fixed_iff _).mp (b.fixed_column_diff hw hs)
  erw [p.det, lumen, b.send_axis, show b.ext.column w = _ from
    (sub_add_cancel (b.ext.column w) b.column).symm,
    map_add, EC.brace_add_right, hc, zero_add, ← b.arch_eq, b.signed.arch]
  exact stamp_formula E n b.S b.pos

theorem replace (i : Fin 2) (hi : p.d.repr (emb ℂ b.v) i ≠ 0) :
    b.ext.Coordinates (plateField 2) ![E.L (n+1 : ℕ), p.d.repr (b.ext.column w) i] := by
  let t (j : Fin 2) := p.d.repr (emb ℂ b.v) j / stamp E n b.S
  have ht (j : Fin 2) : t j ∈ plateField 2 :=
    div_mem ((over_emb _ _).repr p.d (fun j => over_d (p.hd j)) j) (by simp)
  have hn : t i ≠ 0 := div_ne_zero hi b.stamp_ne'
  refine (higher_column p.d p.hd (u := b.ext) w).replace (neg_mem (ht 1)) (ht 0) ?_ i ?_
  · apply mul_left_cancel₀ b.stamp_ne'
    rw [← b.det p hw hs, detD]
    unfold t
    field_simp [b.stamp_ne']
    ring
  · fin_cases i <;> simpa using hn

end

theorem det_ne : detD p.d (emb ℂ b.v) b.column ≠ 0 := by
  rw [column, b.det p b.L.above b.lift_fixed]
  exact mul_ne_zero b.stamp_ne' (L_ne E (by have := b.pos; omega))

theorem nonreal : star b.mark.arch ≠ b.mark.arch := by
  obtain ⟨p⟩ := polar_exists E n
  intro he
  rw [← b.backed.arch_real, b.vane.fixed_shift] at he
  apply b.det_ne p
  erw [p.det, lumen, b.send_axis, ← b.arch_eq, he, mul_zero]

theorem coordinates :
    ∃ t, b.ext.Coordinates (plateField 2) ![E.L (n+1 : ℕ), t] := by
  obtain ⟨d⟩ := polar_exists E n
  have hv : emb ℂ b.v ≠ 0 := (map_ne_zero_iff _ (emb_injective ℂ)).mpr b.axis_ne
  obtain ⟨i, hi⟩ : ∃ i, d.d.repr (emb ℂ b.v) i ≠ 0 := by
    by_contra! h
    exact hv (d.d.ext_elem fun i => by simp [h])
  exact ⟨_, b.replace d b.L.above b.lift_fixed i hi⟩

theorem not_coboundary (p : Primes) :
    ¬ Patch.Coin ((E.cof.shift n).actQ p) (b.mark.z p) 0 :=
  EC.z_nonsplit b.pos b.backed b.bk b.nonreal p

/-- The Beacon extension admits no dyadic Galois splitting. -/
theorem nonsplit : b.ext.Nonsplit := by
  apply nonsplit_iff.mpr
  intro x hx
  by_contra! hs
  let p : Primes := ⟨_, Nat.prime_two⟩
  have h : b.T.HasLift p 0 := by
    refine ⟨x, ?_, ?_⟩
    · apply (aug ℚ_[2]).injective
      rw [aug_emb]
      exact hx
    · intro g
      have h := hs g
      change b.neon.S.ρ g x = x at h
      rw [b.neon.coupled.ρ] at h
      exact (sub_eq_zero.mpr h).trans (map_zero _).symm
  apply b.not_coboundary p
  have bad := b.L.gal_lift (E.coordinates n) h
  simp only [Pi.zero_apply, map_zero] at bad
  exact bad

theorem neons (hn : 0 < n) (T : OneTwin E.qp (n+1))
    (hT : T.seq.cls ∈ PathMark.backlot E (n+1)) :
    Nonempty (T.Neon (kernel E (n+1))) := by
  obtain ⟨v, hv, _⟩ := (kernel_odd E (n+1)).plus
  exact Twin.neon (by omega) T hT ⟨v, 0, hv⟩

/-- Any such modular extension can be used. -/
def kindle (hn : 0 < n) (T : OneTwin E.qp (n+1))
    (hT : T.seq.cls ∈ PathMark.backlot E (n+1))
    (L : T.Link) {y : E.cofShape → ℤ} {S : Finset Primes}
    (hv : E.Vane ((-1)^n) y)
    (hd : E.dues S (-(n : ℤ)) ≠ 0)
    (hs : E.Signed y n S (L.mark (E.coordinates n)))
    (hk : (L.mark (E.coordinates n)).BK) :
    Beacon E n :=
  ⟨hn, T, hT, (neons hn T hT).some, L, y, hv, S, hd, hs, hk⟩

end Beacon

/-- A common extension exists, by the Eisenstein construction. -/
theorem beacon (E : EC ℚ) (n : ℕ) (hn : 0 < n) : Nonempty (Beacon E n) := by
  obtain ⟨T, hT, _, _, L, hv, hd, hs, hk⟩ := E.glistens n hn
  exact ⟨Beacon.kindle hn T hT L hv hd hs hk⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
