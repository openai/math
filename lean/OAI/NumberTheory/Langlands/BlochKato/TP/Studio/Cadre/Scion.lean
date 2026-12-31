module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ibex
import OAI.NumberTheory.Langlands.BlochKato.TP.Tuned

/-!
# Comparison on powers

For a Scion mod n, beta remains an isomorphism mod n ^ k.
Pass to Full to compare multiples; use vertical exactness.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre

open Function

section

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

private structure GoodMod (n : ℕ) (f : A →+ B) : Prop where
  inj (x y) : n • y = f x → ∃ z, n • z = x
  surj (y) : ∃ x z, n • z = y - f x

variable {n : ℕ} {f : A →+ B}

private theorem GoodMod.pow (h : GoodMod n f) (free : Injective fun y : B => n • y)
    (k : ℕ) : GoodMod (n ^ k) f := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨fun x _ _ => ⟨x, one_smul _ _⟩, fun y => ⟨0, _, one_smul _ _⟩⟩
  | succ k ih =>
    rw [pow_succ']
    constructor
    · intro x y eq
      rw [mul_smul] at eq
      obtain ⟨z, rfl⟩ := h.inj _ _ eq
      rw [map_nsmul] at eq
      obtain ⟨w, rfl⟩ := ih.inj _ _ (free eq)
      exact ⟨w, mul_smul ..⟩
    · intro y
      obtain ⟨x, z, e⟩ := h.surj y
      obtain ⟨x', w, g⟩ := ih.surj z
      refine ⟨x + n • x', w, ?_⟩
      rw [mul_smul, g, smul_sub, e, _root_.map_add, map_nsmul, sub_add_eq_sub_sub]

private theorem lift_iff {A' B' : Type} [AddCommGroup A'] [AddCommGroup B']
    {a : A →+ A'} {b : B →+ B'} {g : A' →+ B'}
    (s : StrumRes n a) (t : StrumRes n b)
    (comm : ∀ x, b (f x) = g (a x)) :
    GoodMod n f ↔ Bijective g := by
  constructor
  · intro h
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      obtain ⟨x, rfl⟩ := s.surj x
      rw [← comm, t.ker, s.ker]
      exact fun ⟨y, e⟩ => h.inj x y e
    · intro y
      obtain ⟨y, rfl⟩ := t.surj y
      obtain ⟨x, z, e⟩ := h.surj y
      refine ⟨a x, Eq.symm ?_⟩
      rw [← comm, ← sub_eq_zero, ← map_sub, t.ker]
      exact ⟨z, e⟩
  · intro h
    constructor
    · intro x y e
      apply (s.ker x).mp
      apply h.1
      rw [map_zero, ← comm, t.ker]
      exact ⟨y, e⟩
    · intro y
      obtain ⟨x, e⟩ := h.2 (b y)
      obtain ⟨x, rfl⟩ := s.surj x
      refine ⟨x, (t.ker _).mp ?_⟩
      rw [map_sub, comm, e, sub_self]

end

namespace Scion

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K} {z n C : ℕ} [NeZero n]
  {p : D.Pigment} {sm : ∀ d, (D.piano d).Banks}
  (s : D.Scion z n C p sm)
  {d : ℕ →₀ Pole K}

public def betaFull (hd : d z = 0) :
    (D.piano d).Full × (D.piano d).Full →ₗ[D.E.R] (D.tower d).Full :=
  let f (m) [NeZero m] := (s.beta d m).comp
    (((D.piano d).proj m).prodMap ((D.piano d).proj m))
  let T := D.tower d
  { toFun x := T.assemble (fun m _ => f m x) (fun h => by
      change T.red h (s.beta _ _ ((D.piano d).proj _ x.1, (D.piano d).proj _ x.2)) = _
      rw [s.red hd h, BellTower.red_proj, BellTower.red_proj]
      rfl)
    map_add' x y := T.ext fun m _ => by
      rw [_root_.map_add, T.proj_assemble, T.proj_assemble, T.proj_assemble, _root_.map_add]
    map_smul' a x := T.ext fun m _ => by
      rw [map_smul, T.proj_assemble, T.proj_assemble, map_smul]; rfl }

public theorem proj_betaFull (hd : d z = 0) (m : ℕ) [NeZero m] (x) :
    (D.tower d).proj m (s.betaFull hd x) =
      s.beta d m ((D.piano d).proj m x.1, (D.piano d).proj m x.2) := BellTower.proj_assemble ..

public theorem basis_powers (v : D.Vertical) (hd : d z = 0) (k : ℕ) :
    Bijective (s.beta d (n ^ k)) := by
  have A := v.tuned_piano d
  have B := v.tuned_tower d
  have iff (m : ℕ) [NeZero m] :
      GoodMod m (s.betaFull hd).toAddMonoidHom ↔ Bijective (s.beta d m) :=
    lift_iff
      (a := (((D.piano d).proj m).prodMap ((D.piano d).proj m)).toAddMonoidHom)
      (b := ((D.tower d).proj m).toAddMonoidHom)
      (g := (s.beta d m).toAddMonoidHom)
      (A.res m).pair (B.res m)
      (s.proj_betaFull hd m)
  exact (iff _).mp <| ((iff _).mpr (s.basis hd)).pow (B.free n) k

end Scion
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
