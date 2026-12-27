module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Reader.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Models

/-! # Singular cup calibration -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage

open Plate Sing BSDSpec.RegImage Reader

variable {X K : Type} [CommRing K] {S : Shape X}

open Shape in
private theorem diag_gen (F : Cubical.Plan X K) (p : S.Bi K)
    (h : ∀ i j (a : S.Cube i) (b : S.Cube j), p a.gen b.gen = F i j a b)
    (n : ℕ) (c : S.Cube n) :
    Serre.onCube c p = Cubical.diag F n c := by
  induction n generalizing X with
  | zero => rw [Serre.onCube_zero, h, Cubical.diag]
  | succ n ih =>
    rw [Serre.onCube, Cubical.diag]
    change Serre.onCube c.curry (Serre.step p) =
      Cubical.diag (Cubical.step F) n c.curry
    apply ih
    intro i j a b
    rw [Serre.step, biHom_apply, P_gen, P_gen, mapCh_gen, h]
    rw [a.deg_gen.odd, tw_neg_apply, map_tw, mapCh_gen, map_tw, tw_hom_apply, h]
    have s (n : ℕ) (x : K) : tw n x = (-1:ℤ)^n • x := by
      induction n with
      | zero => simp
      | succ _ ih => rw [Nat.cast_succ, tw_add_one, ih, pow_succ', mul_smul, neg_one_smul]
    rw [s]
    rfl

open Shape in
theorem rawCup_eval (a b : S.raw K) (φ ψ : ∀ n, (Reader.Box n → X) → K)
    (ha : ∀ i (c : S.Cube i), a c.gen = φ i c)
    (hb : ∀ i (c : S.Cube i), b c.gen = ψ i c)
    (n : ℕ) (c : S.Cube n) :
    S.rCupWith .mul a b c.gen =
      Cubical.diag (fun i j u v => φ i u * ψ j v) n c := by
  rw [rCupWith_apply, Δ_gen]
  apply diag_gen
  intro i j u v
  rw [Cup.pair_apply, ha, hb]
  rfl

open RdAux in
@[instance_reducible]
def readerCup (j : Qbar →+* ℂ) (K : Type) [CommRing K] :
    Cup (models.singular j K) where
  cnst X := (Sm.shape j (venue X)).rCnst K
  mul X a b := (Sm.shape j (venue X)).rCupWith .mul a b
  value X n a c hc := by
    refine (look_good _ _ ⟨c, (Sm.plots j (venue X) n c).mp hc⟩).trans ?_
    erw [Shape.rCnst_apply, Shape.aug_gen]
    split <;> simp
  calibration X n x y c hc :=
    (look_good _ _ ⟨c, (Sm.plots j (venue X) n c).mp hc⟩).trans
      (rawCup_eval x y _ _ (fun _ a => (look_good _ _ a).symm)
        (fun _ b => (look_good _ _ b).symm) n _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
