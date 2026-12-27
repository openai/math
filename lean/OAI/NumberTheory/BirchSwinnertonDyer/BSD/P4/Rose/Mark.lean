module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marking
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.Sum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High

/-!
# The full mark on the circle

Use the zero point, with path the generating positive loop. Thus
the exact sequence is split; at finite places use the lifts from the
splitting. We verify horizontal-lift inputs including residual
control and a local packet, also at 2.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Hodge CategoryTheory Filter _root_.Matrix Matrix

lemma low : Y.Low := Coeff.isLow_tate.gauss

lemma height : Y.height = 1 := low.height

variable (p ℓ : Nat.Primes)

lemma cyc_localFrob_val (h : ℓ ≠ p) :
    (cyc ℚ_[p] ℓ (localFrob ℚ_[p])).val = p.val := by
  have hx := cyc_arithFrob (ratPlace p) h.symm
  rw [FPlace.arithFrob, cyc_loc] at hx
  exact hx

namespace Path

section Packet

lemma cyc_inert (h : ℓ ≠ p) {g : Gp p} (hg : g ∈ localInertia ℚ_[p]) :
    cyc ℚ_[p] ℓ g = 1 :=
  cyc_localInertia (norm_prime_one (ratPlace p) h.symm) hg

lemma cyc_deg (h : ℓ ≠ p) (w : Gp p) (d : ℕ)
    (hw : localDegreeMap ℚ_[p] w = ZHat.gen ^ d) :
    (cyc ℚ_[p] ℓ w).val = (p.val : ℤ_[ℓ]) ^ d := by
  have hw' := cyc_inert p ℓ h (g := w * (localFrob ℚ_[p] ^ d)⁻¹)
    (localDegreeMap_eq_one_iff.mp (by rw [map_mul, map_inv, map_pow, localDegreeMap_frob, hw,
      mul_inv_cancel]))
  rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at hw'
  rw [hw', Units.val_pow_eq_pow_val, cyc_localFrob_val p ℓ h]

abbrev Away := Y.obj.atPrime p ℓ

lemma rho (g : Gp p) (hg : ε p g = 1) :
    (Away p ℓ).V.ρ g = algebraMap ℤ_[ℓ] ℚ_[ℓ] (cyc ℚ_[p] ℓ g).val • 1 := by
  refine LinearMap.ext fun v => ?_
  rw [MatRep.toCRep_ρ_apply, MatRep.rational_act, Y_atPrime_act, hg, Int.cast_one, one_mul,
    Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

open Polynomial in
lemma packet (h : ℓ ≠ p) : Fax.PacketAt Y.obj p ℓ := by
  refine ⟨(ε p).ker, (isOpen_discrete ({1} : Set ℤ)).preimage (ε_locallyConstant p).continuous,
    fun w hw d hd hw' => Or.inl ⟨fun g hg hi => ?_, ?_⟩⟩
  · rw [rho p ℓ _ hg, cyc_inert p ℓ h hi, Units.val_one, map_one, one_smul]
  · obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d by omega)
    rw [zpow_natCast] at hw'
    refine ⟨C ((p.val : ℚ)^d) * X - 1, ?_, ?_⟩
    · rw [eval_sub,eval_mul,eval_C,eval_X,mul_one,eval_one]
      exact (sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast p.prop.one_lt) (by omega))).ne'
    · have hpos : (Away p ℓ).V.ρ w = (p.val : ℚ_[ℓ]) ^ d • 1 := by
        rw [rho p ℓ _ hw, cyc_deg p ℓ h _ d hw', map_pow, map_natCast]
      rw [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, Polynomial.map_one, map_sub,
        map_mul, map_one, aeval_C, aeval_X, map_pow, map_natCast, Algebra.algebraMap_eq_smul_one,
        ← hpos, ← map_mul, mul_inv_cancel, map_one, sub_self]

end Packet

abbrev E := Y.sum .unit

def ι : Y ⟶ E := ⟨Coeff.inl ..⟩

def π : E ⟶ Primary.unit := ⟨Coeff.snd ..⟩

lemma E_conj : E.obj.conj = 1 := by
  change (Y.obj.sum Coeff.unit).conj = _
  rw [Coeff.sum_conj, Y_conj]
  exact fromBlocks_one

/-- Nonstandard splitting on Betti: the positive loop. -/
def path : Splitting (fromRows (1 : Matrix Unit Unit ℤ) (0 : Matrix Unit Unit ℤ))
    (fromCols 0 (1 : Matrix Unit Unit ℤ)) where
  r := fromCols 1 (-1)
  s := fromRows 1 1
  zero := by simp [fromCols_mul_fromRows]
  ri := by simp [fromCols_mul_fromRows]
  ps := by simp [fromCols_mul_fromRows]
  id := by
    rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
    simp [fromBlocks_one]

def splitting : Splitting ι.hom.matrix π.hom.matrix := path

lemma designated : Coeff.Designated ι.hom π.hom :=
  ⟨⟨splitting⟩, Or.inr Y_weights,
    Or.inl ⟨low, low.isLow.sum (Coeff.isLow_triv _), Coeff.isLow_triv _⟩⟩

lemma π_mulVec {R : Type} [Ring R] (x : Unit ⊕ Unit → R) :
    π.hom.matrix.castInt R *ᵥ x = x ∘ Sum.inr := by
  change (fromCols (0 : Matrix Unit Unit ℤ) 1).castInt R *ᵥ x = _
  rw [castInt_fromCols, castInt_zero, castInt_one, fromCols_mulVec, zero_mulVec, one_mulVec, zero_add]

lemma act_mulVec {R : Type} [CommRing R] (φ : ℤ_[ℓ] →+* R)
    (g : Gp p) (x : Unit ⊕ Unit → R) :
    ((E.obj.atPrime p ℓ).act g).map φ *ᵥ x =
      Sum.elim (φ ((ε p g : ℤ_[ℓ]) * (cyc ℚ_[p] ℓ g).val) • (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
  change (fromBlocks ((Y.obj.atPrime p ℓ).act g) 0 0 1).map φ *ᵥ x = _
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Y_atPrime_act, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
    fromBlocks_mulVec]
  simp [smul_mulVec]

lemma residual (h : p.val ^ 2 < ℓ.val)
    (x : Unit ⊕ Unit → ZMod (ℓ.val ^ 1))
    (hπ : π.hom.matrix.castInt _ *ᵥ x = 0)
    (hx : ∀ g, ((E.obj.atPrime p ℓ).act g).map (PadicInt.toZModPow 1) *ᵥ x = x) :
    x = 0 := by
  have : Fact (ℓ.val ^ 1).Prime := ⟨by rw [pow_one]; exact ℓ.prop⟩
  have hp : 1 < p.val ^ 2 := one_lt_pow₀ p.prop.one_lt (by decide)
  have hne : ℓ ≠ p := by
    rintro rfl
    nlinarith
  rw [π_mulVec] at hπ
  funext j
  rcases j with j|j
  · specialize hx ((localFrob ℚ_[p]) ^ 2)
    rw [act_mulVec, map_pow, ε_sq, Int.cast_one, one_mul, map_pow, Units.val_pow_eq_pow_val,
      cyc_localFrob_val p ℓ hne, ← Nat.cast_pow, map_natCast] at hx
    by_contra hz
    have e : ((p.val ^ 2 : ℕ) : ZMod (ℓ.val ^ 1)) = 1 :=
      mul_right_cancel₀ hz ((congrFun hx (.inl j)).trans (one_mul _).symm)
    apply hp.ne'
    rw [← ZMod.val_natCast_of_lt (show p.val ^ 2 < ℓ.val ^ 1 by rwa [pow_one]), e,
      ZMod.val_one]
  · exact congrFun hπ j

/-- The split finite-place lift. -/
def v : E.obj.ι → ℚ_[ℓ] := Sum.elim (fun _ => 0) (fun _ => 1)

lemma fixed (g : Gp p) : (E.obj.atPrime p ℓ).V.ρ g (v ℓ) = v ℓ := by
  rw [MatRep.toCRep_ρ_apply, MatRep.rational_act, act_mulVec,
    show v ℓ ∘ Sum.inl = 0 by rfl, smul_zero]
  rfl

lemma proj : π.hom.matrix.castInt ℚ_[ℓ] *ᵥ v ℓ = Pi.single () 1 := by
  rw [π_mulVec]
  funext ⟨⟩
  rw [Pi.single_eq_same]
  rfl

def input : Fax.Input π p := .atomic {
  v := v
  fixed ℓ _ := fixed p ℓ
  integ := Eventually.of_forall fun _ i => by
    rcases i with i|i
    · exact ⟨0, PadicInt.coe_zero⟩
    · exact ⟨1, PadicInt.coe_one⟩
  period := (E.obj.localRep p).pureCris (v p) (fixed p p)
  phi := MatRep.phi_pureCris ..
} {
  proj ℓ _ := by dsimp only; rw [proj, Pi.single_eq_same]
  period_proj := by
    dsimp only
    rw [Cris.map, D.val_map, MatRep.val_pureCris, Periods.map_pure, Coeff.Hom.localV_apply, proj]
    rfl
} (by
    obtain ⟨n, hn, h⟩ := Nat.exists_infinite_primes (p.val ^ 2 + 1)
    refine ⟨⟨n,h⟩, fun e => ?_, residual p ⟨n,h⟩ hn⟩
    have : n = p.val := congrArg Subtype.val e
    nlinarith
) (.high ⟨Y, ι, designated, (eventually_cofinite_ne p).mono (packet p)⟩)

end Path

/-- The positive loop mark. -/
@[instance_reducible] def mark : Marking Y where
  E := Path.E
  ι := Path.ι
  π := Path.π
  splitting := Path.splitting
  invariant := by rw [Path.E_conj, Matrix.one_mul]
  designated := Path.designated
  input := Path.input

abbrev ms (_ : Unit) := mark

lemma entry_mark {S : Set Nat.Primes} (hs : two ∈ S) : Entry S mark.E :=
  (entry hs).sum (Entry.unit S)

def pr : mark.E ⟶ Y := ⟨Coeff.fst ..⟩

def sec : Primary.unit ⟶ mark.E := ⟨Coeff.inr ..⟩

lemma ι_pr : mark.ι ≫ pr = 𝟙 _ :=
  InducedCategory.hom_ext (Coeff.inl_fst ..)

lemma sec_π : sec ≫ mark.π = 𝟙 _ :=
  InducedCategory.hom_ext (Coeff.inr_snd ..)

lemma sec_pr : sec ≫ pr = 0 :=
  InducedCategory.hom_ext (Coeff.inr_fst ..)

lemma pr_ι_add_π_sec : pr ≫ mark.ι + mark.π ≫ sec = 𝟙 _ :=
  InducedCategory.hom_ext (Coeff.fst_inl_add_snd_inr ..)

lemma lift_apply (i) : mark.lift i = 1 := by
  rcases i with ⟨⟩ | ⟨⟩ <;> rfl

lemma pr_lift : pr.hom.matrix *ᵥ mark.lift = fun _ => 1 := by
  change (fromCols (1 : Matrix Unit Unit ℤ) 0) *ᵥ _ = _
  rw [fromCols_mulVec, one_mulVec, zero_mulVec, add_zero]
  exact funext fun _ => lift_apply _

lemma lift_cast (R : Type*) [Ring R] :
    (fun i => (mark.lift i : R)) =
      mark.ι.hom.matrix.castInt R *ᵥ (fun _ => 1) + sec.hom.matrix.castInt R *ᵥ (fun _ => 1) := by
  change _ = (fromRows (1 : Matrix Unit Unit ℤ) (0 : Matrix Unit Unit ℤ)).castInt R *ᵥ _ +
    (fromRows (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)).castInt R *ᵥ _
  simp only [castInt_fromRows, castInt_one, castInt_zero, fromRows_mulVec, one_mulVec, zero_mulVec]
  funext j
  rcases j with j|j <;> simp [lift_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
