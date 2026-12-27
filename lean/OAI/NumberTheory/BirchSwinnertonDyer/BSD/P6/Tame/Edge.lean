module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Jack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField

/-!
# Tame edges

We prove the local condition for integral Galois cocycles associated
to function-field symbols. The precise properties we use: a tame
test at valuations, and the point-pairing formula for the specialization
of symbols. Bounded denominators and finite field extensions of bounded
degree allowed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame

open Common _root_.Matrix Matrix
open scoped Bay LocalNorm
variable (E : EC ℚ) (p q : Nat.Primes)

section

variable {F : Type} [Field F]

abbrev Letters (F : Type) [Field F] := List (Fˣ × Fˣ)

abbrev Eye (F : Type) [Field F] := Fˣ →* Multiplicative ℝ

def Sees (V : ValuationSubring F) (a : Eye F) : Prop :=
  ∀ x : Fˣ, (x : F) ∈ V → (x : F)⁻¹ ∈ V → a x = 1

def det (a b : Eye F) (x : Fˣ × Fˣ) : ℝ :=
  (a x.1).toAdd * (b x.2).toAdd - (b x.1).toAdd * (a x.2).toAdd

/-- The tame test: for valuations over q or trivial on ℚ,
the wedge vanishes. -/
def Dry (σ : Letters F) : Prop :=
  ∀ V : ValuationSubring F, (∀ r : Nat.Primes, r ≠ q → (r.val : F)⁻¹ ∈ V) →
  ∀ a b, Sees V a → Sees V b → (σ.map (det a b)).sum = 0

variable {q}

/-- Generic specialization at an embedding, then invariant. -/
def ringOut (σ : Letters F) (L : Bay q) (N : ℕ) [NeZero N] (i : F →+* Ω q) : QModZ :=

  (σ.map fun x => L.hail N (i x.1) (i x.2)).sum

end

scoped instance integral : AlgebraicGeometry.IsIntegral E.space.scheme.left :=
  AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton E.scheme.hom

abbrev FF := E.space.ff

def visit (i : FF E →+* Ω q) : E.pts (Ω q) :=
  E.map i (Subsingleton.elim ..) E.space.eta

def PointLaw (σ : Letters (FF E)) (y : Seas E p q) : Prop :=
  ∃ b : ℕ, 0 < b ∧
    ∀ (n : ℕ) (L : Bay q) [L.Small], L.μ (p.val ^ n) →
    ∀ (i j : FF E →+* Ω q), (∀ x, i x ∈ L) → (∀ x, j x ∈ L) →
    ∃ (M : Bay q) (h : L ≤ M), M.Small ∧ Bay.deg h ≤ b ∧ ∃ k,
      Jack E p n M (visit E q i - visit E q j) k ∧
      b • (ringOut σ M (p.val ^ n) i - ringOut σ M (p.val ^ n) j) = b • tide E p y n M k

/-- Cocycles with the tame test and point-pairing formula. -/
structure Edge (σ : Letters (FF E)) (y : Seas E p q) : Prop extends Flood E p q y where
  dry : Dry q σ
  point : PointLaw E p q σ y

variable {E p q} {L M : Bay q}

lemma visit_mem (i : FF E →+* Ω q) (h : ∀ g, sail E q (L.act g) (visit E q i) = visit E q i) :
    ∀ x, i x ∈ L := by
  intro x
  refine (L.mem_iff _).mpr fun g => ?_
  let j := (L.act g).toRingHom.comp i
  have e : visit E q j = visit E q i :=
    (E.map_map_eq (show (L.act g).toRingHom.comp i = j from rfl) _).symm.trans (h g)
  exact DFunLike.congr_fun (E.space.eta_inj e) x

lemma Torch.mem (T : Torch E p q) {u : Ω q} (hu : u ≠ 0) (ul : u ∈ L)
    {i : FF E →+* Ω q} (e : visit E q i = T.t u) : ∀ x, i x ∈ L :=
  visit_mem i fun _ => by rw [e,T.gal _ hu,L.act_fix _ ul]

lemma spec_has {F : Type} [Field F] (i : F →+* Ω q) (hi : ∀ x, i x ∈ L) (x : Fˣ) :
    L.Has (i x) := ⟨hi x,(map_ne_zero _).mpr x.ne_zero⟩

lemma ringOut_res {F : Type} [Field F] (σ : Letters F) {N : ℕ} [NeZero N]
    [L.Small] [M.Small] (h : L ≤ M) (w : L.μ N) (i : F →+* Ω q) (hi : ∀ x, i x ∈ L) :
    ringOut σ M N i = Bay.deg h • ringOut σ L N i := by
  unfold ringOut
  induction σ with
  | nil => simp
  | cons a σ ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [smul_add,w.res h (spec_has i hi _) (spec_has i hi _)]

lemma PointLaw.torch {σ : Letters (FF E)} {y : Seas E p q}
    (h : PointLaw E p q σ y) (hy : Flood E p q y)
    (T : Torch E p q) :
    ∃ d : ℕ, 0 < d ∧ ∀ (n : ℕ) (a : ℚ_[q]), Spark y T.x n a →
      ∀ (L : Bay q) [L.Small], L.μ (p.val ^ n) →
      ∀ (u v : Ω q), u ≠ 0 → u ∈ L → v ≠ 0 → v ∈ L →
      ∀ i j, visit E q i = T.t u → visit E q j = T.t v →
        d • (ringOut σ L (p.val ^ n) i - ringOut σ L (p.val ^ n) j) =
          d • L.hail (p.val ^ n) (algebraMap _ _ a) (u/v) := by
  obtain ⟨b,pos,hb⟩ := h
  refine ⟨b * b.factorial, Nat.mul_pos pos (Nat.factorial_pos _),
    fun n a ha L _ w u v hu ul hv vl i j hi hj => ?_⟩
  have iL := T.mem hu ul hi
  have jL := T.mem hv vl hj
  obtain ⟨M,e,sm,deg,k,jk,eq⟩ := hb n L w i j iL jL
  have ax : L.Has (algebraMap _ _ a) := ⟨L.algebraMap_mem _,(map_ne_zero _).mpr ha.1⟩
  have dx : L.Has (u/v) := ⟨L.div_mem ul vl,div_ne_zero hu hv⟩
  rw [hi,hj,← T.div hu hv] at jk

  rw [T.hale (w.mono e) hy ha dx.nz (e dx.mem) jk,
    w.res e ax dx, ringOut_res σ e w _ iL, ringOut_res σ e w _ jL, ← smul_sub] at eq
  obtain ⟨f,hf⟩ := Nat.dvd_factorial (Bay.deg_pos e) deg
  rw [hf, ← mul_assoc, mul_comm _ f]
  simp only [mul_smul,eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
