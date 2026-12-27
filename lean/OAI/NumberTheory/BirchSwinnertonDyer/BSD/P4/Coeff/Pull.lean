module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.RealizationMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Admit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.VoucherAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Tickets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.ToV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed

/-!
# Pullback of stamps

Includes subquotient soundness lemmas. See also Combo. Does not need
the arch theorem.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

variable {A B C A' B' C' : Coeff}
variable {i : A ⟶ B} {p : B ⟶ C}

section Subquotients

variable {a b : ℤ} {q : Nat.Primes}
  (f : A ⟶ B) {r : Matrix A.ι B.ι ℤ} (hf : r * f.matrix = 1)
include hf

private lemma localV_inj :
    Function.Injective (f.localV q).hom := by
  intro x y h
  rw [Hom.localV_apply, Hom.localV_apply] at h
  simpa only [Matrix.mulVec_mulVec, ← Matrix.castInt_mul, hf, Matrix.castInt_one,
    Matrix.one_mulVec] using congrArg (r.castInt ℚ_[q]).mulVec h

lemma DRWeights.sub_lr (h : B.DRWeights a b) : A.DRWeights a b := by
  refine drWeights_iff.mpr fun q => (MatRep.drWeights_iff ..).mpr ?_
  obtain ⟨d, w⟩ := (MatRep.drWeights_iff ..).mp (h.localRep q)
  rw [MatRep.isDR_iff] at d ⊢
  exact ⟨d.inj _ (localV_inj f hf), w.inj _ (localV_inj f hf)⟩

private lemma triv_sub {ℓ : Nat.Primes} {g} (h : (B.atPrime q ℓ).act g = 1) :
    (A.atPrime q ℓ).act g = 1 := by
  have e := f.isEquivariant.atPrime q ℓ g
  rw [h, Matrix.one_mul] at e
  calc
    _ = (r * f.matrix).castInt _ * (A.atPrime q ℓ).act g := by
      rw [hf, Matrix.castInt_one, Matrix.one_mul]
    _ = 1 := by
      rw [Matrix.castInt_mul, Matrix.mul_assoc, ← e, ← Matrix.castInt_mul, hf, Matrix.castInt_one]

lemma GoodAt.sub_lr (h : B.GoodAt q) : A.GoodAt q := by
  refine goodAt_iff.mpr ⟨(MatRep.isCris_iff _).mpr ?_, fun _ hl _ hg =>
    triv_sub f hf (h.unram hl hg)⟩
  exact ((MatRep.isCris_iff _).mp h.isCris).inj _ (localV_inj f hf)

lemma RamBounded.sub_lr (h : B.RamBounded q) : A.RamBounded q :=
  ramBounded_iff.mpr ((ramBounded_iff.mp h).imp fun _ hh ℓ hl g hg =>
    triv_sub f hf (hh ℓ hl g hg))

/-- Soundness inherited through injection (lattice retraction given). -/
lemma Sound.sub_lr (h : B.Sound) : A.Sound :=
  ⟨h.weights.imp (fun _ hw => hw.sub_lr f hf),
    h.eventually_goodAt.mono (fun _ hq => hq.sub_lr f hf),
    fun q => (h.ramBounded q).sub_lr f hf⟩

end Subquotients

/-- Soundness inherited through surjection (lattice section given). -/
lemma Sound.quot_lr (h : A.Sound) (f : A ⟶ B) {s : Matrix A.ι B.ι ℤ}
    (hf : f.matrix * s = 1) : B.Sound := by
  have e : sᵀ * f.dual.matrix = 1 := by
    rw [Hom.dual_matrix, ← Matrix.transpose_mul, hf, Matrix.transpose_one]
  rw [← B.dual_dual]
  exact ⟨h.weights.imp (fun _ hw => by
      simpa only [neg_neg] using (hw.dual.sub_lr f.dual e).dual),
    h.eventually_goodAt.mono (fun _ hq => (hq.dual.sub_lr f.dual e).dual),
    fun q => ((h.ramBounded q).dual.sub_lr f.dual e).dual⟩

/-- To build a coupon we can just find tickets for the basis vectors,
rather than explicitly giving any parcel. -/
lemma Vouch.from_tickets (F : Submodule ℂ (B.ι → ℂ))
    (real : ∀ x ∈ F, B.archStar x ∈ F)
    (strict : ∀ x, i.matrix.castInt ℂ *ᵥ x ∈ F → x ∈ A.archFil)
    (ticket : ∀ j, Ticket F p (Pi.single j 1)) : Vouch i p := by
  choose w hw lift using ticket
  refine Coupon.vouch {
    F := F
    real := real _
    strict := strict _
    parcel := w
    into := hw
    lift := ?_ }
  intro j x
  induction x with
  | cls t => rw [aug_cls]; exact lift j t
  | zero => simp
  | add _ _ a b => rw [map_add, Matrix.mulVec_add, a, b, map_add, Pi.single_add]
  | smul _ _ a => rw [map_smul, Matrix.mulVec_smul, a, map_smul, Pi.single_smul]

section Pull

variable {i' : A ⟶ B'} {p' : B' ⟶ C'} (b : B' ⟶ B)

/-- Joint retraction in a pullback diagram. -/
lemma pull_retraction (e : Matrix.Splitting i.matrix p.matrix)
    (e' : Matrix.Splitting i'.matrix p'.matrix)
    (hi : i' ≫ b = i) :
    ∃ (u : Matrix B'.ι B.ι ℤ) (v : Matrix B'.ι C'.ι ℤ),
      u * b.matrix + v * p'.matrix = 1 := by
  let u := i'.matrix * e.r
  have h : (1 - u * b.matrix) * i'.matrix = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← comp_matrix, hi]
    unfold u
    rw [Matrix.mul_assoc, e.ri, Matrix.mul_one, sub_self]
  refine ⟨u, (1 - u * b.matrix) * e'.s, ?_⟩
  rw [Matrix.mul_assoc _ e'.s, ← sub_eq_of_eq_add' e'.id.symm, Matrix.mul_sub,
    Matrix.mul_one, ← Matrix.mul_assoc _ i'.matrix, h, Matrix.zero_mul, sub_zero, add_sub_cancel]

private lemma Ticket.pull
    (e : Matrix.Splitting i.matrix p.matrix)
    (e' : Matrix.Splitting i'.matrix p'.matrix) (c : C' ⟶ C)
    (hi : i' ≫ b = i) (hp : b ≫ p = p' ≫ c) (hc : C'.KTrivial)
    {F : Submodule ℂ (B.ι → ℂ)} {y : C'.ι → ℤ}
    (t : Ticket F p (c.matrix *ᵥ y)) :
    Ticket (F.comap (b.matrix.castInt ℂ).toLin') p' y := by
  obtain ⟨w, hw, h⟩ := t
  -- Pull back the integral label along y times augmentation.
  let N : Label w.d (cx w.X w.a) (cx w.X w.b) C'.ι := Parcel.flat y
  let P := e'.s.toLin'.comp N.z
  let D := w.label.z - b.matrix.toLin'.comp P
  let L : Label w.d (cx w.X w.a) (cx w.X w.b) B'.ι :=
    ⟨i'.matrix.toLin'.comp (e.r.toLin'.comp D) + P⟩
  have PP (x) : p'.matrix *ᵥ P x = N.z x := by
    change p'.matrix *ᵥ (e'.s *ᵥ N.z x) = _
    rw [Matrix.mulVec_mulVec, e'.ps, Matrix.one_mulVec]
  have FL (t) : N.z (cls ℤ _ t) = y := Parcel.flat_cls y t
  have PL (x) : p'.matrix *ᵥ L.z x = N.z x := by
    change p'.matrix *ᵥ (i'.matrix *ᵥ _ + P x) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, e'.zero, Matrix.zero_mulVec, zero_add, PP]
  have BL (t) : b.matrix *ᵥ L.z (cls ℤ _ t) = w.label.z (cls ℤ _ t) := by
    obtain ⟨a, ha⟩ := (e.exact_iff (D (cls ℤ _ t))).mp (by
      change p.matrix *ᵥ (w.value t - b.matrix *ᵥ P _) = _
      rw [Matrix.mulVec_sub, h, Matrix.mulVec_mulVec, ← comp_matrix, hp, comp_matrix,
        ← Matrix.mulVec_mulVec, PP, FL, sub_self])
    change b.matrix *ᵥ (i'.matrix *ᵥ (e.r *ᵥ D _) + P _) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← comp_matrix, hi, ← ha]
    rw [Matrix.mulVec_mulVec a, e.ri, Matrix.one_mulVec, ha]
    exact sub_add_cancel _ _
  refine ⟨{ w with label := L, gal := ?_ }, ?_, fun t => (PL _).trans (FL t)⟩
  · intro ℓ g hg x
    -- Test jointly by b and p'; over K the quotient is trivial.
    obtain ⟨u, v, uv⟩ := pull_retraction b e e' hi
    have inj {z z' : B'.ι → ℚ_[ℓ]}
        (hb : b.matrix.castInt _ *ᵥ z = b.matrix.castInt _ *ᵥ z')
        (hp : p'.matrix.castInt _ *ᵥ z = p'.matrix.castInt _ *ᵥ z') : z = z' := by
      rw [← Matrix.one_mulVec z, ← Matrix.one_mulVec z',
        ← Matrix.castInt_one, ← uv, Matrix.castInt_add, Matrix.castInt_mul, Matrix.castInt_mul]
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hb, hp]
    apply inj
    · rw [Matrix.mulVec_mulVec, ← b.isEquivariant.isKEquivariant.p_adic ℓ g hg,
        ← Matrix.mulVec_mulVec, Parcel.read_mul BL, Parcel.read_mul BL, w.gal ℓ g hg]
    · rw [Matrix.mulVec_mulVec, ← p'.isEquivariant.isKEquivariant.p_adic ℓ g hg,
        hc.actQ_one ℓ g hg, Matrix.one_mul,
        Parcel.read_mul (fun _ => PL _), Parcel.read_mul (fun _ => PL _)]
      simp only [N, Parcel.flat_read, Symbol.galQ_aug]
  · intro x hx
    change b.matrix.castInt ℂ *ᵥ L.read ℂ x ∈ F
    rw [Parcel.read_mul BL]
    exact hw hx

/-- Pull back the stamped sequence along a map of Gaussian Artin quotients. -/
theorem Stamp.pull (h : Stamp i p)
    (he : Nonempty (Matrix.Splitting i'.matrix p'.matrix))
    (c : C' ⟶ C) (hi : i' ≫ b = i) (hp : b ≫ p = p' ≫ c)
    (hc : C'.KTrivial) : Stamp i' p' := by
  obtain ⟨e⟩ := h.split
  refine ⟨h.on, he, ?_, hc, ?_⟩
  · obtain ⟨u, v, uv⟩ := pull_retraction b e he.some hi
    apply (h.sound.sum hc.isPrimary.sound).sub_lr (lift b p') (r := Matrix.fromCols u v)
    rw [lift_matrix, Matrix.fromCols_mul_fromRows, uv]
  · obtain ⟨k⟩ := vouch_iff.mp h.vouch
    refine Vouch.from_tickets (k.F.comap (b.matrix.castInt ℂ).toLin') ?_ ?_
      (fun _ => Ticket.pull b e he.some c hi hp hc (k.ticket _))
    · intro x hx
      change b.matrix.castInt ℂ *ᵥ B'.archStar x ∈ k.F
      rw [← b.archStar]
      exact k.real hx
    · intro x hx
      apply k.strict
      rw [← congrArg Hom.matrix hi, comp_matrix, Matrix.castInt_mul, ← Matrix.mulVec_mulVec]
      exact hx
end Pull

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
