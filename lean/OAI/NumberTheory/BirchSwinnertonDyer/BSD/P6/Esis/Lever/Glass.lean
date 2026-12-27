module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Stamp

/-!
# Full and zero rungs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever

open CategoryTheory Plate Common Garden Spray Polar Edge
open scoped Common.Analytic

open Stamp _root_.Matrix Matrix

variable {D L ℓ : ℕ} [Tall D] [Tall L] {E : EC ℚ} {φ : PoseD D E} {ψ : PoseD L E} {d : D ∣ L}

lemma rolls_single {i : ℕ} {C : Crowd L D} (s : Stamp d ℓ i C)
    (h : down d 0 ≫ φ.f = ψ.f) (u : Label D)
    (map : ∀ y, s.run 0 y = (deck u 0).hom.app here ((down d 0).hom.app here y))
    (eq : ∀ (M : Label D) (z : ℂ), High z → image φ M z = image φ (u*M) z) :
    Rolls (fun _ : Unit ↦ s) φ ψ (sheet d) := by
  refine ⟨sheet d, fun x ↦ ?_⟩
  obtain ⟨N,z,hz,rfl⟩ := onto_rootPt here x
  obtain ⟨M,rfl⟩ : ∃ M, N = u*M := ⟨_, (mul_inv_cancel_left u N).symm⟩
  have pre (y) : s.run 0 y = rootPt here (u*M) z ↔
      (down d 0).hom.app here y = rootPt here M z := by
    rw [map, ← deck_rootPt _ _ _ hz]
    exact (TopCat.homeoOfIso ((QP.ptFunctor here).mapIso
      (asIso (deck u 0)))).injective.eq_iff
  let f : Gains d M → Lakes (fun _ : Unit ↦ s) (rootPt here (u*M) z) :=
    fun Q ↦ ⟨(),rootPt here Q.val z, (pre _).mpr (by rw [down_rootPt _ _ _ hz,Q.prop])⟩
  have bij : Function.Bijective f := by
    constructor
    · intro Q R e
      exact Subtype.ext (down_root_inj d here (Q.prop.trans R.prop.symm) hz
        (congrArg (fun p ↦ p.2.val) e))
    · rintro ⟨_, y, hy⟩
      obtain ⟨M,p,rfl⟩ := (down_root_fiber d here _ hz _).mp ((pre _).mp hy)
      exact ⟨⟨M,p⟩,rfl⟩
  apply load_swap (f := fun _ ↦ atRoot φ (rootPt here (u*M) z)) (Equiv.ofBijective f bij)
  · intro Q
    change atRoot ψ (rootPt here Q.val z) = image φ _ _
    rw [atRoot_eq h _ hz,Q.prop,eq M z hz]
  · let := Fintype.ofFinite (Gains d M)
    refine ⟨gains_card ..,sheet_pos d,?_⟩
    rw [finsum_eq_sum_of_fintype,Finset.sum_const,Finset.card_univ,
      ← Nat.card_eq_fintype_card,gains_card,natCast_zsmul]

variable [Fact ℓ.Prime] (m : L = D*ℓ) (d : D ∣ L) (e : ℓ ∣ L)

omit [Tall D] in
lemma batch_none : batch d e none = lifts d := by
  ext
  simp [mem_batch,admits,mem_lifts]

def full (m : L = D*ℓ) (d : D ∣ L) (e : ℓ ∣ L) : Stamp d ℓ 0 (batch d e none) where
  hom := down d
  a := 1
  b := 1
  r := ℓ
  s := ℓ
  ar := (one_mul _).symm
  bs := (one_mul _).symm
  ba := by simp
  good := fun _ ↦ True
  adapt _ := ⟨1,trivial⟩
  color := redLabel d
  det _ := by simp
  map _ _ hz x := by
    rw [down_ch _ _ _ hz]
    simp [Function.comp_def, pinch_diag]
  split _ P y := by rw [batch_none]; exact split_all m d _ P y

lemma full_rolls (h : down d 0 ≫ φ.f = ψ.f) :
    Rolls (fun _ : Unit ↦ full m d e) φ ψ (sheet d) :=
  rolls_single _ h 1 (by intro; rw [deck_one]; rfl) (by simp)

def stop (c : ℓ.Coprime D) : Label D :=
  GeneralLinearGroup.scalar _ (ZMod.unitOfCoprime _ c)

omit [Tall D] [Fact ℓ.Prime] in
lemma rel (c : ℓ.Coprime D) (N : Label D) :
    N.val = (ℓ : ZMod D) • ((stop c)⁻¹ * N).val := by
  generalize g : (stop c)⁻¹ * N = M
  rw [inv_mul_eq_iff_eq_mul.mp g, Units.val_mul]
  change Matrix.scalar _ _ * _ = _
  ext; rw [Matrix.scalar_apply,Matrix.diagonal_mul]; rfl

def dotter (m : L = D*ℓ) (d : D ∣ L) (e : ℓ ∣ L) (c : ℓ.Coprime D) :
    Stamp d ℓ 2 (batch d e (some none)) where
  hom t := (down d t ≫ deck (stop c)⁻¹ t) ≫ times D t ℓ
  a := ℓ
  b := ℓ
  r := 1
  s := 1
  ar := (mul_one _).symm
  bs := (mul_one _).symm
  ba := (pow_two _).symm
  good := fun _ ↦ True
  adapt _ := ⟨1,trivial⟩
  color M := (stop c)⁻¹ * redLabel d M
  det M := by
    nth_rw 1 [rel c (redLabel d M)]
    rw [det_smul, Fintype.card_fin]
  map {t M} _ _ hz x := by
    change (times _ _ _).hom.app here
      ((deck _ _).hom.app here ((down d t).hom.app here _)) = _
    rw [down_ch _ _ _ hz,deck_ch _ _ _ hz,times_ch _ _ _ hz,div_self (NeZero.ne _),one_mul]
    congr; funext j; exact (pinch_diag ..).symm
  split _ := split_zero m d e c _ _ (rel c _)

lemma dotter_rolls (h : down d 0 ≫ φ.f = ψ.f) (c : ℓ.Coprime D)
    {a} (eig : Eigen φ ℓ a) :
    Rolls (fun _ : Unit ↦ dotter m d e c) φ ψ (sheet d) := by
  apply rolls_single _ h (stop c)⁻¹
  · intro y
    obtain ⟨M,z,hz,rfl⟩ := onto_rootPt here y
    rw [(dotter m d e c).root trivial hz,down_rootPt _ _ _ hz,deck_rootPt _ _ _ hz]
    simp [dotter,NeZero.ne ℓ]
  · exact fun M ↦ eig.scalar _ _ _ (rel c M)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever
