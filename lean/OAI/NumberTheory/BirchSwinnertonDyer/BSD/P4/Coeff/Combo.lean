module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.North
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel.Postmark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation

/-!
# Combining stamps

Also see Pull. Results such as pushout use the naturality of archFil.
We also stamp the marking sequences of split 1-motives.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix


variable {A B C A' B' C' : Coeff}
variable {i : A ⟶ B} {p : B ⟶ C}

/-- Push out the stamped sequence along a map of primaries. -/
theorem Stamp.push (h : Stamp i p) {i' : A' ⟶ B'} {p' : B' ⟶ C}
    (he : Nonempty (Matrix.Splitting i'.matrix p'.matrix))
    (a : A ⟶ A') (b : B ⟶ B')
    (hi : i ≫ b = a ≫ i') (hp : b ≫ p' = p)
    (ha : A.IsPrimary) (ha' : A'.IsPrimary) : Stamp i' p' := by
  obtain ⟨e⟩ := h.split
  obtain ⟨e'⟩ := he
  refine ⟨h.on, ⟨e'⟩, ?_, h.kTrivial, ?_⟩
  · have hp' : p'.dual ≫ b.dual = p.dual := by
      rw [← hp]
      apply hom_ext
      simp [Matrix.transpose_mul]
    obtain ⟨u, v, uv⟩ := pull_retraction b.dual (p := i.dual) (p' := i'.dual)
      e.transpose e'.transpose hp'
    apply (h.sound.sum ha'.sound).quot_lr (desc b i') (s := Matrix.fromRows uᵀ vᵀ)
    rw [desc_matrix, Matrix.fromCols_mul_fromRows]
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose uv
  · obtain ⟨k⟩ := vouch_iff.mp h.vouch
    refine Vouch.from_tickets (k.F.map (b.matrix.castInt ℂ).toLin') ?_ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, k.real hx, (b.archStar x).symm⟩
    · rintro y ⟨x, hx, hxy⟩
      change b.matrix.castInt ℂ *ᵥ x = _ at hxy
      let E : Matrix.Splitting (i.matrix.castInt ℂ) (p.matrix.castInt ℂ) :=
        e.map (Int.castRingHom ℂ)
      let E' : Matrix.Splitting (i'.matrix.castInt ℂ) (p'.matrix.castInt ℂ) :=
        e'.map (Int.castRingHom ℂ)
      obtain ⟨z, rfl⟩ := (E.exact_iff x).mp (by
        rw [← hp, comp_matrix, Matrix.castInt_mul, ← Matrix.mulVec_mulVec,
          hxy, Matrix.mulVec_mulVec, E'.zero, Matrix.zero_mulVec])
      rw [Matrix.mulVec_mulVec, ← Matrix.castInt_mul, ← comp_matrix, hi, comp_matrix,
        Matrix.castInt_mul, ← Matrix.mulVec_mulVec] at hxy
      rw [← E'.injective hxy]
      exact a.isEquivariant.isKEquivariant.archFil ha ha' (k.strict hx)
    · intro j
      apply (k.ticket (Pi.single j 1)).push b.isEquivariant.isKEquivariant
      · exact fun _ hx => ⟨_, hx, rfl⟩
      · intro _ hx
        rw [Matrix.mulVec_mulVec, ← comp_matrix, hp, hx]

/-- Split short exact sequence with Gaussian Artin quotient. -/
theorem Stamp.of_split (r : B ⟶ A) (s : C ⟶ B)
    (hz : i ≫ p = 0) (hi : i ≫ r = 𝟙 A) (hp : s ≫ p = 𝟙 C)
    (hid : r ≫ i + p ≫ s = 𝟙 B) (ha : A.Sound) (hc : C.KTrivial) :
    Stamp i p := by
  let e : Matrix.Splitting i.matrix p.matrix :=
    ⟨r.matrix, s.matrix, congrArg Hom.matrix hz, congrArg Hom.matrix hi,
      congrArg Hom.matrix hp, congrArg Hom.matrix hid⟩
  refine ⟨HighOn.enabled, ⟨e⟩, ?_, hc, ?_⟩
  · exact (ha.sum hc.isPrimary.sound).quot_lr (desc i s) e.block_right
  let F := LinearMap.ker (r.matrix.castInt ℂ).toLin'
  refine Vouch.from_tickets F ?_ ?_ ?_
  · intro x hx
    change r.matrix.castInt ℂ *ᵥ x = 0 at hx
    change r.matrix.castInt ℂ *ᵥ B.archStar x = 0
    rw [← r.archStar, hx, map_zero]
  · intro x hx
    change r.matrix.castInt ℂ *ᵥ _ = 0 at hx
    rw [Matrix.mulVec_mulVec, ← Matrix.castInt_mul, e.ri, Matrix.castInt_one,
      Matrix.one_mulVec] at hx
    exact hx.symm ▸ A.archFil.zero_mem
  · intro j
    have t : Ticket ⊤ (𝟙 C) (Pi.single j 1) := by
      obtain ⟨z, hz, h⟩ := Parcel.exists_flat (A := C) (V := ⊤) (Pi.single j 1)
        (fun ℓ g hg => by rw [hc.actQ_one ℓ g hg, Matrix.one_mulVec]) trivial
      exact ⟨z, hz, fun _ => by rw [id_matrix, Matrix.one_mulVec, h]⟩
    apply t.push s.isEquivariant.isKEquivariant
    · intro x _
      change r.matrix.castInt ℂ *ᵥ _ = 0
      rw [Matrix.mulVec_mulVec, ← Matrix.castInt_mul, e.rs, Matrix.castInt_zero, Matrix.zero_mulVec]
    · intro _ h
      rwa [Matrix.mulVec_mulVec, ← comp_matrix, hp]

lemma KTrivial.sum (h : A.KTrivial) (h' : B.KTrivial) : (A.sum B).KTrivial := by
  intro ℓ g hg
  rw [sum_act, h ℓ g hg, h' ℓ g hg, Matrix.fromBlocks_one]

/-- Direct sum (at primary kernels). -/
theorem Stamp.sum (h : Stamp i p) {i' : A' ⟶ B'} {p' : B' ⟶ C'}
    (h' : Stamp i' p') (ha : A.IsPrimary) (ha' : A'.IsPrimary) :
    Stamp (i.sum i') (p.sum p') := by
  refine ⟨h.on, ?_, h.sound.sum h'.sound, h.kTrivial.sum h'.kTrivial, ?_⟩
  · obtain ⟨e⟩ := h.split
    obtain ⟨f⟩ := h'.split
    refine ⟨Matrix.fromBlocks e.r 0 0 f.r, Matrix.fromBlocks e.s 0 0 f.s,
      ?_, ?_, ?_, ?_⟩ <;>
      simp -index only [Hom.sum_matrix, Matrix.Splitting.id, Matrix.Splitting.ri,
        Matrix.Splitting.ps, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.fromBlocks_one,
        e.zero, f.zero, Matrix.fromBlocks_zero]
  obtain ⟨k⟩ := vouch_iff.mp h.vouch
  obtain ⟨k'⟩ := vouch_iff.mp h'.vouch
  let F := k.F.comap ((fst B B').matrix.castInt ℂ).toLin' ⊓
    k'.F.comap ((snd B B').matrix.castInt ℂ).toLin'
  have mem (x) : x ∈ F ↔ (fst B B').matrix.castInt ℂ *ᵥ x ∈ k.F ∧
      (snd B B').matrix.castInt ℂ *ᵥ x ∈ k'.F := Iff.rfl
  refine Vouch.from_tickets F ?_ ?_ ?_
  · intro x hx
    rw [mem, ← Hom.archStar, ← Hom.archStar]
    exact ⟨k.real hx.1, k'.real hx.2⟩
  · intro x hx
    rw [mem, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.castInt_mul,
      ← Matrix.castInt_mul, ← comp_matrix, ← comp_matrix, sum_fst, sum_snd] at hx
    simp only [comp_matrix, Matrix.castInt_mul, ← Matrix.mulVec_mulVec] at hx
    rw [← Matrix.one_mulVec x, ← Matrix.castInt_one, ← id_matrix, ← fst_inl_add_snd_inr]
    simp only [add_matrix, comp_matrix, Matrix.castInt_add, Matrix.castInt_mul,
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    exact Submodule.add_mem _
      ((inl A A').isEquivariant.isKEquivariant.archFil ha (ha.sum ha') (k.strict hx.1))
      ((inr A A').isEquivariant.isKEquivariant.archFil ha' (ha.sum ha') (k'.strict hx.2))
  · suffices ∀ y, Ticket F (p.sum p') y from fun _ => this _
    intro y
    rw [← Matrix.one_mulVec y, ← id_matrix, ← fst_inl_add_snd_inr]
    simp only [add_matrix, comp_matrix, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    apply Ticket.add
    · apply (k.ticket ((fst C C').matrix *ᵥ y)).push
        (inl B B').isEquivariant.isKEquivariant
      · intro x hx
        rw [mem]
        simp only [Matrix.mulVec_mulVec, ← Matrix.castInt_mul, ← comp_matrix, inl_fst, inl_snd]
        simp [hx]
      · intro x hx
        rw [Matrix.mulVec_mulVec, ← comp_matrix, inl_sum, comp_matrix, ← Matrix.mulVec_mulVec, hx]
    · apply (k'.ticket ((snd C C').matrix *ᵥ y)).push
        (inr B B').isEquivariant.isKEquivariant
      · intro x hx
        rw [mem]
        simp only [Matrix.mulVec_mulVec, ← Matrix.castInt_mul, ← comp_matrix, inr_fst, inr_snd]
        simp [hx]
      · intro x hx
        rw [Matrix.mulVec_mulVec, ← comp_matrix, inr_sum, comp_matrix, ← Matrix.mulVec_mulVec, hx]

/-- The marking sequence of a split 1-motive is stamped. -/
theorem Stamp.of_oneMotive {Y : GS ℚ} [Y.IsSplitSemiAV] {s : Shape} (M : OneMotive Y s) :
    Stamp M.ι M.π := by
  refine ⟨HighOn.enabled, ⟨M.splitting⟩, M.cof_primary.sound, kTrivial_triv s, ?_⟩
  refine Vouch.from_tickets (LinearMap.ker M.per) ?_ ?_ ?_
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [archStar_apply, star_castInt_mulVec]
    exact (M.per_conj x).trans (smul_eq_zero_of_right _ hx)
  · intro x hx
    have ha : Y.cof.archFil = LinearMap.ker Y.per := Y.emptyMotive.archFil
    rw [M.ι_matrix, M.castInt_inclMat, M.mulVec_inclMat, LinearMap.mem_ker] at hx
    rw [ha, LinearMap.mem_ker]
    exact (M.per_incl x).symm.trans hx
  · intro j
    obtain ⟨x, hx⟩ := M.splitting.surjective (Pi.single j 1)
    obtain ⟨w, -, proj, leak⟩ := Travel.low M x
    refine ⟨w, fun _ h => leak _ h, fun t => ?_⟩
    rw [← hx, M.π_matrix, M.mulVec_projMat, M.mulVec_projMat,
      Parcel.value, proj, aug_cls, one_smul]

variable {T : Coeff}

private theorem tensorK_full (h : Stamp i p) (ht : T.KTrivial)
    (ha : A.IsPrimary) (hat : (A.tensor T).IsPrimary) :
    Stamp (i.tensor (𝟙 T)) (p.tensor (𝟙 T)) :=
  h.tensorK_step ht fun j _ hx => (Column.inj_equiv _ ht j).archFil ha hat hx

/-- Tensor with a Gaussian Artin lattice stays in the primary alphabet. -/
theorem IsPrimary.tensorK (h : A.IsPrimary) (ht : T.KTrivial) :
    (A.tensor T).IsPrimary := by
  suffices ∀ A : Primary, (A.obj.tensor T).IsPrimary from this ⟨A, h⟩
  intro U
  induction U using Primary.induction with
  | low V h => exact (h.isLow.tensorK ht).isPrimary
  | sticker V h on => exact (h.tensorK ht).isPrimary on
  | stamp A _ _ _ _ h ih _ => exact (tensorK_full h ht A.property ih).isPrimary ih
  | sum _ _ ih jh => exact (ih.sum jh).of_iso (sumTensorIso ..)
  | iso _ _ e ih => exact ih.of_iso (tensorCongr e (Iso.refl T))

theorem Stamp.tensorK (h : Stamp i p) (ht : T.KTrivial) (ha : A.IsPrimary) :
    Stamp (i.tensor (𝟙 T)) (p.tensor (𝟙 T)) :=
  tensorK_full h ht ha (ha.tensorK ht)

/-- Designations survive tensoring with a Gaussian Artin lattice. -/
theorem Designated.tensorK (h : Designated i p) (ht : T.KTrivial) (ha : A.IsPrimary) :
    Designated (i.tensor (𝟙 T)) (p.tensor (𝟙 T)) := by
  rcases h.tag with ⟨a, b, c⟩|s
  · exact ⟨h.split.map (fun e => e.kroneckerOne T.ι),
      h.weights.imp (fun g => g.tensorK ht) (fun g => g.tensorK ht),
      .inl ⟨a.tensorK ht, b.tensorK ht, c.tensorK ht⟩⟩
  · exact (s.tensorK ht ha).designated

namespace Induction

theorem primary (h : A.IsPrimary) : (induced A).IsPrimary :=
  h.tensorK kTrivial

theorem stamp (h : Stamp i p) (ha : A.IsPrimary) : Stamp (map i) (map p) :=
  h.tensorK kTrivial ha

theorem designated (h : Designated i p) (ha : A.IsPrimary) :
    Designated (map i) (map p) :=
  h.tensorK kTrivial ha

end Induction

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
