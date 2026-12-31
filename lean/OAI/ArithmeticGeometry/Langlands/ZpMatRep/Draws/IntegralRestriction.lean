module

public import OAI.ArithmeticGeometry.Langlands.ZpMatRep
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.NumberTheory.Langlands.ScalarRestrict
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.ArithmeticGeometry.Langlands.Word.Defs
import OAI.Geometry.Langlands.Basis
import OAI.NumberTheory.Langlands.FRep.RestrictSplit

/-!
# Restriction of scalars on integral matrices

Draw integral matrices over L in ℤp. Integral additive encoding and
decoding, compatibly with reduction at all widths. Over QpBar the
representation splits as the sum over embeddings.
-/

open OAI.NumberTheory.Langlands

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open Module

/-- Restriction of scalar entries through an integral matrix representation.
See `Draws.exists_rep` for existence. -/
structure ZpMatRep.Draws {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : ZpMatRep p G κ) {L : Type} [NontriviallyNormedField L]
    [IsUltrametricDist L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (ρ : G →* Matrix ι ι (integers L)) : Prop where
  iso : M.qpRep.Iso
    ((FRep.ofMatrix ((integers L).subtype.mapMatrix.toMonoidHom.comp ρ)).restrictScalars ℚ_[p])
  forward : ∃ f : Matrix ι ι (integers L) →+ Matrix κ κ ℤ_[p], ∀ g, f (ρ g) = M g
  backward : ∃ f : Matrix κ κ ℤ_[p] →+ Matrix ι ι (integers L), ∀ g, f (M g) = ρ g

end OAI.ArithmeticGeometry.Langlands
end
end

public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.ZpMatRep.Draws

open Geometry.Langlands

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
  [IsUltrametricDist L] [Algebra ℚ_[p] L]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Module

variable (b : Basis κ ℚ_[p] (ι → L))

private def out (A : Matrix ι ι L) : Matrix κ κ ℚ_[p] :=
  LinearMap.toMatrix b b ((Matrix.toLin' A).restrictScalars ℚ_[p])

private def inp (A : Matrix κ κ ℚ_[p]) : Matrix ι ι L :=
  Matrix.of fun i j => Matrix.toLin b b A (Pi.single j 1) i



private structure Ortho (b : Basis κ ℚ_[p] (ι → L)) : Prop where
  col (a : κ) : ‖b a‖ ≤ 1
  row (x) : ‖x‖ ≤ 1 → ∀ i, ‖b.repr x i‖ ≤ 1

omit [DecidableEq ι] in
private lemma mulVec_bound {R : Type} [NormedField R] [IsUltrametricDist R]
    (A : Matrix ι ι R) (x : ι → R)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖A.mulVec x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one] at hx ⊢
  intro i
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro j _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hA i j)).trans (hx j)


omit [IsUltrametricDist L] in
private lemma out_add (A B : Matrix ι ι L) :
    out b (A+B) = out b A + out b B := by
  simp [out]

omit [IsUltrametricDist L] [Fintype ι] in
private lemma inp_add (A B : Matrix κ κ ℚ_[p]) :
    inp b (A+B) = inp b A + inp b B := by
  ext; simp [inp]

omit [IsUltrametricDist L] in
private lemma inp_out (A : Matrix ι ι L) :
    inp b (out b A) = A := by
  ext; simp [inp, out, Matrix.toLin'_apply, Matrix.mulVec_single]

private lemma out_int (h : Ortho b) (A : Matrix ι ι L) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (i j) : ‖out b A i j‖ ≤ 1 := by
  rw [out, LinearMap.toMatrix_apply, LinearMap.restrictScalars_apply, Matrix.toLin'_apply]
  exact h.row _ (mulVec_bound _ _ hA (h.col j)) _

private lemma inp_int [NormSMulClass ℚ_[p] L]
    (h : Ortho b) (A : Matrix κ κ ℚ_[p]) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (i j) : ‖inp b A i j‖ ≤ 1 := by
  let x : ι → L := Pi.single j 1
  have hx : ‖x‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [show x i = _ from Pi.single_apply ..]
    split <;> simp
  rw [inp, Matrix.of_apply]
  rw [Matrix.toLin_apply, Finset.sum_apply]

  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_
  have hn := mulVec_bound A (b.repr x) hA
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (h.row x hx))
  intro a _
  rw [Pi.smul_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).mp hn _)).trans ((norm_le_pi_norm _ _).trans (h.col a))

variable {G : Type*} [Group G]

omit [Fintype κ] [DecidableEq κ] in
private lemma matrix_lift {B C : Type} [AddCommGroup B] [AddCommGroup C]
    {S : Type} [Semiring S] (f : C →+ Matrix κ κ S) (hf : Function.Injective f)
    (A : B → Matrix κ κ S)
    (h : ∀ x y, A (x + y) = A x + A y) (hr : ∀ x, A x ∈ Set.range f) :
    ∃ g : B →+ C, ∀ x, f (g x) = A x := by
  choose g hg using hr
  have ha (x y : B) : g (x+y) = g x + g y :=
    hf (by rw [map_add, hg, hg, hg, h])
  have hz : g 0 = 0 := add_left_cancel (a := g 0) (by rw [← ha]; simp)
  exact ⟨⟨⟨g, hz⟩, ha⟩, hg⟩

local notation "P" => algebraMap ℤ_[p] ℚ_[p]

private lemma solve [NormSMulClass ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (h : Ortho b) (ρ : G →* Matrix ι ι (integers L)) :
    ∃ M : ZpMatRep p G κ, M.Draws ρ := by
  let c : Matrix ι ι (integers L) →+* Matrix ι ι L := (integers L).subtype.mapMatrix
  let e : ResScalar ℚ_[p] L (ι → L) ≃ₗ[ℚ_[p]] (ι → L) := ResScalar.equiv ..
  let X := (FRep.ofMatrix (c.toMonoidHom.comp ρ)).restrictScalars ℚ_[p]
  let u : Basis κ ℚ_[p] X := b.map e.symm
  have eq g : X.toMatrix u g = out b (c (ρ g)) := by
    ext
    rw [FRep.toMatrix_apply, out, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have em (j : κ) : u j = e.symm (b j) := Basis.map_apply ..
    have er (x : X) : u.repr x = b.repr (e x) := DFunLike.congr_fun (Basis.map_repr b e.symm) x
    rw [er, em]
    rfl
  have pc : Function.Injective P := fun _ _ t => Subtype.ext t
  have pm : Function.Injective ((P).mapMatrix (m := κ)) := fun _ _ t =>
    Matrix.ext fun i j => pc (congrArg (· i j) t)
  obtain ⟨M, hM⟩ := Matrix.exists_hom_lift (X.toMatrix u) P pc (by
    intro g i j
    rw [eq]
    exact ⟨⟨_, out_int b h _ (fun i j => (ρ g i j).prop) i j⟩, rfl⟩)
  change ZpMatRep p G κ at M
  have me g : (P).mapMatrix (M g) = out b (c (ρ g)) :=
    (DFunLike.congr_fun hM g).trans (eq g)
  refine ⟨M, ⟨?_, ?_, ?_⟩⟩
  · change (FRep.ofMatrix ((P).mapMatrix.toMonoidHom.comp M)).Iso X
    rw [hM]
    exact (X.iso_ofMatrix u).symm
  · obtain ⟨f, hf⟩ := matrix_lift (P).mapMatrix.toAddMonoidHom pm
      (fun A => out b (c A))
      (fun x y => by rw [map_add, out_add])
      (fun A => ⟨Matrix.of (fun i j => ⟨_, out_int b h (c A) (fun i j => (A i j).prop) i j⟩), rfl⟩)
    exact ⟨f, fun g => pm ((hf (ρ g)).trans (me g).symm)⟩
  · have cm : Function.Injective c := fun _ _ t =>
      Matrix.ext fun i j => Subtype.ext (congrArg (· i j) t)
    obtain ⟨f, hf⟩ := matrix_lift c.toAddMonoidHom cm
      (fun A => inp b ((P).mapMatrix A))
      (fun x y => by rw [map_add, inp_add])
      (fun A => ⟨Matrix.of (fun i j =>
        ⟨_, inp_int b h ((P).mapMatrix A) (fun i j => (A i j).prop) i j⟩), rfl⟩)
    refine ⟨f, fun g => cm ((hf (M g)).trans ?_)⟩
    rw [me, inp_out]

/-- Integral restriction exists. -/
theorem exists_rep [NormSMulClass ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (ρ : G →* Matrix ι ι (integers L)) :
    ∃ n, ∃ M : ZpMatRep p G (Fin n), M.Draws ρ := by
  let := toNormedAlgebra ℚ_[p] L
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  have : IsModuleTopology ℚ_[p] L := isModuleTopologyOfFiniteDimensional
  obtain ⟨b, c, r⟩ := compact_maximal_basis (finBasis ℚ_[p] (ι → L))
    (isCompact_closedBall 0 1)
    (span_eq_top_of_mem_nhds_zero _ (Metric.closedBall_mem_nhds _ zero_lt_one))
  simp only [Metric.mem_closedBall, dist_zero_right] at c r
  exact ⟨_, solve b ⟨c, r⟩ ρ⟩




variable {M : ZpMatRep p G κ} {ρ : G →* Matrix ι ι (integers L)}
  [FiniteDimensional ℚ_[p] L]

/-- Splitting on extension to QpBar. -/
theorem barRep (h : M.Draws ρ) :
    M.barRep.Iso
      (FRep.pi fun σ : L →ₐ[ℚ_[p]] QpBar p =>
        FRep.ofMatrix ((σ.toRingHom.comp (integers L).subtype).mapMatrix.toMonoidHom.comp ρ)) :=
  M.baseChange_qpRep_iso.symm.trans <| (h.iso.baseChange _).trans <|
    (FRep.baseChange_restrictScalars ..).trans <|
      FRep.Iso.pi fun σ => FRep.map_ofMatrix_iso _ σ.toRingHom

private lemma cast_matrix
    {R S R' S' : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    (r : R →+* R') (s : S →+* S') (hr : Function.Surjective r) (n : ℕ)
    (hr' : ∀ x, r x = 0 → (n:R) ∣ x) (hs : (n : S') = 0)
    (f : Matrix ι ι R →+ Matrix κ κ S) :
    ∃ g : Matrix ι ι R' →+ Matrix κ κ S', ∀ x, g (x.map r) = (f x).map s := by
  let b := (s.mapMatrix.toAddMonoidHom.comp f)
  have hh : Function.Surjective (r.mapMatrix (m := ι)).toAddMonoidHom := by
    intro A
    choose z hz using fun i j => hr (A i j)
    exact ⟨Matrix.of z, Matrix.ext hz⟩
  have hk : r.mapMatrix.toAddMonoidHom.ker ≤ b.ker := by
    intro x hx
    choose z hz using fun i j => hr' (x i j) (congrArg (· i j) hx)
    have hx : x = n • Matrix.of z := Matrix.ext fun i j => (hz i j).trans (nsmul_eq_mul _ _).symm
    change b x = 0
    rw [hx, map_nsmul]
    ext
    rw [Matrix.smul_apply, Matrix.zero_apply, nsmul_eq_mul, hs, zero_mul]
  exact ⟨AddMonoidHom.liftOfSurjective _ hh ⟨b,hk⟩,
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨b,hk⟩⟩



variable [NormSMulClass ℚ_[p] L] [LocalFld L]

omit [FiniteDimensional ℚ_[p] L] in
private lemma res (p) [Fact p.Prime] [Algebra ℚ_[p] L] [NormSMulClass ℚ_[p] L] :
    (resChar L).val = p := by
  refine congrArg Subtype.val ((resChar_eq_iff L ⟨p, Fact.out⟩).mpr ?_)
  change ‖(p : L)‖ < 1
  rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap'', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out (p := p.Prime)).one_lt)

theorem forward_mod (h : M.Draws ρ) (n : ℕ) :
    ∃ f : Matrix ι ι (Word L n) →+ Matrix κ κ (ZMod (p^n)),
      ∀ g, f ((ρ g).map (Word.mk n)) = M.red n g := by
  obtain ⟨f, hf⟩ := h.forward
  obtain ⟨e, he⟩ := cast_matrix (Word.mk n) (PadicInt.toZModPow n) Word.mk_surjective
      (p^n) (by
        intro x hx
        simpa [res p] using (Word.mk_eq_iff_dvd.mp (hx.trans (map_zero _).symm)))
      (ZMod.natCast_self _) f
  exact ⟨e, fun g => by rw [he, hf]; rfl⟩

theorem backward_mod (h : M.Draws ρ) (n : ℕ) :
    ∃ f : Matrix κ κ (ZMod (p^n)) →+ Matrix ι ι (Word L n),
      ∀ g, f (M.red n g) = (ρ g).map (Word.mk n) := by
  obtain ⟨f, hf⟩ := h.backward
  obtain ⟨e, he⟩ := cast_matrix (PadicInt.toZModPow n) (Word.mk n)
      (ZMod.ringHom_surjective _) (p^n)
      (by
        intro x hx
        rwa [Nat.cast_pow, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
          RingHom.mem_ker])
      (by simpa [res p] using (Word.pow_eq_zero (K := L) (n := n))) f
  exact ⟨e, fun g => (he _).trans (by rw [hf])⟩

end OAI.ArithmeticGeometry.Langlands.ZpMatRep.Draws
