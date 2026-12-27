module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Basis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Gauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cris.PhiEquiv

/-!
# Tight arithmetic support

From a tower needle supported on the singleton, for an SWallet pin,
derive arithmetic support on the singleton. Likewise for calibrated
operators and for inverse Frobenius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Delta.Needle

open _root_.CategoryTheory CategoryTheory Log P4 P2

variable {B : Basin} {p : Nat.Primes} {U : Set ℝ} {X : SWallet B}

/-- Reflection: tighten a rational live entry using plus support of its tower image. -/
private lemma reflect (x : B.R.AQ) (hx : x ∈ SWallet.ringQ B)
    (hy : B.R.af p x ∈ (B.R.paletteFPlus p).live U) :
    x ∈ (B.R.paletteAQ.live U) := by
  let a := physical (B.model.spread B.model.axes)
  let b := physical U
  have e : a ∩ insert 0 b ⊆ b := by
    intro i h
    exact (Set.mem_insert_iff.mp h.2).resolve_left fun he => zero_notMem_physical _ (he ▸ h.1)
  refine (B.R.af_mem_paletteF p x).mp ((B.R.paletteF p).mono e ?_)
  rw [B.R.paletteF_inter p]
  exact ⟨(B.R.af_mem_paletteF p x).mpr hx, B.R.paletteFPlus_le p _ hy⟩

private lemma of_tower (f : X ⟶ X)
    (h : ∀ i j, Wallet.tower p ((SWallet.free B).map f) i j ∈ (B.R.paletteFPlus p).live U) :
    f.hom.raw.over (B.R.paletteAQ.live U) :=
  fun i j => reflect _ (f.hom.raw_over i j) (h i j)

private lemma product {R : Type*} [Ring R] {S : Subring R}
    {m n k : Type} [Fintype n] {A : Matrix m n R} {B : Matrix n k R}
    (a : ∀ i j, A i j ∈ S) (b : ∀ i j, B i j ∈ S) (i j) :
    (A * B) i j ∈ S :=
  S.sum_mem (fun _ _ => S.mul_mem (a ..) (b ..))

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : Needle p ((SWallet.free B).obj X) ι}

lemma tight_obj (h : n.Local U) :
    X.back.raw.over (B.R.palette.live U) := by
  have ht := of_tower (p := p) (U := U) (𝟙 X) (by rw [(SWallet.free B).map_id, ← n.cr]; exact product h.1 h.2)
  intro i j
  exact B.R.aAQ_mem_aqSupport.mp (ht i j)

lemma tight_of_reads (h : n.Local U) (f : X ⟶ X) {A}
    (hf : n.Reads ((SWallet.free B).map f) A) :
    f.hom.raw.over (B.R.paletteAQ.live U) := by
  apply of_tower (p := p)
  rw [hf]
  exact product (product h.1 (fun _ _ => (B.R.FsupportPlus _ _).algebraMap_mem _)) h.2

end
end BSD.P5.Delta.Needle

namespace BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory Log P4 P2

variable {s : Setting} {X : s.SA}

/-- Tight-support arithmetic rings. -/
abbrev Setting.orbit (s : Setting) : Set ℝ := s.B.model.spread {s.spare}
abbrev Setting.orbitA (s : Setting) := s.R.palette.live s.orbit
abbrev Setting.orbitQ (s : Setting) := s.R.paletteAQ.live s.orbit

namespace Compass
variable {phi : X ⟶ X} {op : s.J → (X ⟶ X)}

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : Needle s.p (s.report.obj X) ι}

private lemma of_inverse (h : n.Local s.orbit) (b : Module.Basis ι ℚ_[s.p] s.V)
    (hf : n.Reads (s.report.map phi) (LinearMap.toMatrix b b s.φ))
    (g : X ⟶ X) (w : phi ≫ g = 𝟙 X) :
    g.hom.raw.over s.orbitQ := by
  let e : s.V ≃ₗ[ℚ_[s.p]] s.V := Common.Hodge.Cris.phiEquiv _ _
  have d : s.φ * e.symm.toLinearMap = (1 : s.Endo) :=
    LinearMap.ext fun x => e.apply_symm_apply x
  refine Needle.tight_of_reads h g (A := LinearMap.toMatrix b b e.symm.toLinearMap) ?_
  rw [n.reads_iff] at hf ⊢
  apply left_inv_eq_right_inv (a := n.encode (End.coeEnd (s.report.map phi)))
  · rw [← map_mul, ← End.coeEnd_comp, ← Functor.map_comp, w, s.report.map_id,
      End.coeEnd_id, map_one]
  · rw [hf, ← Matrix.map_mul, ← LinearMap.toMatrix_mul, d, LinearMap.toMatrix_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)

end

/-- The pin presentation (integral), Frobenius, coefficient actions,
and any available inverse Frobenius, all supported on the singleton. -/
theorem tight (h : Compass s (s.report.obj X) (s.report.map phi)
      (fun a => s.report.map (op a))) :
    X.back.raw.over s.orbitA ∧
    phi.hom.raw.over s.orbitQ ∧
    (∀ a, (op a).hom.raw.over s.orbitQ) ∧
    ∀ g : X ⟶ X, phi ≫ g = 𝟙 X → g.hom.raw.over s.orbitQ := by
  let b := Module.finBasis ℚ_[s.p] s.V
  obtain ⟨n, hn, f, o⟩ := h b
  exact ⟨Needle.tight_obj hn, Needle.tight_of_reads hn _ f, fun a => Needle.tight_of_reads hn _ (o a), of_inverse hn b f⟩

end Compass
end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
