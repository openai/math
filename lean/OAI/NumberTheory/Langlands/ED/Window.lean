module

public import OAI.NumberTheory.Langlands.ED.FramedLaw
public import OAI.NumberTheory.Langlands.AG.QC.Generated
public import OAI.NumberTheory.Langlands.AG.QC.Pow
import OAI.NumberTheory.Langlands.AG.QC.Line.PowIso

/-!
# Arbitrary projective coordinates in the width-line dictionary
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Window
@[expose] public section

open CategoryTheory AG LineData

variable [Curve] [OriginData] [LineData]
variable {d : Type} [Fintype d]

abbrev Aperture (x : d → GaussRat) (V : Width d) (M : QC.Line E) :=
  (M.pull (TE.eval x)).sheaf ≅ (L V).sheaf

lemma aperture (x : d → GaussRat) (n : ℕ) :
    Nonempty (Aperture x (n • Width.sq x) (theta.pow n)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_smul,QC.Line.pow_zero]
    exact ⟨unitIso d⟩
  | succ n ih =>
    obtain ⟨i⟩ := ih
    rw [Nat.cast_succ,add_smul,one_smul]
    refine ⟨(QC.pull (TE.eval x)).mapIso (theta.powAddIso n 1).symm ≪≫
      QC.tensorIso i (evalIso x) ≪≫ mulIso _ _⟩

variable [Division] [Realize]
variable {x : d → GaussRat} {V : Width d} {M : QC.Line E} (u : Aperture x V M)

/-- View a section in division geometry. -/
def shutter (s : M.sheaf.Sec) : Division.Arrow 0 V :=
  realize.symm ((unitIso d).inv ≫ (QC.pull (TE.eval x)).map s.hom ≫ u.hom)

variable [FramedLaw]
variable {k : Type} [Field k] [Algebra K0 k] {R : Type} [CommRing R] [Algebra k R]
variable (p : Framed k d R)

/-- Pullback section coefficients are section values, in a common frame
(which needn't be chosen in advance). -/
lemma snapshot :
    ∃ e : M.Frame ((TE.eval x).app p.point),
      ∀ s : M.sheaf.Sec, p.eval (shutter u s) = e.coeff (s.eval _) := by
  obtain ⟨b,h⟩ := p.point_matches
  let f : (QC.Line.one (TE d)).Frame p.point :=
    (b 0).transport (unitIso d).symm
  let c := (QC.Line.Frame.one p.point).ratio f
  let g : (M.pull (TE.eval x)).Frame p.point := (b V).transport u.symm
  refine ⟨(g.unpull (TE.eval x)).scale c⁻¹,fun s => ?_⟩
  rw [h, shutter, LinearEquiv.apply_symm_apply, QC.Line.Frame.coeff_scale, inv_inv]
  change g.coeff ((s.hom.app _ f.vec)) = _
  rw [QC.Sec.hom_app]
  exact g.coeff_smul _ _

lemma span {ι : Type} {s : ι → M.sheaf.Sec} (h : QC.Generates s) :
    Ideal.span (Set.range (fun i => p.eval (shutter u (s i)))) = (⊤ : Ideal R) := by
  obtain ⟨e,eq⟩ := snapshot u p
  apply top_unique
  intro z _
  obtain ⟨m,hm⟩ := e.coeffL.surjective z
  change e.coeff m = _ at hm
  rw [← hm]
  clear hm
  induction m using h.induction with
  | mem i => exact Ideal.subset_span ⟨i,eq _⟩
  | zero => rw [e.coeff_zero]; exact Ideal.zero_mem _
  | add a b ha hb => rw [e.coeff_add]; exact add_mem ha hb
  | smul r a ha => rw [e.coeff_smul]; exact Ideal.mul_mem_left _ _ ha

end
end OAI.NumberTheory.Langlands.ED.Window
