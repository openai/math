module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.ChartGlue
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.MVCut

/-! # Tangent interpretation of OH -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {X : Scheme.{0}} (M : AGp X) [Smooth M.alg.π]
  {R S : Type} [CommRing R] [CommRing S] (s : X.pt R) [IsOpenImmersion s.hom]

abbrev TO := OH M.lieBundle s.hom.opensRange

lemma lands : s.Lands s.hom.opensRange := fun x _ => ⟨x,rfl⟩

def toc : TO M s ≃+ M.Tan s :=
  ((M.lieBundle.hZeroOnSec _).symm.trans <|
    AddEquiv.ofBijective (M.lieBundle.secPt s (lands s)).toAddMonoidHom
      (M.vb_lieBundle.fp.qc.bijective_secPt s (lands s) rfl)).trans
        (M.tanEquiv s).toAddEquiv.symm

lemma toc_eq (x) :
    M.tanEquiv s (toc M s (M.lieBundle.hZeroOnSec _ x)) =
      M.lieBundle.secPt s (lands s) x := by
  simp [toc]
  rfl

variable {s} {t : X.pt S} [IsOpenImmersion t.hom]

lemma toc_res (φ : R →+* S) (e : s.map φ = t) (i : t.hom.opensRange ≤ s.hom.opensRange)
    (x : TO M s) :
    toc M t (rOH M.lieBundle i x) = M.tanMap φ e (toc M s x) := by
  obtain ⟨x,rfl⟩ := (M.lieBundle.hZeroOnSec _).surjective x
  have eqn : rOH M.lieBundle i (M.lieBundle.hZeroOnSec _ x) =
      M.lieBundle.hZeroOnSec _ (M.lieBundle.res i.hom x) :=
    M.lieBundle.resH_hZeroOn _ _
  apply (M.tanEquiv t).injective
  rw [eqn,toc_eq,AGp.tanEquiv_tanMap,toc_eq,ModSh.ptMap_secPt,ModSh.secPt_res]

variable (p : ℕ) [Fact p.Prime]

instance (v) : IsOpenImmersion (pp p v).hom := by
  change IsOpenImmersion (ProjectiveLine.ofPoly ..); infer_instance

instance : IsOpenImmersion (tt p).hom :=
  inferInstanceAs (IsOpenImmersion (Line.j p))

abbrev UP (v) := (pp p v).hom.opensRange
abbrev UT := (tt p).hom.opensRange

lemma UP_eq (v) :
    UP p v = ProjectiveLine.chart (Sp (ZMod p)) (Line.idx v) :=
  ProjectiveLine.opensRange_ofPoly ..

lemma UT_eq : UT p = UP p false ⊓ UP p true := by
  rw [UP_eq,UP_eq]
  exact TopologicalSpace.Opens.ext (Line.range_j p)

lemma UT_le (v) : UT p ≤ UP p v := by rw [UT_eq]; cases v <;> simp

lemma cover_UP : ⊤ ≤ UP p false ⊔ UP p true := by
  rw [UP_eq,UP_eq]
  intro x _
  by_cases h : x ∈ ProjectiveLine.chart (Sp (ZMod p)) (Line.idx true)
  · exact Or.inr h
  · rw [(Line.notMem_chart p x false).mp h]
    exact Or.inl (Line.endpt_mem p false)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
