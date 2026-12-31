module
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

public import OAI.NumberTheory.Langlands.AG.Wing.Swipe
public import OAI.NumberTheory.Langlands.AG.Wing.Flash
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions

/-! # Cycles cut by powers of a coordinate -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

open AffSpace

variable {k : Type} [Field k] {X : Space k}

def stub (X : Space k) : X ⟶ AffSpace X Unit := lift (𝟙 X) (fun _ => 0)

lemma cuts_stub : Cuts (coord X ()) (stub X) where
  mono := (Space.mono_iff_injective _).mpr fun _ _ _ e => congrArg Prod.fst e
  factors f := by
    refine ⟨?_, fun e => ⟨f ≫ π X Unit, Space.hom_ext fun _ x =>
      Prod.ext rfl (funext fun | () => congrArg (·.eval x) e.symm)⟩⟩
    rintro ⟨g, rfl⟩; rfl

lemma nib_stub {d} (h : Body X d) : Nib (coord X ()) (stub X) d := by
  let j := totalLift (M := unit X) (π X Unit) (coord X ())
  have : IsIso j := (isIso_iff_bijective j).mpr fun A => by
    refine ⟨?_, fun y => ⟨(y.1, fun _ => y.2), rfl⟩⟩
    rintro ⟨x, v⟩ ⟨y, w⟩ e
    obtain rfl : x = y := congrArg Sigma.fst e
    exact Prod.ext rfl (funext fun | () => (Sigma.mk.inj e).2.eq)
  exact ⟨_, h, Line.one X, _, 𝟙 _, j, .of_isIso _, .of_isIso _, ⟨stub X, rfl⟩, Iso.refl _, rfl⟩

lemma zeros_pow (s : (unit X).Sec) (n : ℕ) (h : 0 < n) :
    (s ^ n).zeroSet = s.zeroSet := by
  ext x
  induction x using Pt.inductionField
  rw [Sec.zeroSet_field, Sec.zeroSet_field, Sec.eval_pow, pow_eq_zero_iff h.ne']


variable [ChowBM k] [Biv (Space k)] [Orientation k] [FlatAPI k]
    [TotalChowAPI k] [EulerOnAPI k]

lemma cut_pow [Good X] [CycleAPI k] {d : ℤ} (s : (unit X).Sec) {z : Cy X}
    (hz : z ∈ Cy.graded X d) (hs : s.zeroSet ⊆ dimLE X (d-1)) {n : ℕ} (hn : 0 < n) :
    Cy.eCut (s ^ n) z = (n : ℚ) • Cy.eCut s z := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h : (unit X).HasRank 1 := (Line.one X).isLine
    have hi : (s ^ n).zeroSet ⊆ dimLE X (d-1) := (zeros_pow s n hn).symm ▸ hs
    have e : s ^ (n+1) = ((s ^ n).tensor s).map (tensorLid (unit X)).hom := by
      rw [pow_succ]; rfl
    rw [e, Cy.eCut_iso (tensorLid (unit X)) (((Line.one X).mul (Line.one X)).isLine)
      h _ hz, Cy.eCut_tensor h h hz, ih, Nat.cast_succ, add_smul, one_smul]
    · exact (Cy.regular_iff hz).mpr (Set.inter_subset_right.trans hi)
    · exact (Cy.regular_iff hz).mpr (Set.inter_subset_right.trans hs)
    · rw [Sec.zeroSet_tensor, Nat.cast_one]
      exact Set.inter_subset_right.trans (Set.union_subset hi hs)

variable [FlatCyclesAPI k] [ChowModelAPI k] [QPFlatAPI k] [AmpleAPI]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
open perfection (proj)

/-- Choose a single full cycle upstairs, by transport along a
perfect equivalence to the affine-line model, with prescribed cuts. -/
lemma calibrated {T : Space k} {d : ℕ} (hx : Plain X d) (ht : PerfectQP T)
    {f : T ⟶ AffSpace X Unit} (hf : PerfectEquiv p f)
    (i : X.perfection p ⟶ T) (e : i ≫ f = proj p X ≫ stub X) :
    PreirreducibleSpace T.Pt ∧
    ∃ z : Cy T, Full z (d+1) ∧ ∀ (n : ℕ), 0 < n →
      Cy.eCut (((coord X ()) ^ n).pull f) z =
        (n : ℚ) • Cy.push i (Cy.fundPerf p X) := by
  have P : Plain (AffSpace X Unit) (d+1) := by simpa using hx.aff Unit
  have := P.preirr
  have j := hf.isHomeomorph
  refine ⟨j.isOpenEmbedding.preirreducibleSpace, ?_⟩

  have : Good T := by
    obtain ⟨_, _, ⟨g⟩⟩ := ht.exists_model p
    exact (BRep.iso g.hom).source
  have := P.body.good
  have := hx.body.good
  have h := (bequiv_of_model hf).proper
  have a := cuts_stub (X := X)
  have b := (a.closed (L := Line.one _)).bproper
  have hi : BProper i := BProper.of_comp (e.symm ▸ (proj_prop p).comp b) h.rep

  obtain ⟨z, _, hz⟩ : Cy.fund (AffSpace X Unit) ∈ (Cy.supported Set.univ).map (Cy.push f) := by
    rw [Cy.push_supported_eq h j.injective, Set.image_univ, j.surjective.range_eq]
    exact Cy.supported_univ
  have F := P.body.full
  have hz' : Full z (d+1) :=
    ⟨(Cy.push_graded_iff h j.injective ..).mp (hz.symm ▸ F.graded),
      by rw [Cy.carrier_eq_push h j.injective, hz, F.carrier]; rfl,
      (Cy.push_nonneg_iff h j.injective ..).mp (hz.symm ▸ F.nonneg)⟩
  refine ⟨z, hz', fun n hn => ?_⟩
  have bd : (coord X ()).zeroSet ⊆ dimLE _ (((d+1:ℕ) : ℤ)-1) := by
    rw [a.range, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact hx.body.bound _
  apply Cy.push_injective h j.injective
  have u : (unit (AffSpace X Unit)).HasRank 1 := (Line.one _).isLine
  rw [map_smul, ← Cy.push_comp hi h, e, Cy.push_comp (proj_prop p) b,
    Cy.push_fundPerf, ← Cy.eCut_push_of h u _ hz'.graded isClosed_univ Cy.supported_univ,
    hz, cut_pow _ F.graded bd hn]
  · erw [Nib.cut (K := Line.one _) P.body hx.body a (nib_stub hx.body)]
  · rw [Set.univ_inter, zeros_pow _ _ hn, Nat.cast_one]
    exact bd

end OAI.NumberTheory.Langlands.AG.Wing
