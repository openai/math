module
import OAI.NumberTheory.Langlands.BZ.WhScale
import OAI.NumberTheory.Langlands.BZ.ExponentBasic
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Statement
public import OAI.NumberTheory.Langlands.FiniteRS.Crossing
import OAI.NumberTheory.Langlands.BZ.ProductDiagram
import OAI.NumberTheory.Langlands.BZ.ProductTwist
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.BZ.SegmentBasic

/-!
# Standard modules

Compatibility properties of the notation `Standard`, via BZ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable {m n : ℕ} {π : SmRep (MGL n K)} {x : Irr K}

abbrev Descending (l : List (Seg K)) : Prop :=
  l.Pairwise (fun s t => t.exp ≤ s.exp)

abbrev moduleList (l : List (Seg K)) :=
  induce (l.map Seg.st)

variable [CrossingInput]

lemma Standard.quot (hx : Standard π x) (y : Irr K) : y.QuotOf π ↔ y = x := by
  obtain ⟨l,e,h,iso⟩ := hx
  rw [iso.quotOf_iff, y.quotOf_induce_st_iff h, ← e, Irr.blocks_injective.eq_iff]

lemma Standard.rank (hx : Standard π x) : x.rank = n :=
  ((hx.quot x).mpr rfl).rank

lemma list_standard (l : List (Seg K)) (hl : Descending l) :
    Standard (moduleList l) (Irr.ofBlocks ↑l) :=
  ⟨l, Irr.blocks_ofBlocks _, hl, .refl _⟩


omit [CrossingInput] in
lemma Standard.hiso (hx : Standard π x) {σ : SmRep (MGL m K)}
    (h : HIso π σ) : Standard σ x := by
  obtain ⟨l,e,d,i⟩ := hx
  exact ⟨l,e,d,h.symm.trans i⟩

lemma exists_standard (x : Irr K) :
    ∃ π : SmRep (MGL x.rank K), Standard π x := by
  obtain ⟨l,h,d⟩ := Seg.exists_descending x.blocks
  have hl : Standard (moduleList l) x := ⟨l,h.symm,d,.refl _⟩
  exact ⟨_,hl.hiso (.cast hl.rank.symm _)⟩

lemma Standard.length (hx : Standard π x) : π.FiniteLength := by
  obtain ⟨l,_,_,i⟩ := hx
  exact i.finiteLength_iff.mpr (finiteLength_induce _)

lemma Standard.central (hx : Standard π x) : HasCentral π x.central := by
  obtain ⟨χ,c⟩ : ∃ χ, HasCentral π χ := by
    obtain ⟨l,_,_,i⟩ := hx
    obtain rfl := i.rank
    exact ⟨_,(hasCentral_induce _).of_iso i.symm.same⟩
  obtain ⟨r,f,hf⟩ := (hx.quot x).mpr rfl
  subst n
  rw [x.central_eq (c.of_surjective f hf)]
  exact c


lemma Standard.dual (hx : Standard π x) : Standard (π.pull diagramₜ) x.dual := by
  obtain ⟨l,h,d,i⟩ := hx
  refine ⟨(l.map Seg.dual).reverse,?_, ?_, ?_⟩
  · simp [x.blocks_dual,h]
  · simpa [List.pairwise_reverse,List.pairwise_map]
  · obtain rfl := i.rank
    refine (HIso.of_isIso (i.same.pull diagramₜ)).trans ((diagram_induce _).trans ?_)
    have cong {a b : List (Irr K)} (e : a = b) : HIso (induce a) (induce b) := by subst b; exact .refl _
    apply cong
    simp [List.map_map,Function.comp_def, Seg.dual_st]


lemma growth_length (hπ : π.FiniteLength) (m : ℕ) : ∃ c, Growth π m c := by
  suffices ∀ᶠ c in (atTop : Filter ℝ), ∀ a : Fin (n+1),
      0 < a.val → StepProperty π a.val (n-a.val) (by omega) c by
    obtain ⟨c,hc⟩ := this.exists
    refine ⟨c,growth_of_step fun a b h ha _ => ?_⟩
    obtain rfl : b = n-a := by omega
    exact hc ⟨a,by omega⟩ ha
  rw [eventually_all]
  rintro ⟨a,ha⟩
  rw [eventually_all]
  intro pos
  change 0 < a at pos
  obtain ⟨p,hp,e⟩ := exists_aeval_jacquet a (n-a) (by omega) hπ (uniformizer K)
  have hq : (1:ℝ) < resCard K := by exact_mod_cast one_lt_resCard K
  obtain ⟨C,hc⟩ := (p.roots.toFinset.finite_toSet.image (‖·‖)).bddAbove
  have tend : Tendsto (fun c : ℝ => (resCard K:ℝ) ^ (a*c)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one _ hq).comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [tend.eventually (eventually_ge_atTop C)] with c he
  refine ⟨p,hp.ne_zero,fun z hz => (hc ?_).trans he, fun v => ?_⟩
  · exact Set.mem_image_of_mem _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp.ne_zero).mpr hz))
  · rw [jacquetProj_aeval,e]; rfl


lemma Standard.hiso_unlinked (hx : Standard π x) (hg : x.Generic) : HIso π x.rep := by
  obtain ⟨l,h,_,i⟩ := hx
  obtain ⟨hi,e⟩ := PairwiseUnlinked.induce_st (l:=l) (h ▸ hg.unlinked)
  have hh : Irr.ofBlocks (Multiset.ofList l) = x := by rw [← h,x.ofBlocks_blocks]
  exact i.trans (((HIso.ofRep hi).symm).trans ((HIso.rep_rep ..).mpr (e.trans hh)))

variable {ψ : AddCharacter K}

abbrev Line (ψ : AddCharacter K) (π : SmRep (MGL n K)) : Prop :=
  ∃ L : wh ψ π, IsBasis L

lemma Line.of_generic (hg : x.Generic) (hψ : ψ ≠ 1) : Line ψ x.rep :=
  Generic.basis ⟨hψ,x.irred,(Irr.generic_iff hψ).mp hg⟩

lemma Line.iso {σ : SmRep (MGL m K)} (h : Line ψ π) (i : HIso π σ) : Line ψ σ := by
  obtain rfl := i.rank
  obtain ⟨f⟩ := i.symm.same
  obtain ⟨L,hL⟩ := h
  let e := LinearEquiv.ofBijective (whPull ψ f.toHom)
    ⟨whPull_injective _ f.surjective,whPull_surjective _ _ f.injective⟩
  exact ⟨e L,hL.char,e.injective.ne hL.ne |>.trans_eq (map_zero e),
    e.symm.finrank_eq.trans hL.rank⟩


omit [LocalFld K] [IsUltrametricDist K] [CrossingInput] in
lemma basis_mem {L : wh ψ π} (h : IsBasis L) {W} (hw : W ∈ Whittaker ψ π) :
    ∃ v, whFn L v = W := by
  rwa [← whFn_range L (fun M => (h.prop M).imp fun _ => Eq.symm)] at hw

lemma nil_line (hψ : ψ ≠ 1) : Line ψ (moduleList (K:=K) []) := by
  have h := list_standard (K:=K) [] List.Pairwise.nil
  have g := Irr.ofBlocks_generic (m:=Multiset.ofList ([] : List (Seg K))) (by simp)
  exact (Line.of_generic g hψ).iso (h.hiso_unlinked g).symm

end OAI.NumberTheory.Langlands.FiniteRS.GCD
