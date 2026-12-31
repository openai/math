module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refine.RefineWeights
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Thread
import OAI.NumberTheory.Langlands.AG.Tower
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.AG.Op.RightFactor
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.DSpace.DPull

/-!
# Space for refinement

The incidence space is the perfection of an ordinary flag bundle over lattices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refine
open AG _root_.CategoryTheory LatticeModifications Space

section
variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} (s : Step n E)

abbrev moduleOf := latSpace.red p k n s.factor
abbrev bundle := FlagB (moduleOf p k s) (shape s)
abbrev proj := FlagB.π (moduleOf p k s) (shape s)

lemma tower : GrassTower (proj p k s) (s.dim + s.rank.choose 2) := by
  rw [← dim s]
  exact FlagB.tower _ (by rw [total]; exact latSpace.hasRank_red ..)

abbrev incidence := (bundle p k s).perfection p

abbrev flip := perfection.proj p (bundle p k s)
abbrev start := flip p k s ≫ proj p k s

section
variable {p k} {R S : CommAlgCat.{0} k} [PerfectRing R p] [PerfectRing S p]

def raw : (Σ L : Lats p n E R, Flag s L) ≃ bundle p k s R :=
  Equiv.sigmaCongr (Equiv.ofBijective Lats.pt Lats.pt_bijective)
    (fun _ => latSpace.flags s.factor rfl)

lemma map_raw (φ : R ⟶ S) (L : Lats p n E R) (F : Flag s L) :
    (bundle p k s).map φ (raw s ⟨L,F⟩) =
      raw s ⟨_,flagMap s L F φ.hom.toRingHom⟩ :=
  ((flagD _ _).map_eq φ _ _ (Lats.pt_map φ L).symm).mpr
    (latSpace.map_flags _ φ (Lats.pt_map φ L).symm rfl rfl F)

variable [NeZero n]

def strands (L : Lats p n E R) (F : Flag s L) : pair p k [s] (finer s) R :=
  ⟨((coarse s L F).pt,(fine s L F).pt),rfl⟩

private def make (x : incidence p k s R) : pair p k [s] (finer s) R :=
  let q := (raw s).symm ((flip p k s).app x)
  strands s q.1 q.2

private lemma make_raw (x : incidence p k s R) (L : Lats p n E R) (F : Flag s L)
    (h : (flip p k s).app x = raw s ⟨L,F⟩) :
    make s x = strands s L F := by rw [make,h,Equiv.symm_apply_apply]

private lemma make_map (φ : R ⟶ S) (x : incidence p k s R) :
    make s ((incidence ..).map φ x) =
      (pair ..).map φ (make s x) := by
  obtain ⟨⟨L,F⟩,h⟩ := (raw s).surjective ((flip p k s).app x)
  have m := ((flip p k s).naturality φ x)
  rw [← h,map_raw] at m
  rw [make_raw s x L F h.symm,make_raw s _ _ _ m]
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg Chain.pt (map_coarse s L F φ.hom.toRingHom).symm).trans
      (Chain.pt_baseChange _ _)
  · exact (congrArg Chain.pt (map_fine s L F φ.hom.toRingHom).symm).trans
      (Chain.pt_baseChange _ _)
end

variable [Grass.API] [Finite E]

lemma incidence_local : PerfectLocal p (incidence p k s) := by
  have : PerfectLocal p ((latSpace p k n E).perfection p) :=
    PerfectLocal.of_iso p (asIso (perfection.proj ..)).symm
  exact perfectLocal_perfection p (Mosaic.representable_tower (tower p k s))

variable [NeZero n]

attribute [local instance] incidence_local

local instance : Zariski (pair p k [s] (finer s)) := by unfold pair; infer_instance

lemma has_strands : ∃ f : incidence p k s ⟶ pair p k [s] (finer s),
    ∀ (R : CommAlgCat.{0} k) [PerfectRing R p]
      (x : incidence p k s R) (L : Lats p n E R) (F : Flag s L),
    (flip p k s).app x = raw s ⟨L,F⟩ → f.app x = strands s L F := by
  refine ⟨PerfectLocal.lift p (make s) (fun φ => make_map s φ), ?_⟩
  intro R _ x L F h
  exact (PerfectLocal.lift_app ..).trans (make_raw s x L F h)

def pathways := (has_strands p k s).choose

lemma pathways_app {R : CommAlgCat.{0} k} [PerfectRing R p]
    (x : incidence p k s R) (L : Lats p n E R) (F : Flag s L)
    (h : (flip p k s).app x = raw s ⟨L,F⟩) :
    (pathways p k s).app x = strands s L F :=
  (has_strands p k s).choose_spec _ _ _ _ h

lemma pathways_start :
    pathways p k s ≫ pair.fst .. ≫ chain.src .. = start p k s := by
  apply PerfectLocal.hom_ext p
  intro R _ x
  obtain ⟨⟨L,F⟩,h⟩ := (raw s).surjective ((flip p k s).app x)
  rw [comp_app, pathways_app p k s x L F h.symm,start,comp_app,comp_app,← h]
  rfl

end

open Fix Step

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} [NeZero n] {E : Type} [Finite E] [Grass.API] (s : Step n E)

section
variable {p k} {R : CommAlgCat.{0} k} [PerfectRing R p]

omit [Finite E] [Grass.API] [NeZero n] in
lemma raw_h {L : Lats p n E R} (F : Flag s L)
    {x : latSpace p k n E R} (h : L.pt = x) :
    raw s ⟨L,F⟩ = ⟨x,latSpace.flags _ h F⟩ := by subst x; rfl

private lemma pts (L : Lines p n E R) (u : Key s) :
    ∃ t : incidence p k s R,
      (flip p k s).app t =
        ((flagD (moduleOf p k s) (shape s)).pullMap (input ..)).app
          (((splitSlices p k 0 s.factor).flag (grades s u)).app L.pt) ∧
      (pathways p k s ≫ pair.fst ..).app t = (splitChain L (inputIdx s u)).pt ∧
      (pathways p k s ≫ pair.snd ..).app t = (splitChain L (outputIdx s u)).pt := by
  obtain ⟨t,h⟩ := (PerfectEquiv.proj p (bundle p k s) R).2
    (raw s ⟨_,splitFlag L _ (grades s u)⟩)
  refine ⟨t, ?_, ?_⟩
  · refine h.trans ((raw_h s _ (splitMap_pt 0 L).symm).trans ?_)
    rw [splitFlag_apply]
    rfl
  rw [comp_app, comp_app, pathways_app p k s _ _ _ h]
  exact ⟨congrArg Chain.pt (coarse_split ..),congrArg Chain.pt (fine_split ..)⟩
end

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k]
  [FlatAPI k] [GrassChowAPI k] [GrassExpansionAPI k] [ProperCancel (Space k)]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E] [PairProper p k n E]
  [CorrMatrix p k n E] [MatrixFormula p k n E]

theorem realize :
    ∃ α : Corr p k [s] (finer s), Realizes α (refineStep s) := by
  classical
  have t := tower p k s
  have : Zariski (bundle p k s) := (Mosaic.representable_tower t).relZariski.dom
  have : Zariski (incidence p k s) := by unfold incidence; infer_instance
  have b : BEquiv (flip p k s) := ChowModelAPI.proj_equiv ..
  have w := pathways_start p k s
  have hp : BProper (pathways p k s) := .of_comp (by rw [w]; exact b.proper.comp t.proper)
    ((pair.fst_proper p k [s] (finer s)).comp (chain.src_proper ..)).rep
  let β : Op (start p k s) := (flatOp (proj p k s)).thenAs b.op rfl
  have db : β.HasDegree (-((s.dim + s.rank.choose 2 : ℕ) : ℤ)) := by
    rw [← add_zero (-_)]
    exact t.strong.degree.thenAs b.op_degree _
  refine ⟨Corr.ofOp _ w β,realizes_refineStep ?_ ?_⟩
  · convert Corr.ofOp_degree _ w db using 1
    simp
  obtain ⟨K,hK,φ,ι,H⟩ := MatrixFormula.exists_formula (p := p) (k := k) (n := n) (E := E)
  let d := flagD (moduleOf p k s) (shape s)
  have hc (u : Key s) :
      levelStripe (grades s u) (fun i => ι (z ℚ s.factor i)) =
        ι ((grades s u).euler (z ℚ s.factor)) := by
    simp [levelStripe,FlagShape.Level.euler,apply_ite ι]
  intro x I
  rw [← sum_keys]
  apply ι.injective
  rw [map_mul,map_sum]
  refine (H.toLocFormula.pivot db hp w t.proper.rep (.proj p (bundle p k s)) rfl
    (d.pull_square (input ..))
    (s := fun u => (splitSlices p k 0 s.factor).flag (grades s u))
    (e := fun _ => rfl)
    (c := fun u => ι (((grades s u).euler (z ℚ s.factor))⁻¹))
    ?_ _ _ (fun _ _ L u => pts s L u) _ _).trans ?_
  · erw [Op.thenEquiv_post t.proper.rep b,flatOp_base t.flat]
    exact ((H.weight 0 s.factor).flag (w := shape s) (by rw [Fintype.card_fin, total])).reindex
      (grades s).symm (fun i => by rw [Equiv.apply_symm_apply])
      (fun i => by rw [map_inv₀, ← hc, Equiv.apply_symm_apply])
  · simp [apply_ite ι]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refine
