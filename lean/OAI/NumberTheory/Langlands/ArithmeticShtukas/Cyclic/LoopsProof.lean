module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ScopeBuild
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassFormula
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelNormalization.Panel
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.GrassExpansion
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.RetraceProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial.DialReturn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial.DialEval
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial.DialBasin
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refine.RefineSpace
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Extension
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.SatakeAction
import OAI.NumberTheory.Langlands.Satake.Dual

/-!
# Geometric loops
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG Space LatticeModifications MarkCH

open Satake in
private lemma symmetric_reps {n r : ℕ} {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [LocalFld K] (c : Cell n K r) :
    ∃ b : MGL n K, b.val.transpose = b.val ∧ colLattice b = c.lattice ∧
      c.rep⁻¹ * b ∈ MGL.maxK n K := by
  obtain ⟨p,rfl⟩ := param.surjective c
  let b := triangular p * (echU p).transpose
  have e : colLattice b = (param p).lattice := by
    rw [← lattice_triangular]
    symm
    apply colLattice_of_mem
    unfold b
    rw [inv_mul_cancel_left]
    exact MGL.transpose_mem_maxK_ultra (echU_mem_maxK p)
  refine ⟨b,?_,e,inv_mul_mem ((param p).colLattice_rep.trans e.symm)⟩
  let x := (echU p).val
  let d := (step K p.1.val).val
  change (x * d * x.transpose).transpose = x * d * x.transpose
  have hd : d.transpose = d := Matrix.diagonal_transpose _
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hd,mul_assoc]

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {p : Nat.Primes} (l : Atlas F p n)

open Classical

private lemma rise_eq (v : AbovePrime F p) (a b : MGL n v.1.Comp)
    (h : a⁻¹ * b ∈ MGL.maxK _ _) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : l.J →* Module.End ℂ V) (m : V) (hm : Stable l ρ m) :
    ρ (l.rise (Pi.mulSingle v b)) m = ρ (l.rise (Pi.mulSingle v a)) m := by
  let x := l.rise (Pi.mulSingle v a)
  let y := l.rise (Pi.mulSingle v b)
  have z : x⁻¹ * y ∈ J.unit _ _ _ _ := by
    rw [← l.unit,map_mul,map_inv]
    unfold x y
    rw [ContinuousMulEquiv.symm_apply_apply,ContinuousMulEquiv.symm_apply_apply]
    simp only [MGL.AtPrime.maxK,Subgroup.mem_pi,Set.mem_univ,forall_true_left]
    intro u
    by_cases e : u = v
    · subst u; simpa using h
    · simp [Pi.mulSingle_eq_of_ne e]
  change ρ y m = _
  rw [← mul_inv_cancel_left x y,map_mul,Module.End.mul_apply,hm _ z]

open Fix

variable [Grass.API]
  [ChowBM (Base p)]
  [Biv (Space (Base p))]
  [Orientation (Base p)]
  [ChowModelAPI (Base p)]
  [GrassChowAPI (Base p)]
  [GrassExpansionAPI (Base p)]
  [OpDetectAPI (Base p)]
  [AffineHomotopyAPI (Base p)]
  [BMLaws (Space (Base p))]
  [ProperCancel (Space (Base p))]
  [ChainOrientation p.val (Base p) n l.Emb]
  [ChainOrientationLaws p.val (Base p) n l.Emb]
  [PanelNormalization p.val (Base p) n l.Emb]
  [PairProper p.val (Base p) n l.Emb]
  [CorrMatrix p.val (Base p) n l.Emb]
  [CorrMatrixLaws p.val (Base p) n l.Emb]
  [MarkActionLaws p.val (Base p) n l.Emb]
  [MatrixFormula p.val (Base p) n l.Emb]
  [Good (pt (Base p))]

theorem loops [FlatBasic (Base p)] : GeometricLoops l := by
  intro σ r A t
  let d : Dial p.val (Base p) n l.Emb l.perm := ⟨r,σ,A,t⟩
  refine ⟨d.opener.make,d.closer.take,
    cupReal n l.Emb p.val (Base p) A t.down,
    t.realizes_cap t.next (track_retrace_loc p.val (Base p) t t.next),?_⟩
  intro W _ _ ρ m hm
  obtain ⟨g,hg⟩ := Dial.root_scope l d
  choose b hs hb hk using fun c : Satake.Cell n (l.above d.σ).1.Comp d.r => symmetric_reps c

  have hit := d.strike g g.bijective (fun _ => d.basin_all _)
  let j c := l.rise (Pi.mulSingle (l.above d.σ) (b c))
  refine (d.hit_loop ρ m g j hit (fun c => hg c (b c)
    (Plane.stamp c _ _ (hb c) (hs c) _ (Dial.res_zero l d.σ)))).trans ?_
  exact congrArg (std ρ) (Finset.sum_congr rfl fun c _ =>
    rise_eq l (l.above d.σ) c.rep _ (hk c) ρ m hm)

variable [ChowPointAPI (Base p)]
  [FlatAPI (Base p)]
  [CorrMatrixFrob p.val (Base p) n l.Emb]
  [Crossing p.val (Base p) n l.Emb]
  [CrossingLaws p.val (Base p) n l.Emb]

theorem action [NeZero n] : CyclicAction l := by
  refine buildCyclicAction l generationQ actionExtension satakeAction ?_ ?_ (loops l)
  · intro σ
    exact ⟨_,cupReal _ _ _ _ _ (fun j => by
      obtain rfl : j = ⟨0,Nat.zero_lt_one⟩ := @Subsingleton.elim (Fin 1) _ _ _
      rfl)⟩
  · intro s
    exact Refine.realize ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
