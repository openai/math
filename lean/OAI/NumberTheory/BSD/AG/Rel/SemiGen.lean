module
public import OAI.NumberTheory.BSD.AG.Rel.Semi
public import OAI.NumberTheory.BSD.AG.Rel.SemiInterp
public import OAI.NumberTheory.BSD.AG.VB.Section
public import OAI.NumberTheory.BSD.AG.Rel.ShapeDetect
import OAI.NumberTheory.BSD.AG.Rel.SemiCalc
import OAI.NumberTheory.BSD.AG.Pos.Generated
import OAI.NumberTheory.BSD.AG.VB.Detect
import OAI.NumberTheory.BSD.AG.VB.Pi

/-!
# Generation via interpolation and trace

Given section trace along multiplication, interpolate at an isolated
point of the fiber then trace down.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

/-- Test for generation on a compact space using evaluation surjectivity. -/
theorem DetectClosed.generated_of_eval {X : Space} [CompactSpace (Point X)]
    {s} (hs : DetectClosed s) {E : VB X}
    (h : ∀ p ∈ s, Function.Surjective (E.eval p)) : E.Generated := by
  let U (t : E.ι → E.Γ) := {p | VB.Spans t p}
  have ho (t) : IsOpen (U t) := by
    unfold U
    simp only [VB.spans_iff_ofCols]
    exact VB.Hom.isOpen_surjective _
  have hc : Set.univ ⊆ ⋃ t, U t := by
    apply hs.subset isOpen_univ (isOpen_iUnion ho)
    rintro p ⟨-,hp⟩
    choose t ht using fun i : E.ι => h p hp (Pi.basisFun p.R E.ι i)
    refine Set.mem_iUnion.mpr ⟨t,?_⟩
    unfold U
    rw [Set.mem_ofPred_eq, VB.Spans, funext ht]
    exact (Pi.basisFun p.R E.ι).span_eq
  obtain ⟨A,hA⟩ := isCompact_univ.elim_finite_subcover U ho hc
  apply VB.Generated.join (fun t : A => t.val)
  intro p
  obtain ⟨t,ht,hp⟩ := Set.mem_iUnion₂.mp (hA (Set.mem_univ p))
  exact ⟨⟨t,ht⟩,hp⟩

end OAI.NumberTheory.BSD.AG

namespace OAI.NumberTheory.BSD.C11.AuxGeom.SemiCalc

open AG
open scoped AuxFast Matrix

local notation "Mat" R:max => Matrix (Fin 2) (Fin 2) R
local notation "μ" n:max => (n • Map.id : Map surf surf)
local notation "k" => Kalg
local notation "pt" => surf.point

variable {E F : VB surf.sp} {A : Mat ℝ} {L : Line surf.sp} {B : Mat ℤ} {n : ℕ}

/-- Input: trace formula on fibers of multiplication. -/
@[expose] def Trace : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (E : VB surf.sp) (s : (E.pull (μ n).hom).Γ),
    ∃ t : E.Γ, ∀ (y : surf.K) {ι : Type} [Fintype ι] (x : ι → surf.K),
      Fintype.card ι = (n^2)^2 → Function.Injective x → (∀ i, n • x i = y) →
      E.eval (pt y) t = ∑ i, ((E.pull (μ n).hom).eval (pt (x i)) s : E.ι → k)

/-- Can interpolate an arbitrary value at p, isolated in its multiplication fiber. -/
private def Isolated (n : ℕ) (p : surf.K) (E : VB surf.sp) : Prop :=
  ∀ v, ∃ s : E.Γ, E.eval (pt p) s = v ∧
    ∀ q, n • q = n • p → q ≠ p → E.eval (pt q) s = 0

variable {p : surf.K}

private theorem Isolated.iso (h : Isolated n p E) (e : E ≃ᵥ F) : Isolated n p F := by
  intro v
  obtain ⟨w,rfl⟩ := (e.fiber (pt p)).surjective v
  obtain ⟨s,hs,z⟩ := h w
  refine ⟨e.hom.Γ s,?_,?_⟩
  · rw [VB.Hom.eval_Γ,hs]; rfl
  · intro q hq hne
    rw [VB.Hom.eval_Γ,z q hq hne,map_zero]

private theorem Isolated.pi (h : Isolated n p E) (r : ℕ) :
    Isolated n p (VB.pi (fun _ : Fin r => E)) := by
  intro v
  choose s hs z using fun i => h (VB.piFiber _ _ v i)
  refine ⟨(VB.piΓEquiv _).symm s,?_,?_⟩
  · rw [VB.piΓEquiv_symm_eval,funext hs,LinearEquiv.symm_apply_apply]
  · intro q hq hne
    have z' : (fun i => E.eval (pt q) (s i)) = 0 := funext fun i => z i q hq hne
    rw [VB.piΓEquiv_symm_eval,z',map_zero]

variable [CurveRR]

private theorem roots (hn : 0 < n) (y : M.K) :
    ∃ S : Finset M.K, S.card = n^2 ∧ ∀ x, x ∈ S ↔ n • x = y := by
  obtain ⟨S,hS,e⟩ := CurveRR.roots (show (n : ℤ) ≠ 0 by omega) y
  exact ⟨S, by exact_mod_cast hS, by simpa using e⟩

private theorem desc (tr : Trace) (hn : 0 < n)
    (h : ∀ p, Isolated n p (E.pull (μ n).hom)) (y : surf.K) :
    Function.Surjective (E.eval (pt y)) := by
  intro v
  obtain ⟨S,hS,e⟩ := roots hn (y 0)
  obtain ⟨T,hT,e'⟩ := roots hn (y 1)
  let x (i : S × T) : surf.K := ![i.1.val,i.2.val]
  have card : Fintype.card (S × T) = (n^2)^2 := by simp [hS,hT,sq]
  have inj : Function.Injective x := by
    intro i j e
    exact Prod.ext (Subtype.ext (congrFun e 0)) (Subtype.ext (congrFun e 1))
  have ex (i) : n • x i = y := by
    funext a
    fin_cases a
    · exact (e _).mp i.1.property
    · exact (e' _).mp i.2.property
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (S × T) by rw [card]; positivity)
  obtain ⟨s,hs,z⟩ := h (x i) v
  obtain ⟨t,ht⟩ := tr n hn E s
  refine ⟨t,(ht y x card inj ex).trans ?_⟩
  rw [Fintype.sum_eq_single i]
  · exact hs
  · intro j hj
    exact z _ ((ex j).trans (ex i).symm) (inj.ne hj)

variable [Curve.CubeAPI] [Curve.CoordAPI] [Curve.ThetaAPI]
variable [SurfaceRR]

private theorem isolated (hn : 0 < n) (hL : Form L B) (pos : (B - n^2 • 1).PosDef) :
    Isolated n p L.vb := by
  intro v
  obtain ⟨S,hS,e⟩ := roots hn (n • p 0)
  obtain ⟨T,hT,e'⟩ := roots hn (n • p 1)
  obtain ⟨_,⟨f,hf,rfl⟩,ef,z⟩ := grid hL.form' pos S T hS hT p
    ((e _).mpr rfl) ((e' _).mpr rfl) (v ())
  refine ⟨L.ΓEquiv.symm ⟨f,hf⟩, funext fun _ => ef,?_⟩
  intro q hq hne
  exact funext fun _ => z q hne ((e _).mpr (congrFun hq 0)) ((e' _).mpr (congrFun hq 1))

private theorem surj (tr : Trace) (h : Semi E A) (pos : (A - (2:ℝ) • 1).PosDef)
    (y : surf.K) : Function.Surjective (E.eval (pt y)) := by
  obtain ⟨n,hn,L,B,hL,e,r,⟨d⟩⟩ := h.split
  apply desc tr hn
  intro p
  exact ((isolated hn hL (buffer hn e pos)).pi r).iso d.symm

theorem api [Curve.GeometryAPI] (tr : Trace) : SemiAPI where
  gen h pos := by
    have g : Good surf := inferInstance
    have := g.qcs
    exact g.dense.generated_of_eval (by rintro _ ⟨y,rfl⟩; exact surj tr h pos y)
  line := line
  dual := dual
  tensor := tensor
  twist := twist
  pull_lin := pull_lin

end OAI.NumberTheory.BSD.C11.AuxGeom.SemiCalc
