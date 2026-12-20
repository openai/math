module
import OAI.NumberTheory.BSD.RADCOM.C11.World.TestPD
public import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Album
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Moves
public import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Quota
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ChartAPI
import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Rank
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.PosSum
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Twist
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GoodBasic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict

/-!
# The rank bound on spectral systems

Apply `Gram.rank_bound` at a support point. States are evaluation classes
restricted to events, with moves from `Gram.Moves`. At every restriction,
a reachable tree has neutral root carrying the energy inequality; HiddenEI
propagates an inequality to the leaves. Thus `quota` for the leaf scores.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Gram

open MeasureTheory Sheet Energy Spectrum C11EC

variable {C : Sheet}

section Copies
variable {S : Shell C}

private def emptyStack (X : C.Ob) (h : X.full = ⊥) : C.Stack Empty :=
  Stack.ofElem Empty.elim X Empty.elim Empty.elim
    (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)
    (fun x => by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      have hx : X.id x ∈ X.full := C.pr_mem X x
      rw [h,Cut.mem_bot] at hx
      exact hx.symm)

private theorem copies {d : Chart S ℝ} (g : FrameBasis d)
    {A} (a : S.Ok A) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (s : C.Stack ι) (B : S.F),
      d.Stable s (fun _ => A) B ∧ g.val B = n • g.val A := by
  induction n with
  | zero =>
    exact ⟨Empty,inferInstance,emptyStack _ g.null,g.blank,
      { ok := g.ok
        total := rfl
        inc := fun i => nomatch i
        pr := fun i => nomatch i },
      by rw [zero_smul, g.val_blank]⟩
  | succ n ih =>
    obtain ⟨ι,_,s,B,h,e⟩ := ih
    have hp := h.plus g.law (g.law.stable_unique (ι := Unit) a)
    rw [show Sum.elim (fun _ : ι => A) (fun _ : Unit => A) = fun _ => A by
      funext i; cases i <;> rfl] at hp
    exact ⟨ι ⊕ Unit,inferInstance,_,_,hp,by rw [g.val_plus h.ok a,e,succ_nsmul]⟩

end Copies

variable [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
variable {I : Type} [Fintype I] [DecidableEq I] {x : QCol I} {β : Beta}
variable {μ : Measure (SVal I)}

section General
variable {S : Shell C} {c : Chart S (β.Form (I × Fin 2))} {q : S.Shapes}

/-- Data required at each event to run all moves and extract leaf costs. -/
private structure Piece (x : QCol I) (c : Chart S (β.Form (I × Fin 2))) (q : S.Shapes)
    (ν : Measure (SVal I)) where
  base : S.F
  strong : Strong c base
  X : C.Ob
  point : Op X (mp (I × Fin 2))
  good : point.Good (c.test 1) q base
  label : Label X.End (SVal I)
  law : label.law = ν
  slot (T : ThetaWord I) : Slot x c (LF point q base (twice T)) label T

private abbrev Event (I : Type) := {E : Set (SVal I) // MeasurableSet E}

variable (g : FrameBasis (c.test 1))
variable (r : ∀ E : Event I, Piece x c q (μ.restrict E.1))

private def states : ThetaWord I → Event I → g.State :=
  lfState g (fun E => (r E).point) q (fun E => (r E).base)

private theorem states_zero (E) : states g r 0 E = g.val (r E).base := by
  let h := (r E).good
  unfold states lfState LF
  rw [map_zero,g.val_eq h.isom_zero]
  exact g.val_eq (h.isom_change_line ((r E).point.lframe_spec _) (r E).point.lframe_one)

variable [HiddenEI] [Label.Scored.API] [CostBound] [IsFiniteMeasure μ]

private theorem feasible (law : c.MatrixLaw) {v : SVal I} (hv : v ∈ μ.support) :
    GradesTo.Feasible (states g r 0) (states g r)
      (cost (fun u => (v.1 u).quad x) β) := by
  intro t n h
  obtain ⟨k,T,rfl⟩ : ∃ (k : ℕ) (T : Fin k → ThetaWord I), t = Finset.univ.val.map T :=
    ⟨_,t.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  rw [Multiset.map_map]
  refine quota law T ?_ hv
  intro E hE
  let P := r ⟨E,hE⟩
  refine ⟨_,_,_,P.law,fun i => P.slot (T i),?_⟩
  obtain ⟨_,_,_,_,stack,e⟩ := copies g P.strong.ok n
  have ht := h.eval ⟨E,hE⟩
  rw [Pi.smul_apply,states_zero,Multiset.map_map,Multiset.map_map] at ht
  have tree := g.tree (fun i => (P.slot (T i)).ok) ht stack.ok e
  have root := (P.strong.amp stack).ei
  have out := HiddenEI.grade (c := c) _ (fun _ => law.test) root tree
  exact @out.1


private theorem rank [CodeFacts] [CubeLaw]
    (pieces : ∀ E : Event I, Nonempty (Piece x c q (μ.restrict E.1)))
    (law : c.MatrixLaw)
    {v : SVal I} (hv : v ∈ μ.support) (hm : IsMass v.1)
    {a : ℕ} (ha : 0 < a) (hb : (β:ℝ) = (a:ℝ)⁻¹) :
    (v.gram.pull (QMat.diag (fun i => x i ()))).rePart.mat.rank ≤ 4 * a := by
  let r E := (pieces E).some
  have h := (r ⟨_,MeasurableSet.empty⟩).good
  obtain ⟨g⟩ := FrameBasis.exists_of_full h.law h.full h.ok
  have hp : Pencils (states g r) := pencils g (fun E => (r E).good)
  exact rank_bound hp hm ha (hb ▸ feasible g r law hv)

end General

section Piece

variable [StrongTheory] [Label.Scored.ChartAPI]
variable {S : Shell C} {c : Chart S (β.Form (I × Fin 2))} {q : S.Shapes}
variable {A : S.F} {X : C.Ob}

private theorem piece (setup : Setup c q) (strong : Strong c A)
    {P : Op X (mp (I × Fin 2))} (h : P.Robust (c.test 1) q A)
    {J : Label X.End (SVal I)}
    (scores : ∀ T (z : Fin 2 → ℤ), IsCoprime (z 0) (z 1) →
      J.Scored ((c.test (β.sq (probeVec x z))).D (LF P q A (twice T)))
        (fun v => v.1.score x z ((2:ℕ) • T)))
    (E : Event I) (central : P.Centralizes (J.event E))
    (hp : (c.test 1).Integral A A (J.proj E)) :
    Nonempty (Piece x c q (J.law.restrict E.1)) := by
  have s : P.Stable (J.cut E) := by
    intro a
    unfold Label.cut Label.proj
    rw [← Arr.im_comp, ← Ob.Hom.arr_mul, (central a).symm.eq, Ob.Hom.arr_mul]
    exact Arr.im_comp_le_im ..
  have law := h.good.law
  have r := hp.im law
  have zero : c.deg A (J.cut E) = 0 := by
    have e := setup.law.deg_ker_im_of_pd Form.pd_one
      (hp.tight_proj law (by rw [h.good.eta]; exact J.isProj E))
    exact le_antisymm (strong.nonpos r) (calc
      _ = _ + _ := strong.total.symm.trans e.symm
      _ ≤ _ := add_le_of_nonpos_left (strong.nonpos (hp.ker law)))
  refine ⟨{
    base := q.sub A (J.cut E)
    strong := (StrongTheory.sub setup strong r zero).1
    X := X.sub (J.cut E)
    point := P.sub s
    good := (h.sub r s).good
    label := J.sub (J.cut E)
    law := J.law_sub_cut E.2
    slot := ?_ }⟩
  intro T
  have t := h.tight_sub_twist r s (P.lframe_spec (twice T))
  refine ⟨t.ok_src,t.on.src.symm,fun z hz => ?_⟩
  exact (scores T z hz).event (setup.law.test_sq (β.probe _))
    (setup.law.tight_of_pd Form.pd_one t _) (X.mono_incl _)
    (X.im_incl (J.cut_le_full E)) (J.stable_cut _).incl

end Piece

variable [CodeFacts] [CubeLaw] [HiddenEI] [CostBound]
  [Label.Scored.API] [Label.Scored.ChartAPI] [StrongTheory]

private theorem thin [C.Tensor] [C.Rectangle] [Nonempty I]
    {a : ℕ} (ha : 0 < a) (hb : (β:ℝ) = (a:ℝ)⁻¹)
    {W : C.Ob} {w : Plane β W} {P : WordOps W} {J : Label (W.word I).End (SVal I)}
    (hw : w.Valid) (hP : P.Rich w.words) (h : Correct P w J) :
    ∀ᵐ v ∂J.law, Frames.Thin a v.gram := by
  filter_upwards [Measure.support_mem_ae, h.mass] with v hv hm
  refine ⟨mass_nonneg hm _, fun u => ?_⟩
  let x : QCol I := QMat.ofMatrix (Matrix.of fun i _ => u i)
  obtain ⟨setup,strong⟩ := StrongTheory.plane hw (probePhase x)
  refine rank (x := x) (q := (w.phase (probePhase x)).famShapes) ?_ setup.law hv hm ha hb
  intro E
  refine piece (P := (P.point I).toOp) setup strong ?_ ?_ E (h.adm.centralizes E) ?_
  · rw [← Plane.free_test]
    exact hP.test_robust _ Form.pd_one.nonneg
  · intro T z hz
    rw [twice_eq, show β.sq (probeVec x z) = (β.probe (probeVec x z)).sq from rfl,
      Chart.test_sq, ← Chart.free_probe]
    exact h.theta x z hz _
  · refine setup.law.integral Form.pd_one.nonneg (fun p => ?_)
    rw [← Chart.free_probe]
    exact h.adm.integral (PProbe.arr (probePhase x) p.vec) E

public theorem proveThin : Album.ThinTheorem where
  thin ha hb _ _ _ _ hw hP hj _ _ _ _ := thin ha hb hw hP (hj _)

end OAI.NumberTheory.BSD.RADCOM.C11.Gram
