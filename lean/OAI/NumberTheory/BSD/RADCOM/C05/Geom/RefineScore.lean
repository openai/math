module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainRows
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainFlag

/-!
# Flags over a grading specified on a refinement
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.FChain.Refine
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.ShaFiniteness.WProd (get)
open MeasureTheory

variable {L : Type*} [RankLat L] {c d : FChain L} (r : Refine c d)

/-- Scores decreasing per parent. -/
def Anti (s : d.ι → ℝ) : Prop :=
  ∀ ⦃u v⦄, r.parent u = r.parent v → u ≤ v → s v ≤ s u

/-- Flag in the original graded space specified by such scores. -/
def scoreFlag (s : d.ι → ℝ) : F c.Gr :=
  WProd.join fun i => (r.fiber i).flag (s ∘ r.rowsFiber.idx i)

theorem get_scoreFlag (s i) :
    get (r.scoreFlag s) i = (r.fiber i).flag (s ∘ r.rowsFiber.idx i) :=
  congrFun (WProd.get_join _) i

variable {r} {s : d.ι → ℝ}

theorem Rows.anti {g} (w : r.Rows g) (hs : r.Anti s) (i) :
    Antitone (s ∘ w.idx i) :=
  fun _ _ l => hs ((w.parent _ _).trans (w.parent _ _).symm) ((w.mono i).monotone l)

theorem Rows.anti_iff {g} (w : r.Rows g) :
    r.Anti s ↔ ∀ i, Antitone (s ∘ w.idx i) := by
  refine ⟨w.anti, fun h u v e l => ?_⟩
  obtain ⟨j,hj⟩ := w.onto u
  obtain ⟨k,hk⟩ := w.onto' e.symm
  rw [← hj, ← hk]
  exact h _ ((w.mono _).le_iff_le.mp (by rwa [hj,hk]))

namespace Anti

variable (hs : r.Anti s)
include hs

theorem trF_scoreFlag : r.trF (r.scoreFlag s) = d.center s := by
  apply r.rowsFiber.isometry_iter.injective
  refine WProd.get_ext fun i => ?_
  rw [r.rowsFiber.get_iter_trF, r.rowsFiber.get_iter_center, get_scoreFlag]
  exact gradeF_flag (r.rowsFiber.anti hs i)

theorem eq_of_trF {x} (h : r.trF x = d.center s) : r.scoreFlag s = x := by
  refine WProd.get_ext fun i => ?_
  rw [get_scoreFlag]
  refine flag_eq_of_grade (r.rowsFiber.anti hs i) ?_
  rw [← r.rowsFiber.get_iter_trF, h, r.rowsFiber.get_iter_center]

theorem simple : Simple (r.scoreFlag s) := by
  rw [WProd.simple_get_iff]
  intro i
  rw [get_scoreFlag]
  exact simple_flag (r.rowsFiber.anti hs i)

theorem simpleOn {D : Set L} (h : ∀ u, d.Edge u → u ∈ D) :
    SimpleOn (c.grOn D) (r.scoreFlag s) := by
  refine ⟨hs.simple, fun t i => h _ (r.rowsFiber.edge i ?_)⟩
  rw [← WProd.cut_get, get_scoreFlag]
  exact edge_cut_flag (r.rowsFiber.anti hs i) t

theorem len_scoreFlag : len (r.scoreFlag s) = ∑ u, d.mass u * s u :=
  calc
    _ = len (r.trF (r.scoreFlag s)) :=
      ((r.grade_tr.len_pushF _).trans (one_mul _)).symm
    _ = _ := by rw [hs.trF_scoreFlag, len_center]

theorem size_scoreFlag_sq : size (r.scoreFlag s) ^ 2 = ∑ u, d.mass u * s u ^ 2 :=
  calc
    _ = size (r.trF (r.scoreFlag s)) ^ 2 :=
      ((r.grade_tr.size_pushF_sq _).trans (one_mul _)).symm
    _ = _ := by rw [hs.trF_scoreFlag, size_center_sq]

theorem pair_scoreFlag (x : F c.Gr) :
    pair x (r.scoreFlag s) = pair (r.trF x) (d.center s) := by
  rw [← r.rowsFiber.pair_iter, RProd.pair_get, RProd.pair_get]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [get_scoreFlag, r.rowsFiber.get_iter_trF, r.rowsFiber.get_iter_center]
  exact pair_flag_gradeF (r.rowsFiber.anti hs i) _

theorem pair_scoreFlag_scoreFlag {s'} (ht : r.Anti s') :
    pair (r.scoreFlag s) (r.scoreFlag s') = ∑ u, d.mass u * (s u * s' u) := by
  rw [ht.pair_scoreFlag, hs.trF_scoreFlag]
  simp only [center, WProd.pair_central_central, one_mul, total_layer]

theorem inCap {a b} (lo : ∀ u, a ≤ s u) (hi : ∀ u, s u ≤ b) :
    InCap a b (r.scoreFlag s) := by
  rw [WProd.inCap_get_iff]
  intro i
  rw [get_scoreFlag]
  exact inCap_flag (r.rowsFiber.anti hs i) (fun _ => lo _) (fun _ => hi _)

/-- Layer formula in the product degree convention: sum of layer integrals per parent,
for endpoint difference function `f(U) - f(parent.lo)`. -/
theorem sum_integral_layer {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] (f : L → A) :
    ∑ i, (∫ t, ((f (cut (get (r.scoreFlag s) i) t).val - f (c.lo i)) -
        if t ≤ 0 then f (c.hi i) - f (c.lo i) else 0)) =
      ∑ u, s u • (f (d.hi u) - f (d.lo u)) := by
  rw [r.rowsFiber.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [get_scoreFlag]
  refine (integral_layer_flag (r.rowsFiber.anti hs i) (f := fun u => f u.val - f (c.lo i))
    (sub_self _)).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_sub_sub_cancel_right]
  rfl

end Anti

theorem Rows.get_scoreFlag {g} (w : r.Rows g) (hs : r.Anti s) (i) :
    get (r.scoreFlag s) i = (g i).flag (s ∘ w.idx i) := by
  symm
  refine flag_eq_of_grade (w.anti hs i) ?_
  rw [← w.get_iter_trF, hs.trF_scoreFlag, w.get_iter_center]

theorem scoreFlag_of_antitone (r : c.Refine d) (hs : Antitone s) :
    r.scoreFlag s = c.gradeF (d.flag s) := by
  refine Anti.eq_of_trF (fun _ _ _ l => hs l) ?_
  rw [trF_gradeF, gradeF_flag hs]

theorem scoreFlag_parent (r : c.Refine d) (p : c.ι → ℝ) :
    r.scoreFlag (p ∘ r.parent) = c.center p :=
  Anti.eq_of_trF (fun _ _ e _ => (congrArg p e).ge) (r.trF_center p)

theorem Anti.comp_parent {e : FChain L} (hs : r.Anti s) (r' : d.Refine e) :
    (r.trans r').Anti (s ∘ r'.parent) :=
  fun _ _ h l => hs h (r'.mono l)

theorem Anti.scoreFlag_comp_parent {e : FChain L} (hs : r.Anti s) (r' : d.Refine e) :
    (r.trans r').scoreFlag (s ∘ r'.parent) = r.scoreFlag s :=
  (hs.comp_parent r').eq_of_trF (by rw [trF_trans, hs.trF_scoreFlag, trF_center])

theorem Anti.scoreFlag_trans {b : FChain L} (r₀ : b.Refine c)
    (hs : (r₀.trans r).Anti s) :
    r.scoreFlag s = r₀.trF ((r₀.trans r).scoreFlag s) := by
  refine Anti.eq_of_trF (fun _ _ e l => hs (congrArg r₀.parent e) l) ?_
  rw [← trF_trans, hs.trF_scoreFlag]

/-- Every simple graded flag becomes central in a refinement.
If its cuts are admissible so are all refined edges. -/
theorem exists_scoreFlag {x : F c.Gr} {D : Set L} (bot : ⊥ ∈ D)
    (hx : SimpleOn (c.grOn D) x) :
    ∃ (d : FChain L) (r : c.Refine d) (s : d.ι → ℝ),
      d.Strict ∧ r.Anti s ∧ r.scoreFlag s = x ∧ ∀ u, d.Edge u → u ∈ D := by
  choose g t hg ht e using fun i => ((WProd.simple_get_iff _).mp hx.simple i).exists_fchain
  let d := c.lex g
  let r := c.lexRefine g
  let s (u : d.ι) := t (ofLex u).1 (ofLex u).2
  let w := c.rowsLex g
  have hs : r.Anti s := w.anti_iff.mpr fun i => (ht i).antitone
  refine ⟨d,r,s,w.strict.mpr hg,hs,WProd.get_ext (fun i => (w.get_scoreFlag hs i).trans (e i)),
    fun _ h => w.edge_cases h bot ?_⟩
  intro i u hu
  obtain ⟨a,eq⟩ := (edge_iff_flag (ht i)).mp hu
  rw [← eq, e, WProd.cut_get]
  exact hx.mem a i

end OAI.NumberTheory.BSD.RADCOM.FChain.Refine

namespace OAI.NumberTheory.BSD.RADCOM.FChain
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

/-! ## Trivial grading -/

variable {L : Type*} [RankLat L] (c : FChain L)

def IsTrivial : Prop := ∀ ⦃u⦄, c.Edge u → u = ⊥ ∨ u = ⊤

theorem isTrivial_single : (single L).IsTrivial := by
  rintro _ (rfl|⟨i,rfl⟩)
  · exact .inl rfl
  · exact .inr rfl

def refineSingle : (single L).Refine c :=
  .of (fun _ => ()) monotone_const (fun _ => bot_le) (fun _ => le_top)

namespace IsTrivial
variable {c} (h : c.IsTrivial)
include h

theorem aligned (U : L) : c.Aligned U := by
  intro u e
  rcases h e with rfl|rfl
  · exact .inl bot_le
  · exact .inr le_top

theorem canCat (U : c.Gr) : c.CanCat U := by
  intro i j l
  rcases h (c.edge_hi i) with b|t
  · left
    refine Subtype.ext ((U i).2.2.antisymm ?_)
    exact b.trans_le bot_le
  · right
    refine Subtype.ext (le_antisymm ?_ (U j).2.1)
    exact le_top.trans (t.ge.trans (c.disjoint l))

/-- Trivial grading is isomorphic to original. -/
def iso (h : c.IsTrivial) : RIso L c.Gr where
  toOrderIso := {
    toFun := c.grade
    invFun := c.cat
    left_inv u := (h.aligned u).cat_grade
    right_inv v := (h.canCat v).grade_cat
    map_rel_iff' := by
      intro u v
      refine ⟨fun k => ?_, fun k => c.push_grade.mono k⟩
      rw [← (h.aligned u).cat_grade, ← (h.aligned v).cat_grade]
      exact c.cat_mono k
  }
  len_eq := c.len_grade

theorem iso_apply (u : L) : h.iso u = c.grade u := rfl

theorem iso_symm_apply (u : c.Gr) : h.iso.symm u = c.cat u := rfl

theorem alignedF (x : F L) : c.AlignedF x := fun _ => h.aligned _

theorem canCatF (x : F c.Gr) : c.CanCatF x := fun _ => h.canCat _

theorem gradeF_surjective : Function.Surjective c.gradeF :=
  fun x => ⟨_, (h.canCatF x).gradeF_catF⟩

theorem strictify : c.strictify.IsTrivial :=
  fun _ e => h (c.edge_strictify.mp e)

end IsTrivial
end OAI.NumberTheory.BSD.RADCOM.FChain
