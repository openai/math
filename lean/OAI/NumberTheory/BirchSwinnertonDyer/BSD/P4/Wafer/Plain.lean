module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Ware
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Capture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Cubes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Size
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeOps

/-!
Uniform-spoke bands.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits SharedCat

open Ribbon P3.Stars

variable {C : Context} {p : Aster ℝ Unit → Prop} {T : Ribbon}

/-- Plain variation fixed in everything but the monochrome star. -/
structure Pane (C : Context) (p : Aster ℝ Unit → Prop) (T : Ribbon) : Prop where
  valid : ∀ a : Subtype p, (T.plain a.val).Valid C
  root : ∀ ⦃a b : Subtype p⦄, a ≤ b → a.val.root = b.val.root

abbrev wares (h : Pane C p T) : Subtype p ⥤ Ware C :=
  (show Monotone (fun a => (⟨_,h.valid a⟩ : Ware C)) from fun _ _ le =>
    ⟨(Aster.uniform_le ..).mpr le, h.root le,rfl,le_rfl⟩).functor

variable {J : Finset ℝ} (e : Insertion p J)

private lemma fresh {i} (hi : i ∈ J) : i ∉ e.base.face :=
  Finset.disjoint_right.mp e.disjoint hi

private abbrev add (T : Ribbon) (s : Corners J) :=
  T.plain (e.base.put e.w s.val)

private lemma leaf (s : Corners J) (i) :
    i ∈ (add e T s).leaves ↔ e.base.Leaf i ∨ i ∈ s.val := by
  rw [Ribbon.mem_leaves]
  change (e.base.put e.w s.val).Leaf i ↔ _
  by_cases h : i ∈ s.val
  · simp [Aster.Leaf,h,ne_of_mem_of_not_mem e.base.root_mem (fresh e (s.property h)) |>.symm]
  · simp [Aster.Leaf,h]

private lemma bloom : Bloom (add e T) id where
  inj := Set.injOn_id _
  fresh i hi h := by
    rcases (leaf e _ _).mp h with a | a
    · exact fresh e hi a.1
    · exact Finset.notMem_empty _ a
  trim s t l := by
    have eq (i) (m : i ∈ (add e T s).leaves) :
        (add e T t).star.spoke i = (add e T s).star.spoke i := by
      rcases (leaf e _ _).mp m with a | b
      · have n : i ∉ t.val := fun h => fresh e (t.property h) a.1
        simp [Aster.spoke,Aster.put_wind,n,show i ∉ s.val from fun h => n (l h)]
      · simp [Aster.spoke,Aster.put_wind,b,l b]
    refine ⟨rfl,rfl,rfl,rfl,fun i => ?_, fun i m => (eq i m).le, fun i m _ => eq i m⟩
    rw [leaf,leaf]
    by_cases h : i ∈ s.val
    · simp [h,l h]
    · simp [h]

variable {ℓ : ℝ} {b : ℝ → ℝ}

/-- In fact diagonal insertion is tested with the mass inequality alone. -/
lemma Pane.insert_mass (h : Pane C p T)
    (z : ∀ i ∈ J, T.width i < Spoke.mass (fun _ => e.w i ()))
    (n : ℤ) (hn : n < J.card) :
    AbsoluteExactAt ((cubeFr J).cochain (e.diagram ((wares h ⋙ casesTri C) ⋙ diag))) n := by
  have neg : Negative (add e T) id := by
    refine ⟨bloom e,fun i m => ?_⟩
    change T.width i < Spoke.mass (fun _ => (e.base.put e.w J).wind i ())
    rw [Aster.put_wind,ite_eq_left m]
    exact z i m
  exact insertion (e.diagram (wares h)) neg n hn

open Filter

private lemma fenced (c : BinaryCut ℝ Unit) :
    ∃ g, Fenced (T.plain c.parent) (T.plain c.left)
      (T.plain c.right) (T.plain c.meet) c.i g := by
  obtain ⟨d,pos,spec⟩ := c.sep
  let w := c.parent.uniform.spoke c.i
  obtain ⟨s,hs⟩ := (eventually_spaced w.span).exists
  have pay (v : Place ℚ) (a : ℝ) :
      ∀ᶠ g : Wide.Pole (Place ℚ) in atTop, a ≤ g v :=
    (eventually_ge_atTop (Finsupp.single v a)).mono fun _ h =>
      by simpa using h v
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 0, pay hereInf (w.wire d),
    eventually_all.mpr (fun p : s => pay (.finite p.val) (w.height * (2 * w.span)))]
    with g h t m
  exact c.fenced T pos spec h t
    (fun p hp => m ⟨p,hs.mem hp⟩)

open Depth

private lemma dead (X : Ware C) (z : IsZero (X.val.wide C)) :
    IsZero ((casesTri C).obj X) := by
  rw [IsZero.iff_id_eq_zero, ← (casesTri C).map_id]
  have e : (warehouse C).band.map (𝟙 X) = 0 := by
    change (res C X.val X.val).localMap hereInf = _
    rw [z.eq_of_tgt (res C _ _) 0, Wide.Hom.localMap_zero]
  exact MatSystem.hom_ext (congrArg DSeq.Hom.mat (show
    ((warehouse C).band.map (𝟙 X)).laurent ((warehouse C).co X) ((warehouse C).co X) = 0 by
      rw [e,Wide.Band.Hom.laurent_zero]))

theorem Pane.bands (h : Pane C p T) (w : ∀ i, T.width i ≤ b i) :
    Bands (wares h ⋙ casesTri C) ℓ b where
  empty a n := dead _ (isZero_of_dead (h.valid a)
    (mt a.val.mask_uniform_nonempty.mp (Set.not_nonempty_iff_eq_empty.mpr n)))
  shrink := fun _ e => shrinking (e.diagram (wares h)) (T.plain_shrink _ _ e.leaf e.le).positive
  insert := by
    intro J e z
    refine h.insert_mass e (fun i m => lt_of_le_of_lt (w i) ?_)
    refine (Spoke.Valid.const _).mass_large (ℓ := ℓ) ?_
    obtain ⟨⟨a,b,l,k⟩,r,u,v⟩ := (z i m).1
    exact ⟨⟨a,b,l,fun _ => k ()⟩,r,u,fun _ => v ()⟩
  cut c k := by
    obtain ⟨g,f⟩ := fenced (T := T) c
    obtain ⟨n,l⟩ := exists_nat_ge (g hereInf)
    exact ⟨n,capture (cell (wares h) c k) f n l⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
