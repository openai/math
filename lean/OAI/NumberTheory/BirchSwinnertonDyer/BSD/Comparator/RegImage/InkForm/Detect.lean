module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.InkForm.Term
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Detection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.LogF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.SpiralHol

/-!
# Glue smooth-logarithmic forms from local cube formulas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage


namespace InkForm
open BSD.Common BSD.Plate BSDSpec.RegImage.Space
open Sing Filter Set MeasureTheory
open scoped BSD.Common.Analytic _root_.Topology

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {p : ℤ} {n : ℕ} {x : K.X.space.pt r}

private theorem spiral_slot {k u}
    (h : Fits (K.dome r) (range (K.rise r)) x k u) :
    K.Spiral r x (K.float r (slot (K.dome r) k u)) := by
  cases k with
  | plain => exact .plain h.1.smooth.good_df
  | bar => exact .plain h.1.smooth.good_df.bar
  | log => exact K.spiral_dLog r h.1 (h.2 rfl)

private theorem spiral_form {w : Term _ n}
    (h : Good (K.dome r) (range (K.rise r)) x w) :
    K.Spiral r x (K.float r (form (K.dome r) w)) := by
  induction n with
  | zero =>
    exact .plain (by simpa [form,wedge,← Stage.fn_mul] using h.1.good_fn)
  | succ n ih =>
    have e : form (K.dome r) w =
        slot (K.dome r) (w.kind 0) (w.u 0) * form (K.dome r) (drop w) := by
      unfold form wedge; rw [List.ofFn_succ,List.prod_cons,mul_smul_comm]; rfl
    rw [e,map_mul]
    exact (spiral_slot K r (h.2 0)).mul (ih ⟨h.1,fun i => h.2 i.succ⟩)

private theorem style {ws : List (Term _ n)}
    (h : ∀ w ∈ ws, Good (K.dome r) (range (K.rise r)) x w ∧ p ≤ count w) :
    K.Spiral r x (K.float r (sum (K.dome r) ws)) ∧
    ((K.dome r).J x).High p (sum (K.dome r) ws x) ∧
    Blade.Deg n (sum (K.dome r) ws x) := by
  induction ws with
  | nil =>
    simp only [sum,List.map_nil,List.sum_nil,map_zero,Pi.zero_apply]
    exact ⟨K.spiral_zero r x,Tint.high_zero _ _,Blade.deg_zero _⟩
  | cons w ws ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨a,b,c⟩ := ih h.2
    rw [show sum (K.dome r) (w::ws) =
        form (K.dome r) w + sum (K.dome r) ws by simp [sum],map_add,Pi.add_apply]
    have d := h.1.1.both
    exact ⟨(spiral_form K r h.1.1).add a,
      (d.left.high.mono h.1.2).add b,
      (show Blade.Deg n _ from by simpa using d.degree).add c⟩

theorem other_degree_zero {X : Type} [TopologicalSpace X] {M : Stage X}
    {a : SmRaw M ℂ} {d : ℤ} (h : DG.Deg _ d a) (e : d ≠ n)
    {g} (hg : (boxRoom n).Smooth M g) :
    a (sCube hg) = 0 := by
  rw [← h,DG.dualOver.part_apply,(deg_sCube hg).part,_root_.ite_eq_right (by omega),map_zero]


open Shape in
/-- Glue local integral formulas around all points of the compactification.
Overlap agreement follows by testing on little cubes using `detect`.
Equality with the cochain is only asserted in the germ quotient. -/
theorem detect_local (c : SmRaw (K.air r).toStage ℂ) (dg : DG.Deg _ n c)
    (h : ∀ x, ∃ U, x ∈ U ∧ IsOpen U ∧ ∃ ws : List (Term _ n),
      (∀ y ∈ U, ∀ w ∈ ws,
        Good (K.dome r) (range (K.rise r)) y w ∧ p ≤ count w) ∧
      ∀ g (hg : (boxRoom n).Smooth (K.air r) g),
        MapsTo (K.rise r ∘ g) (Icc 0 1) U →
        c (sCube hg) = ∫ t in Icc (0:Fin n → ℝ) 1,
          (ws.map fun w => w.integrand (K.rise r ∘ g) t).sum) :
    ∃ a ∈ K.directF r p, integrate (K.air r).toStage a = smQ (K.air r).toStage _ c := by
  choose U mem op ws hw hint using h
  let i := K.rise r
  let b x := K.float r (sum (K.dome r) (ws x))
  have loc x y (hy : i y ∈ U x) : (K.air r).Good (b x) y ∧
      ((K.air r).J y).High p (b x y) ∧ Blade.Deg n (b x y) := by
    obtain ⟨s,t,d⟩ := style K r (hw x (i y) hy)
    exact ⟨(K.spiral_interior r).mp s,(K.rise_hol r y).high_pull t,Blade.deg_pull _ d⟩
  have nh x y (hy : i y ∈ U x) : i ⁻¹' U x ∈ 𝓝 y :=
    (K.rise_smooth r y).continuousAt ((op x).mem_nhds hy)
  have integral x g (hg : (boxRoom n).Smooth (K.air r) g)
      (ge : MapsTo g (Icc 0 1) (i ⁻¹' U x)) :
      boxIntegral ((boxRoom n).pull _ g (b x)) = c (sCube hg) := by
    rw [hint x g hg ge]
    unfold b
    rw [hg.pull_pull (K.rise_smooth r)]
    exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
      integrand_sum ((hg t).trans (K.rise_smooth r _))
        (fun w hw' => (hw x _ (ge ht) w hw').1)
  let f : (K.air r).Form := fun y => b (i y) y
  have overlap x y (hy : i y ∈ U x) : b x y = f y := by
    have a := loc x y hy
    have d := loc (i y) y (mem _)
    change b x y = b (i y) y
    rw [← a.2.2.eq,← d.2.2.eq]
    refine Sing.detect a.1 d.1 (inter_mem (nh _ _ hy) (nh _ _ (mem _))) fun g hg s => ?_
    rw [integral x g hg (fun _ _ => (s ⟨_,rfl⟩).1),
      integral _ g hg (fun _ _ => (s ⟨_,rfl⟩).2)]
  have sp x : K.Spiral r x f :=
    (style K r (hw x x (mem x))).1.congr
      ⟨U x,(op x).mem_nhds (mem _),fun y => overlap x y⟩
  let a : (K.air r).dR := ⟨f,fun _ => (K.spiral_interior r).mp (sp _)⟩
  refine ⟨a, ⟨(K.air r).high_iff_forall.mpr fun y => (loc _ y (mem _)).2.1, sp⟩, ?_⟩
  have da : DG.Deg _ n a := (K.air r).dR_deg.mpr
    ((K.air r).deg_iff_forall.mpr fun y => (loc _ y (mem _)).2.2)
  rw [← smQ_integrateRaw,← sub_eq_zero,← map_sub]
  refine cq_eq_zero.mpr fun y => ⟨_,nh _ y (mem _), rZeroOn_sm_iff.mpr fun m g hg ge => ?_⟩
  by_cases e : n = m
  · subst m
    rw [DG.dualOver.sub_apply,integrateRaw_sCube,← integral (i y) _ hg ge]
    exact sub_eq_zero.mpr (boxIntegral_congr fun _ ht =>
      Stage.pull_eq _ _ (overlap _ _ (ge ht)).symm)
  · exact other_degree_zero (((integrateRaw _).deg₀ da).sub dg) (by omega) _

end InkForm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
