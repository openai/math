module

public import OAI.DifferentialTopology.Handles.RegularPatches

/-! Triviality of loop transport in small neighborhoods of a sheet junction. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {N K : Set complexTwoSpace} {z : complexTwoSpace} {χ : ambientSelfMap}

lemma diffeoOn_star (s : DiffeoOn χ K) (g : IsOpen K) (x : z ∈ K) (t : StarConvex ℝ z K) :
   InessentialIn (χ '' K) (χ '' K) := by
 obtain ⟨e, rfl, rfl⟩ := s.exists_partialHomeomorph g
 rw[e.image_source_eq_target]
 intro _ _ _ h p i l
 rw[←show ↑e ∘ (↑e.symm ∘ p) = p from funext fun t => e.right_inv (i.mapsInto t)]
 exact h.homotopicOn ((homotopicOn_star t).swap.join e.continuousOn e.mapsTo)
      (i.comp e.symm.continuousOn e.symm.mapsTo) (congr_arg e.symm l) (h.const _ (e.mapsTo x))

/-- Closure of the transverse half-plane. -/
def closedTransverseHalfPlane : Set complexTwoSpace := {z|z.1.im = 0 ∧ z.2.im = 0 ∧ 0 ≤ z.2.re}
lemma closedTransverseHalfPlane_closed : IsClosed closedTransverseHalfPlane :=
   ((isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (show Continuous (fun z : complexTwoSpace => z.2.re) from by fun_prop))))

lemma closedTransverseHalfPlane_star {K : Set complexTwoSpace} (n : K ∈ 𝓝 0) (v : Convex ℝ K) :
    ∃ x ∈ K\closedTransverseHalfPlane, StarConvex ℝ x (K\closedTransverseHalfPlane) := by
 let L (r : ℝ) : complexTwoSpace := (0,-↑r)
 have e : Tendsto L (𝓝[>] 0) (𝓝 0) := by
   simpa[L, show (0, 0) = (0 : complexTwoSpace) from rfl] using ((show Continuous L from by unfold L; fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
 obtain ⟨r,m,h⟩:=((show ∀ᶠr in 𝓝[>]0, L r∈K from e n).and self_mem_nhdsWithin).exists
 have p : r>0 := h
 have t : L r ∉ closedTransverseHalfPlane := fun h => by
   have := h.2.2
   simp[L, p.not_ge] at this
 refine ⟨_, ⟨m, t⟩, fun y j a b w q u => ⟨v m j.1 w q u,?_⟩⟩
 by_cases k : b = 0
 · have : a = 1 := by linarith
   rwa [k, this, one_smul, zero_smul, add_zero]
 have b' := lt_of_le_of_ne q (Ne.symm k)
 intro i
 apply j.2
 obtain ⟨l, z, d⟩ := i
 simp [L] at l z d
 constructor
 · exact l.resolve_left k
 exact ⟨z.resolve_left k, by nlinarith⟩

variable {W A : Set complexTwoSpace}
lemma margin_pass
    (u : IsOpen (A\W))
    (c : A ∈ 𝓝 (χ 0))
    (a : LocalDiffeoAt χ 0)
    (e:∀ᶠz in 𝓝 0, z∈closedTransverseHalfPlane→χ z∈W)
    (h:∀ᶠz in 𝓝 0, z∉closedTransverseHalfPlane→χ z∈W→HasTrivialMeridian A W (χ z)):
     ∀ᶠz in 𝓝 (χ 0), z∈regularLocus W→ HasTrivialMeridian A W z:= by
  obtain ⟨P, n, i⟩ := a.toImmersionAt.inj
  obtain ⟨r,p,w⟩:=Metric.mem_nhds_iff.mp ((show ∀ᶠz in 𝓝 0,z∈P from n).and
     (a.near.and ((a.smoothAt.continuousAt.eventually (p := fun z => z ∈ A) c).and (e.and h))))
  let C := ball (0 : complexTwoSpace) r
  have s : DiffeoOn χ C := ⟨fun _ y => (w y).2.1, i.mono (fun _ m => (w m).1)⟩
  obtain ⟨x, m, j⟩ := closedTransverseHalfPlane_star (ball_mem_nhds _ p) (convex_ball (0 : complexTwoSpace) _)
  let L := χ '' (C\closedTransverseHalfPlane)
  have o := isOpen_ball (x := (0 : complexTwoSpace)) (ε := r) |>.sdiff closedTransverseHalfPlane_closed
  have g : IsOpen L := by
    obtain ⟨v, t, d⟩ := (s.mono sdiff_subset).exists_partialHomeomorph o
    unfold L; rw[←d,←t, v.image_source_eq_target]; exact v.open_target

  have f : InessentialIn (A\W) (L\W) := local_trivialTransport u g (image_subset_iff.mpr fun _ h =>
    (w h.1).2.2.1) (diffeoOn_star (s.mono sdiff_subset) o m j) (by
      rintro _ ⟨⟨z, q, rfl⟩, d⟩
      exact (w q.1).2.2.2.2 q.2 d)
  let H := χ '' C
  have b : IsOpen H := by
    obtain ⟨v, t, d⟩ := s.exists_partialHomeomorph isOpen_ball
    unfold H; rw[←d,←t, v.image_source_eq_target]; exact v.open_target
  have r : (A\W) ∩ H ⊆ L\W := by
    rintro _ ⟨t, z, m, rfl⟩
    exact ⟨⟨_, ⟨m, fun h => t.2 ((w m).2.2.2.1 h)⟩, rfl⟩, t.2⟩
  filter_upwards[b.eventually_mem (mem_image_of_mem χ (mem_ball_self p)), c] with z m a h
  exact ⟨h, a, fun j => ⟨_, b.mem_nhds m, fun i => f _ j (i.mono r)⟩⟩

lemma HasJunctionModel.first (e : HasJunctionModel W χ) :
    ∀ᶠz in 𝓝 0,z∈offAxisSheet→RegularSheetPoint W (χ z):=by
  filter_upwards[e.chart.near, eventually_eventually_nhds.mpr e.modelsJunction] with z a l t
  refine ⟨_, _, rfl, a, t.1,?_⟩
  have c : ContinuousAt (fun z : complexTwoSpace => z.1.im) z := by fun_prop
  filter_upwards[l, c.eventually_ne t.2] with y q r
  exact q.trans (or_iff_left (fun h => r h.1))

lemma HasJunctionModel.transfer_boundaryModel (e : HasJunctionModel W χ) :
    ∀ᶠz in 𝓝 0,z∈transverseHalfPlane→RegularSheetPoint W (χ z):= by
  let j (u : complexTwoSpace) : complexTwoSpace := (toComplex u.1.re u.2.re, toComplex u.1.im u.2.im)
  have c (u) : SmoothAt j u := by unfold j; fun_prop
  have swap (u) : j (j u) = u := Prod.ext (by simp[j, toComplex_pair]) (by simp[j, toComplex_pair])
  have p(u):LocalDiffeoAt j u:=LeftInverseGerm.immersionAt (f:=j) (g:=j) ⟨c u,c _,Eventually.of_forall swap⟩ |>.localDiffeoAt_of_dim_eq (by simp)
  filter_upwards[e.chart.near, eventually_eventually_nhds.mpr e.modelsJunction] with z a l t
  refine ⟨χ ∘ j, j z, congr_arg χ (swap z), (p _).join (swap z ▸ a), by simp[j, t.1, t.2.1],?_⟩
  have h : ContinuousAt (fun q : complexTwoSpace => q.1.im) (j z) := by fun_prop
  filter_upwards [(c _).continuousAt.eventually ((swap z).symm ▸ l), h.tendsto (Ioi_mem_nhds t.2.2)]
       with y r g
  change 0<y.1.im at g
  refine r.trans ⟨?_, fun v => Or.inr (by simp [transverseHalfPlane, j, v, g])⟩
  rintro (u | ⟨u, v, _⟩)
  · exact ((g).ne' <| congr_arg Complex.re (show (j y).2 = 0 from u)).elim
  exact Complex.ext u v

lemma closedTransverseHalfPlane_in : closedTransverseHalfPlane ⊆ junctionModel := by
 rintro z ⟨u, v, t⟩
 rcases t.eq_or_lt with t|t
 · exact Or.inl (Complex.ext t.symm v)
 exact Or.inr ⟨u, v, t⟩
lemma junctionModel_no : junctionModel\closedTransverseHalfPlane ⊆ offAxisSheet := by
 rintro z ⟨m, k⟩
 rcases m with t|⟨q, w, t⟩
 · exact ⟨t, fun l => k ⟨l, congr_arg Complex.im t, le_of_eq (congr_arg Complex.re t).symm⟩⟩
 exact (k ⟨q, w, t.le⟩).elim

lemma HasJunctionModel.pass
    (a : HasJunctionModel W χ)
    (v : A ∈ 𝓝 (χ 0))
    (u : IsOpen (A\W))
    (h:∀ᶠz in 𝓝 0, z∈offAxisSheet → HasTrivialMeridian A W (χ z)):
     ∀ᶠz in 𝓝 0,z∈transverseHalfPlane→ HasTrivialMeridian A W (χ z):=by
 have k := margin_pass u v a.chart
     (a.modelsJunction.mono fun _ r t => r.mpr (closedTransverseHalfPlane_in t))
     (h.mp (a.modelsJunction.mono fun _ r d m n => d <| junctionModel_no ⟨r.mp n, m⟩))
 exact a.transfer_boundaryModel.mp ((a.chart.smoothAt.continuousAt.eventually k).mono fun _ g j x => g (j x))

lemma frequently_mem_thirdSheet:∃ᶠz in 𝓝 0, z∈transverseHalfPlane:=by
 let L (r : ℝ) : complexTwoSpace := (0,↑r)
 have e : Tendsto L (𝓝[>] 0) (𝓝 0) := by
   simpa[L, show (0, 0) = (0 : complexTwoSpace) from rfl] using ((show Continuous L from by unfold L; fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
 exact e.frequently (((show ∀ᶠr in 𝓝[>]0,(0:ℝ)<r from self_mem_nhdsWithin).mono
    fun _ i => (show L _ ∈ transverseHalfPlane from ⟨rfl, rfl, i⟩)).frequently)

end DifferentialTopology.Handles

end

end

end OAI
