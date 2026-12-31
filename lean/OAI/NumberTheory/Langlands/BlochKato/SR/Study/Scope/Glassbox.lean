module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Study.Scope.Develop
import OAI.NumberTheory.Langlands.BlochKato.HS.BoxMetric
import Mathlib.Topology.MetricSpace.Thickening

/-! # Boxes through the microscope -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Study.Scope

open Filter Skew
open Ink (Mat)
open scoped Topology RealInnerProductSpace _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {R : Spectrum ι} {S : Study R}

open HS

variable (p : Scope S)
variable {m : ℕ} (Z : Fin m → Mat ι)

def offset (u : Fin m → ℝ) : Mat ι := ∑ i, u i • Z i

omit [Nonempty ι] [Fintype ι] [DecidableEq ι] in
lemma offset_gap (i) (u) :
    offset Z (Function.update u i 1) - offset Z (Function.update u i 0) = Z i := by
  rw [offset,offset,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Function.update_of_ne h]
  · simp

def vertex (a : Fin m → Bool) (i : Fin m) : ℝ := if a i then 1 else 0

lemma Tracks.eval {p : Scope S} (v : ∀ n, Box m (S.Site n)) (X)
    (h : ∀ a, p.Tracks (fun n => v n a) (X + offset Z (vertex a)))
    {u : S.I → Fin m → ℝ} {b} (t : Tendsto u S.l (𝓝 b)) (g : ∀ᶠ n in S.l, InCube (u n)) :
    p.Tracks (fun n => (v n).eval (u n)) (X + offset Z b) := by
  induction m generalizing X with
  | zero =>
    simpa [Box.eval,offset] using h (fun i => i.elim0)
  | succ m ih =>
    let Z' (i : Fin m) := Z i.succ
    let u' n (i : Fin m) := u n i.succ
    let b' (i : Fin m) := b i.succ
    have t' : Tendsto u' S.l (𝓝 b') :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp t i.succ
    have g' : ∀ᶠ n in S.l, InCube (u' n) :=
      g.mono fun _ hn i => hn i.succ
    have x := ih Z' (fun n => (v n).face false) X
      (fun a => by
        simpa [offset, Box.face, vertex, Fin.sum_univ_succ, Z']
          using h (Fin.cons false a)) t' g'
    have y := ih Z' (fun n => (v n).face true) (X+Z 0)
      (fun a => by
        simpa [offset, Box.face, vertex, Fin.sum_univ_succ, Z', add_assoc]
          using h (Fin.cons true a)) t' g'
    have z := x.chord y (tendsto_pi_nhds.mp t 0) (g.mono fun _ hn => hn 0)
    have eq : X + offset Z b =
        (1-b 0) • (X + offset Z' b') + b 0 • (X+Z 0 + offset Z' b') := by
      simp only [offset,Fin.sum_univ_succ,Z',b']
      module
    simp_rw [eq, Box.eval_succ]
    exact z

def cube (n) : Box m (S.Site n) :=
  fun a => p.axis n (offset Z (vertex a))

lemma cube_tracks {u : S.I → Fin m → ℝ} {b} (t : Tendsto u S.l (𝓝 b))
    (g : ∀ᶠ n in S.l, InCube (u n)) :
    p.Tracks (fun n => (p.cube Z n).eval (u n)) (offset Z b) := by
  rw [← zero_add (offset Z b)]
  exact Tracks.eval Z _ _ (fun a => by rw [zero_add]; exact p.tracks _) t g

lemma cube_edges (unit : ∀ i, ‖Z i‖ ≤ 1) {s} (hs : 1 < s) :
    ∀ᶠ n in S.l, (p.cube Z n).Edges (s * S.scale n) := by
  unfold Box.Edges cube
  refine eventually_all.mpr (fun a => eventually_all.mpr fun i => ?_)
  have v (b : Bool) : vertex (Function.update a i b) =
      Function.update (vertex a) i (if b then 1 else 0) := by
    funext j
    rcases eq_or_ne j i with rfl|h
    · simp [vertex]
    · simp [vertex,Function.update_of_ne h]
  have e : dist (offset Z (vertex (Function.update a i false)))
      (offset Z (vertex (Function.update a i true))) < s := by
    rw [dist_comm,dist_eq_norm_sub,v,v]
    simpa [offset_gap] using (unit i).trans_lt hs
  filter_upwards [(p.axis_isometry _ _).eventually_le_const e] with n h
  exact (div_le_iff₀ (S.pos n)).mp h

omit [Nonempty ι] in
private lemma uniform {P : S.I → (Fin m → ℝ) → Prop}
    (h : ∀ u b, Tendsto u S.l (𝓝 b) → (∀ᶠ n in S.l, InCube (u n)) → ∀ᶠ n in S.l, P n (u n)) :
    ∀ᶠ n in S.l, ∀ a, InCube a → P n a := by
  have e n : ∃ a, InCube a ∧ (P n a → ∀ v, InCube v → P n v) := by
    by_cases g : ∀ v, InCube v → P n v
    · exact ⟨0,fun _ => ⟨le_rfl,zero_le_one⟩,fun _ => g⟩
    · push Not at g
      obtain ⟨a,m,f⟩ := g
      exact ⟨a,m,fun k => (f k).elim⟩
  choose u g f using e
  obtain ⟨b,_,t⟩ := S.compact isCompact_Icc
    (.of_forall fun n => (inCube_iff_mem_Icc _).mp (g n))
  exact (h _ _ t (.of_forall g)).mono f

lemma cube_tube {E} (he : p.energy < E) :
    ∀ᶠ n in S.l, ∃ ε > 0, ∀ u, InCube u → ∀ x, dist x ((p.cube Z n).eval u) < ε →
      (S.z n).surplus x ≤ E := by
  obtain ⟨e,ge,lt⟩ := exists_between he
  have s : ∀ᶠ n in S.l, ∀ u, InCube u → (S.z n).surplus ((p.cube Z n).eval u) ≤ e := by
    apply uniform
    intro u b t g
    obtain ⟨c,h⟩ := (p.cube_tracks Z t g).localizes
    filter_upwards [p.tail c ge,h] with n a ⟨Q,q,d⟩
    rw [d]
    exact a _ q
  filter_upwards [s] with n a
  have c := (isCompact_Icc (a := 0) (b := 1)).image (p.cube Z n).continuous_eval
  obtain ⟨r,hr,h⟩ := c.exists_thickening_subset_open
    (isOpen_lt (S.z n).cont_surplus (continuous_const (y := E)))
    (by rintro _ ⟨u,m,rfl⟩; exact (a u ((inCube_iff_mem_Icc _).mpr m)).trans_lt lt)
  exact ⟨r,hr,fun u m _ d => le_of_lt (h (Metric.mem_thickening_iff.mpr
    ⟨_,⟨u,(inCube_iff_mem_Icc _).mp m,rfl⟩,d⟩))⟩

def faceGap (v : R.M.Space) (i : Fin m) (n : S.I) (u : Fin m → ℝ) :=
  let f := (p.cube Z n).eval
  ⟪v,(S.z n).W (f (Function.update u i 1)) - (S.z n).W (f (Function.update u i 0))⟫

lemma cube_faces {v} (hv : v ∈ R.audible) (i) {c} (hc : c < ⟪v,p.differential (Z i)⟫) :
    ∀ᶠ n in S.l, ∀ u, InCube u → c * S.scale n ≤ p.faceGap Z v i n u := by
  apply uniform
  intro u b t g
  have l (r) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      Tendsto (fun n => ⟪v,p.glass n ((p.cube Z n).eval (Function.update (u n) i r))⟫)
        S.l (𝓝 ⟪v,p.differential (offset Z (Function.update b i r))⟫) := by
    apply Tracks.listen _ hv
    apply p.cube_tracks
    · apply tendsto_pi_nhds.mpr
      intro j
      rcases eq_or_ne j i with rfl|h
      · simp
      · simpa [Function.update_of_ne h] using tendsto_pi_nhds.mp t j
    · exact g.mono fun _ hn => hn.update i hr
  have h := (l 1 ⟨zero_le_one,le_rfl⟩).sub (l 0 ⟨le_rfl,zero_le_one⟩)
  rw [← inner_sub_right,← map_sub,offset_gap] at h
  filter_upwards [h.eventually (le_mem_nhds hc)] with n hn
  apply (le_div_iff₀ (S.pos n)).mp
  simpa [← inner_sub_right,glass_sub,real_inner_smul_right,faceGap,inv_mul_eq_div] using hn

variable {Z} {v : Fin m → R.M.Space}

lemma cube_bound (unit : ∀ i, ‖Z i‖ ≤ 1) (hv : ∀ i, v i ∈ R.audible)
    (orth : Orthonormal ℝ v) {s E} (hs : 1 < s) (he : p.energy < E)
    {c : Fin m → ℝ} (nn : ∀ i, 0 ≤ c i)
    (lt : ∀ i, c i ≠ 0 → c i < ⟪v i,p.differential (Z i)⟫) :
    ∑ i, (c i)^2 ≤ s^2 * (2*E) := by
  have f : ∀ᶠ n in S.l, ∀ i, c i ≠ 0 → ∀ u, InCube u →
      c i * S.scale n ≤ p.faceGap Z (v i) i n u :=
    eventually_all.mpr fun i => by
      by_cases h : c i = 0
      · simp [h]
      · exact (p.cube_faces Z (hv i) i (lt i h)).mono fun _ hn _ => hn
  obtain ⟨n,⟨faces,edges⟩,tube⟩ :=
    ((f.and (p.cube_edges Z unit hs)).and (p.cube_tube Z he)).exists
  let L : R.M.Space →ₗ[ℝ] Fin m → ℝ :=
    { toFun := fun x i => ⟪v i,x⟫
      map_add' := fun _ _ => funext fun _ => inner_add_right ..
      map_smul' := fun _ _ => funext fun _ => inner_smul_right .. }
  have r := S.pos n
  have := zero_lt_one.trans hs
  have b : ∑ i, (c i * S.scale n)^2 ≤ (s * S.scale n)^2 * (2*E) := by
    refine (S.z n).box (p.cube Z n) L _ _ (fun i => c i * S.scale n)
      (fun _ => Set.mem_univ _) ?_ (by positivity) edges tube
      (fun i => mul_nonneg (nn i) r.le) (fun i hi => faces i (left_ne_zero_of_mul hi))
    intro x
    simpa [L,Real.norm_eq_abs] using orth.sum_inner_products_le (s := Finset.univ) x
  simp_rw [mul_pow] at b
  rw [← Finset.sum_mul, mul_right_comm (s^2)] at b
  exact le_of_mul_le_mul_right b (pow_pos r 2)

lemma diagonal_bound (unit : ∀ i, ‖Z i‖ ≤ 1) (hv : ∀ i, v i ∈ R.audible)
    (orth : Orthonormal ℝ v) (nn : ∀ i, 0 ≤ ⟪v i,p.differential (Z i)⟫) :
    ∑ i, ⟪v i,p.differential (Z i)⟫^2 ≤ 2*p.energy := by
  let c i := ⟪v i,p.differential (Z i)⟫
  have t : Tendsto (fun r => r) (𝓝[>] 0) (𝓝 (0:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have a : Tendsto (fun r : ℝ => ∑ i, max 0 (c i-r) ^ 2) (𝓝[>] 0) (𝓝 (∑ i, c i ^ 2)) := by
    apply tendsto_finsetSum
    intro i _
    have := (t.const_sub (c i))
    simpa [max_eq_right (show 0 ≤ c i from nn i)] using
      ((tendsto_const_nhds (x := (0:ℝ))).max this).pow 2
  have b := ((t.const_add 1).pow 2).mul ((t.const_add p.energy).const_mul 2)
  rw [add_zero,add_zero,one_pow,one_mul] at b
  apply le_of_tendsto_of_tendsto a b
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact p.cube_bound unit hv orth (by linarith) (by linarith)
    (c := fun i => max 0 (c i-r)) (fun _ => le_max_left ..) (fun i h => by
      change max 0 (c i-r) < c i
      rcases le_total 0 (c i-r) with l|l
      · rw [max_eq_right l]
        linarith
      · exact (h (max_eq_left l)).elim)

end OAI.NumberTheory.Langlands.BlochKato.SR.Study.Scope
