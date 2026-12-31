module

public import OAI.AlgebraicGeometry.Langlands.Betti.Flight
public import OAI.AlgebraicGeometry.Langlands.Betti.Standard

/-! A neighborhood basis admitting a holomorphic homotopy to a point. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Flight

open TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  [TopologicalSpace Z] [PlotSpace Z]

def times {f g : X → Y} (H : Flight f g) :
    Flight (fun p : X × Z => (f p.1, p.2)) (fun p => (g p.1, p.2)) where
  move p := (H.move (p.1, p.2.1), p.2.2)
  holo t ht p :=
    ((H.holo t ht p.1).comp
      (f := fun p : ℂ × (X × Z) => (p.1, p.2.1))
      (holo_fst.prodMk (holo_fst.comp holo_snd)).holoAt).prodMk
      (holo_snd.comp holo_snd).holoAt
  start p := congrArg (fun y => (y,p.2)) (H.start p.1)
  finish p := congrArg (fun y => (y,p.2)) (H.finish p.1)

lemma mk_open {U : Opens Y} {f g : X → U} (m : ℂ × X → Y)
    (hm : ∀ (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 → ∀ x, HoloAt m (t,x) ∧ m (t,x) ∈ U)
    (start : ∀ x, m (0,x) = f x) (finish : ∀ x, m (1,x) = g x) :
    Nonempty (Flight f g) := by
  classical
  let n (z : ℂ × X) : U := if h : m z ∈ U then ⟨m z,h⟩ else f z.2
  have e {z} (h : m z ∈ U) : (n z).val = m z := by simp [n,h]
  refine ⟨n, ?_, fun x => Subtype.ext ((e ?_).trans (start x)),
    fun x => Subtype.ext ((e ?_).trans (finish x))⟩
  · intro t ht x
    obtain ⟨h,w⟩ := hm t ht x
    exact holoAt_subtype_iff.mpr (h.congr
      ((h.continuousAt.eventually (U.isOpen.mem_nhds w)).mono fun _ hy => (e hy).symm))
  · rw [start]; exact (f x).property
  · rw [finish]; exact (g x).property

lemma basis [Nice X] {x : X} {W : Opens X} (hx : x ∈ W) :
    ∃ (U : Opens X) (u : x ∈ U), U ≤ W ∧
      Nonempty (Flight (fun _ : U => (⟨x,u⟩ : U)) id) := by
  obtain ⟨n,e,hx'⟩ := Nice.patch x
  let a := e.symm x
  have ha : a ∈ e.source := e.map_target hx'
  have ea : e a = x := e.right_inv hx'
  have mem : e.source ∩ (fun z => e z) ⁻¹' (W : Set X) ∈ 𝓝 a :=
    inter_mem (e.open_source.mem_nhds ha)
      ((e.holoAt ha).continuousAt (W.isOpen.mem_nhds (ea.symm ▸ hx)))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp mem
  let U : Opens X := ⟨_, e.isOpen_image_of_subset_source Metric.isOpen_ball
    (h.trans Set.inter_subset_left)⟩
  have u : x ∈ U := ⟨a,Metric.mem_ball_self hr,ea⟩
  refine ⟨U,u,?_,?_⟩
  · rintro y ⟨z,hz,rfl⟩; exact (h hz).2
  have target (y : U) : y.val ∈ e.target := by
    rcases y with ⟨_,z,hz,rfl⟩; exact e.map_source (h hz).1
  have b (y : U) : e.symm y ∈ Metric.ball a r := by
    obtain ⟨z,hz,eq⟩ := y.property
    rwa [← eq, e.left_inv (h hz).1]
  let s (p : ℂ × U) := p.1 • (e.symm p.2 - a) + a
  refine mk_open (e ∘ s) ?_ ?_ ?_
  · intro t ht y
    have sm : s (t,y) ∈ Metric.ball a r := by
      dsimp only [s]
      rw [Metric.mem_ball,dist_eq_norm, add_sub_cancel_right, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2)
        (by simpa [dist_eq_norm] using Metric.mem_ball.mp (b y))
    refine ⟨(e.holoAt (h sm).1).comp ?_, ⟨_,sm,rfl⟩⟩
    have g : HoloAt (fun p : ℂ × U => e.symm p.2) (t,y) :=
      (e.holoAt_symm (target y)).comp (f := fun p : ℂ × U => p.2.val)
        (holo_val.comp holo_snd).holoAt
    exact (holo_fst.holoAt.smul (g.sub (holo_const a).holoAt)).add (holo_const a).holoAt
  · intro y
    simpa [s] using ea
  · intro y
    simpa [s] using e.right_inv (target y)

end OAI.AlgebraicGeometry.Langlands.Betti.Flight
