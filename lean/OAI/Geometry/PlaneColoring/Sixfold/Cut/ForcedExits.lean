module

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.GridPeeling

/-!
# Using forced exits

This file is where the connectivity in the plot is crucial. An exit is
a phase with a cluster contained in some cut on the left, and a cluster
hitting outside the cut on the right. We use absence of exits in two ways:

* to isolate the cut, globally or locally;
* to deny a sample pair when it would force an exit within a certain
  time window ("tail" after one or two anchors).
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Sixfold.Cut.Db
open Words

variable (d : Db)

open Set Filter _root_.Topology

/-! ### If an arena splits, it contains an exit -/

private lemma unbounded {W : World} {v} (h : v ∈ W.actual) (x : ℝ) :
    ∃ y, x < y ∧ W.plot y v := by
  obtain ⟨θ,h⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt (x - θ)
  have per := (W.plot_add θ v (6*n)).mpr h
  refine ⟨θ + ((6 * n : ℤ) : ℝ), ?_, ?_⟩
  · push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  · have e : ((6 * n : ℤ) : Hex) = 0 := by
      push_cast
      rw [show (6 : Hex) = 0 from rfl, zero_mul]
    have z : rho 0 v = v := by funext k; simp
    rwa [e,z] at per

private lemma arena_exit (W : World) (θ t o) (s : Set Word) {u v}
    (hu : u ∈ arena W θ t o) (hv : v ∈ arena W θ t o)
    (us : u ∈ s) (vn : v ∉ s) :
    ∃ c, (o = true → W.ord c) ∧ W.plot.cl c true ⊆ arena W θ t o ∧
      W.plot.cl c false ⊆ s ∧ ¬ W.plot.cl c true ⊆ s := by
  cases o
  · obtain ⟨x,hx⟩ := hu
    obtain ⟨y,xy,hy⟩ := unbounded (W := W) hv x
    obtain ⟨c,_,e⟩ := W.plot.exit s xy
      (W.plot.mem_cl hx true) (W.plot.mem_cl hy false) us vn
    exact ⟨c,by simp,cl_actual W c true,e⟩
  · have h := (W.eventually_ord θ t).and (W.plot.eventually_cl_subset θ t)
    cases t
    · obtain ⟨a,ha,h⟩ := (nhdsLT_basis θ).eventually_iff.mp h
      obtain ⟨x,⟨ax,xt⟩,hx⟩ := W.plot.occ_left hu ha
      obtain ⟨c,⟨xc,ct⟩,e⟩ := W.plot.exit s xt (W.plot.mem_cl hx true) hv us vn
      obtain ⟨ord,sub⟩ := h ⟨ax.trans xc,ct⟩
      exact ⟨c,fun _ => ord,sub true,e⟩
    · obtain ⟨a,ha,h⟩ := (nhdsGT_basis θ).eventually_iff.mp h
      obtain ⟨y,⟨ty,ya⟩,hy⟩ := W.plot.occ_right hv ha
      obtain ⟨c,⟨tc,cy⟩,e⟩ := W.plot.exit s ty hu (W.plot.mem_cl hy false) us vn
      obtain ⟨ord,sub⟩ := h ⟨tc,cy.trans ya⟩
      exact ⟨c,fun _ => ord,sub true,e⟩

/-! ### Solved exit frames -/

private lemma no_exit {f}
    (s : d.Split (d.cols f) (d.rows f) (d.target f))
    (n : d.No f (d.rows f) (d.target f))
    {W c} (g : d.Follows (d.axis f) W c)
    (r : W.plot.cl c true ⊆ d.words (d.cols f))
    (l : W.plot.cl c false ⊆ d.words (d.rows f))
    (out : ¬ W.plot.cl c true ⊆ d.words (d.rows f)) : False := by
  obtain ⟨p,hp⟩ := W.plot.nonempty_cl c false
  obtain ⟨q,hq,qn⟩ := Set.not_subset.mp out
  have hit : d.hit (W.plot.cl c true) (d.target f) := by
    have qb := r hq
    rw [s.1] at qb
    exact ⟨q,hq,qb.resolve_left qn⟩
  exact n W c ⟨g,l,r,hit⟩ ⟨p,hp,l hp⟩ hit

theorem isolate (k o f)
    (g : d.Single (d.axis f) k o false)
    (i : d.Iso k o (d.cols f))
    (s : d.Split (d.cols f) (d.rows f) (d.target f))
    (n : d.No f (d.rows f) (d.target f)) :
    d.Iso k o (d.rows f) := by
  rintro W θ t h ⟨u,hu,ua⟩ v hv
  by_contra vn
  obtain ⟨c,ord,sub,l,out⟩ := arena_exit W θ t o _ hu hv ua vn
  have r := sub.trans (i W θ t h ⟨u,hu,s.1.symm ▸ Or.inl ua⟩)
  exact d.no_exit s n (d.followsSingle g h ord (by simp)) r l out

/-! ### Anchored tail -/

/--
Advancing from a guide `g` to an extended guide `h`. The current
phase with constraints `t` in the former becomes an anchor in the
latter. Its available tail goes up to one unit after the *first*
anchor; we want a left-cluster hit of `x` there (at the first anchor).
-/
def Advance (g : G) (t : Tie) (h : G) (x : S) : Prop :=
  ∀ W β, d.Follows g W β → d.tied W β t →
    ∃ α, β < α+1 ∧ d.hit (W.plot.cl α false) x ∧
      ∀ c ∈ Ioo β (α+1), d.Follows h W c

theorem advanceFirst (k g t h)
    (s : d.Single g k false false) (e : d.Double h k t) :
    d.Advance g t h t.1.1 := by
  intro W β w b
  refine ⟨β,by linarith,b.1.1,?_⟩
  intro c hc
  have f := w.fits
  rw [s] at f
  exact (d.followsDouble e).mpr ⟨f,β,hc.1,hc.2,b⟩

theorem advanceSecond (k g t h a)
    (s : d.Double g k a) (e : d.Triple h k a t) :
    d.Advance g t h a.1.1 := by
  intro W β w b
  obtain ⟨f,α,ab,ba,u⟩ := (d.followsDouble s).mp w
  refine ⟨α,ba,u.1.1,?_⟩
  intro c hc
  exact (d.followsTriple e).mpr ⟨f,α,β,ab,hc.1,hc.2,u,b⟩

/--
Suppose there is no exit in the tail. If the current right cluster
hits inside the cut, the one-unit translate of a left sample of the
first anchor cannot be outside the cut. So if our ties would force
this, they're impossible.
-/
theorem tail (g t f x y)
    (a : d.Advance g t (d.axis f) x)
    (m : d.Moves 2 x y)
    (l : d.Included y (d.target f))
    (r : d.Included t.2.1 (d.rows f))
    (i : d.Iso (d.ctx g) false (d.cols f))
    (s : d.Split (d.cols f) (d.rows f) (d.target f))
    (n : d.No f (d.rows f) (d.target f)) :
    d.Never g t := by
  intro W β w b
  obtain ⟨α,ba,⟨v,hv,vx⟩,next⟩ := a W β w b
  obtain ⟨u,hu,ua⟩ := b.2.1.mono r
  have hv' := (W.cl_add_one α v false).mpr hv
  have outside := Set.disjoint_right.mp s.2 (l (d.moves_rot m vx))
  obtain ⟨c,hc,firm,out⟩ := W.plot.exit _ ba hu hv' ua outside
  have sub := i.global w.fits
    ⟨u,cl_actual _ _ _ hu,s.1.symm ▸ Or.inl ua⟩
  exact d.no_exit s n (next c hc)
    ((cl_actual W c true).trans sub) firm out
