module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel.Tuck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Ideal

/-!
# A moving kernel of periods

At length one. A good filtration in the sense needed for interpolation,
without having to construct the full Hodge filtration.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel
open Common TruncPath CategoryTheory
open scoped Analytic
open Filter Topology

variable {G : GS ℂ} [G.IsSemiAV]
variable {S : Type} [TopologicalSpace S] (f : C(S,G.pt (.id ℂ))) {a b : S}

lemma turn_order : Order 2 (turn f : Arc a b → _) := by
  refine (order_succ 1).mpr fun g => (order_succ 0).mpr fun h => order_zero.mpr fun p => ?_
  simp [turn_trans]

def drift : P ℂ 1 a b →ₗ[ℂ] G.Lie :=
  lift ℂ 1 (turn f) (turn_order _)

lemma drift_cls (p : Arc a b) : drift f (cls ℂ 1 p) = turn f p :=
  lift_cls ℂ 1 _ (turn_order _) p

lemma drift_one : drift f (1 : P ℂ 1 a a) = 0 := by
  rw [← cls_refl,drift_cls,turn_refl]

lemma drift_append (p : Arc a b) (x : P ℂ 1 a a) :
    drift f (append p x) = drift f x + aug x • turn f p := by
  induction x with
  | zero => simp
  | cls q => rw [append_cls,drift_cls,turn_trans,drift_cls,aug_cls,one_smul]
  | add => simp_all [add_smul]; abel
  | smul => simp_all [smul_add, mul_smul]

variable (a) in
def shade : Flag 1 a := fun _ => LinearMap.ker (drift f)

lemma mem_shade (x : P ℂ 1 a b) : x ∈ shade f a b ↔ drift f x = 0 := Iff.rfl

lemma mem_view (p : Arc a b) (x : P ℂ 1 a a) :
    x ∈ (shade f a).view p ↔ drift f x + aug x • turn f p = 0 := by
  rw [← drift_append]
  exact Iff.rfl

variable (h : Full f a)
include h

private lemma rise :
    ∃ L : G.Lie →ₗ[ℂ] P ℂ 1 a a,
      ∀ y, L y ∈ length 1 ∧ drift f (L y) = y := by
  let A : Submodule ℂ (P ℂ 1 a a) := length 1
  have hr : ((drift f).comp A.subtype).range = ⊤ := by
    rw [eq_top_iff, ← G.span_lattice_complex, Submodule.span_le]
    intro x hx
    obtain ⟨p,hp⟩ := h x hx
    refine ⟨⟨cls _ 1 p - cls _ 1 (.refl a), (mem_length_one _).mpr (by simp)⟩, ?_⟩
    change drift f (cls ℂ 1 p - cls ℂ 1 (.refl a)) = _
    rw [map_sub,drift_cls,drift_cls,turn_refl,sub_zero,hp]
  obtain ⟨L,hL⟩ := LinearMap.exists_rightInverse_of_surjective _ hr
  exact ⟨A.subtype.comp L, fun y => ⟨(L y).2, DFunLike.congr_fun hL y⟩⟩

lemma graded (p : Arc a b) : SameGr length (shade f a a) ((shade f a).view p) := by
  rintro (_|i)
  · obtain ⟨L,hL⟩ := rise f h
    simp only [length_zero, inf_top_eq]
    apply Eq.trans (b := ⊤)
    · rw [eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨x - L (drift f x), ?_, _, (hL _).1, sub_add_cancel ..⟩
      rw [mem_shade,map_sub,(hL _).2,sub_self]
    · rw [eq_comm,eq_top_iff]
      intro x _
      let z := drift f x + aug x • turn f p
      refine Submodule.mem_sup.mpr ⟨x - L z, ?_, _, (hL _).1, sub_add_cancel ..⟩
      rw [mem_view,map_sub,(hL z).2,map_sub,(mem_length_one _).mp (hL z).1, sub_zero]
      unfold z; abel
  congr 1
  ext x
  simp only [Submodule.mem_inf]
  refine and_congr_left fun hx => ?_
  rw [mem_view,mem_shade,(mem_length_one _).mp (length_anti (by omega) hx), zero_smul, add_zero]

lemma regular {I : Type} {A : Subalgebra ℂ (I → ℂ)} {endpt : I → S} (p : ∀ i, Arc a (endpt i))
    {K} (s : Split length K (shade f a a))
    (r : Reg A (fun i => turn f (p i))) :
    Reg A (fun i => Split.pr K ((shade f a).view (p i))) := by
  obtain ⟨L,hL⟩ := rise f h
  let R := (Split.pr K (shade f a a)).comp L
  have r₁ : Reg A (fun i => (R.comp (drift f (a:=a) (b:=a))) +
      aug.smulRight (R (turn f (p i)))) :=
    (Reg.const _).add ((r.map R).map (LinearMap.smulRightₗ aug))
  refine r₁.congr fun i => LinearMap.ext fun x => ?_
  change R (drift f x) + aug x • R (turn f (p i)) = _
  rw [← R.map_smul, ← R.map_add]
  let y := drift f x + aug x • turn f (p i)
  have d : drift f (R y) = y := by
    have := s.sub finFil (L y)
    rw [mem_shade,map_sub,(hL y).2,sub_eq_zero] at this
    exact this.symm
  have z : x - R y ∈ (shade f a).view (p i) := by
    have le : R y ∈ length 1 := s.preserves finFil (hL y).1
    rw [mem_view,map_sub,d,map_sub,(mem_length_one _).mp le,sub_zero]
    unfold y; abel
  have t := s.vary finFil (graded f h (p i))
  have := t.right finFil z
  have rk : R y ∈ K := s.mem finFil _
  rw [map_sub,t.left finFil rk,sub_eq_zero] at this
  exact this.symm

omit h

private lemma offset {D W : Set ℂ} (p : Family a) (hp : p.Flat D)
    (w : W ⊆ D) (c : IsPathConnected W)
    (u : ℂ → G.Lie) (uc : ContinuousOn u W)
    (hu : ∀ z ∈ W, G.exp (u z) = f (p.x z)) :
    ∃ v, ∀ z ∈ W, turn f (p.q z) = u z + v := by
  obtain ⟨hx,hq⟩ := hp
  obtain ⟨z,hz⟩ := c.nonempty
  refine ⟨turn f (p.q z) - u z, fun y hy => ?_⟩
  obtain ⟨g,hg⟩ := c.joinedIn z hz y hy
  let q : Path (⟨z,w hz⟩ : D) ⟨y,w hy⟩ := {
    toFun t := ⟨g t,w (hg t)⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext g.source
    target' := Subtype.ext g.target }
  have ht : turn f (.mk (q.map hx.domRestrict)) = u y - u z := by
    rw [turn_lift f (q.map hx.domRestrict) (uc.comp_continuous g.continuous hg) (fun t => hu _ (hg t))]
    simp
  refine (congrArg (turn f) (hq _ _ (.mk q)).symm).trans ?_
  refine (turn_trans f (p.q z) (.mk (q.map hx.domRestrict))).trans ?_
  erw [ht]; abel

private lemma inside (p : Family a) {D : Set ℂ} (hD : IsOpen D) (hp : p.Flat D)
    (hx : ∀ z ∈ D, G.AnalyticPtAt (fun w => f (p.x w)) z)
    (z : ℂ) (hz : z ∈ D) :
    AnalyticAt ℂ (fun w => turn f (p.q w)) z := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hD z hz
  have bz := Metric.mem_ball_self (x:=z) hr
  obtain ⟨u,uc,ha,hu⟩ := disk_analytic hr (fun w hw => hx w (sub hw))
  obtain ⟨v,hv⟩ := offset f p hp sub ((convex_ball z r).isPathConnected ⟨_,bz⟩) u uc hu
  exact (ha.add (analyticAt_const (v:=v))).congr
    ((eventually_mem_set.mpr (Metric.isOpen_ball.mem_nhds bz)).mono fun w hw => (hv w hw).symm)

lemma good {X : Sch ℂ} {a : X.pts ℂ} (f : C(X.pts ℂ,G.pt (.id ℂ)))
    (j : X ⟶ G.space) (hj : ∀ x, f x = j.onPts ℂ x)
    (h : Full f a) :
    GoodFil X 1 a (shade f a) where
  unit := (mem_shade _ _).mpr (drift_one _)
  graded _ p := graded f h p
  interior D hD p hx hp K s z hz := by
    have h' (w) (hw : w ∈ D) : G.AnalyticPtAt (fun w => f (p.x w)) w := by
      simp_rw [hj]
      exact (hx w hw).app j
    exact regular f h p.q s fun l =>
      mem_holAt.mpr ((l.toContinuousLinearMap.analyticAt _).comp (inside f p hD hp h' z hz))
  cusp p hx hp K s := by
    have h' : Cusp G.space (Real.exp 1) (fun w => f (p.x w)) := by
      obtain ⟨C,U,i,g,v,h₁,h₂,h₃,h₄⟩ := hx
      refine ⟨C,U,i,g ≫ j,v,h₁,h₂,h₃,fun z hz => ?_⟩
      obtain ⟨t,ht,hg⟩ := h₄ z hz
      exact ⟨t,ht,by dsimp only; rw [hj, ← hg]; rfl⟩
    obtain ⟨u,uc,hu,r⟩ := cusp_log _ h'
    have hw {w : ℂ} : w ∈ halfPlane (Real.exp 1) ↔ w.re < 1 := by
      simp [halfPlane,Complex.norm_exp]

    have hc : IsPathConnected (halfPlane (Real.exp 1)) := by
      rw [show halfPlane (Real.exp 1) = {w : ℂ | w.re < 1} from Set.ext (fun _ => hw)]
      exact (convex_halfSpace_lt Complex.reLm.isLinear 1).isPathConnected ⟨0, by simp⟩
    obtain ⟨v,hv⟩ := offset f p hp (Set.Subset.refl _) hc u uc hu
    exact regular f h (fun w : {z : ℂ // z.re ≤ 0} => p.q w.1) s
      ((r.add (Reg.const v)).congr (fun w =>
        (hv w.1 (hw.mpr (w.2.trans_lt zero_lt_one))).symm))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel
