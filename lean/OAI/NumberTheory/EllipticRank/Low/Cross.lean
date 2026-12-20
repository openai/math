module
public import OAI.NumberTheory.EllipticRank.Low.Portal
public import OAI.NumberTheory.EllipticRank.Low.Amounts
public import OAI.NumberTheory.RankCircuits.HX.Join

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X : C.Obj} {x : D.Obj}
variable {t : Tune G L}
variable {I : NSA.Obj.{0}} [G.Small I] [L.Small I]

namespace Tune

theorem fix_sum_bridge (t : Tune G L) {F : I → G.R} {f : I → L.R} {g : I → ℝˢ}
    (hg : Legal g) (h : ∀ i, g i =ₐ[G.v] (F i).val) (k : ∀ i, g i =ₐ[L.v] (f i).val) :
    t.Fix (Scale.sum F) (Scale.sum f) := by
  have := L.small_hFinite I
  unfold Fix
  rtrop [Scale.sum_approx hg h, Scale.sum_approx hg k,t.le]

theorem fix_sum_res (t : Tune G L) {g : I → ℝˢ}
    (hg : Legal g) (h : ∀ i, L.Mod (g i)) :
    t.Fix (Scale.sum (fun i => G.res (g i))) (Scale.sum (fun i => L.res (g i))) :=
  t.fix_sum_bridge hg (fun i => by rtrop [h i,t.le]) (fun i => by rtrop [h i])

theorem fix_sum {F : I → G.R} {f : I → L.R} (hF : Legal F)
    (h : ∀ i, t.Fix (F i) (f i)) : t.Fix (Scale.sum F) (Scale.sum f) := by
  obtain ⟨g,hg,k⟩ := Legal.liftRes hF
  unfold Fix at h
  subst F
  exact t.fix_sum_bridge (g := fun i => g i) (by legal)
    (fun i => by rtrop [hg i]) (fun i => by rtrop [hg i,h i,t.le])

end Tune

namespace Portal
variable {a : Portal t X x}

theorem meet {U : I → X.Sub} {u : I → x.Sub}
    (h : ∀ i, a.Matches (U i) (u i)) (hU : Legal U := by legal) (hu : Legal u := by legal) :
    a.Matches (⋀ₕ i, U i) (⋀ₕ i, u i) := by
  have lc : Legal (fun i => t.cell (U i)) := by unfold Tune.cell; legal
  have eqn : t.cell (⋀ₕ i, U i) = ⋀ₕ i, t.cell (U i) := by
    ext p
    rw [HX.Obj.Sub.mem_meet]
    simp (disch := licit) [Tune.cell]
    exact forall_comm
  intro p
  rw [eqn, HX.Obj.Sub.mem_meet, HX.Obj.Sub.mem_meet]
  exact forall_congr' fun i => h i p

variable {Y : I → C.Obj} {y : I → D.Obj}
variable {b : ∀ i, Portal t (Y i) (y i)}

theorem pi_ker {F : ∀ i, X ⟶ₕ Y i} {f : ∀ i, x ⟶ₕ y i}
    (h : ∀ i, a.Maps (b i) (F i) (f i)) (hY : Legal Y := by legal) (hy : Legal y := by legal)
    (hF : Legal F := by legal) (hf : Legal f := by legal) :
    a.Matches (Hom.pi F).ker (Hom.pi f).ker := by
  rw [Hom.ker_pi, Hom.ker_pi]
  exact meet (fun i => (h i).ker)

theorem pi_rank {F : ∀ i, X ⟶ₕ Y i} {f : ∀ i, x ⟶ₕ y i}
    (h : ∀ i, a.Maps (b i) (F i) (f i)) (hY : Legal Y := by legal) (hy : Legal y := by legal)
    (hF : Legal F := by legal) (hf : Legal f := by legal) :
    t.Span (Hom.pi F).range.dim (Hom.pi f).range.dim := by
  have e := a.dim.sub (pi_ker h).dim
  rwa [← (Hom.pi F).dim_ker_add_range, ← (Hom.pi f).dim_ker_add_range,
    add_sub_cancel_left, add_sub_cancel_left] at e
