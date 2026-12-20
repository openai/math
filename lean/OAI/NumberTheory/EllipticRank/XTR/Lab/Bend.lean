module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Bay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {X X' Y Y' Z W : E.Ray}
namespace Curve

def flip (f : Curve G) : Curve G :=
  ⟨fun x => -f (-x), fun _ _ h => neg_le_neg (f.mono (neg_le_neg h)),
    fun _ h => (f.mod h.neg).neg, by legal⟩

@[simp] theorem flip_run (f : Curve G) (x) : f.flip x = -f (-x) := rfl
@[legal] theorem legal_flip : Legal (@flip G) := by unfold flip; legal

structure Gentle (p : G.R) (f : Curve G) (d : ℝˢ) : Prop where
  lip {x y} (h : x ≤ y) : f y - f x ≤ d * (y - x)
  small : d ≼ₐ[p.val] 1
  zero : f 0 ≼ₐ[p.val] 1

namespace Gentle
variable {f : Curve G} {d} (h : f.Gentle p d)
include h

theorem nn : 0 ≤ d := by
  trop only [h.lip (show 0 ≤ 1 by trop), f.mono (show 0 ≤ 1 by trop)]

theorem mod : G.Mod d := by rtrop only [h.small]

theorem flip : f.flip.Gentle p d := by
  refine ⟨?_,h.small,?_⟩
  · intro x y k; simp; linarith only [h.lip (neg_le_neg k)]
  · rw [flip_run,neg_zero]; trop only [h.zero]

def rest : Curve G where
  run x := d*x - f x
  mono := fun _ _ k => by linarith only [h.lip k]
  mod := fun _ m => (h.mod.mul m).sub (f.mod m)
  legal := by legal

theorem rest_run (x) : h.rest x = d*x - f x := rfl

theorem rest_gentle : h.rest.Gentle p d := by
  refine ⟨?_, h.small,?_⟩
  · intro x y k
    rw [rest_run,rest_run]
    linarith only [f.mono k]
  · rw [rest_run]; trop only [h.zero]

theorem pair (X Z : E.Ray) :
    (X.bend f).pair Z + (X.bend h.rest).pair Z = G.res' d h.mod * X.pair Z := by
  pilot E; intro w
  stage (X w) (Z w)
  intro x y _ _
  rw [rest_run]; ring

theorem pair_flip (X Z : E.Ray) :
    (X.bend f.flip).pair Z + (X.bend h.rest.flip).pair Z = G.res' d h.mod * X.pair Z := by
  pilot E; intro w
  stage (X w) (Z w)
  intro x y _ _
  rw [flip_run, flip_run, rest_run]; ring

theorem small_res : G.res d ≼ₐ[p] 1 := by rtrop only [h.small]

theorem lip_sq (x y) : (f x - f y)^2 ≤ d^2*(x-y)^2 := by
  rw [← mul_pow, sq_le_sq]
  rcases le_total x y with k|k
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (f.mono k))]
    apply (h.lip k).trans
    rw [← neg_sub x y,mul_neg]
    exact neg_le_abs _
  · rw [abs_of_nonneg (sub_nonneg.mpr (f.mono k))]
    exact (h.lip k).trans (le_abs_self _)

end Gentle
end Curve

namespace Ray

variable {f : Curve G} {d} (h : f.Gentle p d)

theorem Near.bend (h : f.Gentle p d) (e : X ≈ᵣ[p] Y) :
    X.bend f ≈ᵣ[p] Y.bend f := by
  have u : (X.bend f).d2 (Y.bend f) ≤ G.res' d h.mod ^2 * X.d2 Y := by
    pilot E; intro w; stage (X w) (Y w)
    intro x y _ _; exact h.lip_sq ..
  trop only [u,e,h.small_res]

theorem Mild.bend (h : f.Gentle p d) (m : X.Mild p) : (X.bend f).Mild p := by
  have z := f.mod G.mod_zero
  have u : (X.bend f).energy ≤ 2*((G.res' d h.mod)^2 * X.energy + (G.res' (f 0) z)^2) := by
    pilot E; intro w; stage (X w) (X w)
    intro x y _ _
    linarith only [h.lip_sq x 0,sq_nonneg ((f x - f 0) - f 0)]
  have s : G.res' (f 0) z ≼ₐ[p] 1 := by rtrop only [h.zero]
  trop only [u,m,h.small_res,s]

theorem Opp.bend (h : f.Gentle p d) (o : Opp p X X') :
    Opp p (X.bend f) (X'.bend f.flip) := by
  refine ⟨o.fst.bend h,o.snd.bend h.flip,near_zero.mpr ?_⟩
  have u : (X.bend f + X'.bend f.flip).energy ≤ (G.res' d h.mod)^2*(X + X').energy := by
    pilot E; intro w; stage (X w) (X' w)
    intro x y _ _
    rw [Curve.flip_run]
    linarith only [h.lip_sq x (-y)]
  trop only [u,near_zero.mp o.cancel,h.small_res]

theorem Splits.bend_l (h : f.Gentle p d) (o : Opp p X X') (m : Z.Mild p)
    (s : Splits p Z X X') : Splits p (Z.bend f) X X' := by
  have b : ((Z.bend f).pair X + (Z.bend f).pair X') +
        ((Z.bend h.rest).pair X + (Z.bend h.rest).pair X') =ₐ[p] 0 := by
    rw [add_add_add_comm,h.pair,h.pair,← mul_add]
    trop only [s,h.small_res]
  trop only [b,o.upper (m.bend h),o.upper (m.bend h.rest_gentle)]

theorem Splits.bend_r (h : f.Gentle p d) (o : Opp p X X') (m : Z.Mild p)
    (s : Splits p Z X X') : Splits p Z (X.bend f) (X'.bend f.flip) := by
  have b : (Z.pair (X.bend f) + Z.pair (X'.bend f.flip)) +
        (Z.pair (X.bend h.rest) + Z.pair (X'.bend h.rest.flip)) =ₐ[p] 0 := by
    rw [Z.pair_comm,Z.pair_comm,Z.pair_comm,Z.pair_comm,
      add_add_add_comm,h.pair,h.pair_flip,← mul_add]
    trop only [s.eq,h.small_res]
  trop only [b,(o.bend h).upper m,(o.bend h.rest_gentle).upper m]

end Ray
namespace Bay

variable {F : Bay E p} {f : Curve G} {d} (h : f.Gentle p d)
include h

theorem Cal.bend (m : F.Cal X) : F.Cal (X.bend f) :=
  ⟨m.mild.bend h, fun a => (m.splits a).bend_l h (F.beam a).opp m.mild⟩

theorem Beam.bend (b : F.Beam X X') : F.Beam (X.bend f) (X'.bend f.flip) :=
  ⟨b.fst.bend h,b.snd.bend h.flip,fun t => (b.splits t).bend_r h b.opp t.mild⟩

theorem Span.bend (b : F.Span X) : F.Span (X.bend f) :=
  (b.choose_spec.bend h).span

end Bay
end OAI.NumberTheory.RankCircuits.XTR.Lab
