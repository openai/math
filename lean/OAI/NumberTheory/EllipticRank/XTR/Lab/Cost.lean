module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Cable
public import OAI.NumberTheory.EllipticRank.XTR.Cross

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} {κ' : HX.Sig H} {C' : HX H κ'} {D : Lab C'}
variable {p : G.R} {q : H.R}

namespace Curve

/-- Positive-part square. -/
def sun (f : Curve G) : Curve G where
  run x := max (f x) 0 ^ 2
  mono := fun _ _ h => pow_le_pow_left₀ (le_max_right ..) (max_le_max (f.mono h) le_rfl) _
  mod := fun _ m => by trop only [f.mod m]
  legal := by legal

@[legal] theorem legal_sun : Legal (@sun G) := by unfold sun; legal

theorem Tame.sun {f : Curve G} (t : f.Tame p) : f.sun.Tame p := by
  intro x m
  dsimp [Curve.sun]
  trop only [t m]

end Curve

namespace Reel
variable (R : Reel p) (f : Curve G) {X : E.Ray} (x : X.ZBox R.r)

def rise (i : R.Edge) : ℝˢ :=
  f (R.mark i) - f (R.mark i - 1)

theorem rise_nn (i) : 0 ≤ R.rise f i :=
  sub_nonneg.mpr (f.mono (by trop))

theorem rise_tame (t : f.Tame p) (i) : R.rise f i ≼ₐ[p.val] 1 := by
  have m : (R.mark i:ℝˢ) ≼ₐ[p.val] 1 := by xrtrop +cash only [R.bounds i,R.tame]
  unfold rise; trop only [t m,t (x := R.mark i - 1) (by trop)]

variable (t : f.Tame p)

@[legal] theorem legal_rise : Legal (R.rise f) := by unfold rise; legal

include t
theorem rise_mod (i) : G.Mod (R.rise f i) := by rtrop only [R.rise_tame f t i]

def start : ℝˢ := f (-R.r)

theorem start_tame : R.start f ≼ₐ[p.val] 1 := t (by trop only [R.tame])
theorem start_mod : G.Mod (R.start f) := by rtrop only [R.start_tame f t]

include x in
theorem trace :
    (X.bend f).tr - G.res' (R.start f) (R.start_mod f t) =
      Scale.sum (fun i =>
        G.res' (R.rise f i) (R.rise_mod f t i) * (X.cut (R.mark i)).dim) := by
  refine Eq.trans ?_ ((R.telescope (fun j => ((X.bend (R.head j)).bend f).tr) (by legal)).trans ?_)
  · pilot E; intro w; stage (X w) (X w) [x w]
    rintro z _ _ _ ⟨_,a,b⟩
    dsimp [head,clip,start]; push_cast at *
    rw [max_eq_right (a.trans b),min_self,min_eq_left b,max_self,
      min_eq_right (a.trans b),min_eq_right a,mul_one]
  · focus_sum; intro i; pilot E; intro w; stage (X w) (X w) [x w]
    rintro z _ _ _ ⟨h,_,_⟩
    dsimp [head,rise]
    obtain ⟨a,b⟩ := R.clip_step i
    rw [a,b,← h]
    split
    · rw [min_eq_right (by trop),min_eq_right (by trop),mul_one]
    · rw [min_eq_left (by trop),min_eq_left (by xrtrop +cash),sub_self,mul_zero]

end Reel

theorem Bay.Wave.energy {X X' : E.Ray} {F : Bay E p} (x : F.Wave X X')
    (f : Curve G) (t : f.Tame p) :
    (X.bend f).energy =ₐ[p] (X.bend f.sun).tr + (X'.bend f.flip.sun).tr := by
  have e := (x.beam.symm.bendZ t.flip.sun x.snd x.fst).opp.cancel.tr
  rw [Ray.tr_add,Ray.tr_zero] at e
  have k : (X.bend f).energy = (X.bend f.sun).tr - (X.bend f.flip.sun.flip).tr := by
    pilot E; intro w; stage (X w) (X w)
    intros; dsimp [Curve.sun,Curve.flip]; rw [neg_neg]; xtrop
  trop only [e,k]

namespace Cable

variable {L : ℝˢ} {F : Bay E p} {P : Cable E p D q L}
variable {X X' Y Y' Z Z' : E.Ray} {U U' V V' W W' : D.Ray}

theorem one (P : Cable E p D q L) : 1 ≤ₐ[p.val] L := by
  have e := P.len P.top
  rw [Cut.dim_top,Cut.dim_top] at e; rtrop only [e]

variable {f : Curve G} {g : Curve H}

/-- Cost comparison for nonnegative tame rescoring,
by length bound integrated over bits. -/
theorem Wire.cost (x : P.Wire X U) (eq : f.run = g.run) (t : f.Tame p) (pos : ∀ a, 0 ≤ f a) :
    (U.bend g).tr.val ≤ₐ[p.val] L * (X.bend f).tr.val := by
  obtain ⟨r,n,m,a,b⟩ := x.box
  have align := P.aligned
  have bud := P.budget
  have u := P.match_tame eq t
  let R : Reel p := ⟨r,n,m⟩
  let S : Reel q := ⟨r,n,by trop⟩
  have e : R.start f = S.start g := by unfold Reel.start; rw [eq]

  have ep : 0 ≤ R.start f := pos _
  suffices ((U.bend g).tr - H.res' (S.start g) (S.start_mod g u)).val ≤ₐ[p.val]
      L * ((X.bend f).tr - G.res' (R.start f) (R.start_mod f t)).val by
    xrtrop only [this,align,bud,e,ep,P.one,R.start_tame f t]
  rw [R.trace f a t,S.trace g b u]
  have : G.Small S.Edge := inferInstanceAs (G.Small R.Edge)
  refine reval_cross _ (by legal) (by legal) ?_ (by rtrop) (by rtrop) bud.2 ?_
  · rw [HMeasure.mass_count,HFinset.card_univ]
    change (hcard R.Edge:ℝˢ) ≼ₐ[p.val] 1
    rw [hcard_hFin]
    xrtrop +cash only [R.count_val,R.tame]
  intro i
  have e : R.rise f i = S.rise g i := by unfold Reel.rise; rw [eq]; rfl
  rw [show S.mark i = R.mark i by rfl]
  xrtrop only [e,P.len (x.cut (R.mark i)),(X.cut (R.mark i)).unit,(U.cut (R.mark i)).unit,
    align,bud,R.rise_tame f t i,R.rise_nn f i]

/-- Energy is controlled too (recover lower tails by
wave opposition); here even after a common tame bend at both ends. -/
theorem Twin.energy (x : P.Twin F X X' U U') (eq : f.run = g.run) (t : f.Tame p) :
    (U.bend g).energy.val ≤ₐ[p.val] L * (X.bend f).energy.val := by
  have u := P.match_tame eq t
  have e : f.sun.run = g.sun.run := by dsimp [Curve.sun]; rw [eq]
  have e' : f.flip.sun.run = g.flip.sun.run := by dsimp [Curve.sun,Curve.flip]; rw [eq]
  xrtrop only [P.aligned,P.budget,x.wave.energy f t,x.out.energy g u,
    x.fst.cost e t.sun (fun _ => sq_nonneg _),x.snd.cost e' t.flip.sun (fun _ => sq_nonneg _)]

end Cable
end OAI.NumberTheory.RankCircuits.XTR.Lab
