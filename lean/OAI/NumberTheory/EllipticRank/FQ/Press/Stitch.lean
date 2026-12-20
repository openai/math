module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Slab

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.Press.Slab
open Gems OAI.NumberTheory.RankCircuits.Flow
set_option synthInstance.maxSize 4096

variable {W : Type} {α : W → Type} {P : Ports} {x y : Slab α}

theorem ahead {H : ℝ} (hx : x.Clamp H) :
    Test.exact (-H) id ≤ x.c.reveals (P := P) x.s :=
  (Ctx.exact_rev ..).trans (Ctx.reveals_mono fun i => (abs_le.mp (hx i)).1)

/-- Push the leading y-test and y starts later while keeping the mixed test on x,y;
use cold y step (and cold x step to zero). -/
theorem wall_plain (t : Test P (x.A × y.A)) (u : Test P y.A) (d : ℝ) (hd : 0 ≤ d) :
    ((x.prod y).play (t + u.pull Prod.snd)).scene.Stitch
      (((0 : Tape x.c Clock.dry).prod (.step y.c d)).scene)
      ((x.prod (y.late d)).play (t + (u.shift d).pull Prod.snd)).scene := by
  let X := x.c.reveals (P := P) x.s
  let T := t.pull (x.prod y).code
  let Y := (y.play u).scene
  let b := ((0 : Tape x.c Clock.dry).prod (.step y.c d)).scene
  have e (x y : Slab α) (t : Test P (x.A × y.A)) (u : Test P y.A) :
      ((x.prod y).play (t + u.pull Prod.snd)).scene =
        ((x.c.reveals x.s).pull Prod.fst + t.pull (x.prod y).code) +
        (y.play u).scene.pull Prod.snd := by
    simp [prod,Ctx.reveals_prod,Function.comp_def]
    ac_rfl
  rw [e]
  erw [e x (y.late d) t (u.shift d),scene_late]
  let a := (X.pull (fun w : (x.prod y).c.Ω => w.1) + T) +
    Y.pull (fun w : (x.prod y).c.Ω => w.2)
  have l : Test.exact 0 Prod.fst ≤ b := by
    unfold b; rw [Tape.prod_scene]
    exact le_trans (by simpa using Test.pull_mono (Tape.zero_read (P:=Clock.dry) x.c id) (@Prod.fst _ y.c.Ω)) Test.fst_le
  have r : Test.exact d Prod.snd ≤ b := by
    unfold b; rw [Tape.prod_scene]
    exact le_trans (by simpa using Test.pull_mono (Tape.step_read (P:=Clock.dry) y.c d id) (@Prod.snd x.c.Ω _)) Test.snd_le
  change a.Stitch b
    ((X.pull (fun w : (x.prod y).c.Ω => w.1) + T) +
      (Y.shift d).pull (fun w : (x.prod y).c.Ω => w.2))
  apply Test.Stitch.add
  · refine .left Test.fst_le (fun _ _ => Test.exact_le.mpr ?_)
    intro i j q
    exact congrArg _ (Prod.ext (q.eq l) (q.eq ((Test.exact_mono hd).trans r)))
  · simpa using Test.Stitch.carry (A := a) Y Prod.snd 0 d (by rw [Test.shift_zero]; exact Test.snd_le) r

/-- As `wall_plain`, but recover the mixed test on `(x,0)`:
the later y starts supply y by that horizon; use additivity. -/
theorem wall {t : Test P (x.A × y.A)} (u : Test P y.A) (ht : t.Additive)
    {B H} (lt : t.Bounded B) (hy : y.Clamp H) {d} (hd : 0 ≤ d) (far : B ≤ -H+d) :
    ((x.prod y).play (t + u.pull Prod.snd)).scene.Stitch
      (((0 : Tape x.c Clock.dry).prod (.step y.c d)).scene)
      (((x.play (t.pull (fun a => (a,0)))).prod ((y.late d).play (u.shift d))).scene) := by
  apply (wall_plain t u d hd).down
  rw [← play_prod x (y.late d) _ (u.shift d), scene_play, scene_play, Test.add_pull, Test.add_pull]
  let Y := y.late d
  let c := (x.prod Y).code
  let r := (x.prod Y).c.reveals (P := P) (x.prod Y).s
  let s := r + (t.pull c + ((u.shift d).pull Prod.snd).pull c)
  have l : Y.c.reveals (P := P) Y.s = (y.c.reveals y.s).shift d := reveals_shift ..
  have j : Test.exact B Prod.snd ≤ r := by
    have g : Test.exact B id ≤ Y.c.reveals (P := P) Y.s := by
      rw [l]; refine (Test.exact_mono far).trans ?_
      simpa using Test.shift_mono (ahead (P := P) hy) d
    dsimp only [r,prod]
    rw [Ctx.reveals_prod]
    exact le_trans (by simpa using Test.pull_mono g (@Prod.snd x.c.Ω _)) Test.snd_le
  have a : t.pull c ≤ s := Test.fst_le.trans Test.snd_le
  have b : t.pull (fun p => (0,Y.code p.2)) ≤ s := by
    apply lt.pull_le
    intro v w h
    exact Prod.ext rfl (congrArg Y.code (h.eq (j.trans Test.fst_le)))
  refine Test.add_le.mpr ⟨Test.fst_le, Test.add_le.mpr ⟨?_,Test.snd_le.trans Test.snd_le⟩⟩
  rw [Test.pull_pull,Test.pull_pull]
  have : c - (fun p => (0,Y.code p.2)) = fun p => (x.code p.1,0) := by
    funext p; exact Prod.ext (sub_zero _) (sub_self _)
  have k := ht.sub a b; erw [this] at k; exact k

abbrev twist (x y : Slab α) (f : x.Hom y) : (x.prod y).Hom y :=
  AddMonoidHom.snd _ _ - f.comp (AddMonoidHom.fst ..)

abbrev mix (x y : Slab α) (f : x.Hom y) := twist x y f ∘ (x.prod y).code

/-- Fresh signal interpolation. Shift y earlier — thus at these earlier depths
also have y dawn and test on `y-fx` (thanks to x start). Stitch with cold `y-fx` at
difference depth, thus get dawn and test on `y-fx` at original depths. Also x start;
hence y start by timeliness. -/
theorem push {t : Test P y.A} (ht : t.Additive) {B H K}
    (lt : t.Bounded B) (hx : x.Clamp H) (hy : y.Clamp K)
    {f : x.Hom y} (hf : x.Timely y f) {d : ℝ}
    (far : max K B + -d ≤ -H) :
    ((x.play 0).prod ((y.late (-d)).play (t.shift (-d)))).scene.Stitch
      (Tape.tap _ d (mix x y f) (P:=Clock.dry)).scene
      ((x.prod y).play (t.pull (twist x y f))).scene := by
  let u := y.dawn + t
  let m := mix x y f
  let n (p : (x.prod y).c.Ω) := f (x.code p.1)
  let k (p : (x.prod y).c.Ω) := y.code p.2
  let b := (Tape.tap _ d m (P:=Clock.dry)).scene
  let r := (x.c.reveals (P:=P) x.s).pull (fun w : (x.prod y).c.Ω => w.1)
  have v : (y.play t).scene = u.pull y.code := by simp [u]
  rw [Tape.prod_scene,scene_play x,Test.zero_pull,add_zero,scene_late,v,
    Test.pull_shift,Test.pull_pull]
  let a := r + (u.shift (-d)).pull k
  have i : a.Stitch b r :=
    .left Test.fst_le fun _ _ =>
      (Tape.zero_read (x.prod y).c _).trans (Tape.zero_le_tap ..)
  have j : Test.exact (-H) Prod.fst ≤ a := by
    refine le_trans ?_ Test.fst_le
    simpa using Test.pull_mono (ahead (P:=P) hx) (@Prod.fst _ y.c.Ω)
  have bound : (u.shift (-d)).Bounded (-H) := by
    have : u.Bounded (max K B) :=
      Test.bounded_add.mpr ⟨hy.dawn.mono (le_max_left ..),lt.mono (le_max_right ..)⟩
    exact (this.shift _).mono far
  have l : (u.shift (-d)).pull n ≤ a :=
    bound.pull_le fun _ _ h => congrArg (f ∘ x.code) (h.eq j)
  have ready : (u.pull m).shift (-d) ≤ a := by
    rw [Test.pull_shift]
    exact ((y.dawn_additive.add ht).shift _).sub (f := k) Test.snd_le l
  have o : a.Stitch b (u.pull m) := by
    have p := Test.Stitch.carry u m (-d) d ready
      (show _ ≤ b from Tape.tap_read ..)
    rw [neg_add_cancel, Test.shift_zero] at p
    exact p
  apply (i.add o).down
  rw [scene_play,Test.pull_pull]
  change _ ≤ r + (y.dawn+t).pull m
  rw [Test.add_pull]
  dsimp only [prod]
  rw [Ctx.reveals_prod,← dawn_read y,Test.pull_pull]
  refine Test.add_le.mpr ⟨Test.add_le.mpr ⟨Test.fst_le, ?_⟩,
    Test.snd_le.trans Test.snd_le⟩
  have nn : (y.dawn (P:=P)).pull n ≤ r := by
    simpa [r] using! Test.pull_mono
      (Test.pull_mono (hf P) x.code) (@Prod.fst _ y.c.Ω)
  change (y.dawn.pull k) ≤ _
  rw [show k = m+n from (sub_add_cancel k n).symm]
  exact y.dawn_additive.plus (Test.fst_le.trans Test.snd_le) (nn.trans Test.fst_le)
