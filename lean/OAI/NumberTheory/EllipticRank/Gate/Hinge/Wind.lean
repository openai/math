module
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Poster

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Hinge
variable {p : Pile t r a} (h : Hinge p)

def _root_.OAI.NumberTheory.EllipticRank.Gate.Stage.arm (t : Stage) := 2 / t.v

lemma _root_.OAI.NumberTheory.EllipticRank.Gate.Stage.arm_pos (t : Stage) : 0 < t.arm :=
  div_pos (by norm_num) t.v_pos

lemma previous {q} (w : q ∈ t.strokes) (i : t.Row) (n : i ≠ 0) :
    t.rise i ≤ t.rise (t.prev i)*(1-q) + (-t.arm)*q := by
  have a : t.rise i + 5 = t.rise (t.prev i) := by
    unfold Stage.rise
    rw [← t.val_prev i n]
    push_cast
    ring
  have k : t.arm*q ≤ 4 := by cash only [t.v_pos,(stroke_lo_hi w).2] unfold [Stage.arm]
  have j : t.rise (t.prev i)*q ≤ 1 := by
    gpay both t [t.rise_le (t.prev i),stroke_lo_hi w]
  linear_combination k+j+a

lemma moved (l d c : ℝ) (e : ∀ q ∈ t.strokes, c ≤ l*(1-q)+d*q) :
    h.τ.Bid none (tap h.x.sig l + tap h.z.sig c + tap h.gas d)
      (l*p.e + c*p.e + d*h.fuel) := by
  refine ((h.triple l c d).free (A := tap h.z.sig c) ?_ le_rfl).down ?_
  · apply may
    simp only [Realm.has_add,tap,Realm.has_tap]
    rintro _ ⟨⟨x,y⟩,g⟩
    rw [h.z_sig,funext (pm_apply h.plus (t.pass _ _ _))]
    exact y.add ((thrust h.motor h.x.tune e x g).map (pm h.plus))
  · skim

lemma tail :
    h.τ.Bid none (tap h.gas (-1) + tap h.pair.sig (-1)) (-2*p.e-h.fuel) := by
  have j := h.moved (-1) (-1) (-1) (by intro _ _; linarith)
  exact (j.down (Test.both Test.snd_le ((h.pair_to _).trans Test.fst_le))).mono (by linarith only)

/-- Arm-length fuel advance lets us hear the perturbation; stitch
with scaled center. -/
lemma head :
    h.gain ≤ t.arm * (h.τ.p h.center + h.fuel) := by
  have f := h.moved 0 t.arm 1 (fun q w => by
    cash only [(stroke_lo_hi w).1,t.v_pos] unfold [Stage.arm])
  have b := (h.center_good.dil t.arm).bid
  rw [h.center_good.scale t.arm_pos.le] at b
  have b := b.down (v := none) (U := tap h.x.sig + tap h.z.sig + tap h.gas (-t.arm)) (by
    simp only [center,tap,Test.add_dil,Test.exact_dil,mul_neg,mul_one,mul_zero]
    exact Test.both ((Test.both (h.pair_x _) (h.pair_z _)).trans Test.snd_le) Test.fst_le)
  have m := b.stitch f (v := none)
    (T := tap h.x.sig + tap h.z.sig 1 + tap h.gas) (by skim <;> simp)
  have n := (m.down (by
    simp only [center,tap,Test.add_stamp,Test.exact_stamp]
    exact Test.both (Test.both Test.snd_le ((h.pair_to _).trans (by skim; norm_num)))
      (by skim))).boundH h.center_good (h.z.live.trans h.center_knows)
  rw [h.center_H] at n
  unfold gain
  linarith only [n]

/-- Ramp allows arm-length fuel retreat instead. -/
lemma incline :
    h.τ.Bid none (tap h.gas (-t.arm) + t.run (a.prod a) h.pair.sig)
      (2*p.ramp - t.arm*h.fuel) := by
  refine (((h.rolls (-t.arm)).free ?_ le_rfl).down (add_le_add Test.snd_le le_rfl)).mono (by linarith only)
  apply may
  simp only [run,tap,Realm.has_add,Realm.has_sum,Realm.has_tap,Finset.mem_univ,true_implies]
  rintro R ⟨⟨x,y⟩,g⟩ i
  have e : R.Held (fun u => t.pass h.motor a h.x.sig u i) (t.rise i.2) := by
    have k (z) : R.Held (t.ear a (i,z) (t.pass h.motor a h.x.sig)) (t.rise i.2) :=
      thrust_ear h.motor h.x.tune _
        (d := t.rise (t.prev i.2)) (fun n _ w => previous w _ n)
        ((x (i.1,t.prev i.2)).map (fun v => a.coord v z)) g
    exact R.read _ k (fun _ _ l => a.coord.injective (funext l))
  have z : R.Held (fun u => h.z.sig u i) (t.rise i.2) := by
    simp only [h.z_sig,Pi.add_apply,pm_apply]
    exact (y i).add (e.map (pm h.plus))
  exact (x i).pair z

/-- Rate gain alone (through the tiny ε² factor). -/
lemma spin :
    h.gain ≤ t.arm * (h.pair.H - 2*p.e) := by
  refine h.head.trans (mul_le_mul_of_nonneg_left ?_ t.arm_pos.le)
  have c := h.tail.extend
    (by rw [Test.solid_plain]; exact .add (Live.tap h.gear.live _) (Live.tap h.pair.live _))
    h.start.good h.pair.live Test.snd_le 0 (by norm_num)
  have c := (c.down (Test.both (Test.fst_le.trans Test.fst_le) Test.snd_le)).cold h.center_good
  change h.τ.p h.center ≤ _ + _ * h.pair.H at c
  linarith only [c]
