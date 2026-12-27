module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Excursion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightWeight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Tone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sheet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Radius.Radius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit.Trial

/-!
# Kit laws and costs

Input: Excursion, plus the general sheet laws and pulses.
We split the returned excursion with the tone corresponding to the recoup
operator. Its high swing cancels the extra finite backdrop; low swing
handles lowered cutoff. This provides all the ingredients for trials.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 P3 P3.Odd P4 P5 P5.Trial Log BSD.Bound Real

namespace P5.Trial.Radius
variable {C : Type*} [Category* C] [Preadditive C] [Price C]
  {r : Rate} {S : Radius r} {a : ℝ} {X Y : C} {f : X ⟶ Y}

lemma For.left (h : S.For a f) (T : Radius r) : (S.add T).For a f :=
  fun t => price_mono (h t) (le_add ..) le_rfl

lemma For.right (h : S.For a f) (T : Radius r) : (T.add S).For a f :=
  fun t => price_mono (h t) (le_add' ..) le_rfl

lemma of_good {R : Realization} {I : Type} {u : I → ℝ} {X Y : I → Raw R.A}
    {g : ∀ i, X i ⟶ Y i}
    (h : R.plot.Good (.quick u) (fun i => (g i).matrix)) :
    ∃ S : Radius .lin, ∀ i, S.For (u i) (g i) :=
  let hc := R.W.plotA_quick (F := g) h
  of_family hc.1 hc.2

end P5.Trial.Radius
namespace P2.Realization
variable (R : Realization) [R.World] (P : Primary)

/-- Crop request. -/
structure CropJob where
  v : ℝ
  x : ℝ
  p : ℝ
  t : ℝ
  q : ℝ
  u : ℝ
  w : |p| ≤ exp v
  z : |t| ≤ exp v
  w' : |q| ≤ exp v
  z' : |u| ≤ exp v

public lemma cheap_core : (R.kit P).CheapCrop := by
  let g (j : CropJob) := R.cropL j.x P.obj.ι j.p j.t j.q j.u
  have b : R.plot.Good (.quick CropJob.v) (fun j => (g j).matrix) := by
    have t := (Lin.refl CropJob.v).exp
    exact R.good_cropL CropJob.x (Budget.room _ _)
      (Budget.quick_sm.mpr (((t.of_le' CropJob.z).sub (t.of_le' CropJob.w)).max (.const _ _)))
      (Budget.quick_sm.mpr (((t.of_le' CropJob.z').sub (t.of_le' CropJob.w')).max (.const _ _)))
  obtain ⟨S,h⟩ := Radius.of_good (g := g) b
  exact ⟨S,fun {v} _ x {p t q u} hp ht hq hu => h ⟨v,x,p,t,q,u,hp,ht,hq,hu⟩⟩

lemma compare_weight (p : Nat.Primes) (n : ℕ) {v w : ℝ} (h : v ≤ w) (k : 0 ≤ w) :
    n * Real.log p.val * (Fintype.card P.obj.ι / R.b * v) ≤
    eyeUnit p n * ((R.kit P).r * w) := by
  have a := (Real.log_pos (by exact_mod_cast p.prop.one_lt : (1:ℝ) < p.val)).le
  have b := div_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card P.obj.ι)) R.b_pos.le
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h b)
    (mul_nonneg (Nat.cast_nonneg n) a)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left ..)) a)
      (mul_nonneg b k))

lemma discount (lo : P.obj.DRWeights 0 1) (p : Nat.Primes) {w : ℝ} (h : 0 ≤ w) : w * P.mean p ≤ w :=
  mul_le_of_le_one_right h ((P.mean_le_hi p).trans (by exact_mod_cast P.hi_le_of_one lo))

public lemma laws_core (lo : P.obj.DRWeights 0 1) : (R.kit P).Laws where
  pair_symm := Ne.symm
  supp_symm {x y _ _ f} h := by
    change f.over (R.live {y,x})
    rw [Set.pair_comm]
    exact h
  supp_zero _ _ _ _ := Proj.Hom.over.zero
  supp_add := Proj.Hom.over.add
  supp_neg := Proj.Hom.over.neg
  supp_comp := Proj.Hom.over.comp
  supp_crop _ _ _ _ _ := R.cropL_over (Set.mem_insert _ _)
  r_nonneg := div_nonneg (Nat.cast_nonneg _) R.b_pos.le
  mass_le := Backdrop.abs_mass_le
  mass_bump b d := by
    change (Backdrop.bump b d).mass = Backdrop.mass b + d
    simp [Backdrop.mass, Backdrop.bump, Backdrop.pin_pole]
  size_bump := Backdrop.size_bump
  bump_zero _ := Backdrop.pin_zero ..
  bump_add _ _ _ := Backdrop.pin_add ..
  shorten x {_ _ _ _ _} ha hp h _ _ := R.sheet_shorten x P _ _ ha hp h
  tail x {_ _ _ _ _} ha h k _ _ := R.sheet_tail x P _ _ ha h k
  cutoff x {_ _ _ _ _} ha h k _ _ := R.sheet_cutoff x P _ _ ha k h
  increase x {_ _ _ _ _} ha h k _ _ := R.sheet_mono x P _ _ ha k
    (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr h))
  len_band x {_ _} h s :=
    (R.eye_archL x s.1 s.2 P.obj.ι).le.trans <|
      ENNReal.ofReal_le_ofReal <| R.compare_weight P _ _
        (sup_le le_rfl (sub_nonneg.mpr h)) (sub_nonneg.mpr h)
  size_V x {_ _ _ _} ha hp ht s :=
    (R.sheet_size_low x P s.1 s.2 lo ha hp ht).le.trans <|
      ENNReal.ofReal_le_ofReal <| R.compare_weight P _ _
        (add_le_add le_rfl (discount P lo _ ha.le)) (add_nonneg (sub_nonneg.mpr hp) ha.le)
  size_cutoff x {b a c p t} ha h hp ht s := by
    refine (R.sheet_size_low x P s.1 s.2 lo (ha.trans_le h) hp ht).le.trans ?_
    refine le_trans ?_ (add_le_add (R.sheet_size_low x P s.1 s.2 lo ha hp
      ((add_le_add le_rfl h).trans ht)).ge le_rfl)
    apply le_trans _ ENNReal.ofReal_add_le
    refine ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp ?_)
    rw [← mul_sub, ← mul_sub, add_sub_add_left_eq_sub, ← sub_mul]
    exact R.compare_weight P _ _ (discount P lo _ (sub_nonneg.mpr h)) (sub_nonneg.mpr h)

end P2.Realization

/-! ### Inner jump -/

namespace P3.Odd
variable (R : Realization) [R.World] (P : Primary)

lemma hop_sends (lo : P.obj.DRWeights 0 1) (x) (d : Drop) (b : Backdrop) (s t) (w : s ≤ b.mass) (p n) :
    (R.sheet x P b d.a s t p n).push ((R.eye p n).map (hop R P x d s t)) ≤
      R.sheet x P (b.bump (32 * d.amt)) (d.a / d.k) s t p n := by
  refine R.swing_sheet_low _ _ _ _ _ lo d.a_pos d.ratio_pos w ?_ ?_
    (d.fee_pays _) ?_
  · refine w.trans ?_
    simp [Backdrop.bump, Backdrop.mass, Backdrop.pin_pole, d.amt_pos.le]
  · rw [Backdrop.atDepth, Backdrop.atDepth, Backdrop.pin_pole, add_sub_right_comm]
    exact le_rfl
  · intro
    rw [Drop.jumper_motion]
    exact d.plays_jump (R.costs _) pgood_ratCast

namespace Config

structure Jump (r : Config) where
  v : ℝ
  x : ℝ
  p : ℝ
  t : ℝ
  s : Step
  fits : r.motor.Fits v s
  left : |p| ≤ exp v
  right : |t| ≤ exp v

variable (r : Config)

lemma cheap :
    ∃ S : Radius .lin, ∀ j : r.Jump,
      S.For j.v (hop R P j.x (asDrop j.s) j.p j.t) := by
  refine Radius.of_good (good_hop R P _ (drop_budget _ Jump.fits) (Budget.quick_sm.mpr ?_))
  have e := (Lin.refl (fun j : r.Jump => j.v)).exp
  exact ((e.of_le' Jump.right).sub (e.of_le' Jump.left)).max (.const _ _)

/-! ### Recoup at x -/

namespace Job
variable {R P r} (j : r.Job R P)

def f := r.recoup.tone R j.route.x j.step j.thin

def down := j.f.low P j.route.p j.e.t (j.route.p - j.h) (j.e.t - j.h)

def up := j.f.high P j.route.p j.route.z (j.route.p - j.h) j.e.z

lemma turn : j.e.z ≤ j.route.z - j.f.h := by
  change j.e.z ≤ j.e.z + j.h - j.h
  simp

lemma up_sends (lo : P.obj.DRWeights 0 1) : (R.kit P).Sends j.up
    ((R.kit P).V j.route.x (Backdrop.raise j.e.b r.f j.e.step.a)
      (r.K * j.e.step.a) j.route.p j.route.z)
    ((R.kit P).V j.route.x j.e.b j.e.step.a (j.route.p - j.h) j.e.z) := by
  intro s
  refine j.f.high_sheet P lo (mul_pos (zero_lt_one.trans_le r.one_le) j.pos) j.pos ?_
    ((sub_le_self _ j.h_pos.le).trans j.start_le) le_rfl j.turn ?_ s.1 s.2
    (fun _ => r.recoup.tone_high ..)
  · rw [Backdrop.mass, Backdrop.pole_raise, Pole.width_add]
    exact j.start_le.trans (le_add_of_nonneg_right (Pole.width_nonneg j.f.saving))
  · rw [Backdrop.pole_raise, sub_le_iff_le_add]
    exact le_rfl

variable (k : Packet R P r j.route)

def deep := j.f.low P j.route.p k.t' (j.route.p - j.h) j.e.z

lemma deep_turn : j.e.z ≤ k.t' - j.f.h :=
  j.turn.trans (sub_le_sub k.x_long le_rfl)

lemma long : j.e.z ≤ k.t' := (j.deep_turn k).trans (sub_le_self _ j.f.nn)

lemma deep_sends (lo : P.obj.DRWeights 0 1) : (R.kit P).Sends (j.deep k)
    ((R.kit P).V j.route.x j.e.b ((1 - j.e.δ) * j.e.step.a) j.route.p k.t')
    ((R.kit P).V j.route.x j.e.b j.e.step.next (j.route.p - j.h) j.e.z) := by
  rw [← j.ratio]
  intro s
  exact j.f.low_sheet P lo (mul_pos (by linarith [j.ready.δ_lt]) j.pos) j.step.ratio_pos
    j.start_le ((sub_le_self _ j.h_pos.le).trans j.start_le)
    le_rfl (j.deep_turn k) le_rfl s.1 s.2 (fun _ => r.recoup.tone_low ..)

def bridge : (r.acc R P).Bridge j.e where
  t' := k.t'
  bg := k.bg
  q := k.s
  u := k.u
  u' := k.u'
  count := k.count
  S := j.down
  S' := j.deep k
  A := k.A
  A' := k.long
  B i := k.B i ≫ j.up

lemma split :
    j.deep k + (R.cropL j.route.x P.obj.ι j.route.p k.t' j.route.p j.route.z ≫ j.up) =
    j.f.n • R.cropL j.route.x P.obj.ι j.route.p k.t' (j.route.p - j.h) j.e.z :=
  congrArg (j.deep k + ·) (j.f.crop_high P le_rfl j.turn le_rfl k.x_long)
    |>.trans (j.f.recombine P le_rfl (j.deep_turn k))

lemma cancel :
    j.route.weight • j.deep k + ∑ i, k.long i ≫
        many R P j.route.y j.route.list k.s k.u' j.route.n ≫ k.B i ≫ j.up =
    (j.route.weight * j.f.n) •
      R.cropL j.route.x P.obj.ι j.route.p k.t' (j.route.p - j.h) j.e.z := by
  rw [mul_smul, ← j.split k, nsmul_add, ← Preadditive.nsmul_comp,
    ← k.cancel, Preadditive.sum_comp]
  simp only [Category.assoc]

lemma sound (lo : P.obj.DRWeights 0 1) {S : Radius .lin} (hs : S.For j.e.v j.down)
    (ha : ∀ i, S.For j.e.v (k.A i))
    (hb : ∀ i, S.For j.e.v (k.B i ≫ j.up)) :
    (j.bridge k).Sound S where
  x_long := j.long k
  width_lo := k.width_lo
  width_hi := k.width_hi
  y_short := k.y_short
  y_long := k.y_long
  fits := by
    have le : exp (j.e.v / 4) ≤ exp (j.e.v / 2) :=
      exp_le_exp.mpr (by linarith [j.ready.size])
    exact ⟨j.ready.step.upper.trans le, j.ready.step.lower.trans le,
      k.size.trans j.box, k.start.trans j.box, k.stop.trans j.box⟩
  bound := k.bound
  shorten_S :=
    (j.f.crop_low P le_rfl le_rfl le_rfl (j.ready.le.trans (j.long k))).trans
      (j.f.low_crop P le_rfl (j.deep_turn k) le_rfl
        ((sub_le_self _ j.f.nn).trans j.ready.le)).symm
  shorten_A := k.short
  lowers := j.deep_sends k lo
  there i s := k.there i _ _
  back i := Obs.Sends.comp (f := k.B i) (fun _ => k.back i _ _) (j.up_sends lo)
  cancel := by
    rw [acc_many]
    exact j.cancel k
  supp_S := j.f.low_over P (Set.mem_insert _ _)
  supp_A := k.supp_A
  supp_B i := (k.supp_B i).comp (j.f.high_over P (Set.mem_insert _ _))
  price_S := hs
  price_A := ha
  price_B := hb

end Job

section
variable {R P r} {I : Type} (j : I → r.Job R P)

lemma budget : Tone.Budgeted (.quick (u j)) (fun i => (j i).f) :=
  (recoup_budget j).tone R _ (Budget.quick_sm.mpr (thin j))

lemma good_down : R.plot.Good (.quick (u j)) (fun i => (j i).down.matrix) := by
  have s := speed j
  refine (budget j).low P (Budget.quick_sm.mpr ?_) (Budget.quick_sm.mpr ?_)
    (fun _ => le_rfl) (fun _ => le_rfl)
  · exact (s.short.sub s.start).max (.const _ _)
  · exact ((s.short.sub (h j)).sub (s.start.sub (h j))).max (.const _ _)

lemma good_up : R.plot.Good (.quick (u j)) (fun i => (j i).up.matrix) := by
  have s := speed j
  refine (budget j).high P (Budget.quick_sm.mpr ?_) (Budget.quick_sm.mpr ?_)
    (fun _ => le_rfl) (fun i => (j i).turn)
  · exact (s.long.sub s.start).max (.const _ _)
  · exact ((z j).sub (s.start.sub (h j))).max (.const _ _)

variable (k : ∀ i, Packet R P r (j i).route)

abbrev Index := Σ i, Fin (k i).count

lemma pool (lo : P.obj.DRWeights 0 1)
    (ha : R.plot.Good (.quick (u j ∘ Sigma.fst))
      (fun ij : Index j k => ((k ij.1).A ij.2).matrix))
    (hb : R.plot.Good (.quick (u j ∘ Sigma.fst))
      (fun ij : Index j k => ((k ij.1).B ij.2).matrix)) :
    ∃ S : Radius .lin, ∀ i, ((j i).bridge (k i)).Sound S := by
  obtain ⟨A,a⟩ := Radius.of_good ha
  obtain ⟨D,d⟩ := Radius.of_good (good_down j)
  obtain ⟨B,z⟩ := Radius.of_good
    (g := fun ij : Index j k => (k ij.1).B ij.2 ≫ (j ij.1).up)
    ((good_up (fun ij : Index j k => j ij.1)).mul hb)
  exact ⟨D.add (A.add B), fun i =>
    (j i).sound (k i) lo ((d i).left _)
      (fun l => ((a ⟨i,l⟩).left _).right _) (fun l => ((z ⟨i,l⟩).right _).right _)⟩

end
end Config

lemma accelerator (lo : P.obj.DRWeights 0 1) (ex : Excursion R P) :
    ∃ a : Accelerator (R.kit P), a.Laws := by
  obtain ⟨r,h⟩ := ex
  refine ⟨r.acc R P, ?_⟩
  constructor
  · exact fun x {s} _ {_ _ _} _ h => hop_crop R P x (asDrop s) le_rfl h
  · exact fun x {s} _ {_ _ _} h _ => hop_crop R P x (asDrop s) h le_rfl
  · intro x s hs b p t w _
    have d := hop_sends R P lo x (asDrop s) b p t w
    rw [asDrop_ratio hs, asDrop_a hs, ← r.shift hs] at d
    exact fun _ => d _ _
  · intro x y _ s _ p t _
    exact hop_over R P x (asDrop s) p t (Set.mem_insert _ _)
  · obtain ⟨S,c⟩ := r.cheap R P
    exact ⟨S, fun {v} _ x {s} hs {p t} _ hp ht => c ⟨v,x,p,t,s,hs,hp,ht⟩⟩
  · let j := @id (r.Job R P)
    obtain ⟨k,a,b⟩ := h (Config.speed j)
    obtain ⟨S,q⟩ := Config.pool j k lo a b
    exact ⟨S, fun e he => ⟨_,q ⟨e,he⟩⟩⟩

end P3.Odd

public theorem P2.Realization.yields_core (R : Realization) [R.World] (P : Primary)
    (lo : P.obj.DRWeights 0 1)
    {mode : Mode} (ex : Excursion R P) (pulse : (R.kit P).Pulses mode) :
    (R.kit P).Yields mode :=
  let ⟨a,s⟩ := accelerator R P lo ex
  (R.kit P).yields (R.laws_core P lo) (R.cheap_core P) pulse a s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
