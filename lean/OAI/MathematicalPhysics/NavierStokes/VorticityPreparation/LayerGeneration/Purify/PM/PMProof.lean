module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PM.OneVariationOnPanel
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Windows


open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.PM

/-! ## Building the absolute stroke transcript

These are general outputs of the variation estimate (with trivial
panel gauge). No pressure input or price propagation needed.
-/

section
namespace Scene
open Brush

variable {p : TierBudgets} (l : Scene p) {X x : R3} {t : ℝ}

lemma arc (hX : l.d.Room X) (ht : t ∈ l.I) : l.Arc X l.a t := ⟨hX, le_rfl, ht.2, ht.1⟩

lemma entry : l.a ∈ l.I := ⟨le_rfl, l.le⟩
lemma exitTime : l.b ∈ l.I := ⟨l.le, le_rfl⟩

lemma offset_self (X) : l.o.offset (X - X) := by simp [Op.offset]

lemma kernel (hX : l.d.Room X) (ht : t ∈ l.I) {s} (hs : s ∈ Icc l.a t) :
    Wash (l.fog X s t) l.cut 1 ∧ ∫ w, l.fog X s t w = 1 := by
  obtain ⟨_, h⟩ := (l.arc hX ht).frame hs
  exact ⟨h.wash, by rw [h.law, Frame.law_mass]⟩

lemma full_wash (hX : l.d.Room X) : Wash (l.fog X l.a l.b) l.cut 1 :=
  (l.kernel hX l.exitTime l.entry).1

lemma mild : 1 ≤ temp p l.load ∧ temp p l.load ≤ p.E ^ 3 := by
  unfold temp
  split <;> constructor <;> payfund []

lemma mild_speed (ht : t ∈ l.I) (hx : x ∈ l.S.dom) :
    ‖l.selfVec t x‖ ≤ p.E ^ (-23 : ℝ) ∧ ‖fderiv ℝ (l.selfVec t) x‖ ≤ p.E ^ (-23 : ℝ) := by
  rw [show l.selfVec t = p.V • (l.vel t ∘ l.S.place l.F t) from rfl,
    fderiv_const_smul_field, Pi.smul_apply, Pi.smul_apply]
  have h := l.valid.speed ht hx
  dsimp only at h
  constructor <;> payfund [h, l.mild]

lemma basic_offer {note : Bool} (hX : l.d.Room X) (ht : t ∈ l.I)
    (hx : l.o.offset (x - X)) {F} (hF : l.dim ≤ F) (hn : note = false → p.E ^ (-23 : ℝ) ≤ F) :
    l.Offer (Panel.basicPanel p) note x l.a t (temp p l.load) F := by
  refine ⟨fun _ h => (h rfl).elim, fun {s} hs {w} hw => ?_⟩
  have hz : (Panel.basicPanel p).w.cap ≤ 0 := le_rfl
  have hd : (Panel.basicPanel p).face (x + w) ⊆ l.S.dom := by
    rintro _ ⟨_, hv, rfl⟩
    dsimp only
    rw [add_right_comm]
    exact hX (Arc.shift (Offer.face hx (n := Panel.basicPanel p) ⟨_, hv, rfl⟩)
      (l := l) (mem_closedBall_zero_iff.mpr hw))
  have hs' := (l.arc hX ht).time hs
  refine ⟨fun b => Panel.basic hz (fun _ hy => l.valid.bound hs' b (hd hy)),
    l.mild.1, hF, fun he => ⟨Panel.basic hz ?_, Panel.basic hz ?_⟩⟩
  · exact fun _ hy => (l.mild_speed hs' (hd hy)).1.trans (hn he)
  · exact fun _ hy => (l.mild_speed hs' (hd hy)).2.trans (hn he)

private lemma coarse_price :
    ∃ F, l.dim ≤ F ∧ p.E ^ (-23 : ℝ) ≤ F ∧ p.tierBudget 229800 * F * temp p l.load ≤ l.o.fee p := by
  rw [dim, fade, Op.fee]
  split
  · rename_i h
    have hf : l.load = false := Bool.eq_false_iff.mpr
      (fun he => by rw [l.valid.isLoad he] at h; contradiction)
    rw [hf, show temp p false = p.D ^ (-0.08 : ℝ) from rfl]
    refine ⟨_, le_rfl, by payfund [], ?_⟩
    payfund []
  · refine ⟨_, ?_, le_rfl, ?_⟩ <;> payfund [l.mild]

section
variable [FeeRule p] [Purse p] [KernelTheory]

lemma coarse (hX : l.d.Room X) (ht : t ∈ l.I) (b) (hx : l.o.offset (x - X)) :
    ‖l.Z b t x - l.filterPair b X l.a t x‖ ≤ l.o.fee p := by
  obtain ⟨_, hF, hn, h⟩ := l.coarse_price
  exact ((l.basic_offer hX ht hx hF (fun _ => hn)).residue
    (l.arc hX ht) hx b).norm_le.trans h

lemma response (ho : l.o.amp = false) (hX : l.d.Room X) (ht : t ∈ l.I)
    (hx : ‖x - X‖ ≤ 100) :
    ‖l.Z false t x - l.filterPair false X l.a t x - ∫ s in l.a..t, l.echo true X s t x‖ ≤
      p.V ^ (-0.0001 : ℝ) := by
  have hy : l.o.offset (x - X) := ⟨hx, by simp [ho]⟩
  refine ((l.basic_offer (note := true) hX ht hy le_rfl (by simp)).variation
    (l.arc hX ht) hy (fun _ => rfl)).norm_le.trans ?_
  rw [dim, fade, ite_eq_right (by simp [ho])]
  payfund [l.mild]

lemma endpoint (hX : l.d.Room X) (b) :
    ‖l.Z b l.b X‖ ≤ ‖l.filterPair b X l.a l.b X‖ + 1 := by
  rw [← sub_le_iff_le_add']
  refine (norm_sub_norm_le ..).trans ((l.coarse hX l.exitTime b
    (l.offset_self X)).trans ?_)
  rw [Op.fee]
  split <;> payfund []

lemma bound_step (hX : l.d.Room X) (b) {M}
    (h : ∀ y ∈ ball X 1, ‖l.Z b l.a y‖ ≤ M) :
    ‖l.Z b l.b X‖ ≤ M + 1 := by
  have hM := (norm_nonneg _).trans (h X (mem_ball_self one_pos))
  have hw := (l.full_wash hX).mono (show l.cut ≤ 1 by payfund []) le_rfl
  exact (l.endpoint hX b).trans (add_le_add
    ((hw.norm_act hM h).trans_eq (one_mul M)) le_rfl)

end

lemma spatial (ht : t ∈ l.I) (b) : ContDiffOn ℝ 2 (l.Z b t) l.S.dom :=
  fun _ hy => (l.pair_reg ht hy b).contDiffWithinAt

lemma restart (ho : l.o = .scrub) (hX : l.d.Room X) {M} (hM : 0 ≤ M)
    (h : ∀ y ∈ ball X 1, ‖l.Z false l.a y‖ ≤ M) :
    ‖l.filterPair true X l.a l.b X‖ ≤ p.tierBudget 209000 * M := by
  have he : l.cut = p.mist := by rw [cut, ho]; rfl
  have hw := he ▸ l.full_wash hX
  have hd : ball X p.mist ⊆ l.S.dom := (ball_subset_ball (by payfund [])).trans hX
  have hf := ((l.spatial l.entry false).mono hd).of_le (show 1 ≤ _ by decide)
  have hp := (l.scrub_cal ho ((l.arc hX l.entry).center)).2
  have hc : EqOn (curl (l.Z false l.a)) (l.Z true l.a) (ball X p.mist) :=
    fun _ hy => l.curl_Z l.entry (hd hy)
  rw [filterPair, ← hw.act_congr hc, ← hw.curl_act hf]
  refine (curl_op.norm_le ..).trans
    ((Finset.sum_le_card_nsmul _ _ (p.tierBudget 208000 * M) ?_).trans ?_)
  · intro i _
    rw [hw.pd_act_left i hf.continuousOn, norm_neg, one_mul]
    exact ((hp.wash_pd i).norm_act hM (fun _ hy =>
      h _ (ball_subset_ball (by payfund []) hy))).trans (by payfund [hM])
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    payfund [hM]

variable [FeeRule p] [Purse p] [KernelTheory]

lemma bound_scrub (ho : l.o = .scrub) (hX : l.d.Room X) {M}
    (h : ∀ y ∈ ball X 1, ‖l.Z false l.a y‖ ≤ M) (b) :
    ‖l.Z b l.b X‖ ≤ p.tierBudget 210000 * (M + 1) := by
  have hM := (norm_nonneg _).trans (h X (mem_ball_self one_pos))
  cases b
  · exact (l.bound_step hX false h).trans (by payfund [hM])
  · exact (l.endpoint hX true).trans (by payfund [l.restart ho hX hM h, hM])

lemma raw : l.d.Raw p l.o l.load l.fog where
  time := l.valid.time
  spatial ht := l.spatial ht
  curl_eq ht _ hy := l.curl_Z ht hy
  bound ht := l.valid.bound ht
  «global» ho _ ht b := ((l.whole ho).pair b).contDiff ht
  global_u ho _ ht := ((l.whole ho).cx_u.contDiff ht).of_le (by decide)
  joint hX _ ht := ((l.arc hX ht).cont_echo true).mono
    (prod_mono Subset.rfl (closedBall_subset_closedBall (by norm_num)))
  kernel hX _ ht := l.kernel hX ht
  scrub ho _ hX := l.scrub_cal ho (l.arc hX l.entry).center
  heat ho _ hX := fun hL hf => l.y_cal ho (l.arc hX l.entry).center hL hf
  coarse hX _ ht b _ hx := l.coarse hX ht b hx
  response ho _ hX _ ht _ hx := l.response ho hX ht hx
  bound_step hX := l.bound_step hX
  bound_scrub ho _ hX := l.bound_scrub ho hX

end Scene

/-! ### Leading terms -/

namespace Scene
open Brush

variable {p : TierBudgets} {l : Scene p} {n : Panel p}
  {X x : R3} {a t H : ℝ}

def Line (l : Scene p) (n : Panel p) (X : R3) (a t H : ℝ) :=
  ∀ b, n.Quote X (l.filterPair b X a t) H

namespace Arc
variable (r : l.Arc X a t)
include r

lemma start : a ∈ l.I := r.time ⟨le_rfl, r.le⟩

lemma room_ball (hx : ‖x - X‖ ≤ 6) : ball x l.cut ⊆ l.S.dom :=
  (ball_subset_ball' (by rw [dist_eq_norm]; linarith [show l.cut ≤ 1 by payfund []])).trans r.room

lemma propagate (h : ∀ w, ‖w‖ ≤ l.cut → l.PairPrice n a (X + w) H) :
    l.Line n X a t H := by
  obtain ⟨_, hP⟩ := r.frame ⟨le_rfl, r.le⟩
  have hg := hP.wash
  intro b
  refine (Panel.Quote.integral (μ := volume)
    (f := fun w y => l.fog X a t w • l.Z b a (y + w)) (fun y hy => ?_)
    (hg.integrable.abs.mul_const H) ?_).mono ?_
  · exact hg.integrable_act ((l.spatial r.start b).continuousOn.mono
      (r.room_ball ((n.face_norm hy).trans (by norm_num))))
  · apply Eventually.of_forall
    intro w
    by_cases he : l.fog X a t w = 0
    · simpa [he] using n.const X (0 : R3)
    · exact (h w (mem_ball_zero_iff.mp (hg.supp (subset_tsupport _ he))).le b).shift.csmul _
  · rw [integral_mul_const]
    payfund [hg.l1, (h 0 (by payfund []) b).nonneg]

lemma create [FeeRule p] (hl : l.load = false) {K} (hK : K ∈ Icc 1 (p.tierBudget 210000))
    (h : ∀ P, (l.sky X).Window p a t l.cut P → ‖P.B.comp n.embed‖ ≤ p.tierBudget 156100 * K)
    (hc : VortexLayer.Spec.Allows n.w (p.tierBudget 159995 * K)) :
    l.Line n X a t (p.D ^ (-0.1 : ℝ) / 2) := by
  obtain ⟨P, hP⟩ := r.frame ⟨le_rfl, r.le⟩
  intro b
  rw [filterPair, hP.law]
  refine (Panel.gev (R := p.tierBudget 156200 * K) (A := p.tierBudget 156003 * temp p l.load)
    (by payfund [hK.1]) (by payfund [hK.2]) (hc.mono (by payfund [hK.1]))
    (fun k z hz => ?_)).mono ?_
  · have hd := r.room_ball (x := X + n.embed z) (by
      rw [add_sub_cancel_left]; exact (n.m.embed_bound hz).trans (by norm_num))
    exact hP.fits.plot k n.embed X z (by payfund [hK.1, h P hP])
      ((l.spatial r.start b).continuousOn.mono hd)
      (fun y hy => l.valid.bound r.start b (hd hy))
  · rw [hl, show temp p false = p.D ^ (-0.08 : ℝ) from rfl]
    payfund []

lemma step [FeeRule p] [Purse p] [KernelTheory]
    (hf : l.Line n X a t (H / 2))
    (h : l.Offer n false X a t (4 * H) p.b) :
    l.PairPrice n t X H := by
  intro b
  have hq := (h.residue r (l.offset_self X) b).mono
    (show _ ≤ H / 2 from by payfund [h.one r])
  exact (((hf b).add hq).mono (add_halves H).le).congr (fun _ _ => (add_sub_cancel ..).symm)

end Arc
end Scene
end

/-! ## Price clip induction -/

open VortexLayer.Spec
variable {p : TierBudgets}

/-! ### Counting reach -/

def rounds (p : TierBudgets) := ⌈p.tierBudget 155000⌉₊

lemma rounds_cost (n : Panel p) : n.w.cap ≤ rounds p :=
  n.nice.cap.trans (Nat.le_ceil _)

lemma rounds_le : (rounds p : ℝ) ≤ p.tierBudget 155090 :=
  (Nat.ceil_lt_add_one (p.pos _).le).le.trans (by payfund [])

lemma rounds_budget : (rounds p : ℝ) ≤ p.tierBudget 155100 := by payfund [rounds_le (p := p)]

def Hops (p : TierBudgets) (o : Op) (k : ℕ) (X x : R3) :=
  ‖x - X‖ ≤ k * p.V ^ (0.641 : ℝ) ∧ (o ≠ .talk → |x 1 - X 1| ≤ k * p.V ^ (0.091 : ℝ))

namespace Hops

variable {o : Op} {k k' : ℕ} {X x y : R3}

lemma self : Hops p o k X X := by
  unfold Hops
  rw [sub_self, sub_self, norm_zero, abs_zero]
  exact ⟨by payfund [], fun _ => by payfund []⟩

lemma trans (h : Hops p o k X x) (h' : Hops p o k' x y) :
    Hops p o (k' + k) X y := by
  unfold Hops
  rw [Nat.cast_add, add_mul, add_mul]
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub y x X).trans (add_le_add h'.1 h.1), fun ho =>
    (norm_sub_le_norm_sub_add_norm_sub (y 1) (x 1) (X 1)).trans (add_le_add (h'.2 ho) (h.2 ho))⟩

lemma jump (h : ‖x - X‖ ≤ 200) {v} (hv : Jump p o v) : Hops p o 1 X (x + v) := by
  unfold Hops
  rw [add_sub_right_comm]
  refine ⟨by payfund [h, hv.1], fun ho => ?_⟩
  rw [show (x + v) 1 - X 1 = (x - X) 1 + v 1 from add_sub_right_comm ..]
  exact (abs_add_le ..).trans (by payfund [h, PiLp.norm_apply_le (x - X) 1, hv.2 ho])

lemma short (h : ‖x - X‖ ≤ 200) : Hops p o 1 X x := by
  simpa using jump (p := p) (o := o) h (v := 0) (jump_small (by simp))

lemma cut {l : Scene p} {w} (hw : ‖w‖ ≤ l.cut) : Hops p o 1 X (X + w) :=
  short (by rw [add_sub_cancel_left]; payfund [Scene.cut.eq_1 l, hw])

lemma talk (h : Hops p o k X x) {o' : Op} (he : o' = .talk) :
    Hops p o' k X x := ⟨h.1, fun hn => (hn he).elim⟩

lemma reach (h : Hops p o k X x) (hk : k ≤ p.tierBudget 155100) : x ∈ o.reach p X :=
  ⟨by payfund [h.1, hk], fun ho => by payfund [h.2 ho, hk]⟩
end Hops

namespace Scene

variable {l : Scene p} {n : Panel p} {X x : R3} {t H : ℝ} {k : ℕ}

lemma room_of_hops (hr : l.o.reach p X ⊆ l.S.dom)
    (h : Hops p l.o k X x) (hk : ((1 + k : ℕ) : ℝ) ≤ p.tierBudget 155100) :
    l.d.Room x :=
  fun _ hy => hr ((h.trans (Hops.short (by rw [← dist_eq_norm]; exact le_of_lt hy))).reach hk)

lemma permits_mark (hm : l.o.mark n.m) : permits l.o n.wide l.a l.b t :=
  fun hw => ⟨Bool.eq_false_iff.mpr (fun he => hw (hm (.inr he))),
    fun he => (hw (hm (.inl he))).elim⟩

lemma SpeedPrice.mono {H'} (h : l.SpeedPrice n t X H) (hle : H ≤ H') :
    l.SpeedPrice n t X H' := ⟨h.1.mono hle, h.2.mono hle⟩

/-! ### The clip race

Raise the ceiling on the spectral penalty by one unit at a time.
Target H does **not change** between rounds. Key step: to reach
round k+1 estimate the leading directly at the desired price
(in fact always full gauge and even H/2). The rest is an error:
a one-unit clip difference only costs a constant; region of reach
grows by one hop to get source quotes for the variation estimate.
This also makes time induction very flexible: propagation from an
entrance quote takes all times at every round; creation uses a heat
clock to enable the direct leading bound, and thus targets *later
times* at later rounds.

`Ready` and `play` below. We also support reach narrower than the
pressure hop if a velocity quote is already available throughout
(used for a seat).
-/

/-- `H` target, `o` determines reach. -/
structure Race (l : Scene p) (n : Panel p) (H : ℝ) where
  o : Op
  after : ℕ → ℝ → Prop
  mem {k : ℕ} {t : ℝ} : after k t → t ∈ l.I
  permit {k : ℕ} {t : ℝ} : after k t → permits l.o n.wide l.a l.b t
  hl : l.load = false
  low : p.D ^ (-0.1 : ℝ) ≤ H
  high : H ≤ p.E ^ (0.2 : ℝ)

namespace Race
variable (r : l.Race n H)

/-- Good starting position: can launch from an earlier time with
leading price already cheap at full gauge. If not using common
reach, we also need advance pressure control. -/
structure Ready (X : R3) : Prop where
  room : l.d.Room X
  launch {k : ℕ} {t : ℝ} (ht : r.after (k + 1) t) :
    ∃ a, l.Arc X a t ∧ (∀ s ∈ Icc a t, r.after k s) ∧ l.Line n X a t (H / 2)
  localPrice (hne : r.o ≠ l.o) {t : ℝ} (ht : t ∈ l.I) : l.SpeedPrice n t X p.b

lemma zero (ht : r.after 0 t) (h : r.Ready X) :
    l.PairPrice (n.clip 0) t X H := by
  intro b
  refine Panel.initial (fun y hy => (l.valid.bound (r.mem ht) b
    (h.room (by rw [mem_ball, dist_eq_norm]; exact
      (n.face_norm hy).trans_lt (by norm_num)))).trans ?_)
  rw [r.hl, show temp p false = p.D ^ (-0.08 : ℝ) from rfl]
  payfund [r.low]

variable [FeeRule p] [Purse p] [ImpulseTheory]

lemma bid (ht : r.after k t)
    (h : ∀ y, Hops p r.o 1 X y → r.Ready y ∧ l.PairPrice (n.clip k) t y H)
    {w} (hw : ‖w‖ ≤ l.cut) :
    l.Bid (n.clip (k + 1)) false t (X + w) (4 * H) p.b := by
  have hw' := h _ (Hops.cut hw)
  refine ⟨fun b => (hw'.2 b).next, by payfund [r.low], by payfund [], fun _ => ?_⟩
  by_cases he : r.o = l.o
  · refine (pressure (n := n.clip (k + 1)) (H := 4 * H) r.hl (r.mem ht) (r.permit ht)
      (by payfund [r.low]) ?_).mono (by payfund [r.low, r.high])
    intro y hy v hv
    have hd := norm_sub_le_norm_sub_add_norm_sub y (X + w) X
    rw [add_sub_cancel_left] at hd
    have hy' := h (y + v) (Hops.jump (hd.trans ((add_le_add hy
      (show ‖w‖ ≤ 1 from by payfund [hw])).trans (by norm_num))) (by rwa [he]))
    exact ⟨hy'.1.room (mem_ball_self (by norm_num)), fun b => (hy'.2 b).next⟩
  · have hs := hw'.1.localPrice he (r.mem ht)
    exact ⟨hs.1.clip _, hs.2.clip _⟩

lemma play (ht : r.after k t)
    (h : ∀ y, Hops p r.o k X y → r.Ready y) :
    l.PairPrice (n.clip k) t X H := by
  induction k generalizing t X with
  | zero => exact r.zero ht (h X .self)
  | succ k ih =>
    obtain ⟨a, ha, hs, hf⟩ := (h X .self).launch ht
    refine ha.step (fun b => (hf b).clip _)
      ⟨fun ht => r.permit (hs _ ht), fun ht => r.bid (hs _ ht) ?_⟩
    intro y hy
    have h' z hz := h z (hy.trans hz)
    exact ⟨h' y .self, ih (hs _ ht) h'⟩

lemma win (ht : r.after (rounds p) t)
    (h : ∀ y, Hops p r.o (rounds p) X y → r.Ready y) :
    l.PairPrice n t X H := fun b => (r.play ht h b).finish (rounds_cost n)

end Race

/-! ### Creation -/

variable [FeeRule p] [Purse p] [ImpulseTheory]

lemma create (hl : l.load = false)
    (hr : l.o.reach p X ⊆ l.S.dom)
    {K} (hK : K ∈ Icc 1 (p.tierBudget 210000))
    (hlad : Nonempty (l.Ladder n.m K)) (hc : Allows n.w (p.tierBudget 159995 * K)) :
    l.PairPrice n l.b X (p.D ^ (-0.1 : ℝ)) := by
  obtain ⟨d⟩ := hlad
  let r : l.Race n (p.D ^ (-0.1 : ℝ)) :=
    ⟨l.o, d.after, d.mem, d.permit, hl, le_rfl, by payfund []⟩
  refine r.win (d.top _ rounds_budget) (fun y hy => ?_)
  have hx := room_of_hops hr hy (by push_cast; payfund [rounds_le (p := p)])
  refine ⟨hx, ?_, fun h => (h rfl).elim⟩
  intro k t ht
  obtain ⟨a, ha, hs, hf⟩ := d.step ht
  have ha' : l.Arc y a t := ⟨hx, ha.1, (d.mem ht).2, ha.2⟩
  exact ⟨a, ha', hs, ha'.create hl hK (hf y ha'.center) hc⟩

/-! ### Carrying an entrance price -/

lemma carry (hl : l.load = false) (hm : l.o.mark n.m)
    (hp : Tape.priceOK p H) (ht : t ∈ l.I) (o : Op)
    (ha : ∀ y, Hops p o (1 + rounds p) X y → y ∈ l.S.dom ∧ l.PairPrice n l.a y H)
    (hs : o ≠ l.o → ∀ y, Hops p o (rounds p) X y → ∀ s ∈ l.I, l.SpeedPrice n s y p.b) :
    l.PairPrice n t X (2 * H) := by
  let r : l.Race n (2 * H) := ⟨o, fun _ s => s ∈ l.I, fun h => h, fun _ => permits_mark hm, hl,
    by payfund [hp.1], by payfund [hp.1, hp.2]⟩
  refine r.win ht (fun y hy => ?_)
  have hx : l.d.Room y :=
    fun _ hz => (ha _ (hy.trans (Hops.short (by rw [← dist_eq_norm]; exact le_of_lt hz)))).1
  refine ⟨hx, ?_, fun hne _ ht => hs hne _ hy _ ht⟩
  intro k t ht
  have he := l.arc hx ht
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact ⟨_, he, fun _ h => he.time h, he.propagate (fun _ hw => (ha _ (hy.trans (Hops.cut hw))).2)⟩

structure Common (l : Scene p) (n : Panel p) (X : R3) (H : ℝ) : Prop where
  hl : l.load = false
  mark : l.o.mark n.m
  ok : Tape.priceOK p H
  dom : l.o.reach p X ⊆ l.S.dom
  entry : ∀ y ∈ l.o.reach p X, l.PairPrice n l.a y H

namespace Common
variable (c : l.Common n X H)
include c

lemma pair (hx : Hops p l.o k X x) (hk : k ≤ p.tierBudget 155095) (ht : t ∈ l.I) :
    l.PairPrice n t x (2 * H) := by
  refine carry c.hl c.mark c.ok ht l.o (fun y hy => ?_) (fun h => (h rfl).elim)
  have h := (hx.trans hy).reach (by push_cast; payfund [hk, rounds_le (p := p)])
  exact ⟨c.dom h, c.entry y h⟩

lemma speed (hx : Hops p l.o k X x) (hk : k ≤ p.tierBudget 155090) (ht : t ∈ l.I) :
    l.SpeedPrice n t x (p.tierBudget 228000 * p.E ^ (-27 : ℝ) * (2 * H)) := by
  refine pressure c.hl ht (permits_mark c.mark) (by payfund [c.ok.1]) (fun y hy v hv => ?_)
  have h := hx.trans (Hops.jump (hy.trans (by norm_num)) hv)
  exact ⟨c.dom (h.reach (by push_cast; payfund [hk])), c.pair h (by push_cast; payfund [hk]) ht⟩

lemma offer (ht : t ∈ l.I) :
    l.Offer n false X l.a t (2 * H) p.E⁻¹ where
  permits _ := permits_mark c.mark
  bid hs _ hw := by
    have hs' : _ ∈ l.I := ⟨hs.1, hs.2.trans ht.2⟩
    exact ⟨c.pair (Hops.cut hw) (by payfund []) hs',
      by payfund [c.ok.1], by payfund [],
      fun _ => (c.speed (Hops.cut hw) (by payfund []) hs').mono (by payfund [c.ok.1, c.ok.2])⟩

lemma propagate (ht : t ∈ l.I) :
    l.PairPrice n t X (2 * H) ∧
    n.Quote X (l.u t) (p.tierBudget 229000 * p.E ^ (-27 : ℝ) * H) ∧
    (∀ b, n.Quote X (fun y => l.Z b t y - l.filterPair b X l.a t y) (p.E ^ (-0.5 : ℝ))) := by
  have hx : Hops p l.o 0 X X := .self
  have h := room_of_hops c.dom hx (by norm_num; payfund [])
  refine ⟨c.pair hx (by payfund []) ht, ?_, fun b => ?_⟩
  · obtain ⟨j⟩ := l.now n ht (permits_mark c.mark)
    refine (j.quote_u (fun y hy => h ?_) (c.speed hx (by payfund []) ht)).mono (by payfund [c.ok.1])
    rw [mem_ball, dist_eq_norm]
    exact hy.trans_lt (by norm_num)
  · exact ((c.offer ht).residue (l.arc h ht) (l.offset_self _) b).mono
      (by payfund [c.ok.1, c.ok.2])

lemma seat (ht : t ∈ l.I) (ho : l.o = .talk) (hb : H ≤ p.b ^ (-102 : ℝ))
    (q : Panel p) (he : q.m = n.m) (hc : Cheaper q.w n.w (p.E ^ 27 * p.b ^ 105))
    (ha : ∀ y ∈ Op.heat.reach p X, l.PairPrice q l.a y H) :
    l.PairPrice q t X (2 * H) := by
  refine carry c.hl (by rw [he]; exact c.mark) c.ok ht .heat ?_ ?_
  · intro y hy
    have hk : ((1 + rounds p : ℕ) : ℝ) ≤ p.tierBudget 155100 := by
      push_cast; payfund [rounds_le (p := p)]
    exact ⟨c.dom ((hy.talk ho).reach hk), ha y (hy.reach hk)⟩
  · intro _ y hy s hs
    have h := c.speed (hy.talk ho) rounds_le hs
    exact ⟨(h.1.cheaper he hc).mono (by payfund [hb, c.ok.1]),
      (h.2.cheaper he hc).mono (by payfund [hb, c.ok.1])⟩

end Common

/-! ### Conclusion -/

lemma good (l : Scene p) : l.d.Good p l.o l.load := by
  refine ⟨l.fog, l.raw, ?_, ?_, ?_, ?_⟩
  · intro hl m hm X hr w hw H hp ha t ht
    have c : l.Common ⟨m, w, hw⟩ X H := ⟨hl, hm, hp, hr, ha⟩
    exact c.propagate ht
  · intro hl ho m X hr w u hw hu hc H hp hb ha ha' t ht
    have hm : l.o.mark m := by rw [ho]; rintro (h | h) <;> contradiction
    have c : l.Common ⟨m, w, hw⟩ X H := ⟨hl, hm, hp, hr, ha⟩
    exact c.seat ht ho hb ⟨m, u, hu⟩ rfl hc ha'
  · intro hl ho X hr w hw hc
    exact create (n := ⟨.x, w, hw⟩) hl hr ⟨by payfund [], by payfund []⟩ (l.ladder_x ho) hc
  · intro hl ho X hr w hw hc
    exact create (n := ⟨.y, w, hw⟩) hl hr ⟨by payfund [], by payfund []⟩ (l.ladder_y ho) hc

end Scene

/-- Stroke parametrix: at all sufficiently late budgets, transcripts are valid. -/
theorem records [ImpulseTheory] : ∀ᶠ p in funded, Records p := by
  filter_upwards [fee_rule, purses] with p hp hq
  intro s hs r o load hr
  obtain ⟨ν, v, err, hd⟩ := hr.driven
  exact Scene.good (p := p) ⟨r, s, o, load, hs, hr, ν, v, err, hd⟩

end VorticityPreparation.LayerGeneration.Purify.PM

end

end OAI.MathematicalPhysics.NavierStokes
