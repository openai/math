module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Concert

/-! The p-reservoir and payoff for a single test. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


open Audit
variable [Venue B] {t} {F : t.Tune} {z : ℝ}

variable {ι : Type} [Fintype ι]
namespace Concert
variable (c : Concert F ι) {a : ℝ}

abbrev ν (i) := (c.K i).band.lower
abbrev maxD := c.I.upperDepth t.q c.W

lemma within (i) : (c.K i).upperDepth t.q c.W ≤ c.maxD := by
  have ha := c.pw
  have h := logPrime_pos t.q
  have k := c.I.pos
  unfold maxD Box.upperDepth
  apply mul_le_mul _ (Real.exp_le_exp.mpr (c.sub i).1.2) (c.K i).band.upper_pos.le
    (by positivity)
  gcongr
  exact (c.sub i).2

lemma covers (i p) : (c.K i).lowerDepth p c.W ≤ c.maxD := by
  apply le_trans _ (c.within i)
  unfold Box.lowerDepth Box.upperDepth
  have l := mul_pos (c.K i).pos (logPrime_pos p)
  have n := c.pw
  have h := mul_pos (c.K i).pos (logPrime_pos t.q)
  exact mul_le_mul (max_le (by linarith) (by linarith))
    (c.K i).band.lower_lt_upper.le (c.K i).band.lower_pos.le (by linarith)

lemma maxD_pos : 0 ≤ c.maxD :=
  mul_nonneg (add_nonneg c.pw (mul_nonneg c.I.pos.le (logPrime_pos _).le)) c.I.band.upper_pos.le

abbrev main : Span B := ⟨t.p,-c.T,c.maxD⟩
abbrev dry (i a) := c.X.dry F c.b a (c.K i) c.W
abbrev dP (i) := (c.K i).lowerDepth t.p

lemma normal : c.main.Fits 0 := ⟨neg_nonpos.mpr c.time.le,c.maxD_pos⟩


lemma nP (i) (h : a ≤ c.W) : c.main.Fits (c.dP i a) :=
  ⟨c.normal.1.trans (depth_pos ..),(depth_mono _ _ h).trans (c.covers i _)⟩

def color (i) :=
  ⨆ a, ⨆ (_ : 0 ≤ a), ⨆ (_ : a ≤ c.W),
    c.main.chunk (c.room i) (c.dP i a) (c.solo i ⊓ c.dry i a)

abbrev glow := mix (c.mic c.main c.W) c.color
abbrev credit (x) := rk (c.glow ⊓ c.main.sp c.stage x)

lemma free : c.credit ⊥ = 0 := by rw [credit,c.main.bot,inf_bot_eq,rk_bot]

lemma color_le (i) : c.color i ≤ c.main.sp (c.room i) (c.solo i) := by
  refine iSup_le fun _ => iSup_le fun _ => iSup_le fun h => ?_
  rw [c.main.strip (c.nP i h)]
  exact le_trans inf_le_left (c.main.mono _ inf_le_left)

abbrev softPay (i) := ∫ a in 0..c.W, rk (c.V i ⊓ c.soft i a)
abbrev basePay (i) := c.ν i * (c.softPay i - (c.K i).age * logPrime t.p * rk (c.V i))

lemma billing (i) : c.basePay i + c.T*rk (c.V i) ≤ rk (c.color i) := by
  have eq (a) : rk (c.solo i ⊓ c.dry i a) = rk (c.V i ⊓ c.soft i a) := by
    rw [←kept (t.la _ le_rfl c.pw).monic,(t.la _ le_rfl c.pw).monic.push_inf,
      c.rules.dry_lft c.tune _ _ _ le_rfl c.pw,
      ←Mor.seq_push,t.closed _ c.pw,Mor.aid_push]

  have sub {a} (pa : 0 ≤ a) (ha : a ≤ c.W) :
      c.main.chunk (c.room i) (c.dP i a) (c.solo i ⊓ c.dry i a) ≤ c.color i :=
    le_iSup₂_of_le a pa (le_iSup_of_le ha le_rfl)
  have v := c.main.part_volume (c.room i) (c.color i) (c.dry i) (c.solo i)
    (fun _ _ _ _ l => rk_mono (inf_le_inf le_rfl (c.X.dry_anti c.tune _ _ c.pw l)))
    c.pw (mul_nonneg (c.K i).pos.le (logPrime_pos t.p).le) (c.K i).band.lower_pos.le
    c.normal.1 (by rw [zero_add]; exact (c.nP i le_rfl).2)
    (fun _ p h => by rw [zero_add]; exact sub p h)
  simp only [eq] at v
  have r : rk (c.solo i) = rk (c.V i) := c.kept_i ..
  rw [r] at v
  apply le_trans _ v
  apply add_le_add le_rfl
  have d : c.dry i 0 = ⊤ := by
    rw [dry,Accent.dry,zero_add,c.base _ _ c.pw,top_sup_eq]
  have a := sub le_rfl c.pw
  have l : c.dP i 0 = 0 := by
    have := mul_pos (c.K i).pos (logPrime_pos t.p)
    rw [dP,Box.lowerDepth,max_eq_right (by linarith),zero_mul]
  rw [l,d,inf_top_eq] at a
  have s := c.main.strip_size c.normal (c.room i) (c.solo i)
  rw [r,show 0-c.main.a=c.T by simp] at s
  rw [←s]
  exact rk_mono (le_inf a ((c.main.strip c.normal _ _).le.trans inf_le_right))


lemma credit_all : (∑ i, c.basePay i) + c.T*rk c.all ≤ c.credit c.all := by
  rw [c.all_size,Finset.mul_sum,←Finset.sum_add_distrib]
  have le : c.glow ≤ c.main.sp c.stage c.all := by
    rw [all,root,c.lift]
    exact mix_le _ fun i => (Mor.push_mono _ (c.color_le i)).trans
      (c.main.move (le_mix (c.bus _) _ i))
  rw [credit,inf_of_le_left le,glow,(c.split c.main t.hp (c.normal.1.trans c.normal.2) c.pw).size]
  exact Finset.sum_le_sum fun _ _ => c.billing _

abbrev mark (u) := play F u ⊔ c.X.tape u

lemma tint (s : Span B) (i a) (h : t.Hears s (c.K i) a) :
    (s.red.map (t.emit (c.K i) c.W)).push
      (s.sp (c.room i) (F a (c.K i) c.W)) ≤ s.sp (t.T c.W) (play F c.W) := by
  rw [← feed,←sample_self (F a) s (c.K i) c.pw]
  exact plays F a _ _ c.pw le_rfl (h.longer (by linarith))

lemma tint_mark (s : Span B) (i a) (h : t.Hears s (c.K i) (a+c.b)) :
    (s.red.map (t.emit (c.K i) c.W)).push (s.sp (c.room i) (c.dry i a)) ≤
      s.sp (t.T c.W) (c.mark c.W) := by
  rw [dry,Accent.dry,(c.rules.field c.pw _ _).exact_mix
    (c.tune.anti (le_add_of_nonneg_right c.nonneg) _ _ c.pw) s h.prime,Mor.push_sup]

  exact sup_le ((c.tint _ _ _ h).trans (s.mono _ le_sup_left))
    ((Mor.push_mono _ (s.mono _ inf_le_right)).trans
      (s.move ((c.rules.marks _ c.pw).trans le_sup_right)))

lemma chunk_push {A D : B.R.Bundle} (f : Mor A.obj D.obj) (s : Span B) {a} (h : s.Fits a)
    {x y} (l : ((s.thru a).red.map f).push ((s.thru a).sp A x) ≤ (s.thru a).sp D y) :
    (s.red.map f).push (s.chunk A a x) ≤ s.sp D y := by
  rw [Span.chunk,←Mor.seq_push,←s.place.slide_nat,Mor.seq_push]
  exact (Mor.push_mono _ l).trans ((s.strip h _ y).le.trans inf_le_left)

abbrev radio := c.main.red.map (t.emit c.I c.W)
abbrev area := c.main.after 0

lemma glow_le {Y} (h : ∀ i a, 0 ≤ a → a ≤ c.W →
    (c.main.red.map (t.emit (c.K i) c.W)).push
      (c.main.chunk (c.room i) (c.dP i a) (c.solo i ⊓ c.dry i a)) ≤ Y) :
    c.radio.push c.glow ≤ Y := by
  rw [Mor.push_le_iff]
  refine mix_le _ fun i => ?_
  rw [←Mor.push_le_iff,←Mor.seq_push,
    c.main.paste (h:=t.emit (c.K i) c.W) (t.law.res_emit (c.sub i) c.pw),Mor.push_le_iff]
  exact iSup_le fun a => iSup_le fun p => iSup_le fun l => Mor.push_le_iff.mp (h i a p l)


lemma glow_mark : c.radio.push c.glow ≤ c.main.sp (t.T c.W) (c.mark c.W) := by
  refine c.glow_le fun i a p l => ?_
  have e : t.Hears (c.main.thru (c.dP i a)) (c.K i) (a+c.b) := by
    refine ⟨rfl,(c.nP i l).1,?_⟩
    change c.dP i a - -c.T ≤ _
    rw [sub_neg_eq_add]
    exact (add_le_add le_rfl (c.safe i)).trans (depth_add _ _ p c.nonneg)
  let s := c.main.thru (c.dP i a)
  exact chunk_push _ _ (c.nP i l)
    ((Mor.push_mono _ (s.mono _ inf_le_right)).trans (c.tint_mark _ _ _ e))

lemma glow_off :
    (c.main.ender 0 (t.T c.W)).push (c.radio.push c.glow) ≤ c.area.sp (t.T c.W) (play F c.W) := by
  rw [Mor.push_le_iff]
  refine c.glow_le fun i a p l => ?_
  have k : 0 ≤ c.dP i a := depth_pos ..
  have j := (c.nP i l).2
  rw [←Mor.push_le_iff,←Mor.seq_push,c.main.place.slide_nat,Mor.seq_push,
    c.main.chunk_end c.normal k j]
  let s := c.area.thru (c.dP i a)
  have e : t.Hears s (c.K i) a := ⟨rfl,k,(sub_zero (c.dP i a)).le⟩
  have v := s.mono (c.room i) (le_trans (inf_le_right (a:=c.solo i))
    (c.X.dry_le c.tune c.nonneg a _ c.pw))
  exact chunk_push _ c.area ⟨k,j⟩ ((Mor.push_mono _ v).trans (c.tint _ _ _ e))


abbrev bar := c.main.thru 0
abbrev overflow (u x) := gap
  (c.bar.sp (t.T u) ((c.stand u).out x)) (c.bar.sp (t.T u) (c.mark u))

lemma glow_pay {u} (p : 0 ≤ u) (l : u ≤ c.W) (x) :
    (c.stand u).Charged x t.p
      (c.credit x - c.credit ((c.stand u).next x) + c.overflow u x -
        c.T*(rk x - rk ((c.stand u).next x))) := by
  let Y := (c.main.red.map (c.stand u).f).push c.glow
  have e : Y = (c.main.red.map (t.edge u c.W)).push (c.radio.push c.glow) := by
    change (c.main.red.map (_ ≫ₐ _)).push c.glow = _
    rw [AF.map_seq,Mor.seq_push]
  have mark : Y ≤ c.main.sp (t.T u) (c.mark u) := by
    rw [e]
    apply (Mor.push_mono _ c.glow_mark).trans
    apply c.main.move
    rw [Concert.mark,Mor.push_sup,c.tune.law.pre p l]
    exact sup_le_sup le_rfl (c.rules.head p l)
  have off : (c.main.ender 0 (t.T u)).push Y ≤ c.area.sp (t.T u) (play F u) := by
    rw [e,←Mor.seq_push,c.main.place.slide_nat,Mor.seq_push]
    exact (Mor.push_mono _ c.glow_off).trans (c.area.move (c.tune.law.pre p l).le)
  have h := (c.stand u).radiate c.main x c.glow c.normal (c.mark u) le_sup_left mark off
  dsimp only at h
  rw [Till.rk_out,show 0-c.main.a=c.T by simp] at h
  exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Concert
