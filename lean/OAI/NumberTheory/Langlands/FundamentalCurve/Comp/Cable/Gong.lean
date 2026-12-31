module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bars

/-! High slot tests. The p-side bonus as an initial specialization potential. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open Audit
variable [Venue B] {t} {U : t.Voice} {u v w ρ : ℝ}

structure Gong (H : t.Screen) (y : ℝ) where
  z : ℝ
  pos : 0 ≤ z
  field : ℝ → t.Voice
  steady {a} : 0 ≤ a → a ≤ z → Steady (field a)
  fall (K) {w} : 0 ≤ w → Falling (fun a => rk (field a K w))
  mean (K) {w} : 0 ≤ w → t.mass K * y ≤ ∫ a in 0..z, rk (field a K w)
  hits {s : Span B} {K u w a} : 0 ≤ a → a ≤ z → 0 ≤ u → u ≤ w →
    t.Hears s K (a+w-u) →
    sample (field a) s K u w ≤ s.sp (t.T u) (H u)

abbrev check (t : Cable B L) (K w u) (e : ℝ) (Y : (t.T u).Cut) : Till (t.S K w) :=
  ⟨t.T u, t.emit K w ≫ₐ t.clip u e w,Y⟩

lemma depth_pos (K : Box L) (r a) : 0 ≤ K.lowerDepth r a :=
  mul_nonneg (le_max_right ..) K.band.lower_pos.le

lemma depth_mono (K : Box L) (r) : Monotone (K.lowerDepth r) := by
  intro a b h
  have := K.band.lower_pos
  unfold Box.lowerDepth
  gcongr

lemma depth_add (K : Box L) (r) {a b} (u : 0 ≤ a) (v : 0 ≤ b) :
    K.lowerDepth r a + K.lowerDepth r b ≤ K.lowerDepth r (a+b) := by
  unfold Box.lowerDepth

  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ K.band.lower_pos.le
  have := mul_pos K.pos (logPrime_pos r)
  cases max_cases (a - K.age * logPrime r) 0 <;>
    cases max_cases (b - K.age * logPrime r) 0 <;>
    cases max_cases (a+b - K.age * logPrime r) 0 <;> linarith

namespace Gong
variable {H : t.Screen} {y : ℝ} (g : Gong H y) (K : Box L)

abbrev span : Span B := ⟨t.p,0,K.lowerDepth t.p g.z⟩

def radius (w) :=
  ⨆ a, ⨆ (_ : 0 ≤ a), ⨆ (_ : a ≤ g.z),
    (g.span K).chunk (t.S K w) (K.lowerDepth t.p a) (g.field a K w)

def credit (w) (x) := rk (g.radius K w ⊓ (g.span K).sp (t.S K w) x)

lemma credit_bot (w) : g.credit K w ⊥ = 0 := by
  rw [credit,(g.span K).bot,inf_bot_eq,rk_bot]

lemma credit_top (hw : 0 ≤ w) :
    K.band.lower * (t.mass K * y - K.age * logPrime t.p * rk (⊤ : (t.S K w).Cut))
      ≤ g.credit K w ⊤ := by
  rw [credit,(g.span K).top,inf_top_eq]
  have h := (g.span K).part_volume (t.S K w) (g.radius K w) (fun a => g.field a K w) ⊤
    (by simpa using g.fall K hw)
    g.pos (mul_pos K.pos (logPrime_pos t.p)).le K.band.lower_pos.le
    (c:=0) le_rfl (by rw [zero_add]; exact le_rfl)
    (fun a p l => by rw [zero_add,top_inf_eq]; exact le_iSup₂_of_le a p (le_iSup_of_le l le_rfl))
  simp only [top_inf_eq] at h
  apply le_trans _ h
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (by gcongr; exact g.mean K hw) K.band.lower_pos.le)
    (rk_nonneg _)


lemma bonus {e} (hu : 0 ≤ u) (hu' : u ≤ e) (he : e ≤ w)
    {Y} (i : H u ≤ Y) (x) :
    let q := t.check K w u e Y
    q.Charged x t.p (g.credit K w x - g.credit K w (q.next x) +
      K.lowerDepth t.p (e-u) * (rk x - rk (q.next x))) := by
  intro q
  let b := K.lowerDepth t.p (e-u)
  let A := t.S K w
  let s := (g.span K).after (-b)
  let m := s.ender 0 A
  have n : s.Fits 0 := ⟨neg_nonpos.mpr (depth_pos ..),depth_pos ..⟩
  have ker : m.ker ≤ q.toll s := by
    suffices s.chunk A 0 ⊤ ≤ q.toll s by rwa [s.strip n,s.top,top_inf_eq] at this
    apply s.section_toll q n
    let r := s.thru 0
    have d : t.Hears r K (e-u) := ⟨rfl,n.1,by change 0- -b ≤ b; simp⟩
    change _ ≤ (r.red.map (_ ≫ₐ _ ≫ₐ _)).pull _
    rw [AF.map_seq,AF.map_seq,←Mor.seq_assoc,
      r.fill (h:=t.shorten K e w) (j:=t.emit K e) (t.high K (hu.trans hu') he),

      Mor.seq_assoc,quiet hu hu' d,Mor.seq_zero,Mor.zero_pull]
    exact le_top
  have rad : g.radius K w ≤ m.push (q.toll s) := by
    refine iSup_le fun a => iSup_le fun p => iSup_le fun l => ?_
    let c := K.lowerDepth t.p a
    have k : 0 ≤ c := depth_pos ..
    have j : c ≤ s.b := depth_mono _ _ l
    let r := s.thru c
    have d : t.Hears r K (a+e-u) := by
      refine ⟨rfl,n.1.trans k,?_⟩
      change c - -b ≤ _
      rw [add_sub_assoc,sub_neg_eq_add]
      exact depth_add _ _ p (sub_nonneg.mpr hu')
    rw [←s.chunk_end n k j]
    apply Mor.push_mono _ (s.section_toll q ⟨n.1.trans k,j⟩ _ ?_)
    change _ ≤ (r.red.map (_ ≫ₐ _ ≫ₐ _)).pull _
    rw [←Mor.push_le_iff,AF.map_seq,AF.map_seq,Mor.seq_push,Mor.seq_push,
      (g.steady p l).feed_head d.prime K (hu.trans hu') he]
    exact (g.hits p l hu hu' d).trans (r.mono _ i)
  have toll : m.pull (g.radius K w) ≤ q.toll s := by
    apply (m.pull_mono rad).trans
    rw [Mor.pull_push]
    exact sup_le le_rfl ker
  have h := q.charge_piece x s _ toll
  rw [s.suffix_gap n,s.suffix_gap n,show 0-s.a = b by change 0- -b=b; simp] at h
  rw [mul_sub,show ∀ a b c d : ℝ, a-b+(c-d)=a+c-(b+d) by intros; ring]
  exact h


end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Gong
