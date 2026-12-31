module
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Hit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting.ActingEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Bin
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-! # Splicing valid shots into a screen -/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open EN Meters

/-! A transfer lemma for the splice step. -/

namespace Splice

variable {B : Base} {K : LabelKit} {N : Sky K B.R} [N.Good] [N.Grouped]
    {S : Script K} (M : Sky.Screen B N S)
    {p : Nat.Primes} (hr : ∀ i : S.samples.Name p, N.reg (M.sample i))

include hr

lemma eq_of_loc [B.R.GroupingEval] {v : B.R.Place} (hv : v.SectorOf (B.prime p))
    {ω : (B.prime p).Eval} (hp : ω.Picks v) {A} {x y : S.T p A}
    (e : (M.loc p v).stage.eval x = (M.loc p v).stage.eval y) :
    (M.eval ω).stage.eval x = (M.eval ω).stage.eval y := by
  have rel : (M.prime p).stage.Rel (Play.pi (fun τ : (B.prime p).Eval => (M.eval τ).stage))
      (fun _ a b => N.reg a ∧ ∀ τ, N.eval τ a = b τ) :=
    Acting.rel_eval (N.evalGood _) (fun i => ⟨hr i, fun _ => rfl⟩)
      (fun _ _ => ⟨Sky.Good.reg_sun .., fun _ => Sky.Good.eval_sun ..⟩)
  have hx := rel.eval x
  have hy := rel.eval y
  simp only [Play.pi_eval] at hx hy
  apply dist_eq_zero.mp
  rw [← hx.2, ← hy.2, ← hv.part_expand hp, ← (N.restricts hv).eval _ hx.1 hy.1,
    M.res_eval hv, M.res_eval hv, e,dist_self]

end Splice

namespace Dial

open ArithmeticGeometry.Langlands

variable [Fire] {o : OrdFrame} {T : PlaceTower} {B : Base}
  {N : Sky o.kit B.R} [B.Regular] [N.Good]
  (D : Dial o T B N) {E : Set Nat.Primes}
  {Q : Case o → Prop} (a : ∀ i : Label Q, D.S.Cut i.val)

abbrev splice : Sky.Screen B N (script T D.C Q) where
  sample := D.M.sample
  shot i := (D.S.ink (a i)).state

private lemma low (i : Label Q) (t : ℝ) {u : B.R.Place} (ω : u.Eval) :
    Emits i.val.tape (N.fiberSun ω (dilate t ((D.splice a).shot i))) (anchor _ _ 0) := by
  have hz : Emits i.val.tape ((D.splice a).shot i) 0 :=
    Em.le_def.mp (D.rated.indicators.lamp_readWire (wire _ _ _) (a i)).nonneg
  simpa only [dilate_zero,Solar.map_zero,anchor_zero] using
    sun_emit (N.fiberSun ω) (Em.emit_dilation hz t)

variable [N.Grouped] [BoxBranchAPI] {D} (h : D.On E)

include h

private lemma aim (i : Label Q)
    (hc : D.S.roller.Covered E i.val.b.profile (a i))
    {p} (hp : p ∈ E) {n} (k : i.val.F ≤ T.K n) (v : AbovePrime (T.K n) p)
    {t : ℝ} (ht : 0 ≤ t) :
    let u := B.place _ v.val.toPlace
    Emit (vecLab _ _ _) (readMap _ _ _ _)
      (N.sun u (dilate t (D.S.ink (a i)).state))
      ((D.M.loc p u).sample (i.val.name (through T k v) t)) := by
  have e : (D.S.disk v).Works (bar (through T k v) i.val.b.profile) :=
    ⟨h.valid hp v,bar_good i.val.b.step⟩
  dsimp only
  rw [D.S.ink_sp]
  exact ((e.entry_test ht (Console.exact_gauge _) _).mp
    (Disk.emits_face.mpr (hc hp k v ht))).2

variable [B.R.Grouping] [B.R.GroupingEval]

theorem splice_valid
    (mass : ∀ i, rk (a i) = i.val.m.r i.val.F * i.val.b.profile.mass)
    (cost : ∀ i, D.S.base.h (a i) ≤ ↑(i.val.cost D.C))
    (cover : ∀ i : Label Q, D.S.roller.Covered E i.val.b.profile (a i)) :
    (D.splice a).Valid E o.labScale.rate 1 where
  pos := h.pos
  rate_eq := h.rate_eq
  reg hp := h.reg hp
  height i b hb := by
    change b = i.val.cost D.C at hb
    rw [hb,one_mul]
    exact (D.S.ink_height (a i)).trans_le (cost i)
  correct {p} hp ω := by
    intro A c x y r req hc
    cases req with
    | sample i t => exact h.correct hp ω (.sample (S:=script T D.C D.P) i t) hc
    | shot i t b =>
      change Label Q at i
      have ht : 0 ≤ (t:ℝ) := t.2
      change dist (N.fiberSun ω (dilate t (D.S.ink (a i)).state)) (anchor _ _ b)^2 = _
      rw [dist_anchor_sq,Solar.norm,Solar.lon_map,dist_dilate_zero _ ht,lon_dilate _ ht,
        D.S.ink_rank, h.rate_fiber, mul_pow,D.S.ink_sq,mass,
        OrdFrame.Axes.r,mul_assoc _ (_:ℝ) i.val.b.profile.mass,i.val.b.mass,one_mul,one_mul]
      rfl
    | test test =>
      rcases test with ⟨rfl,old⟩|new
      · cases old with
        | dist d h₁ h₂ => exact h.correct hp ω (.test (.inl ⟨rfl,.dist d h₁ h₂⟩)) hc
        | direct d e h₁ h₂ => exact h.correct hp ω (.test (.inl ⟨rfl,.direct d e h₁ h₂⟩)) hc
        | project d e f g hf hg hu =>
          exact h.correct hp ω (.test (.inl ⟨rfl,.project d e f g hf hg hu⟩)) hc
      · cases new with
        | low i t _ =>
          rw [mul_zero,sq_eq_zero_iff,dist_eq_zero]
          exact low D a i t ω
        | aim i t _ k v =>
          rw [mul_zero,sq_eq_zero_iff,dist_eq_zero]
          apply Splice.eq_of_loc (D.splice a) (h.reg hp) (B.subsector_prime v.prop)
            (B.sector_eq_iff.mp hc)
          exact aim a h i (cover i) hp k v t.2

theorem rescreen (Q : Case o → Prop)
    (g : ∀ c, Q c → D.S.roller.Shot E D.C c) :
    ∃ M' : Sky.Screen B N (script T D.C Q),
      M'.Valid E o.labScale.rate 1 ∧
      ∀ {p} (i : Meters.Ordinary.Name o p), M'.sample i = D.M.sample i := by
  choose x m b c using (fun i : Label Q => g i.val i.prop)
  exact ⟨_,splice_valid x h m b c,fun _ => rfl⟩

end Dial
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
