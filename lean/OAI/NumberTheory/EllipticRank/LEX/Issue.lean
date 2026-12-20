module

public import OAI.NumberTheory.EllipticRank.LEX.Coin
public import OAI.NumberTheory.EllipticRank.LEX.Print
public import OAI.NumberTheory.RankCircuits.DeskTheory.Flight

/-! Cashout at a mounting. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace
open Config
variable {τ : E.Trace} {c d : E.Chart} {X : Exact E.Ω} {α : Type} {f : E.Ω → α}

lemma aug_p (g : τ.Good X) (l : τ.Live X f)
    {Y} (y : τ.Knows Y X) :
    τ.Good ((X + tap f).stamp 0 + Y) ∧
      τ.p ((X + tap f).stamp 0 + Y) = τ.p (X.stamp 0 + Y) := by
  rw [Test.add_stamp, add_right_comm]
  have a := (g.stamp 0).add (Knows.stamp_r.mpr y)
  have b := a.add ((Knows.stamp_l (d := 0)).mpr ((Knows.stamp_r.mpr l).trans (.le Test.fst_le)))
  exact ⟨b, le_antisymm ((a.cold.bid.free (l.may 0) Test.fst_le).bound b.cold)
    (a.cold.mono b.cold Test.fst_le)⟩

lemma tariff_tap {Ω β : Type} [Finite Ω] [Nonempty Ω] {x : Reel E.C Ω α} (hx : x.Stock)
    (g : α → β) :
    E.tariff x (.exact 1 g) = x.H g * (E.D / E.Z) := by
  rw [tariff,Test.exact_dil,mul_one,manifest_exact,hx.send_price _ E.D_pos.le]
  ring

lemma zero_lin {n} {u} (a : Linear n u) : u 0 = 0 := by simpa using a.smul_eq 0 0

lemma price_zero_script {Ω : Type} [Finite Ω] [Nonempty Ω] {x : Reel E.C Ω c.ctx.Ω}
    (hx : x.Stock) (v : Flavor E.K) {T : Config E.S E.K c.ctx.Ω} (g : T.Good)
    {n : ℕ} {Y : Clock → Exact E.Ω} (k : Script n Y) :
    x.price v (c.manifestAt 0 (Y 0) + T) = x.price v T := by
  induction k generalizing T with
  | zero => simp [Chart.manifestAt]
  | add _ _ a b =>
    dsimp
    rw [c.manifest_add,add_assoc,a ((show (c.manifestAt _ _).Good from
      good_manifest _ _ _).add g),b g]
  | tap f u =>
    dsimp
    rw [c.manifest_tap,zero_lin u,mul_zero,neg_zero,zero_add]
    exact hx.send_zero v g _

namespace Mount
variable (h : τ.Mount c d X f)
include h

abbrev basis (_h : τ.Mount c d X f) := (τ.block c X f).emit (c.mirror d)
lemma stock : h.basis.Stock := h.book.emit

def medal : Station E.C α := h.stock.promote.box

lemma basis_base (v : E.Mode) :
    h.basis.price (flavor v) 0 =
      (c.mirror d).price (flavor v) 0 - τ.credit v * E.Z := by
  refine h.book.price _ good_zero ?_
  simpa using (h.baseline v).mono_left (fast.horizon_le _)

lemma basis_cold (T : Exact α) :
    E.tariff h.basis T = τ.p (X.stamp 0 + T.pull f) := by
  obtain ⟨g,e⟩ := aug_p h.frame h.live (h.live.pull T)
  have l := h.price_limit none _ (r := τ.p _) (h.small.add (Scoped.pull h.uses T)) (by simpa only [Test.widen_plain] using g.cold.limit)
  rw [e] at l
  simp only [credit_none,sub_zero,flavor,h.echo.left.roll.cold_zero,add_zero] at l
  refine (div_eq_iff E.Z_pos.ne').mpr (h.book.price _ (good_manifest _ _ _) ?_)
  refine (l.mono_left (fast.horizon_le _)).congr fun s => ?_
  rw [← add_assoc,c.manifest_add,c.manifest_from]
  rfl

lemma price (v : Flavor E.K) {T : Config E.S E.K α} (g : T.Good) :
    h.medal.reel.price v T ≤
      (c.mirror d).price v (pull (f ∘ c.emb) T) := by
  apply (h.stock.promote_price v g).trans
  apply ((h.book.playable le_rfl).price (f := f ∘ c.emb) rfl h.echo.left.roll h.stock.roll v g).trans
  simp only [Reel.Multi.script, block,zero_lin τ.back_lin,zero_lin τ.origin_lin,
    zero_lin (τ.offset_lin c),shift_zero,zero_mul,sub_zero]
  exact (price_zero_script h.echo.left.toStock v ((good_pull _).mpr g) (cue_script τ c _)).le

lemma colors : d.Colors f h.medal where
  uses := h.uses.mono h.sub
  cold g := by
    apply (h.price .cold g).trans
    rw [Chart.mirror,Reel.price_screen d.reel_ready.roll h.echo.left.roll _
      ((good_pull _).mpr g),pull_pull]
    have e : (f ∘ c.emb) ∘ (c.read ∘ d.emb) = f ∘ d.emb :=
      funext fun _ => h.uses.emb _
    rw [e]

lemma bound (T) : E.tariff h.medal.reel T ≤ τ.p (X.stamp 0 + T.pull f) := by
  rw [← h.basis_cold]
  exact div_le_div_of_nonneg_right (h.stock.promote_price .cold (good_manifest _ _ _)) E.Z_pos.le

lemma rate : E.rate h.medal = τ.H X f := by
  change h.basis.promote.e * _ = _
  rw [h.stock.promote_e,Reel.e,← tariff_tap h.stock,h.basis_cold,Test.exact_pull]
  rfl

lemma base_le (v : Flavor E.K) :
    h.medal.reel.price v 0 ≤ (c.mirror d).price v 0 := by simpa using h.price v good_zero

lemma height (s : Finset E.Place) :
    E.ht h.medal + wt E.K * (∑ v ∈ s, τ.earned v) ≤ ∑ r ∈ τ.roots, r.ht := by
  have ext := (h.book.scripted.extension h.echo.left.toStock h.stock).trans h.stock.promote_ext
  have cap := ext.cap h.echo.left h.medal.ready
  have strict : ∀ v : E.Place, v ∈ s →
      h.medal.reel.price (.fin v) 0 + τ.earned v * E.Z ≤ (c.mirror d).price (.fin v) 0 := by
    intro v _
    rw [← le_sub_iff_add_le]
    exact (h.stock.promote_price _ good_zero).trans_eq (h.basis_base (some v))
  have t := h.echo.left.liquid_rebate (t := 0) h.medal.ready (u := 0) (fun _ => h.base_le _) s
    _ (fun _ => 0) strict (fun w => by simpa using h.base_le (.arch w))
  simp only [Reel.Ready.liquid_zero,← Finset.sum_mul,← mul_assoc,Finset.sum_const_zero,
    mul_zero,add_zero] at t
  have j : h.medal.ready.ht + wt E.K * (∑ v ∈ s, τ.earned v) * E.Z ≤ c.reel_ready.ht :=
    le_trans (add_le_add (le_add_of_nonneg_right (sub_nonneg.mpr cap)) le_rfl)
      (t.trans h.echo.height)
  refine le_trans ?_ (c.ht h.within h.holds.sound)
  simpa only [add_div,mul_div_cancel_right₀ _ E.Z_pos.ne'] using!
    div_le_div_of_nonneg_right j E.Z_pos.le

end Mount
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
