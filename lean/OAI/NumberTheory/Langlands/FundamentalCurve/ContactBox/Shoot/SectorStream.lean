module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Zoom
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Sampler
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Stream
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-!
# Streaming check modulo slit placement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level
open scoped Ac NNReal

namespace Shoot

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} (m : Shoot L)

open _root_.MeasureTheory _root_.Filter _root_.Topology

variable (e : Sector m.μ) {s t : ℝ} {c : Cartridge}

lemma same (hs : 0 < s) (hc : 0 < c.width) (A F : Light L.K) (hf : A.mass + F.mass ≤ c.width)
    (hd : Disjoint (tsupport A) (tsupport F)) :
    rk (rev (m.reel.center (m.χ.read s) c A ⊔ m.reel.center (m.χ.read s) c F)) ≤
      (∫ x, A.pr.crossing F.pr x ∂m.site.lam) / c.width / s := by
  let w := c.width.toNNReal
  change rk (rev ((m.χ.read s).sp ((m.hl c.tag).kernel w A.pr) ⊔
    (m.χ.read s).sp ((m.hl c.tag).kernel w F.pr))) ≤ _
  rw [soak_rev _ hs, m.mass, Real.coe_toNNReal _ hc.le,div_div,mul_comm c.width s,mul_left_comm s (m.tape c.tag).mult,
      ← mul_div_mul_left _ (s*c.width) (m.mult_pos c.tag).ne']
  exact div_le_div_of_nonneg_right
    (m.bound c.tag (hf.trans (Real.le_coe_toNNReal _)) hd hs.le) (mul_pos (m.mult_pos c.tag) (mul_pos hs hc)).le

lemma shade (hs : 0 < s) (A F Y : Light L.K) (ha : A.mass ≤ c.width) (hf : F.mass ≤ c.width)
    (hy : Y.Away) (k : A.Clears F Y) :
    m.reel.center (m.χ.read s) c F ≤
      m.reel.center (m.χ.read s) c A ⊔ (m.χ.read s).mark (m.site.depth Y) _ :=
  m.beam c.tag (fun _ _ hp hq => (k _ (subset_closure hp.ne') _ (subset_closure hq.ne')).le)
    (ha.trans (Real.le_coe_toNNReal _)) (hf.trans (Real.le_coe_toNNReal _))
    hs (m.site.depth_nonneg _) (m.fee_depth hy).ge

lemma cross_le (hs : 0 < s) (ht : 0 < t) (A F : Light L.K) (c) :
    rk (rev (m.reel.left (m.χ.read t) e s c A ⊔ m.reel.right (m.χ.read t) e s c F)) ≤
      rk (rev (m.reel.wind e s (m.reel.film c A) ⊔
        L.unary.ten.cyl _ (m.χ.residue (m.reel.film c F)))) := by
  unfold Reel.left Reel.right
  refine ((drift m.χ).upper_rev ht ..).trans ?_
  rw [(drift m.χ).tan.cyl,(drift m.χ).tan.fixed (m.valid.wind e hs _)]

namespace Zoom

variable {m} {e : ℕ → Sector m.μ} (h : m.Zoom e)
include h

lemma cross (hs : 0 < s) (ht : 0 < t) (hc : 0 < c.width)
    (A F : Light L.K) (hf : A.mass + F.mass ≤ c.width)
    (r : ℝ) (hr : (∫ x, A.pr.crossing F.pr x ∂m.site.vol) / c.width / s < r) :
    ∀ᶠ n in atTop,
      rk (rev (m.reel.left (m.χ.read t) (e n) s c A ⊔
               m.reel.right (m.χ.read t) (e n) s c F)) ≤ r := by
  let w := c.width.toNNReal
  let y := m.χ.residue ((m.hl c.tag).kernel w F.pr)
  let b := rk (rev ((m.χ.read s).sp ((m.hl c.tag).kernel w A.pr) ⊔ (m.χ.read s).sp y))
  have hb : b < r := by
    refine lt_of_le_of_lt ?_ hr
    rw [show b = _ from soak_rev m.χ hs .., m.mass, Real.coe_toNNReal _ hc.le,
      div_div,mul_comm c.width s,mul_left_comm s (m.tape c.tag).mult,
      ← mul_div_mul_left _ (s*c.width) (m.mult_pos c.tag).ne']
    exact div_le_div_of_nonneg_right
      (m.mixed_bound c.tag (hf.trans (Real.le_coe_toNNReal _)) hs.le) (mul_pos (m.mult_pos c.tag) (mul_pos hs hc)).le
  have t₀ := h.soft.pair m.valid hc hs A (fun _ => y)
    (fun _ => (drift m.χ).tan.mem _)
  filter_upwards [t₀.eventually (le_mem_nhds (sub_neg.mpr hb))] with n hn
  exact (m.cross_le _ hs ht ..).trans ((sub_le_sub_iff_left b).mp hn)

lemma streaming
    (slit : ∀ {s t}, 0 < s → 0 < t →
      ∃ b : ∀ n, m.reel.Splice m.site (m.χ.read t) (e n) s t,
        ∀ F, m.site.Covers s t F →
          Tendsto (fun n => rk (rev ((b n).slit F))) atTop (𝓝 (m.site.toll F / s))) :
    Reel.Streaming m.site m.χ.read m.reel e where
  same := m.same
  beam hs _ := m.shade hs
  cross := h.cross
  slit := slit
  good := (drift m.χ).tan.good
  valid := m.valid
  showing := m.showing rfl
  strips := strips m.χ
  warp := m.warp
  exposed := m.exposed
  coalesces w v u i x eq := by
    subst e
    exact Reel.soft_score m.valid w v u i x h.soft

end Zoom

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
