module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Blaze
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Streak
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Screening

/-!
# Raw sector broad stage criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)

variable {I C : Type} [Finite I] [Finite C]


variable [B.R.Ambient] [RectangleTheory] [JetLevelAPI]

variable (l : Line (Sector.rate (μ := m.μ)) I C) (he : ∀ k, OnReel (l.shade k)) {i j : I} (ne : i ≠ j)
include he

lemma glint_anchor (D : Site L.K)
    (cov : ∀ {F}, D.Covers (l.w i) (l.w j) F → m.site.Covers (l.w i) (l.w j) F) :
    (m.standsAt l j m.χ).Streak l.w l.v i j D (fun F => m.glint l ne F m.χ) := by
  let b := m.splice (m.onReel_iff.mp (he i)) (l.w.pos i) (l.w.pos j)
  let r := b.rough (z := m.reel) j ⟨i,ne⟩ l m.valid (m.showing (x := m.χ) rfl (l.w.pos j))
  exact r.streak cov

lemma glint_streak {x : L.CompactPt} (hx : x.label = m.χ.label) :
    (m.standsAt l j x).Streak l.w l.v i j m.site (fun F => m.glint l ne F x) := by
  let m' := m.atPoint hx
  change (m'.standsAt l j m'.χ).Streak l.w l.v i j m.site (fun F => m'.glint l ne F m'.χ)
  revert l
  unfold μ
  rw [← (show m'.χ.label = m.χ.label from hx)]
  intro k hd
  exact m'.glint_anchor k hd ne _ (m.covers_at hx)

lemma blaze_stripe [L.unary.Independent] :
    (m.stands l).Stripe l.w l.v i j m.site (m.blaze l ne) where
  free := m.blaze_free l ne
  mono hf hg le := (m.blaze_pan l ne he hf).le (m.blaze_pan l ne he hg)
    (fun x hx => (m.glint_streak l he ne (he j x hx)).mono hf hg le)
  packet hf k c A ha := (m.blaze_pan l ne he hf).free (m.packet_pan ..) (m.packet_constant ..)
    (fun x hx => (m.glint_streak l he ne (he j x hx)).packet hf k c A ha)
  slide c A F Y ha hf hy h := ((m.packet_pan ..).inf (m.blaze_pan l ne he hy)).le
    ((m.packet_pan ..).sup (m.blaze_pan l ne he (hy.smaller (fun _ => Y.nonneg _))))
    (fun x hx => (m.glint_streak l he ne (he j x hx)).slide c A F Y ha hf hy h)

omit [RectangleTheory] [JetLevelAPI] in
lemma glint_rank {x : L.CompactPt} (hx : x.label = m.χ.label)
    {F} (h : m.site.Covers (l.w i) (l.w j) F) :
    rk (m.glint l ne F x) = (patchAt (l.shade i) x F).mass / (l.shade i).σ / l.w i := by
  let m' := m.atPoint hx
  change rk (m'.glint l ne F m'.χ) = _
  revert l
  unfold μ
  rw [← (show m'.χ.label = m.χ.label from hx)]
  intro k hd kf
  exact (m'.reel.wing_rank j (k.erase j) (m'.runs.good ..) ⟨i,ne⟩
    m'.valid (k.w.pos j) _).trans
    (m'.cutout_rank (m'.onReel_iff.mp (hd i)) (k.w.pos i) (k.w.pos j) (m.covers_at hx kf))

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
