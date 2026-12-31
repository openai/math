module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Form

/-!
# Raw sector slit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)


open _root_.Filter

/-- Slit, primal orientation. On the pair of sector-tight sector-age
slots x, y on their arithmetic tapes (before conditioning). -/
def slit (e d : Sector m.μ) (s t : ℝ) (F : Light L.K) :=
  Classical.epsilon fun q => ∀ᶠ w in atTop, m.wide e d s t F w = q

variable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {e d : Sector m.μ} (he : OnReel e) (hd : OnReel d)
    {F : Light L.K}

include hs ht he hd

omit ht he hd in
lemma wide_prefix {u} (b : s ≤ u) :
    ∀ᶠ w in atTop, (m.portL e s (e.width u) _).down (m.wide e d u t F w)
        = m.wide e d s t F w := by
  filter_upwards [eventually_ge_atTop (e.width u)] with w k
  exact m.twiceL hs.le b k ..

lemma wide_slit : ∀ᶠ w in atTop, m.wide e d s t F w = m.slit e d s t F := by
  obtain ⟨u,hu,b⟩ := ((m.site.eventually_covers t F).and (eventually_ge_atTop s)).exists
  let v := u.toNNReal
  refine Classical.epsilon_spec (p := fun q => ∀ᶠ w in atTop, m.wide e d s t F w = q) ?_
  refine ⟨(m.portL e s (e.width u) _).down (m.wide e d u t F v),?_⟩
  filter_upwards [eventually_ge_atTop v,m.wide_prefix hs (t:=t) (e:=e) (d:=d) (F := F) b] with w k p
  rw [←p,m.wide_unique (hs.trans_le b) ht he hu ((Real.le_coe_toNNReal _).trans k) hd
    (Real.le_coe_toNNReal u)]

lemma slit_prefix {u} (b : s ≤ u) :
    (m.portL e s (e.width u) _).down (m.slit e d u t F) = m.slit e d s t F := by
  obtain ⟨_,p,r,q⟩ := ((m.wide_prefix hs (t:=t) (e:=e) (d:=d) (F := F) b).and
    ((m.wide_slit (F := F) hs ht he hd).and (m.wide_slit (F := F) (hs.trans_le b) ht he hd))).exists
  rwa [← q,← r]

lemma slit_pass (h : m.site.Covers s t F) :
    m.Pass d t (m.slit e d s t F) (m.front e s F s.toNNReal) := by
  have k := Real.le_coe_toNNReal s
  obtain ⟨w,r,q⟩ := ((m.wide_slit (F := F) hs ht he hd).and (eventually_ge_atTop s.toNNReal)).exists
  rw [← r,m.wide_unique hs ht he h (k.trans q) hd k]
  exact m.front_pass hs ht k

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
