module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Slit

/-!
# Two-slot section slit formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L) (i j : ℝ)


open _root_.Filter _root_.Topology

def frame (F : Light L.K) (b : ℝ≥0 × ℝ≥0) :=
  (m.hl j).sections b.2 ((m.hl i).kernel b.1 F.pr)

/-- Section-image in the sector-age box. Project second slot and then
first slot; each projection is by the date kernel with identification by a
radix from the tight width (`portFits` modulo switching slots). -/
def projection (e d : Sector m.μ) (s t) (F : Light L.K) (b : ℝ≥0 × ℝ≥0) :=
  (m.portL e s b.1 _).down ((m.portR d t b.2 _).down (m.frame e.tag d.tag F b))

structure GoodFrame (i j : ℝ) (F : Light L.K) : Prop where
  rng {w w' : ℝ≥0} (u) (k : w ≤ w') :
    L.unary.map (m.port i w w' ▷ₐ _) (m.frame i j F (w,u)) ≤ m.frame i j F (w',u)
  rng' (w) {u u' : ℝ≥0} (k : u ≤ u') :
    L.unary.map (_ ◁ₐ m.port j u u') (m.frame i j F (w,u)) ≤ m.frame i j F (w,u')
  rat : ∀ᶠ w in atTop,
    (B.R.ofN _).Rational (L.D.sub.incl ((m.hl i).kernel w F.pr))

variable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {e d : Sector m.μ} (he : OnReel e) (hd : OnReel d)
    {F : Light L.K} (g : m.GoodFrame e.tag d.tag F)
include hs ht g

lemma projection_mono : MonotoneOn (m.projection e d s t F)
    (Set.Ici (e.width s,d.width t)) := by
  rintro ⟨w,u⟩ k ⟨v,b⟩ _ h
  exact le_trans
    (m.carryL hs.le k.1 h.1 (m.portR_square _ (g.rng u h.1)))
    ((m.portL ..).mono_down (m.carryR ht.le k.2 h.2 (g.rng' _ h.2)))

omit hs g

lemma projection_le_wide (w u) (k : d.width t ≤ u) :
    m.projection e d s t F (w,u) ≤ m.wide e d s t F w := by
  apply Plug.mono_down
  have p := ((m.hl d.tag).arcLaws _).sections_le (m.portDate ht.le k) ((m.hl e.tag).kernel w F.pr)
  exact ((m.portR ..).mono_down p).trans (m.port_down ht.le k _).le

include hs he hd g

lemma projection_le (b) (k : (e.width s,d.width t) ≤ b) :
    m.projection e d s t F b ≤ m.slit e d s t F := by
  obtain ⟨w,h,l⟩ := ((m.wide_slit hs ht he hd (F := F)).and (eventually_ge_atTop b.1)).exists
  have le : b ≤ (w,b.2) := ⟨l,le_rfl⟩
  exact (m.projection_mono hs ht g k (k.trans le) le).trans
    ((m.projection_le_wide ht w b.2 k.2).trans h.le)

/-- Projected sections increase to the primal slit. -/
lemma projection_tendsto :
    Tendsto (m.projection e d s t F) atTop (𝓝 (m.slit e d s t F)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨w,h,rat,k⟩ := ((m.wide_slit hs ht he hd (F := F)).and
    (g.rat.and (eventually_ge_atTop (e.width s)))).exists
  have ex := ((m.hl d.tag).arcLaws _).exhaust (d.date ht.le) rat
  obtain ⟨u,r,l⟩ := ((ex.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (d.width t))).exists
  have trial : dist (m.projection e d s t F (w,u)) (m.slit e d s t F) < ε := by
    rw [← h, dist_comm]
    refine lt_of_le_of_lt ((m.portL ..).dist_down ..) ?_
    let x := (m.hl e.tag).kernel w F.pr
    let p := m.portR d t u ((m.hl e.tag).wire w)
    change dist (m.reel.wind d t x) (p.down (m.frame e.tag d.tag F (w,u))) < ε
    have q : p.down (m.frame e.tag d.tag F (w,u) ⊔ p.den) = p.down (m.frame e.tag d.tag F (w,u)) := by
      rw [Plug.down,Plug.down,sup_assoc,sup_idem]
    rw [← m.port_down ht.le l x, ←q]
    exact lt_of_le_of_lt (p.dist_down ..) r
  have v : (e.width s,d.width t) ≤ (w,u) := ⟨k,l⟩
  filter_upwards [eventually_ge_atTop (w,u)] with b hb
  refine lt_of_le_of_lt ?_ trial
  rw [dist_eq_rdist,dist_eq_rdist,rdist_of_le (m.projection_le hs ht he hd g _ v),
    rdist_of_le (m.projection_le hs ht he hd g _ (v.trans hb))]
  exact sub_le_sub_left (rk_mono (m.projection_mono hs ht g v (v.trans hb) hb)) _

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
