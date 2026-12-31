module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Line
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldScalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyConvex

/-!
Sustained rays via diverging requests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Assembly Oscillator Filter Literal Mask Capture

variable {p : ℕ} [Fact p.Prime] {I J W N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

open World
open scoped NNRat

variable [Process] [Helpers] [Finite L] [∀ n, Finite (Ls n)]
variable {a : Apt N} {t : ℝ}

private lemma advance {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
    {q : ℚ≥0} {g f : Assembly.Price} {x : Signal p L} {r s : ℝ}
    (hs : 0 ≤ s) (hr : s ≤ r)
    (h : Available c P K (.step c.frame (a.site g.1) x g.2 q))
    (h' : Available c P K (.step c.frame (a.site (g + r • f).1) x (g + r • f).2 q)) :
    Available c P K (.step c.frame (a.site (g + s • f).1) x (g + s • f).2 q) := by
  obtain ⟨u,hu,e⟩ : ∃ u ∈ Set.Icc (0:ℝ) 1, s = u*r := by
    rcases hs.eq_or_lt with rfl|hs
    · exact ⟨0,by simp, by simp⟩
    · have rp := hs.trans_le hr
      exact ⟨s/r,⟨by positivity,(div_le_one rp).mpr hr⟩,(div_mul_cancel₀ _ rp.ne').symm⟩
  have k : g + s • f = (1-u) • g + u • (g + r • f) := by
    rw [e,smul_add,mul_smul,← add_assoc,← add_smul,sub_add_cancel,one_smul]
  rw [k,Offer.step]
  change Available _ _ _ ⟨_, (q:ℝ)*((1-u)*_ + u*_), _⟩
  rw [mul_add,mul_left_comm _ (1-u), mul_left_comm _ u]
  exact Available.interpolate a h h' hu
variable {D : Stage p N κ} {w : World D}
variable {x : Raw p Ls} {k m : Ω → ℕ} {f : Assembly.Price}

lemma ray_of_shot (hk : Tendsto k D.U atTop) (hm : Tendsto m D.U atTop)
    (hv : w.Val t x (-1))
    (hit : ∀ᶠ i in D.U, Shot (D.c i) (w.k i) a t (k i) (m i) f (x i)) :
    w.Ray a x f := by
  let g := vert t (-2)
  have hc : w.Firm (a.site g.1) x g.2 := by
    simpa [g,vert,Apt.site] using (Val.read hv).firm (show (-2:ℝ) < -1 by norm_num)
  refine ⟨g,fun s hs => Firm.read ?_⟩
  intro q
  refine has_step ?_
  filter_upwards [w.visit hit, w.market_good, w.market_sub, (hc q).market_step,
    (Val.live hv).isOpen.market,
    w.visit (hm.eventually (fine_dvd q)),
    w.visit ((tendsto_natCast_atTop_atTop.comp hk).eventually (eventually_ge_atTop s))]
    with i hi hg hsub h0 hx hq he
  obtain ⟨l,rfl⟩ := hq
  refine advance hs (r := k i.n) he h0 ?_
  exact (Available.of_mem hg (hsub.stock hi)).multiple hx l

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
