module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Task
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.MotionActual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper

/-!
# Widen and prepare a stair trial task
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Filter

theorem Widen.mono_left {p : ℕ} [Fact p.Prime] {F : GField} {r : Request F} {ι : F →+* Cp p}
    {a b c} (h : Widen r ι b c) (le : a ≤ b) : Widen r ι a c where
  le := le.trans h.le
  sample ε he := by
    obtain ⟨d, hd, s, hs, h'⟩ := h.sample ε he
    exact ⟨d, hd, s, hs, fun hf g _ _ hy ht ↦ h' hf g (hy.mono le.1) (Scope.sub le ht)⟩

namespace Gate

open ArithmeticGeometry.Langlands

variable {p : Nat.Primes} {F : GField} {r : Request F} {ι : F →+* Cp p}

theorem Task.Valid.mono {q : Task p F} {w w'} (h : q.Valid w) (le : w ≤ w') :
    q.Valid w' :=
  ⟨h.plan, h.fits.mono le, h.widen, h.origin⟩

theorem prepare [HighAPI] [BoxBranchAPI] {w}
    (hr : r.Fits p w) (hl : r.Local ι) (a : Scope) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ S in atTop, ∃ b, (Task.mk r ι S t a b).Valid (t+w) := by
  obtain ⟨e, he⟩ := hl
  obtain ⟨y, hy, hit⟩ := he.actual
  have ep : 0 < e := he.1
  obtain ⟨c, le, hz, hyc⟩ := ((eventually_ge_atTop a).and
    ((Scope.mem_ks 0).and (Scope.thick (hy.isRoot (by positivity))))).exists
  have hl : r.Local ι := ⟨_, he⟩
  obtain ⟨b, hb⟩ := exists_widen hr hl c
  filter_upwards [Taper.eventually_stair r hr ht one_pos, eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r.a / r.b))]
    with S hf hs hs'
  exact ⟨b, ⟨⟨_,hr⟩, hl, hs, (div_le_iff₀' hr.slope).mp hs', ht, b.pos, b.high⟩,
    hf.1, hb.mono_left le, y, fun u hu ↦ by
      obtain ⟨d, hd⟩ := exists_rat_gt (u / r.rate p)
      exact ⟨hyc.mono hb.le.1, hb.le.2.2 hz, hu, d, hit d, (div_le_iff₀' hr.rate_pos).mp hd.le⟩⟩

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
