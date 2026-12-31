module

public import OAI.Geometry.PlaneColoring.Angular.Setup.Rules

/-! Aiming for zone and gap

Given an angle in a configuration, aim from there to another angle,
prescribing both the zone and the gap. Validity and compatibility with
the starting zone suffice: we're asking for the intersection of at most
three arc conditions, compatible in pairs; these arcs are small enough
that we have Helly as on a line.
 -/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD

variable {H : Cover} {s : Score H}
variable {K A M : Type}

open Set

section helly

variable (g : GI) (o : Ang)

private theorem go_inj {x y : ℝ} (hx : x ∈ Ico (-3 : ℝ) (-3+6)) (hy : y ∈ Ico (-3 : ℝ) (-3+6))
    (h : go g o x = go g o y) : x = y := by
  rw [go, go, add_right_inj] at h
  have : Fact (0 < (6:ℝ)) := ⟨by norm_num⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp
    ((Function.Involutive.injective g.frame.sgn_sgn) h)

private theorem arc {a b : Ang} {d : GapI} {x : ℝ}
    (h : diff g a (go g o x) = d) (hb : diff g a b = d) :
    ∃ y ∈ Ioo (x-1) (x+1),
      go g o y = b ∧ ∀ z ∈ uIcc x y, diff g a (go g o z) = d := by
  have hd : d.valid := hb ▸ diff_valid ..
  obtain ⟨i,hi,rfl|rfl⟩ := gap_cases d hd
  · refine ⟨x, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [(diff_exact _ _ _ hi).mp h, (diff_exact _ _ _ hi).mp hb]
    · simpa using h
  · obtain ⟨u, ⟨hu,hu'⟩, e⟩ := (diff_open _ _ _ hi).mp h
    obtain ⟨v, ⟨hv,hv'⟩, rfl⟩ := (diff_open _ _ _ hi).mp hb
    refine ⟨x+(v-u), ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [go_add, e, ← go_add, add_sub_cancel]
    · intro z hz
      refine (diff_open _ _ _ hi).mpr ⟨u+(z-x), ?_, ?_⟩
      · rcases mem_uIcc.mp hz with ⟨_,_⟩ | ⟨_,_⟩ <;> constructor <;> linarith
      · rw [go_add, ← e, ← go_add, add_sub_cancel]

private theorem middle (x y z : ℝ) :
    ∃ t, t ∈ uIcc x y ∧ t ∈ uIcc x z ∧ t ∈ uIcc y z := by
  refine ⟨max (min x y) (min z (max x y)), ?_⟩
  simp only [mem_uIcc]
  grind

theorem diff_helly {a b c : Ang} {d e f : GapI}
    (hab : feasible (diff g a b) e d)
    (hac : feasible (diff g a c) f d)
    (hbc : feasible (diff g b c) f e) :
    ∃ t, diff g a t = d ∧ diff g b t = e ∧ diff g c t = f := by
  obtain ⟨o,hb,ha⟩ := (feasible_iff ..).mp hab
  obtain ⟨u,hc,hu⟩ := (feasible_iff ..).mp hac
  obtain ⟨v,hv,hv'⟩ := (feasible_iff ..).mp hbc
  rw [← go_zero g o] at ha hb
  obtain ⟨x, ⟨hx,hx'⟩, rfl, alongA⟩ := arc g o ha hu
  obtain ⟨y, ⟨hy,hy'⟩, rfl, alongB⟩ := arc g o hb hv'
  obtain ⟨z, ⟨hz,hz'⟩, h, alongC⟩ := arc g o hc hv
  obtain rfl : z = y := go_inj g o ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
  obtain ⟨t,ta,tb,tc⟩ := middle 0 x z
  exact ⟨_, alongA _ ta, alongB _ tb, alongC _ tc⟩

end helly

namespace Setup
variable (w : Setup s K A M)

theorem aim (c : w.Config) (a : Ang) {z : Zone} {d : GapI}
    (hz : w.validZone (w.key c) z)
    (hc : w.compat (w.key c) (w.zone (w.key c) (w.read c a)) d z) :
    ∃ b, diff (w.ambient c) a b = d ∧ w.zone (w.key c) (w.read c b) = z := by
  obtain ⟨da,db⟩ := z
  rw [Params.validZone] at hz
  rw [Params.compat, w.zone_ok] at hc
  simp only [w.zone_ok, Zone.mk.injEq]
  by_cases hb : w.useB (w.key c)
  · obtain ⟨ha,hp⟩ := w.pins_ok c hb
    simp only [ha, hb, hp, ↓reduceIte, Bool.not_true, Bool.false_or,
               Bool.and_eq_true] at hz hc ⊢
    obtain ⟨b,ha',hb',hd⟩ := diff_helly _ hz hc.1.2 hc.2
    exact ⟨b, hd, ha', hb'⟩
  · cases ha : w.useA (w.key c) <;> (simp [ha, hb] at hz hc; simp only [hb, Bool.false_eq_true, ↓reduceIte])
    · obtain ⟨b,hd⟩ := exists_diff (w.ambient c) a _ hc
      exact ⟨b, hd, hz.1.symm, hz.2.symm⟩
    · obtain ⟨b,hd,ha'⟩ := (feasible_iff ..).mp hc.2
      exact ⟨b, hd, ha', hz.2.symm⟩

theorem sym_zone [SweepHypotheses s] (k : K) (x : A) (z : Zone) (d : GapI) :
    w.Sym k x →
    ∃ y, w.validZone k z ∧ w.compat k (w.zone k x) d z →
      w.Pair k x d y ∧
      w.zone k y = z ∧
      (w.isOpenZone k z ∧ isOpenGap d → w.soft k y) := by
  intro h
  by_cases hv : w.validZone k z ∧ w.compat k (w.zone k x) d z
  · obtain ⟨c,a,rfl,rfl⟩ := h
    obtain ⟨b,rfl,rfl⟩ := w.aim c a hv.1 hv.2
    by_cases ho : w.isOpenZone (w.key c) (w.zone (w.key c) (w.read c b)) ∧
                  isOpenGap (diff (w.ambient c) a b)
    · obtain ⟨_,hy⟩ := (w.soften c a b true).exists
      exact ⟨_, fun _ => ⟨⟨_, _, _, rfl, rfl, hy.gap.trans (open_cell _ _ ho.2), rfl⟩,
        hy.zone.trans (w.open_cells_read _ _ _ ho.1), fun _ => hy.soft⟩⟩
    · exact ⟨_, fun _ => ⟨⟨_, _, _, rfl, rfl, rfl, rfl⟩, rfl, fun h => (ho h).elim⟩⟩
  · exact ⟨x, fun h => (hv h).elim⟩

end Setup
end OAI.Geometry.PlaneColoring.Angular
