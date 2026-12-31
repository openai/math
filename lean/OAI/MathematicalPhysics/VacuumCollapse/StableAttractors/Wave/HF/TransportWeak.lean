module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefectDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTime

/-!
# Weak null sequences and infinitesimal bounds

At a fixed level on an HScale, along the ultrafilter:

* `Small`: Has, tends to zero in norm.
* `Weak`: bounded at level, tends to zero one level lower. By interpolation
  this last test could be at *any* strictly lower level. On a proper scale,
  also equivalent (given boundedness) to each fixed coordinate tending to zero.
* Preserved by varying operators with uniform bounds (for Weak, need them
  also one level lower). In particular by PDOs on the torus (shift output
  level by minus order).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

open scoped Accelerate FastAdditive FastMat

@[expose] public section
noncomputable section

open PDO
open scoped Matrix.Norms.Elementwise

section

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {S : HScale E} {T : HScale F} {s t : ℝ} {x y : ℋ E}

open Filter

namespace Small

theorem iff_lim : Small S s x ↔ S.Lim s (@x) curU 0 := /-impl-/ by
  constructor
  · intro h
    exact ⟨S.has_zero _, h.has, by simpa only [sub_zero] using h.norm⟩
  · intro h
    exact ⟨h.ev, by simpa only [sub_zero] using h.tendsto⟩

theorem lower (h : Small S s x) (ht : t ≤ s) : Small S t x := /-impl-/
  iff_lim.mpr ((iff_lim.mp h).lower ht)

theorem zero (S : HScale E) (s : ℝ) : Small S s 0 := /-impl-/
  iff_lim.mpr (S.has_zero s).lim_const

theorem congr (h : Small S s x) (he : Ev (x = y)) : Small S s y := /-impl-/
  iff_lim.mpr ((iff_lim.mp h).congr he)

theorem iff_bd : Small S s x ↔ ∀ ε : ℝ, 0 < ε → Ev (S.Bd s x ε) := /-impl-/ by
  constructor
  · intro h ε hε
    have g : Ev (S.norm s x < ε) := h.norm.eventually (gt_mem_nhds hε)
    evt [h.has, g] with a b
    exact a.bd.mono b.le
  · intro h
    refine ⟨(h 1 one_pos).mono (fun g => g.has), tendsto_order.2 ⟨?_, ?_⟩⟩
    · intro r hr
      exact Eventually.of_forall fun _ => hr.trans_le (HScale.norm_nonneg ..)
    · intro r hr
      exact (h _ (half_pos hr)).mono fun g => g.norm_le.trans_lt (half_lt_self hr)

theorem of_bd {C : ℋ ℝ} (hb : Ev (S.Bd s x C)) (hc : Conv C 0) :
    Small S s x := /-impl-/
  iff_lim.mpr (HScale.lim_zero_of_bd hb hc)

theorem add (h : Small S s x) (g : Small S s y) : Small S s (x+y) := /-impl-/ by
  apply iff_lim.mpr
  simpa only [add_zero] using (iff_lim.mp h).add (iff_lim.mp g)

theorem sub (h : Small S s x) (g : Small S s y) : Small S s (x-y) := /-impl-/ by
  apply iff_lim.mpr
  simpa only [sub_zero] using (iff_lim.mp h).sub (iff_lim.mp g)

theorem neg (h : Small S s x) : Small S s (-x) := /-impl-/ by
  simpa only [zero_sub] using (zero S s).sub h

theorem op (h : Small S s x) {f : ℋ (E → F)} {C : ℝ} (hf : Ev (S.Op s T t f C)) :
    Small T t (f x) := /-impl-/ by
  apply of_bd (C := C * S.norm s x)
  · evt [hf, h.has] with a b
    exact a.bd b.bd
  · simpa using h.norm.const_mul C

theorem weak (h : Small S s x) : Weak S s x := /-impl-/
  ⟨⟨1, iff_bd.mp h 1 one_pos⟩, (h.lower (sub_le_self s zero_le_one)).norm⟩

theorem interp (h : Small S t x) (hb : ∃ C, Ev (S.Bd s x C))
    {r : ℝ} (hr : r < s) : Small S r x := /-impl-/ by
  rcases le_or_gt r t with hl | hl
  · exact h.lower hl
  let θ := (s-r)/(s-t)
  have hd := sub_pos.mpr (hl.trans hr)
  have hp : 0 < θ := div_pos (sub_pos.mpr hr) hd
  have hu : θ ≤ 1 := (div_le_one hd).mpr (sub_le_sub_left hl.le s)
  have hm : HScale.mix θ s t = r := by
    unfold HScale.mix
    linear_combination - div_mul_cancel₀ (s-r) hd.ne'
  rw [← hm]
  obtain ⟨C, hC⟩ := hb
  apply of_bd (C := HScale.geom θ C (S.norm t x))
  · evt [hC, h.has] with a b
    exact a.interp b.bd ⟨hp.le, hu⟩
  · simpa only [Real.zero_rpow hp.ne', mul_zero] using!
      (h.norm.rpow_const (p := θ) (Or.inr hp.le)).const_mul (C ^ (1-θ))

end Small

namespace Weak

theorem has (h : Weak S s x) : Ev (S.Has s x) := /-impl-/
  let ⟨_, a⟩ := h.bd; a.mono fun b => b.has

theorem small (h : Weak S s x) (ht : t < s) : Small S t x := /-impl-/ by
  suffices g : Small S (s-1) x from g.interp h.bd ht
  exact ⟨h.has.mono (fun a => a.lower (sub_le_self s zero_le_one)), h.low⟩

theorem of_small (hb : ∃ C, Ev (S.Bd s x C)) (h : Small S t x) :
    Weak S s x := /-impl-/
  ⟨hb, (h.interp hb (sub_one_lt _)).norm⟩

theorem of_read (hp : S.Proper) (hb : ∃ C, Ev (S.Bd s x C))
    (h : ∀ i, Conv (S.read x i) 0) : Weak S s x := /-impl-/ by
  refine ⟨hb, ?_⟩
  obtain ⟨_, g⟩ := hb
  exact hp.tendsto_norm_zero (sub_one_lt _) g h

theorem read (h : Weak S s x) (i) : Conv (S.read x i) 0 := /-impl-/ by
  have e : S.read 0 i = 0 := congrFun (map_zero S.readLinear) i
  rw [← e]
  exact (Small.iff_lim.mp (h.small (sub_one_lt _))).read i

theorem lower (h : Weak S s x) (ht : t ≤ s) : Weak S t x := /-impl-/ by
  rcases ht.eq_or_lt with rfl | lt
  · exact h
  · exact (h.small lt).weak

theorem congr (h : Weak S s x) (he : Ev (x = y)) : Weak S s y := /-impl-/ by
  obtain ⟨C, a⟩ := h.bd
  apply of_small ⟨C, ?_⟩ ((h.small (sub_one_lt _)).congr he)
  evt [a, he]
  rwa [← he]

theorem add (h : Weak S s x) (g : Weak S s y) : Weak S s (x+y) := /-impl-/ by
  obtain ⟨C, a⟩ := h.bd
  obtain ⟨D, b⟩ := g.bd
  apply of_small ⟨C+D, ?_⟩ ((h.small (sub_one_lt _)).add (g.small (sub_one_lt _)))
  evt [a, b]
  exact a.add b

theorem neg (h : Weak S s x) : Weak S s (-x) := /-impl-/ by
  obtain ⟨C, a⟩ := h.bd
  exact of_small ⟨C, a.mono (fun b => b.neg)⟩ (h.small (sub_one_lt _)).neg

theorem sub (h : Weak S s x) (g : Weak S s y) : Weak S s (x-y) := /-impl-/ by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem of_sub (h : Weak S s x) (g : Small S s (x-y)) : Weak S s y := /-impl-/ by
  simpa only [sub_sub_cancel] using h.sub g.weak

theorem op (h : Weak S s x) {f : ℋ (E → F)} {C D : ℝ} (hf : Ev (S.Op s T t f C))
    (hl : Ev (S.Op (s-1) T (t-1) f D)) : Weak T t (f x) := /-impl-/ by
  obtain ⟨A, a⟩ := h.bd
  apply of_small ⟨C*A, ?_⟩ ((h.small (sub_one_lt _)).op hl)
  evt [a, hf]
  exact hf.bd a

theorem cv_norm (h : Weak S s x) : Conv (S.norm s x) (std (S.norm s x)) := /-impl-/ by
  obtain ⟨C, a⟩ := h.bd
  exact cv_compact (isCompact_Icc (a := 0) (b := C))
    (a.mono fun b => ⟨HScale.norm_nonneg .., b.norm_le⟩)

end Weak
end

/-! ## Torus norms and operators -/

variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {s t m : ℝ} {x : ℋ (V d ι)} {a : ℋ (Symb d (Matrix κ ι ℂ))}

-- begin internal

private theorem wup (h : Weak (H d ι) (s+t) x) : Weak (H d ι) s (up t x) :=
  h.op (Ev.all (op_up s t)) (D := 1) (by
    rw [add_sub_right_comm]
    exact Ev.all (op_up ..))

-- end internal

theorem Weak.up_iff : Weak (H d ι) s (up t x) ↔ Weak (H d ι) (s+t) x := /-impl-/ by
  refine ⟨fun h => ?_, wup⟩
  have g : Weak (H d ι) (s+t) (up (-t) (up t x)) := wup (by simpa)
  simpa only [up_up, neg_add_cancel, up_zero] using g

theorem Small.up_iff : Small (H d ι) s (up t x) ↔ Small (H d ι) (s+t) x := /-impl-/ by
  constructor
  · intro h
    exact ⟨h.has.mono (fun g => has_up.mp g), by simpa only [norm_up] using h.norm⟩
  · exact fun h => h.op (Ev.all (op_up s t))

theorem Weak.up (h : Weak (H d ι) s x) : Weak (H d ι) 0 (up s x) := /-impl-/ by
  rwa [up_iff, zero_add]

theorem Small.up (h : Small (H d ι) s x) : Small (H d ι) 0 (up s x) := /-impl-/ by
  rwa [up_iff, zero_add]

theorem opM_std_bound (ha : plan.S m 1 a) (τ s : ℝ) :
    ∃ C : ℝ, Ev ((H d ι).Op s (H d κ) (s-m) (opM τ a) C) := /-impl-/ by
  obtain ⟨_, ⟨C, hc⟩, h⟩ := ha.opM_bound τ s
  refine ⟨C, ?_⟩
  evt [hc, h]
  rw [show (@plan d).R = 1 from rfl, Torus.torR_one] at h
  exact h.mono ((le_abs_self _).trans (by simpa using hc))

theorem Weak.opM (h : Weak (H d ι) s x) (ha : plan.S m 1 a) (τ : ℝ) :
    Weak (H d κ) (s-m) (opM τ a x) := /-impl-/ by
  obtain ⟨_, g⟩ := opM_std_bound ha τ s
  obtain ⟨_, g'⟩ := opM_std_bound ha τ (s-1)
  rw [sub_right_comm] at g'
  exact h.op g g'

theorem Small.opM (h : Small (H d ι) s x) (ha : plan.S m 1 a) (τ : ℝ) :
    Small (H d κ) (s-m) (opM τ a x) := /-impl-/ by
  obtain ⟨_, g⟩ := opM_std_bound ha τ s
  exact h.op g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
