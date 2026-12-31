module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControlAPI

/-!
# Moderate and negligible sequences at integer levels

Specializations of `ModtH` and `NeglH` (fixed ambient space), with
direct access to membership and norm bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
public section
noncomputable section

open Set Function Filter HScale

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable (K : Scale) (S : HScale E)

/-- Moderate in the given Hilbert space. -/
structure Mild (k : ℕ) (x : ℋ E) : Prop where
  has : Ev (S.Has k x)
  norm : K.Modt (S.norm k x)

/-- Negligible. -/
structure Tiny (k : ℕ) (x : ℋ E) : Prop where
  has : Ev (S.Has k x)
  norm : K.Negl (S.norm k x)

variable {K S} {k j : ℕ} {x y : ℋ E} {r : ℋ ℝ}

theorem Mild.bd (h : Ev (S.Bd k x r)) (hr : K.Modt r) : Mild K S k x :=
  let ⟨_, b⟩ := hr
  ⟨h.mono fun h => h.has, _, (Scale.BdH.of_bd h b).norm⟩

theorem Tiny.bd (h : Ev (S.Bd k x r)) (hr : K.Negl r) : Tiny K S k x :=
  ⟨h.mono fun h => h.has, fun b => (Scale.BdH.of_bd h (hr b)).norm⟩

namespace Mild

theorem congr (hx : Mild K S k x) (e : Ev (x = y)) : Mild K S k y :=
  bd ((hx.has.and e).mono fun h => by rw [← h.2]; exact h.1.bd) hx.norm

theorem lower (hx : Mild K S k x) (hle : j ≤ k) : Mild K S j x :=
  bd (hx.has.mono fun h => h.bd.lower (Nat.cast_le.mpr hle)) hx.norm

theorem zero : Mild K S k 0 := bd (Ev.all (S.bd_zero _)) ⟨0, .zero⟩

theorem add (hx : Mild K S k x) (hy : Mild K S k y) : Mild K S k (x + y) :=
  bd (hx.has.mp (hy.has.mono fun hy hx => hx.bd.add hy.bd)) (hx.norm.add hy.norm)

theorem sub (hx : Mild K S k x) (hy : Mild K S k y) : Mild K S k (x - y) :=
  bd (hx.has.mp (hy.has.mono fun hy hx => hx.bd.sub hy.bd)) (hx.norm.add hy.norm)

end Mild

namespace Tiny

theorem congr (hx : Tiny K S k x) (e : Ev (x = y)) : Tiny K S k y :=
  bd ((hx.has.and e).mono fun h => by rw [← h.2]; exact h.1.bd) hx.norm

theorem lower (hx : Tiny K S k x) (hle : j ≤ k) : Tiny K S j x :=
  bd (hx.has.mono fun h => h.bd.lower (Nat.cast_le.mpr hle)) hx.norm

theorem zero : Tiny K S k 0 := bd (Ev.all (S.bd_zero _)) .zero

theorem add (hx : Tiny K S k x) (hy : Tiny K S k y) : Tiny K S k (x + y) :=
  bd (hx.has.mp (hy.has.mono fun hy hx => hx.bd.add hy.bd)) (hx.norm.add hy.norm)

theorem smul (hx : Tiny K S k x) {z : ℋ ℂ} (hz : K.Modt z) : Tiny K S k (z • x) :=
  bd (hx.has.mono fun hx => hx.bd.smul z) (hz.norm.mul_negl hx.norm)

end Tiny

theorem Tiny.mild (hx : Tiny K S k x) : Mild K S k x := ⟨hx.has, hx.norm.modt⟩

theorem Tiny.small (hx : Tiny K S k x) {ε : ℝ} (hε : 0 < ε) : Ev (S.Bd k x ε) := by
  evt [hx.has, (hx.norm (-1)).ev_lt (K.const_mag hε.ne').lo (by norm_num)] with hx h
  rw [Real.norm_of_nonneg hε.le] at h
  exact hx.bd.mono ((le_abs_self _).trans h.le)

theorem Tiny.raise {l} (hx : Tiny K S k x) (hm : Mild K S l x) (hj : j < l) :
    Tiny K S j x := by
  obtain ⟨a, ha⟩ := hm.norm
  have hl : K.BdH S l a x := .of_bd (hm.has.mono fun h => h.bd) ha
  -- Interpolate toward `k` with a small positive weight.
  obtain ⟨t, hlev, ht, ht'⟩ : ∃ t : ℝ, j < (1-t)*l+t*k ∧ 0 < t ∧ t < 1 := by
    have h : (j : ℝ) < (1-0)*l+0*k := by simpa using (Nat.cast_lt (α := ℝ)).mpr hj
    have c : ContinuousAt (fun t : ℝ => (1-t)*l+t*k) 0 := by fun_prop
    exact (((c.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨(hm.lower hj.le).has, fun b => ?_⟩
  let r := (b-(1-t)*a)/t
  have hk : K.BdH S k r x := .of_bd (hx.has.mono fun h => h.bd) (hx.norm r)
  have h := (hl.interp hk ⟨ht.le, ht'.le⟩).lower hlev.le
  rw [mul_div_cancel₀ _ ht.ne', add_sub_cancel] at h
  exact h.norm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
