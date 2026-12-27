module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Linear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Bridge


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.SD

open _root_.CategoryTheory CategoryTheory P3 Paired Vol Depth Lv Germ Potential TopologicalSpace DockBridge

variable {C : Context} {Q : Pair (E C) ℤ} {s : ℤ → ℝ}

theorem Good.fits {l} {u v : Speed} (h : Good u l) (hu : u / 2 ≤ (v:ℝ)) :
    Fits Lv.linear u v l := by
  refine fits_linear.mpr ⟨lt_of_lt_of_le ?_ hu,?_⟩
  · rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_lt_div_of_pos_left u.pos (by norm_num)
      (by linarith only [h.a,Real.add_one_le_exp l.a])
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ 1) u.pos.le) ?_
    linarith only [h.budget]

def Ready.tempo (h : Ready Q s) (j : ℤ) : Speed :=
  ⟨s j,by obtain ⟨_,_,g,_⟩ := h.labels .p j; exact g.pos⟩

variable (hx : ∀ j, (Q.R j).toShape.Nonneg)
include hx

theorem Ready.plan (h : Ready Q s) : Plan Q linear h.tempo :=
  fun t j =>
    let ⟨_,k,g,h'⟩ := h.labels t j
    ⟨hx _, hx _, _, k, Good.fits g h'⟩

variable (h : Ready Q s)

theorem Ready.radius (j : ℤ) :
    radius (Q.R j) (geo linear (h.tempo j)) = rad (Lin s j) (Q.R j) :=
  funext fun x => geo_linear _ (Int.cast_nonneg (hx j x))

namespace Lift

variable (k : Lift Q (Lin s))
include h

@[instance_reducible] def picture : Picture Q linear h.tempo where
  blocks := k.blocks
  shows t j := by
    rw [Shows,h.radius hx,h.radius hx]
    exact k.acts t j

variable {U : Opens ℂ} {g : ℂ → ℂ} (hg : Substitution U g)
  (i : Precision.Index) (D : Disk) (hD : D.set ⊆ U)
  {F : Entire (Ban ℂ C.R.sat) ⥤ (i.site C.R.sat).RAb} [F.Additive]

theorem fast_comparison (e : F = substitution hg i D hD) :
    Nonempty (HomotopyEquiv (k.pair.map F).complex (Q.map (growth F)).complex) := by
  obtain ⟨_,_,w,_⟩ := (k.picture hx h).bridgeDown hg i D hD e (h.plan hx)
  exact ⟨w.choose.symm⟩

theorem fast :
    Nonempty (HomotopyEquiv (k.pair.map (flow hg i D hD)).complex
      (Q.map (growth (flow hg i D hD))).complex) :=
  k.fast_comparison hx h hg i D hD (flow_eq ..)

theorem fast_plain :
    Nonempty (HomotopyEquiv (k.pair.map (O i D)).complex
      (Q.map (growth (O i D))).complex) :=
  k.fast_comparison hx h _ i D _ (plain_eq i D)

end Lift
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.SD
