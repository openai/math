module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Endpoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.RapidBounds.RapidBounds


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Swift

open _root_.CategoryTheory CategoryTheory Depth Lv P3 Paired Vol Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe} [P.Saturated] {Q : Pair (EntCat (Ban ℂ P)) ℤ}

lemma plan (h : Swift Ban.rank Q) (β : Slow) (s : Speed) :
    Plan Q β (fun _ => s) := by
  obtain ⟨_,ha,w⟩ := h.runs
  intro t j
  obtain ⟨l,r,k⟩ := w t
  exact ⟨h.nonneg _, h.nonneg _, _, k.ebound j,
    fits_self.mpr ⟨ha.trans_le (r.delay j),fun e => (β.property.ne e).elim⟩⟩

@[instance_reducible] def picture (h : Swift Ban.rank Q) (s : Speed) :
    Picture Q half (fun _ => s) where
  blocks := (realize Q s).blocks
  shows t j := by
    rw [geo_half]
    exact (h.acts s t j).emits

private lemma abs_step (t : Tag) (j : ℤ) : |((t.dst j : ℤ):ℝ)| ≤ |(j:ℝ)| + 2 := by
  have a := abs_add_le (j:ℝ) 1
  have b := abs_add_le ((j:ℝ)+1) 1
  rw [abs_one] at a b
  cases t <;> simp only [Tag.dst, Int.cast_add,Int.cast_one] <;> linarith

lemma exists_plan (h : Swift Ban.rank Q) : ∃ s, Plan Q linear s := by
  obtain ⟨a,ha,w⟩ := h.runs
  let d := a/3
  have hd : 0 < d := by unfold d; positivity
  let s (N : ℝ) (j : ℤ) : Speed := ⟨Real.exp (-(1+d*(N+|(j:ℝ)|))), Real.exp_pos _⟩
  have : ∀ᶠ N in atTop, Plan Q linear (s N) := by
    unfold Plan
    refine eventually_all.mpr fun t => ?_
    obtain ⟨l,r,k⟩ := w t
    obtain ⟨p,hp⟩ := r.budget
    obtain ⟨b,hm⟩ := eventually_atTop.mp (p.eventually_le_exp_mul hd)
    filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop b] with N hn hn' j
    refine ⟨h.nonneg _, h.nonneg _, _, k.ebound j, fits_linear.mpr ?_⟩
    dsimp only [s]
    rw [← Real.exp_add, Real.exp_lt_exp, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _),
      mul_one]
    constructor
    · linarith only [ha, show d = a/3 by rfl, r.delay j,
        mul_le_mul_of_nonneg_left (abs_step t j) hd.le]
    · exact lt_of_le_of_lt
        ((((le_abs_self _).trans (hp j)).trans (p.mono (le_add_of_nonneg_left hn))).trans
          (hm _ (hn'.trans (le_add_of_nonneg_right (abs_nonneg _)))))
        (Real.exp_lt_exp.mpr (lt_add_of_pos_left _ one_pos))
  exact ⟨_, this.exists.choose_spec⟩


open Germ Potential TopologicalSpace SharedCat

theorem measurement (h : Fold.Strict Ban.rank Q) (s : Speed)
    {U : Opens ℂ} {g : ℂ → ℂ} (hg : Substitution U g)
    (i : Precision.Index) (D : Disk) (hD : D.set ⊆ U)
    {F : Entire (Ban ℂ P) ⥤ (i.site P).RAb} [F.Additive]
    (e : F = substitution hg i D hD) :
    let m := (Jensen.potMass (realize Q s).blocks.p).integral (countZeros g D)
    lengths ((realize Q s).map F) = lengths (Q.map (growth F)) ∧
    Euler ((realize Q s).map F) m ∧
    Euler (Q.map (growth F)) m := by
  obtain ⟨_,k⟩ := h.exists_plan
  obtain ⟨_,_,E,r⟩ := (h.picture s).bridgeUp hg i D hD e (h.plan _ _) k
  exact ⟨funext fun j => (LengthInf.std _).len_iso (E.choose.toHomologyIso j),
    r (.of_hyp (h.rapidBounds s).hyp)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Swift
