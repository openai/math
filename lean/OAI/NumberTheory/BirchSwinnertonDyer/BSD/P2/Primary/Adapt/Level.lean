module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Measure
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Balancing arithmetic fits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt

open NumberField _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count Pole Real
open scoped Classical

variable {F : Shire}


section
open NumberField.Units dirichletUnitTheorem

private lemma balance_scores (F : Shire) :
    ∃ K : ℝ, ∀ t : InfinitePlace F → ℝ,
      ∃ u : (𝓞 F)ˣ, ∀ v w, t v + log (v (u:F)) ≤ t w + log (w (u:F)) + K := by
  choose f hf using exists_unit F
  let b (w v : InfinitePlace F) := log (v (f w : F))
  obtain ⟨K,hK⟩ := (Set.finite_range fun w ↦ b w w).bddAbove
  let step (p : InfinitePlace F × InfinitePlace F) := if p.2 = p.1 then 1 else - b p.1 p.2
  obtain ⟨p,hstep⟩ := Finite.exists_min step
  have hpos : 0 < step p := by
    unfold step
    split
    · exact one_pos
    exact neg_pos.mpr (hf _ _ ‹_›)
  refine ⟨K + step p, fun t ↦ ?_⟩
  let score (u : (𝓞 F)ˣ) (v : InfinitePlace F) := t v + log (v (u:F))
  choose i hi using (fun u ↦ Finite.exists_max (score u))
  let M := Set.range fun u ↦ score u (i u)
  have bd : BddBelow M := by
    obtain ⟨v,hv⟩ := Finite.exists_min t
    refine ⟨t v, ?_⟩
    rintro _ ⟨u,rfl⟩
    by_contra! h
    have : ∑ w : InfinitePlace F, w.mult * log (w (u:F)) < 0 := by
      refine Finset.sum_neg (fun w _ ↦ mul_neg_of_pos_of_neg ?_ ?_) Finset.univ_nonempty
      · exact_mod_cast w.mult_pos
      · have : score u w < t w := (hi u w).trans_lt (h.trans_le (hv w))
        exact (add_lt_iff_neg_left (t w)).mp this
    exact this.ne (sum_mult_mul_log u)
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_csInf_lt (s := M) (Set.range_nonempty _)
    (lt_add_of_pos_right _ hpos)
  refine ⟨u, fun v w ↦ (hi u v).trans ?_⟩
  change score u (i u) ≤ score u w + _
  have low : sInf M ≤ score (u * f w) (i (u * f w)) := csInf_le bd (Set.mem_range_self _)
  generalize i (u * f w) = j at low
  have e : score (u * f w) j = score u j + b w j := by
    simp [score, b, log_mul, add_assoc]
  rw [e] at low
  by_cases eq : j = w
  · subst j
    have : b w w ≤ K := hK (Set.mem_range_self _)
    linarith
  · have g : step p ≤ - b w j := by simpa [step,eq] using hstep (w,j)
    linarith [hi u j]
end


/-- Prescribed places. -/
def Target (S : Finset (FPlace F)) (v : AbsPlace) : Prop :=
  ∃ w ∈ S, F.sub v = .finite w

structure Gauge (S : Finset (FPlace F)) (D : ℕ) (K : ℝ)
    (x : Place F → Qbar) (d : Qbar) : Prop where
  mem : d ∈ F.K
  ne : d ≠ 0
  upper (v : AbsPlace) (h : ¬v.IsArch) : v.abs (d / x (F.sub v)) ≤ 1
  lower (v : AbsPlace) (h : ¬v.IsArch) : v.abs D ≤ v.abs (d / x (F.sub v))
  tight (v : AbsPlace) (h : Target S v) : v.abs (d / x (F.sub v)) = 1
  arch (v w : AbsPlace) (hv : v.IsArch) (hw : w.IsArch) :
    log (v.abs (d / x (F.sub v))) ≤ log (w.abs (d / x (F.sub w))) + K

def Calibrates (S : Finset (FPlace F)) (D : ℕ) (K : ℝ) : Prop :=
  ∀ x : Place F → Qbar, (Set.range x).Finite → (∀ w, x w ∈ F.K) →
    (∀ w, x w ≠ 0) → ∃ d, Gauge S D K x d

lemma calibrate (S : Finset (FPlace F)) :
    ∃ D : ℕ, 0 < D ∧ ∃ K, Calibrates S D K := by
  obtain ⟨D,pos,cov⟩ := Swatch.covers S
  obtain ⟨K,hK⟩ := balance_scores F
  refine ⟨D,pos,K, fun x fin mem ne ↦ ?_⟩
  let t : Swatch F := ⟨_, finite_comp fin F.get, fun w h ↦ ne w (by
    rw [← Shire.coe_get (mem w), h]; rfl)⟩
  obtain ⟨d,hd,fit,low⟩ := cov t
  let i := IPlace.equivInfinite (K := F)
  let score (w : InfinitePlace F) := log (w (d / t.x (.infinite (i.symm w))))
  obtain ⟨u,hu⟩ := hK score
  let b : F := d * u
  have eq (v : AbsPlace) :
      v.abs ((b:Qbar) / x (F.sub v)) =
        ‖algebraMap F (F.sub v).Completion ((d / t.x (F.sub v)) * u)‖ := by
    have e : (t.x (F.sub v) : Qbar) = x _ := Shire.coe_get (mem _)
    rw [← F.abs v, div_mul_eq_mul_div, ← e]
    rfl
  have finite {v} {w : FPlace F} (e : F.sub v = .finite w) :
      v.abs ((b:Qbar) / x (F.sub v)) = w.abs d / t.val w := by
    rw [eq,e]
    change w.abs (_ * _) = _
    have h : w.abs u = 1 := le_antisymm (w.abs_le_one _) (calc
      1 = w.abs u * w.abs (u⁻¹ : (𝓞 F)ˣ) := by rw [← map_mul]; simp
      _ ≤ _ := mul_le_of_le_one_right (w.abs.nonneg _) (w.abs_le_one _))
    rw [map_mul,h,mul_one,map_div₀]; rfl

  have infinite {v} {w : IPlace F} (e : F.sub v = .infinite w) :
      log (v.abs ((b:Qbar) / x (F.sub v))) = score (i w) + log (i w u) := by
    rw [eq,e]
    change log ‖algebraMap F w.Completion _‖ = _
    rw [IPlace.norm_eq]
    change log (i w _) = _
    simp [score,log_mul,hd,t.ne]
  refine ⟨b,b.property,?_,fun v h ↦ ?_, fun v h ↦ ?_, ?_, fun v w hv hw ↦ ?_⟩
  · simp [b,hd]
  · obtain ⟨w,e⟩ := F.finite h
    rw [finite e,div_le_one (t.pos _)]
    exact (fit w).1
  · obtain ⟨w,e⟩ := F.finite h
    rw [finite e, le_div_iff₀ (t.pos _), show (D:Qbar) = ((D:F):Qbar) by simp, F.abs v,e]
    exact low w
  · rintro v ⟨w,hw,e⟩
    rw [finite e,(fit _).2 hw,div_self (t.pos _).ne']
  · obtain ⟨v',e⟩ := F.infinite hv
    obtain ⟨w',g⟩ := F.infinite hw
    rw [infinite e,infinite g]
    exact hu ..


lemma Gauge.bound {S : Finset (FPlace F)} {D : ℕ} {K : ℝ} {x : Place F → Qbar} {d : Qbar}
    (h : Gauge S D K x d) (pos : 0 < D) (ne : ∀ w, x w ≠ 0)
    (p : Pole) (hp : p.IsPin) (g : ∀ v : AbsPlace, v.abs ((x (F.sub v))⁻¹) ≤ exp (p (.inl v)))
    (v : AbsPlace) (hv : v.IsArch) :
    v.abs (d / x (F.sub v)) ≤ exp (p.width + (K + log D)) := by
  let score (w : AbsPlace) := log (w.abs (d / x (F.sub w)))
  let a := score v - (K + log D)
  have e : growth D + a • H ≤ growth d + p := by
    rintro (w|w)
    · apply le_trans (b := score w)
      · rw [add_apply,growth_inl,Pole.smul_apply,H_inl]
        split
        · rw [mul_one, AbsPlace.IsArch.abs_natCast ‹_›]
          have : score v ≤ score w + K := h.arch _ _ hv ‹_›
          unfold a
          linarith
        · rw [mul_zero,add_zero]
          exact Real.log_le_log (w.abs.pos (by exact_mod_cast pos.ne')) (h.lower _ ‹_›)
      · rw [add_apply,growth_inl]
        unfold score
        rw [div_eq_mul_inv,map_mul,log_mul (w.abs.pos h.ne).ne'
          (w.abs.pos (inv_ne_zero (ne _))).ne']
        exact add_le_add le_rfl ((log_le_iff_le_exp (w.abs.pos (inv_ne_zero (ne _)))).mpr (g w))
    · rw [((isPin_growth _).add (isPin_H.smul _)) w, ((isPin_growth _).add hp) w]
  rw [← log_le_iff_le_exp (v.abs.pos (div_ne_zero h.ne (ne _))), ← sub_le_iff_le_add]
  change a ≤ _
  simpa using width_le_width e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt
