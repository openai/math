module

public import OAI.NumberTheory.Langlands.BlochKato.SR.MintFlip
import OAI.NumberTheory.Langlands.UltraRealization.RecoveryTheory

/-!
# Swapping axes in a fleet
-/

@[expose] public section

open Filter MeasureTheory

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

section

open WeakMean

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U : Ultrafilter I} {b : I → Bill μ}
  {F G : I → Ω → ℝ} {f g : Ω → ℝ}

private lemma weak_congr (p : Weak U b F f)
    (h : ∀ᶠ i in (U : Filter I), F i =ᵐ[μ] G i)
    (q : f =ᵐ[μ] g) : Weak U b G g where
  integrable ht := (p.integrable ht).congr (q.mul (by rfl))
  tendsto {t} ht := by
    rw [integral_congr_ae (show g * t =ᵐ[μ] f * t from q.symm.mul (by rfl))]
    exact (p.tendsto ht).congr' (h.mono fun i hi => (b i).congr (hi.mul (by rfl)))

private lemma weak_mul (p : Weak U b F f)
    (hc : ∀ t, Integrable t μ → Integrable (g * t) μ) :
    Weak U b (fun i => F i * g) (f * g) where
  integrable ht := by rw [mul_assoc]; exact p.integrable (hc _ ht)
  tendsto ht := by
    simp only [mul_assoc]
    exact p.tendsto (hc _ ht)

private lemma weak_local [SigmaFinite μ] (p : Weak U b F f)
    {s : Set Ω} (hs : MeasurableSet s)
    (h : ∀ᶠ i in (U : Filter I), ∀ x ∉ s, F i x = 0)
    (mg : Measurable g) {C} (bnd : ∀ x ∈ s, ‖g x‖ ≤ C) :
    Weak U b (fun i => F i * g) (f * g) := by
  have one (t : Ω → ℝ) : s.indicator (1 : Ω → ℝ) * t = s.indicator t := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  have ind (t : Ω → ℝ) (ht : Integrable t μ) : Integrable (s.indicator (1 : Ω → ℝ) * t) μ := by
    rw [one]
    exact ht.indicator hs
  have ind' (t : Ω → ℝ) (ht : Integrable t μ) : Integrable (s.indicator g * t) μ := by
    refine ht.bdd_mul (c := max C 0) (mg.indicator hs).aestronglyMeasurable (.of_forall fun x => ?_)
    by_cases hx : x ∈ s
    · simpa only [Set.indicator_of_mem hx] using (bnd x hx).trans (le_max_left C 0)
    simp [hx]
  have eq : f =ᵐ[μ] f * s.indicator (1 : Ω → ℝ) := by
    apply p.congr (weak_mul p ind)
    exact h.mono fun i hi => .of_forall fun x => by
      by_cases hx : x ∈ s
      · simp [hx]
      simp [hx, hi x hx]
  apply weak_congr (weak_mul p ind')
  · exact h.mono fun i hi => .of_forall fun x => by
      by_cases hx : x ∈ s
      · simp [hx]
      simp [hi x hx]
  rw [← one, ← mul_assoc]
  exact eq.symm.mul (by rfl)

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

open TimeGroup WeakMean

section

variable {I : Type} {U : Ultrafilter I} {b : I → Bill (kappa G)}
  {F F' : I → TimeGroup G → ℝ} {f : TimeGroup G → ℝ}

private lemma weak_inv (p : Weak U b F f)
    (h : ∀ i z, F' i z = F i z⁻¹) :
    Weak U (fun i => Mint.flipBill (b i)) F' (fun z => f z⁻¹) := by
  have mp := Measure.measurePreserving_inv (kappa G)
  constructor
  · intro t ht
    have hi := p.integrable (mp.integrable_comp_of_integrable ht)
    refine (mp.integrable_comp_of_integrable hi).congr (.of_forall fun z => ?_)
    simp only [Function.comp_apply, Pi.mul_apply, inv_inv]
  · intro t ht
    have jt := mp.integrable_comp_of_integrable ht
    have eq := Age.int_mp mp (p.integrable jt).aestronglyMeasurable
    simp only [Function.comp_apply, Pi.mul_apply, inv_inv] at eq
    simp only [Pi.mul_apply]
    rw [eq]
    refine (p.tendsto jt).congr fun i => (Mint.flipBill_eq _ (fun z => ?_)).symm
    simp only [Pi.mul_apply, h, Function.comp_apply, inv_inv]

private lemma weak_flip (p : Weak U b F f) (k : ℕ) {g : Age G} (hg : g.Compact)
    (hs : ∀ᶠ i in (U : Filter I), ∀ z, g z = 0 → F i z = 0)
    (h : ∀ i z, F' i z = F i z⁻¹ / Age.u z ^ k) :
    Weak U (fun i => Mint.flipBill (b i)) F' (fun z => f z⁻¹ / Age.u z ^ k) := by
  obtain ⟨R,hg⟩ := hg
  have m := Age.continuous_u (G := G)
  have hs' : ∀ᶠ i in (U : Filter I), ∀ z ∉ {z | Age.u z ≤ Real.exp R}, F i z = 0 :=
    hs.mono fun i hi z hz => hi _ (hg z fun h => hz (Real.exp_le_exp.mpr h.2))
  have bnd (z : TimeGroup G) (hz : Age.u z ≤ Real.exp R) :
      ‖Age.u z ^ k‖ ≤ Real.exp R ^ k := by
    rw [norm_pow, Real.norm_of_nonneg (Age.u_pos _).le]
    exact pow_le_pow_left₀ (Age.u_pos _).le hz _
  have hw := weak_local p (measurableSet_le m.measurable measurable_const)
    hs' (m.pow k).measurable bnd
  simp only [div_eq_mul_inv, ← inv_pow, ← Age.u_inv] at h ⊢
  exact weak_inv hw h

end

namespace Fleet

variable {M : Age.Score G} {X : Type} [PseudoMetricSpace X]
  (F : Fleet M (kappa G) id X) (t : Mint.Turn M)

@[instance_reducible]
noncomputable def flip : Fleet M (kappa G) id X where
  I := F.I
  U := F.U
  B i := (F.B i).flip t
  path := F.path

variable {F} {f : Age G}

theorem Ready.flip {d c χ} (h : F.Ready d c χ) :
    (F.flip t).Ready d.swap c χ where
  law i := (h.law i).flip t
  scale := h.scale
  intercept := h.intercept
  grades := by
    obtain ⟨ch,cv,hr⟩ := h.grades
    refine ⟨cv,ch,hr.v,hr.h, fun {a b} ha hb => ?_⟩
    simp only [add_comm (a * _)]
    exact ((hr.mix hb ha).same (d.mix_swap _ _).symm).same_stage
      (.of_forall fun i => ((F.B i).d.mix_swap _ _).symm)

theorem Sees.flip (law : ∀ i, (F.B i).Law)
    (hf : Paper M f) {D} (h : F.Sees f.check D) :
    (F.flip t).Sees f (fun x y z => D x y z⁻¹ / Age.u z ^ 2) := by
  intro x y
  refine weak_flip (h x y) 2 (hf.check t.sound).compact (.of_forall ?_) ?_
  · intro i z hz
    suffices e : ∀ x, (F.B i).solar f.check x z = 0 by rw [e,e,dist_self]; norm_num
    intro x
    unfold Mint.solar
    rw [id_eq,hz,← dist_eq_zero, ((law i).pool z).speed le_rfl, zero_mul]
  · intro i z
    change dist (((F.B i).flip t).solar ..) (((F.B i).flip t).solar ..) ^ 2 = _
    rw [Mint.solar_flip, Mint.solar_flip, ← div_pow]
    congr 1
    exact Pool.dist_reAge (Mint.speed z) ((F.B i).P _) _ _

theorem Swims.flip (law : ∀ i, (F.B i).Law) (hf : Paper M f)
    {N ε χ j} (h : F.Swims f.check N ε χ j) :
    (F.flip t).Swims f (fun z => N z⁻¹ / Age.u z ^ 2) ε χ
      (fun x y z => j x y z⁻¹ / Age.u z) := by
  obtain ⟨m,a,he,hl,hb,hw⟩ := h
  refine ⟨fun i => (F.B i).flipEdit t (m i),a,he.mono ?_,hl,?_,?_⟩
  · intro i hi
    apply (F.B i).earn_flip t
    change (F.B i).Earn _ _ (_ - ((F.B i).flip t).deduction ..)
    rw [Mint.deduction_flip _ _ _ _ hf]
    exact hi
  · intro δ hδ
    refine (hb δ hδ).mono fun i hi => ((Measure.measurePreserving_inv _).quasiMeasurePreserving.ae hi).mono
      (fun z hz => ?_)
    simp only [id_eq, Mint.check_inv] at hz
    have pos := pow_pos (Age.u_pos z) 2
    rw [Mint.dist_flipEdit, div_pow, ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos, id_eq]
    linear_combination hz
  · intro x y
    conv_rhs => enter [z]; dsimp only; rw [← pow_one (Age.u z)]
    refine weak_flip (hw x y) 1 (hf.check t.sound).compact (he.mono ?_) ?_
    · intro i hi z hz
      obtain ⟨K,hK⟩ := (law i).backed (hf.check t.sound) hi
      specialize hK z
      rw [id_eq,hz,mul_zero,dist_le_zero] at hK
      rw [Mint.inc,hK, ((law i).pool _).zero_left, ((law i).pool _).zero_left, sub_self]
    · intro i z
      rw [pow_one]
      exact (F.B i).inc_flip t _ _ _ _

end Fleet
end OAI.NumberTheory.Langlands.BlochKato.SR
