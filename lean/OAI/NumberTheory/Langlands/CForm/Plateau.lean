module

public import OAI.NumberTheory.Langlands.CLaws
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Plateau criterion for velocity

Squeezing forms with given lower or upper thresholds along a filtration.
Even for unbounded flags, across infinite d₁ distances. Key observation:
the gap restricted to each level cannot vary with the level, by subdivision.
Used for a unique characterization of rays from arbitrary based lattices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CForm
open scoped Ac Topology ENNReal
open Filter EBT Geometry.Langlands.Finish

universe u
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}

/-- Completion variant of LForm.nakayama. -/
theorem nakayama {x y : CForm P} (h : x ≤ y)
    (k : ∀ d : ℝ, 0 ≤ d → y ≤ x ⊔ eshift y (-d)) : x = y := by
  have aux {a b : CForm P} (e : a ≤ b) :
      egap b a ≤ egap b y + (egap x a + egap y b) := by
    refine ind_le e (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro L M hm
    rw [egap_mk,LForm.ebt_egap]
    refine le_of_tendsto (LForm.tendsto_wgap ..) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with d hd
    rw [LForm.wgap_eq_egap hm hd, ← LForm.ebt_egap,← egap_mk]
    change egap (mk M) (mk (L ⊔ eshift M (-d))) ≤ _
    rw [← sup_mk,← eshift_mk]
    refine (egap_triangle _ y _).trans (add_le_add le_rfl ?_)
    refine (egap_mono (k d hd) le_rfl).trans ((egap_sup₂ ..).trans ?_)
    rw [egap_eshift]
  refine le_antisymm h (egap_zero.mp (le_zero_iff.mp ?_))
  simpa using aux h

/-- Restricted to ge(t), at least base[t]. -/
def Low (F : Score2 (Sb P)) (x y : CForm P) : Prop :=
  ∀ t : ℝ, restrict (F.ge t).incl_monic (eshift x t) ≤ restrict (F.ge t).incl_monic y

/-- Mod gt(t), at most base[t]. -/
def High (F : Score2 (Sb P)) (x y : CForm P) : Prop :=
  ∀ t : ℝ, project (F.gt t).proj_epic y ≤ project (F.gt t).proj_epic (eshift x t)

variable {x y z : CForm P} {F : Score2 (Sb P)}

theorem Low.mono (h : Low F x y) (e : y ≤ z) : Low F x z :=
  fun t => (h t).trans (mono_restrict _ e)

theorem High.anti (h : High F x z) (e : y ≤ z) : High F x y :=
  fun t => (mono_project _ e).trans (h t)

theorem Low.inf (h : Low F x y) (k : Low F x z) : Low F x (y ⊓ z) :=
  fun t => by rw [restrict_inf]; exact le_inf (h t) (k t)

theorem High.sup (h : High F x y) (k : High F x z) : High F x (y ⊔ z) :=
  fun t => by rw [project_sup]; exact sup_le (h t) (k t)

theorem restrict_ofLE {S T : Sb P} (e : S ≤ T) (x : CForm P) :
    restrict (Sb.ofLE_monic e) (restrict T.incl_monic x) = restrict S.incl_monic x := by
  simp only [restrict_seq,Sb.ofLE_incl]

theorem project_ofLE {S T : Sb P} (e : S ≤ T) (x : CForm P) :
    project (Sb.quotOfLE_epic e) (project S.proj_epic x) = project T.proj_epic x := by
  simp only [project_seq,Sb.proj_quotOfLE]

theorem High.ge (h : High F x y) (t : ℝ) :
    project (F.ge t).proj_epic y ≤ project (F.ge t).proj_epic (eshift x t) := by
  simp only [← project_ofLE (F.gt_le_ge t)]
  exact mono_project _ (h t)

theorem egap_shift_bound (K : ℝ) (h : y ≤ eshift x K) :
    egap y x ≤ ENNReal.ofReal (len (FG C) P) * ENNReal.ofReal K :=
  (egap_mono h le_rfl).trans_eq (egap_orbit ..)

def gapOn (z y : CForm P) (S : Sb P) : ℝ≥0∞ :=
  egap (restrict S.incl_monic z) (restrict S.incl_monic y)

/-- Across any subquotient, inherited lower/upper bounds constrain the gap. -/
theorem gapOn_le {S T : Sb P} (e : S ≤ T) (h : y ≤ z) (K : ℝ)
    (a : restrict T.incl_monic x ≤ restrict T.incl_monic y)
    (b : project S.proj_epic z ≤ project S.proj_epic (eshift x K)) :
    gapOn z y T ≤ gapOn z y S +
      ENNReal.ofReal (rk T - rk S) * ENNReal.ofReal K := by
  let g := T.incl ≫ₐ S.proj
  let L := g.range
  have hk : ShortExactA (Sb.ofLE e) g.factor := by
    refine ⟨Sb.ofLE_monic e, ExactA.iff_range.mpr ?_, g.factor_epic⟩
    rw [Mor.ker_factor, Mor.ker_seq, Sb.ker_proj]
    calc
      _ = T.incl.pull (T.incl.push (Sb.ofLE e).range) := by
        rw [Mor.pull_push,T.incl_monic.ker,sup_bot_eq]
      _ = _ := by rw [← Mor.range_seq,Sb.ofLE_incl,Sb.range_incl]
  have ht : ShortExactA T.incl (S.proj ≫ₐ L.proj) := by
    refine ⟨T.incl_monic, ExactA.iff_range.mpr ?_, S.proj_epic.seq L.proj_epic⟩
    rw [T.range_incl, Mor.ker_seq,Sb.ker_proj]
    unfold L g
    rw [Mor.range_seq,T.range_incl,Mor.pull_push,Sb.ker_proj,sup_eq_left.mpr e]
  have sq := subquotient ht L.short S.proj_epic g.factor_epic g.factor_incl
  unfold gapOn
  rw [egap_restrict_project hk (mono_restrict T.incl_monic h),
    restrict_ofLE,restrict_ofLE]
  have dim : rk T - rk S = len (FG C) L.obj := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (len (FG C)).add hk
  rw [dim]
  refine add_le_add le_rfl (egap_shift_bound _ ?_)
  rw [← project_eshift, ← restrict_eshift]
  calc
    _ ≤ project hk.epic (restrict T.incl_monic (eshift x K)) := by
      rw [sq,sq]
      exact mono_restrict _ b
    _ ≤ _ := mono_project _ (by rw [restrict_eshift,restrict_eshift,eshift_le_eshift]; exact a)

omit [GenericKit.{u}] in
private theorem constant_of_modulus (g : ℝ → ℝ≥0∞) (r : ℝ → ℝ) (hr : Antitone r)
    (h : ∀ s t, s ≤ t →
      g s ≤ g t + ENNReal.ofReal (r s - r t) * ENNReal.ofReal (t-s))
    {s t : ℝ} (hst : s ≤ t) :
    g s ≤ g t := by
  have aux (n : ℕ) {s t d : ℝ} (e : s ≤ t) (hd : 0 < d) (b : t - s ≤ n * d) :
      g s ≤ g t + ENNReal.ofReal (r s - r t) * ENNReal.ofReal d := by
    induction n generalizing s with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,sub_nonpos] at b
      rw [le_antisymm e b]
      exact le_self_add
    | succ n ih =>
      rcases le_total (s+d) t with k|k
      · have m : s ≤ s + d := by linarith
        specialize ih k (by push_cast at b; linarith)
        refine (h s _ m).trans ((add_le_add ih le_rfl).trans ?_)
        rw [add_sub_cancel_left,add_assoc, ← add_mul,
          ← ENNReal.ofReal_add (sub_nonneg.mpr (hr k)) (sub_nonneg.mpr (hr m)),
          add_comm (r (s+d)-_),sub_add_sub_cancel]
      · refine (h s t e).trans (add_le_add le_rfl ?_)
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
  have tt : Tendsto (fun d => g t + ENNReal.ofReal (r s - r t) * ENNReal.ofReal d)
      (𝓝[>] (0 : ℝ)) (𝓝 (g t)) := by
    have u := ENNReal.tendsto_ofReal
      (show Tendsto (fun d => d) (𝓝[>] (0 : ℝ)) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds)
    have v := ENNReal.Tendsto.const_mul u (Or.inr (ENNReal.ofReal_ne_top (r := r s-r t)))
    simpa using v.const_add (g t)
  refine ge_of_tendsto tt ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/d)
  exact aux n hst hd ((div_lt_iff₀ hd).mp hn).le

private theorem squeeze_bounded (a : Low F x y) (b : High F x z) (h : y ≤ z)
    (K : ℝ) (k : z ≤ eshift y K) : y = z := by
  let g := fun t ↦ gapOn z y (F.ge t)
  let r := fun t ↦ rk (F.ge t)
  have hr : Antitone r := fun _ _ e => rk_mono (F.ge_antitone e)
  have hu (s t) (e : s ≤ t) :
      g s ≤ g t + ENNReal.ofReal (r s - r t) * ENNReal.ofReal (t-s) :=
    gapOn_le (F.ge_antitone e) h _ (a s) (by rw [eshift_add,add_sub_cancel]; exact b.ge t)
  have hz (s : ℝ) : g s = 0 := by
    have rt : Tendsto r atTop (𝓝 0) := Sb.rk_bot P ▸
      continuous_rk.continuousAt.tendsto.comp F.tendsto_ge_atTop
    have v := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal rt)
      (Or.inr (ENNReal.ofReal_ne_top (r := K)))
    rw [ENNReal.ofReal_zero,zero_mul] at v
    refine le_zero_iff.mp (ge_of_tendsto v ?_)
    filter_upwards [eventually_ge_atTop s] with t ht
    refine (constant_of_modulus g r hr hu ht).trans (egap_shift_bound K ?_)
    rw [← restrict_eshift]
    exact mono_restrict _ k
  have rt : Tendsto (fun t => len (FG C) P - r t) atBot (𝓝 0) := by
    have v := continuous_rk.continuousAt.tendsto.comp F.tendsto_ge_atBot
    rw [Sb.rk_top] at v
    simpa using v.const_sub (len (FG C) P)
  have v := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal rt)
    (Or.inr (ENNReal.ofReal_ne_top (r := K)))
  rw [ENNReal.ofReal_zero,zero_mul] at v
  refine le_antisymm h (egap_zero.mp (le_zero_iff.mp (ge_of_tendsto v ?_)))
  refine .of_forall fun t => ?_
  have e : len (FG C) P - r t = len (FG C) (F.ge t).quot := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (len (FG C)).add (F.ge t).short
  rw [e,egap_restrict_project (F.ge t).short h,
    show egap _ _ = 0 from hz t,zero_add]
  refine egap_shift_bound K ?_
  rw [← project_eshift]
  exact mono_project _ k

theorem squeeze (a : Low F x y) (b : High F x z) (h : y ≤ z) : y = z := by
  refine nakayama h fun d hd => ?_
  refine (squeeze_bounded (a.mono le_sup_left) b (sup_le h ?_) d ?_).ge
  · exact (eshift_mono le_rfl (neg_nonpos.mpr hd)).trans_eq (eshift_zero _)
  · simpa using eshift_mono
      (le_sup_right (a := y) (b := eshift z (-d))) (le_refl d)

/-- Any solution is least with the lower bounds. -/
theorem le_iff_low (a : Low F x y) (b : High F x y) :
    y ≤ z ↔ Low F x z :=
  ⟨a.mono, fun k => inf_eq_left.mp (squeeze (a.inf k) b inf_le_left)⟩

/-- Any solution is greatest with the upper bounds. -/
theorem le_iff_high (a : Low F x y) (b : High F x y) :
    z ≤ y ↔ High F x z :=
  ⟨b.anti, fun k => sup_eq_left.mp (squeeze a (b.sup k) le_sup_left).symm⟩

end OAI.NumberTheory.Langlands.CForm
