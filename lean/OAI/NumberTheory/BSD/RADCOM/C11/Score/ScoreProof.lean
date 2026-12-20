module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.API
import OAI.NumberTheory.BSD.RADCOM.C11.Score.Gluing
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-!
# Charges, central shifts, and score API
-/

noncomputable section
open MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Sheet Set Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.Label.Scored

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
variable {α : Type} [MeasurableSpace α]
variable {L : Label X.End α} {D : Deg C.Cut ℝ} {s : α → ℝ}

private def indic (L : Label X.End α) (E : Set α) (w : ℝ) : Deg C.Cut ℝ where
  Reg U := U ≤ X.full
  deg U := w * len (U ⊓ L.cut E)

omit [C.Length] [C.Complete] in
private lemma meetId (U V K : C.Cut) :
    (U ⊓ K) ⊓ (V ⊓ K) = (U ⊓ V) ⊓ K := by
  rw [inf_inf_inf_comm, inf_idem]

private lemma indic_law (L : Label X.End α) (E) {w} (hw : 0 ≤ w) : (indic L E w).Law where
  sup := sup_le
  inf hu _ := inf_le_left.trans hu
  bot := bot_le
  deg_bot := by simp [indic, Cut.len_bot]
  supermod {U V} _ _ := by
    simp only [indic, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hw
    rw [← len_val, meetId]
    refine add_le_add le_rfl (len_mono ?_)
    exact sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)

private lemma indic_scored (L : Label X.End α) {E} (he : MeasurableSet E) (w) :
    L.Scored (indic L E w) (E.indicator (fun _ => w)) where
  measurable := measurable_const.indicator he
  integrable := (integrable_const w).indicator he
  reg _ := L.cut_le_full _
  eq hf := by
    simp only [indic]
    rw [← L.cut_inter hf he, cutMass L (hf.inter he), setIntegral_indicator he,
      setIntegral_const, smul_eq_mul, mul_comm]
  bound {U} hu t := by
    change U ≤ X.full at hu
    set a := len (U ⊓ L.cut E)
    have ha : a ≤ L.law.real E := by rw [← cutMass L he]; exact len_mono inf_le_right
    have hb : len U - a ≤ L.law.real Eᶜ := by
      rw [measureReal_compl he, ← cutMass L he, ← fullMass L]
      dsimp only [a]
      linarith [len_val U (L.cut E), len_mono (sup_le hu (L.cut_le_full E))]
    rw [← integral_add_compl he (int_payoff ((integrable_const w).indicator he) t)]
    calc
      _ = (w - t) * a + (0 - t) * (len U - a) := by
        change w * a - _ = _
        ring
      _ ≤ (w - t)⁺ * L.law.real E + (0 - t)⁺ * L.law.real Eᶜ :=
        add_le_add
          (mul_le_mul (le_posPart _) ha (Cut.len_nonneg _) (posPart_nonneg _))
          (mul_le_mul (le_posPart _) hb (sub_nonneg.mpr (len_mono inf_le_left)) (posPart_nonneg _))
      _ = _ := by
        congr 1
        · rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
          exact setIntegral_congr_fun he (by intro x hx; simp [hx])
        · rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
          exact setIntegral_congr_fun he.compl
            (by intro x hx; simp [show x ∉ E from hx])

private lemma plus_sum {ι : Type} {d : ι → Deg C.Cut ℝ} {f : ι → α → ℝ}
    (h : L.Scored D s) (hd : D.Law) (hf : ∀ i, L.Scored (d i) (f i)) (hl : ∀ i, (d i).Law)
    (S : Finset ι) :
    L.Scored (D + ∑ i ∈ S, d i) (fun x => s x + ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction with
  | empty => simpa
  | @insert i S hi ih =>
    have k := ih.add' (hf i) (hd.add (Deg.Law.sum (fun i _ => hl i))) (hl i)
    simpa only [Finset.sum_insert hi, ← add_assoc, add_right_comm _ (d i),
      add_right_comm _ (f i _)] using k

private lemma charges' (h : L.Scored D s) (hd : D.Law)
    {ι : Type} [Fintype ι] {E : ι → Set α} {w : ι → ℝ}
    (he : ∀ i, MeasurableSet (E i)) (hw : ∀ i, 0 ≤ w i) (z : ℝ) :
    L.Scored
      (D.plus (fun U => (∑ i, w i * len (U ⊓ L.cut (E i))) + z * len U))
      (fun x => s x + (∑ i, (E i).indicator (fun _ => w i) x) + z) := by
  refine ((h.plus_sum hd (fun i => indic_scored L (he i) (w i))
    (fun i => indic_law L (E i) (hw i)) Finset.univ).shift' z).same' ⟨?_, ?_⟩
  · intro U
    rw [Deg.reg_shift, Deg.reg_add, Deg.reg_sum]
    exact ⟨And.left, fun hu => ⟨hu, fun _ _ => h.le' hd hu⟩⟩
  · intro U _
    rw [Deg.deg_shift, Deg.deg_add, Deg.deg_sum, add_assoc]; rfl

variable [C.Ab] [Nonempty α]

private def center (L : Label X.End α) (g : α → ℝ) : Deg C.Cut ℝ where
  Reg := L.Stable
  deg U := ∫ x, g x ∂(L.sub U).law

private lemma law_sup {U V} (hu : L.Stable U) (hv : L.Stable V) :
    (L.sub U).law + (L.sub V).law = (L.sub (U ⊓ V)).law + (L.sub (U ⊔ V)).law := by
  ext E he
  rw [← ofReal_measureReal (μ := (L.sub U).law + _),
    ← ofReal_measureReal (μ := (L.sub (U ⊓ V)).law + _), measureReal_add_apply,
    measureReal_add_apply, law_sub_real hu he, law_sub_real hv he,
    law_sub_real (hu.inf hv) he, law_sub_real (hu.sup hv) he,
    sup_inf_cut hu hv, ← meetId, len_val]

private lemma center_law {g} (ig : Integrable g L.law) : (center L g).Law where
  sup := Stable.sup
  inf := Stable.inf
  bot := L.stable_bot
  deg_bot := by
    have e := L.law_sub_cut MeasurableSet.empty
    rw [cut_empty, Measure.restrict_empty] at e
    change (∫ x, g x ∂(L.sub ⊥).law) = 0
    rw [e, integral_zero_measure]
  supermod {U V} hu hv := by
    change L.Stable U at hu
    change L.Stable V at hv
    have i {U} (hu : L.Stable U) := ig.mono_measure (law_sub_le hu)
    simp only [center]
    rw [← integral_add_measure (i hu) (i hv), law_sup hu hv,
      integral_add_measure (i (hu.inf hv)) (i (hu.sup hv))]

variable {β : Type} [MeasurableSpace β] [Nonempty β]

private lemma center_scored {f : α → β} (hf : Measurable f) {g} (hg : Measurable g)
    (ig : Integrable g (L.map f).law) :
    L.Scored (center (L.map f) g) (fun x => g (f x)) where
  measurable := hg.comp hf
  integrable := by
    rw [L.law_map hf, integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable] at ig
    exact ig
  reg E := (L.stable_cut E).map f
  eq {E} he := by
    simp only [center]
    rw [← map_sub (L.stable_cut E) hf, law_map _ hf, L.law_sub_cut he,
      integral_map hf.aemeasurable hg.aestronglyMeasurable]
  bound {U} hu t := by
    change (L.map f).Stable U at hu
    have iu := ig.mono_measure (law_sub_le hu)
    have p : (center (L.map f) g).score t U ≤ ∫ x, (g x - t)⁺ ∂(L.map f).law := by
      apply le_trans _ (integral_mono_measure (law_sub_le hu)
        (.of_forall fun _ => posPart_nonneg _) (int_payoff ig t))
      have r := integral_mono (iu.sub (integrable_const t)) (int_payoff iu t)
        (fun _ => le_posPart _)
      rw [integral_sub' iu (integrable_const t), integral_const,
        law_sub_real hu MeasurableSet.univ, cut_univ, inf_eq_left.mpr hu.1, smul_eq_mul,
        mul_comm] at r
      exact r
    rw [L.law_map hf, integral_map hf.aemeasurable (by fun_prop)] at p
    exact p

private lemma shifted' (h : L.Scored D s) (hd : D.Law)
    {f : α → β} {D' g} (hf : Measurable f) (k : (L.map f).Shifted D D' g) :
    L.Scored D' (fun x => s x + g (f x)) := by
  refine (h.add' (center_scored hf k.measurable k.integrable) hd (center_law k.integrable)).same'
    ⟨fun U => ?_, fun hu => (k.eq hu.1).symm⟩
  rw [← k.iff]
  exact ⟨And.left, fun hu => ⟨hu, k.stable hu⟩⟩

public theorem apiService : API where
  full h := h.full'
  deg_full h := h.deg_full'
  bdd h := h.bdd'
  le h := h.le'
  H h := h.H'
  put h := h.put'
  slope h := h.slope'
  opt_lt h := h.opt_lt'
  opt_le h := h.opt_le'
  lo h := h.lo'
  hi h := h.hi'
  least h := h.least'
  greatest h := h.greatest'
  event_bound h := h.event_bound'
  congr h := h.congr'
  same h := h.same'
  sameLabel h := h.sameLabel'
  uniq h := h.uniq'
  map h := h.map'
  add h := h.add'
  mul h := h.mul'
  shift h := h.shift'
  charges h := h.charges'
  shifted h hd _ _ _ _ _ _ hf k := h.shifted' hd hf k

end OAI.NumberTheory.BSD.RADCOM.Label.Scored
