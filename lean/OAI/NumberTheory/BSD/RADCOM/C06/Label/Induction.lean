module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Basic

/-!
# Event induction on generators; uniqueness of joint labels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical

open scoped RankedRing symmDiff

namespace Label
variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]



open MeasurableSpace

section Tendsto
variable [RankedRing R] (L : Label R α)

lemma dist_event_of_subset {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    dist (L.event s) (L.event t) = L.law.real t - L.law.real s := by
  rw [L.dist_event hs ht, symmDiff_of_le h, Measure.real,
    measure_sdiff h hs.nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono h) (measure_ne_top _ _)]
  rfl

variable {ι : Type*} [Preorder ι] [Countable ι]

lemma tendsto_event_iUnion {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i)) (hm : Monotone s) :
    Tendsto (fun i ↦ L.event (s i)) atTop (𝓝 (L.event (⋃ i, s i))) := by
  have hl : Tendsto (fun i ↦ L.law.real (s i)) atTop (𝓝 (L.law.real (⋃ i, s i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  rw [tendsto_iff_dist_tendsto_zero]
  have hz := (tendsto_const_nhds (x := L.law.real (⋃ i, s i))).sub hl
  rw [sub_self] at hz
  exact hz.congr fun i ↦ (L.dist_event_of_subset (hs i) (.iUnion hs) (subset_iUnion _ _)).symm

lemma tendsto_event_iInter {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i)) (hm : Antitone s) :
    Tendsto (fun i ↦ L.event (s i)) atTop (𝓝 (L.event (⋂ i, s i))) := by
  have hl := L.tendsto_event_iUnion (fun i ↦ (hs i).compl) (fun _ _ h ↦ compl_le_compl (hm h))
  rw [← compl_iInter, L.event_compl (.iInter hs)] at hl
  simpa [L.event_compl (hs _)] using (tendsto_const_nhds (x := (1 : R))).sub hl

end Tendsto

variable {G : Set (Set α)}

private lemma generator_induction
    (hG : generateFrom G = ‹MeasurableSpace α›)
    (p : Set α → Prop) (basic : ∀ s ∈ G, p s)
    (empty : p ∅)
    (compl : ∀ s, MeasurableSet s → p s → p sᶜ)
    (inter : ∀ s t, MeasurableSet s → MeasurableSet t → p s → p t → p (s ∩ t))
    (union : ∀ s : ℕ → Set α, Monotone s → (∀ i, MeasurableSet (s i)) →
      (∀ i, p (s i)) → p (⋃ i, s i))
    (s : Set α) (hs : MeasurableSet s) : p s := by
  have por s t (hs : MeasurableSet s) (ht : MeasurableSet t) (ps : p s) (pt : p t) : p (s ∪ t) := by
    rw [← compl_compl (s ∪ t), compl_union]
    exact compl _ (hs.compl.inter ht.compl) (inter _ _ hs.compl ht.compl (compl _ hs ps)
      (compl _ ht pt))
  rw [← hG] at hs
  have meas : ∀ t, MeasurableSet[generateFrom G] t → MeasurableSet t := by rw [hG]; exact fun _ => id
  induction hs with
  | basic s hs => exact basic s hs
  | empty => exact empty
  | compl s hs ih => exact compl s (meas _ hs) ih
  | iUnion s hs ih =>
    rw [← iUnion_accumulate]
    have ha i : MeasurableSet (accumulate s i) :=
      .iUnion fun _ ↦ .iUnion fun _ ↦ meas _ (hs _)
    refine union _ monotone_accumulate ha fun i ↦ ?_
    induction i with
    | zero => simpa [accumulate] using ih 0
    | succ i ih' =>
      rw [accumulate_succ]
      exact por _ _ (ha _) (meas _ (hs _)) ih' (ih _)

variable [RankedRing R] [RankedRing S]

/-- Closed binary relation on events, containing the generating events,
stable by Boolean operations. -/
lemma event_induction₂ (L : Label R α) (M : Label S α)
    (hG : generateFrom G = ‹MeasurableSpace α›) (p : R → S → Prop)
    (closed : IsClosed {x : R × S | p x.1 x.2})
    (zero : p 0 0)
    (compl : ∀ a b, p a b → p (1 - a) (1 - b))
    (mul : ∀ a b c d, p a b → p c d → p (a*c) (b*d))
    (basic : ∀ s ∈ G, p (L.event s) (M.event s))
    (s) : p (L.event s) (M.event s) := by
  by_cases hs : MeasurableSet s
  · refine generator_induction hG _ basic (by simpa) ?_ ?_ ?_ s hs
    · rintro t ht ih; rw [event_compl _ ht, event_compl _ ht]; exact compl _ _ ih
    · rintro t u ht hu ih jh
      rw [event_inter _ ht hu, event_inter _ ht hu]; exact mul _ _ _ _ ih jh
    · rintro t hm ht ih
      exact closed.mem_of_tendsto
        ((L.tendsto_event_iUnion ht hm).prodMk_nhds (M.tendsto_event_iUnion ht hm))
        (Eventually.of_forall ih)
  · rw [event_nonmeas _ hs, event_nonmeas _ hs]; exact zero

lemma event_induction (L : Label R α)
    (hG : generateFrom G = ‹MeasurableSpace α›) (p : R → Prop)
    (closed : IsClosed {x | p x})
    (zero : p 0) (compl : ∀ a, p a → p (1 - a)) (mul : ∀ a b, p a → p b → p (a*b))
    (basic : ∀ s ∈ G, p (L.event s)) (s) : p (L.event s) :=
  L.event_induction₂ L hG (fun a _ ↦ p a) (closed.preimage continuous_fst)
    zero (fun _ _ ↦ compl _) (fun _ _ _ _ ↦ mul _ _) basic s

lemma ext_of_generateFrom {L M : Label R α}
    (hG : generateFrom G = ‹MeasurableSpace α›)
    (h : ∀ s ∈ G, L.event s = M.event s) : L = M :=
  ext fun s _ ↦ L.event_induction₂ M hG Eq isClosed_diagonal rfl
    (by rintro _ _ rfl; rfl) (by rintro _ _ _ _ rfl rfl; rfl) h s

lemma commute_of_generateFrom (L : Label R α) {z : R}
    (hG : generateFrom G = ‹MeasurableSpace α›)
    (h : ∀ s ∈ G, Commute z (L.event s)) (s) : Commute z (L.event s) :=
  L.event_induction hG (Commute z)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
    (.zero_right _) (fun _ ih ↦ (Commute.one_right z).sub_right ih)
    (fun _ _ ih jh ↦ ih.mul_right jh) h s

section Prod

lemma gen_prod :
    generateFrom ({t | ∃ s, MeasurableSet s ∧ Prod.fst ⁻¹' s = t} ∪
      {t | ∃ s, MeasurableSet s ∧ Prod.snd ⁻¹' s = t}) =
      (inferInstance : MeasurableSpace (α × β)) := by
  rw [← generateFrom_sup_generateFrom, ← comap_eq_generateFrom, ← comap_eq_generateFrom]
  rfl

lemma event_induction_prod₂ (J : Label R (α × β)) (K : Label S (α × β))
    (p : R → S → Prop) (closed : IsClosed {x : R × S | p x.1 x.2})
    (compl : ∀ a b, p a b → p (1 - a) (1 - b))
    (mul : ∀ a b c d, p a b → p c d → p (a*c) (b*d))
    (left : ∀ s, p (J.fst.event s) (K.fst.event s))
    (right : ∀ s, p (J.snd.event s) (K.snd.event s))
    (s) : p (J.event s) (K.event s) := by
  refine J.event_induction₂ K gen_prod p closed (by simpa using left ∅) compl mul ?_ s
  rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · rw [← event_fst _ ht, ← event_fst _ ht]; exact left t
  · rw [← event_snd _ ht, ← event_snd _ ht]; exact right t

lemma event_induction_prod (J : Label R (α × β))
    (p : R → Prop) (closed : IsClosed {x | p x})
    (compl : ∀ a, p a → p (1 - a)) (mul : ∀ a b, p a → p b → p (a*b))
    (left : ∀ s, p (J.fst.event s)) (right : ∀ s, p (J.snd.event s))
    (s) : p (J.event s) :=
  J.event_induction_prod₂ J (fun a _ ↦ p a) (closed.preimage continuous_fst)
    (fun _ _ ↦ compl _) (fun _ _ _ _ ↦ mul _ _) left right s

variable {J K : Label R (α × β)}

lemma ext_prod (h : J.fst = K.fst) (k : J.snd = K.snd) : J = K :=
  ext fun s _ ↦ J.event_induction_prod₂ K Eq isClosed_diagonal
    (by rintro _ _ rfl; rfl) (by rintro _ _ _ _ rfl rfl; rfl)
    (fun _ ↦ by rw [h]) (fun _ ↦ by rw [k]) s

lemma commute_prod {z : R}
    (h : ∀ s, Commute z (J.fst.event s)) (k : ∀ s, Commute z (J.snd.event s))
    (s) : Commute z (J.event s) :=
  J.event_induction_prod (Commute z)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
    (fun _ ih ↦ (Commute.one_right z).sub_right ih)
    (fun _ _ ih jh ↦ ih.mul_right jh) h k s

lemma commutes_prod {L : Label R γ}
    (h : L.Commutes J.fst) (k : L.Commutes J.snd) : L.Commutes J :=
  fun s ↦ commute_prod (h s) (k s)

lemma pair_eq {L : Label R α} {M : Label R β}
    (h : J.fst = L) (k : J.snd = M) : L.pair M = J := by
  have e : (L.pair M).fst = L ∧ (L.pair M).snd = M :=
    pick_spec (p := fun X ↦ X.fst = L ∧ X.snd = M) ⟨J, h, k⟩
  exact ext_prod (e.1.trans h.symm) (e.2.trans k.symm)

@[simp] lemma pair_fst_snd (J : Label R (α × β)) : J.fst.pair J.snd = J :=
  pair_eq rfl rfl

lemma pair_map_map (L : Label R γ) {f : γ → α} {g : γ → β}
    (hf : Measurable f) (hg : Measurable g) :
    (L.map f).pair (L.map g) = L.map (fun x ↦ (f x, g x)) :=
  pair_eq (L.map_map measurable_fst (hf.prodMk hg)) (L.map_map measurable_snd (hf.prodMk hg))

end Prod

section Pi
variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (J : Label R (∀ i, X i))

omit [RankedRing R] in
lemma event_coord (i : ι) {s : Set (X i)} (hs : MeasurableSet s) :
    (J.coord i).event s = J.event ((fun x ↦ x i) ⁻¹' s) :=
  J.event_map (measurable_pi_apply i) hs

omit [RankedRing R] in
lemma commutes_coord (i j : ι) : (J.coord i).Commutes (J.coord j) :=
  J.commutes_map _ _

lemma gen_pi :
    generateFrom (⋃ i, {t | ∃ s, MeasurableSet s ∧ (fun x ↦ x i) ⁻¹' s = t}) =
      (inferInstance : MeasurableSpace (∀ i, X i)) := by
  rw [← iSup_generateFrom]
  simp_rw [← comap_eq_generateFrom]
  rfl

lemma event_induction_pi₂ (K : Label S (∀ i, X i))
    (p : R → S → Prop) (closed : IsClosed {x : R × S | p x.1 x.2})
    (zero : p 0 0)
    (compl : ∀ a b, p a b → p (1 - a) (1 - b))
    (mul : ∀ a b c d, p a b → p c d → p (a*c) (b*d))
    (basic : ∀ i s, p ((J.coord i).event s) ((K.coord i).event s))
    (s) : p (J.event s) (K.event s) := by
  refine J.event_induction₂ K gen_pi p closed zero compl mul ?_ s
  intro _ h
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp h
  rw [← event_coord _ _ ht, ← event_coord _ _ ht]
  exact basic i t

lemma event_induction_pi
    (p : R → Prop) (closed : IsClosed {x | p x})
    (zero : p 0)
    (compl : ∀ a, p a → p (1 - a)) (mul : ∀ a b, p a → p b → p (a*b))
    (basic : ∀ i s, p ((J.coord i).event s))
    (s) : p (J.event s) :=
  J.event_induction_pi₂ J (fun a _ ↦ p a) (closed.preimage continuous_fst)
    zero (fun _ _ ↦ compl _) (fun _ _ _ _ ↦ mul _ _) basic s

variable {J} {K : Label R (∀ i, X i)}

lemma ext_pi (h : ∀ i, J.coord i = K.coord i) : J = K :=
  ext fun s _ ↦ J.event_induction_pi₂ K Eq isClosed_diagonal rfl
    (by rintro _ _ rfl; rfl) (by rintro _ _ _ _ rfl rfl; rfl)
    (fun i _ ↦ by rw [h]) s

lemma commute_pi {z : R}
    (h : ∀ i s, Commute z ((J.coord i).event s))
    (s) : Commute z (J.event s) :=
  J.event_induction_pi (Commute z)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
    (.zero_right _) (fun _ ih ↦ (Commute.one_right z).sub_right ih)
    (fun _ _ ih jh ↦ ih.mul_right jh) h s

lemma commutes_pi {L : Label R α}
    (h : ∀ i, L.Commutes (J.coord i)) : L.Commutes J :=
  fun s ↦ commute_pi (fun i ↦ h i s)

lemma pi_eq {M : ∀ i, Label R (X i)}
    (h : ∀ i, J.coord i = M i) : pi M = J := by
  have e : ∀ i, (pi M).coord i = M i :=
    pick_spec (p := fun K ↦ ∀ i, K.coord i = M i) ⟨J, h⟩
  exact ext_pi (fun i ↦ (e i).trans (h i).symm)

@[simp] lemma pi_coord : pi J.coord = J :=
  pi_eq fun _ ↦ rfl

lemma pi_map (L : Label R α) {f : ∀ i, α → X i}
    (hf : ∀ i, Measurable (f i)) :
    (pi fun i ↦ L.map (f i)) = L.map (fun x i ↦ f i x) :=
  pi_eq fun i ↦ L.map_map (measurable_pi_apply i) (Measurable.of_eval hf)

end Pi

end Label
end OAI.NumberTheory.BSD.RADCOM
