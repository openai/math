module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Extension

/-!
# Changing ranked ring on labels

`exists_related` works for partial continuous homomorphisms described by a relation.
`post` for total continuous ring homs.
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



section Relation
variable [RankedRing R] [RankedRing S]

lemma exists_related (L : Label R α) (p : R → S → Prop)
    (one : p 1 1)
    (sub : ∀ ⦃x y x' y'⦄, p x y → p x' y' → p (x - x') (y - y'))
    (mul : ∀ ⦃x y x' y'⦄, p x y → p x' y' → p (x * x') (y * y'))
    (cont : ∀ x : ℕ → R, ∀ y : ℕ → S, (∀ i, p (x i) (y i)) →
      Tendsto x atTop (𝓝 0) → Tendsto y atTop (𝓝 0))
    (exists_event : ∀ s, ∃ y, p (L.event s) y) :
    ∃ M : Label S α, ∀ s, p (L.event s) (M.event s) := by
  have uniq {x y y'} (h : p x y) (h' : p x y') : y = y' := by
    have h0 : p 0 (y - y') := by simpa only [sub_self] using sub h h'
    exact sub_eq_zero.mp <| tendsto_nhds_unique tendsto_const_nhds
      (cont (fun _ ↦ 0) (fun _ ↦ y - y') (fun _ ↦ h0) tendsto_const_nhds)
  choose e he using exists_event
  have h : ∃ M : Label S α, ∀ s, MeasurableSet s → M.event s = e s := by
    refine exists_of_event e (uniq (he _) ?_) (fun hs ↦ uniq (he _) ?_)
      (fun hs ht ↦ uniq (he _) ?_) ?_
    · rwa [L.event_univ]
    · rw [L.event_compl hs]; exact sub one (he _)
    · rw [L.event_inter hs ht]; exact mul (he _) (he _)
    · intro s hs ha h0
      apply cont _ _ (fun i ↦ he (s i))
      simpa only [h0, event_empty] using L.tendsto_event_iInter hs ha
  obtain ⟨M,hM⟩ := h
  refine ⟨M, fun s ↦ ?_⟩
  by_cases hs : MeasurableSet s
  · rw [hM s hs]; exact he s
  rw [L.event_nonmeas hs, M.event_nonmeas hs]
  simpa only [sub_self] using sub one one

omit [RankedRing R] [RankedRing S] in
lemma cont_related_of_rr {p : R → S → Prop}
    (c : ℝ) (h : ∀ x y, p x y → rr y ≤ c * rr x)
    (x : ℕ → R) (y : ℕ → S) (hp : ∀ i, p (x i) (y i)) (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  have hb := hx.const_mul c
  rw [mul_zero] at hb
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ h _ _ (hp i)) hb

end Relation

section Law
variable {L : Label R α} {M : Label S α}

lemma law_eq_of_rr (h : ∀ s, rr (L.event s) = rr (M.event s)) : L.law = M.law :=
  Measure.ext fun s hs ↦ by rw [L.law_apply hs, M.law_apply hs, h]

lemma law_le_of_rr (h : ∀ s, rr (L.event s) ≤ rr (M.event s)) : L.law ≤ M.law := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [L.law_apply hs, M.law_apply hs]
  exact ENNReal.ofReal_le_ofReal (h _)

lemma law_smul_of_rr (c : ℝ) (h : ∀ s, rr (L.event s) = c * rr (M.event s)) :
    L.law = ENNReal.ofReal c • M.law :=
  Measure.ext fun s hs ↦ by
    rw [L.law_apply hs, Measure.smul_apply, M.law_apply hs,
      h, ENNReal.ofReal_mul' (rr_nonneg _), smul_eq_mul]

lemma law_ac_of_event (h : ∀ s, M.event s = 0 → L.event s = 0) :
    L.law ≪ M.law := by
  exact .mk fun s hs h0 ↦ (L.event_eq_zero hs).mp (h s ((M.event_eq_zero hs).mpr h0))

end Law

variable (L : Label R α)

section Subring

/-- Regard label in subring containing all events. -/
def toSubring (A : Subring R) (h : ∀ s, L.event s ∈ A) : Label A α where
  event s := ⟨_, h s⟩
  law := L.law
  event_univ := Subtype.ext L.event_univ
  event_compl hs := Subtype.ext (L.event_compl hs)
  event_inter hs ht := Subtype.ext (L.event_inter hs ht)
  event_nonmeas hs := Subtype.ext (L.event_nonmeas hs)
  law_apply hs := L.law_apply hs

@[simp] lemma event_toSubring (A : Subring R) (h) (s) :
    ((L.toSubring A h).event s : R) = L.event s := rfl

@[simp] lemma law_toSubring (A : Subring R) (h) :
    (L.toSubring A h).law = L.law := rfl

end Subring

variable {f : R →+* S}

lemma post_eq {L : Label R α} {M : Label S α} (h : ∀ s, M.event s = f (L.event s)) :
    L.post f = M := by
  have h' : ∀ s, (L.post f).event s = f (L.event s) :=
    pick_spec (p := fun N ↦ ∀ s, N.event s = f (L.event s)) ⟨M, h⟩
  exact ext fun s _ ↦ (h' s).trans (h s).symm

@[simp] lemma post_toSubring (A : Subring R) (h) :
    (L.toSubring A h).post A.subtype = L := post_eq fun _ ↦ rfl

@[simp] lemma post_id : L.post (.id R) = L := post_eq fun _ ↦ rfl

lemma post_const (x : α) (f : R →+* S) : (const R x).post f = const S x :=
  post_eq fun s ↦ by
    by_cases hs : MeasurableSet s
    · rw [event_const _ hs, event_const _ hs]; split <;> simp
    · rw [event_nonmeas _ hs, event_nonmeas _ hs, map_zero]

variable [RankedRing R] [RankedRing S]

lemma event_post (hf : Continuous f) :
    ∀ s, (L.post f).event s = f (L.event s) := by
  apply pick_spec (p := fun N ↦ ∀ s, N.event s = f (L.event s))
  refine L.exists_related (fun x y ↦ y = f x) (map_one f).symm
    (by rintro _ _ _ _ rfl rfl; rw [map_sub])
    (by rintro _ _ _ _ rfl rfl; rw [map_mul]) ?_ (fun s ↦ ⟨_, rfl⟩)
  intro x y h hx
  have hz := (hf.tendsto _).comp hx
  rw [map_zero] at hz
  exact hz.congr (fun i ↦ (h i).symm)

lemma post_map (hf : Continuous f) {g : α → β} (hg : Measurable g) :
    (L.map g).post f = (L.post f).map g :=
  ext fun s hs ↦ by rw [event_post _ hf, event_map _ hg hs, event_map _ hg hs, event_post _ hf]

lemma post_post {T : Type*} [Ring T] [MetricSpace T] [RankedRing T]
    (hf : Continuous f) {g : S →+* T} (hg : Continuous g) :
    (L.post f).post g = L.post (g.comp f) :=
  (post_eq fun _ ↦ by rw [event_post _ hg, event_post _ hf]; rfl).symm

lemma Commutes.post {L : Label R α} {M : Label R β} (h : L.Commutes M) (hf : Continuous f) :
    (L.post f).Commutes (M.post f) :=
  fun s t ↦ by rw [event_post _ hf, event_post _ hf]; exact (h s t).map f

lemma post_injective (hf : Continuous f) (hinj : Function.Injective f) :
    Function.Injective (fun L : Label R α ↦ L.post f) :=
  fun L M (h : L.post f = M.post f) ↦ ext fun s _ ↦ hinj (by rw [← L.event_post hf, ← M.event_post hf, h])

lemma law_post_ac (hf : Continuous f) : (L.post f).law ≪ L.law :=
  law_ac_of_event fun _ h ↦ by rw [event_post _ hf, h, map_zero]

lemma law_post_ac' (hf : Continuous f) (hinj : Function.Injective f) :
    L.law ≪ (L.post f).law :=
  law_ac_of_event fun _ h ↦ hinj (by rw [map_zero, ← event_post _ hf]; exact h)

lemma law_post (hf : Isometry f) : (L.post f).law = L.law :=
  law_eq_of_rr fun s ↦ by
    rw [event_post _ hf.continuous]
    simpa [rr] using hf.dist_eq (L.event s) 0

lemma exists_post (M : Label S α) (hf : Isometry f)
    (h : ∀ s, M.event s ∈ range f) : ∃ L : Label R α, L.post f = M := by
  have h' : ∃ L : Label R α, ∀ s, f (L.event s) = M.event s := by
    refine M.exists_related (fun x y ↦ f y = x) (map_one f)
      (by rintro _ _ _ _ rfl rfl; rw [map_sub])
      (by rintro _ _ _ _ rfl rfl; rw [map_mul]) ?_ h
    refine cont_related_of_rr (p := fun x y ↦ f y = x) 1 ?_
    rintro _ y rfl
    rw [one_mul]
    simpa [rr] using (hf.dist_eq y 0).ge
  obtain ⟨L,hL⟩ := h'
  exact ⟨L, post_eq fun s ↦ (hL s).symm⟩

lemma fst_post (J : Label R (α × β)) (hf : Continuous f) :
    (J.post f).fst = J.fst.post f := (J.post_map hf measurable_fst).symm

lemma snd_post (J : Label R (α × β)) (hf : Continuous f) :
    (J.post f).snd = J.snd.post f := (J.post_map hf measurable_snd).symm

lemma coord_post {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (J : Label R (∀ i, X i)) (hf : Continuous f) (i) :
    (J.post f).coord i = (J.coord i).post f :=
  (J.post_map hf (measurable_pi_apply i)).symm

end Label
end OAI.NumberTheory.BSD.RADCOM
