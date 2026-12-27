module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Route.Frequency
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Route

/-!
# Certifying samples via the frequency estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Route

open Trace Set Real MeasureTheory
open scoped ContDiff

open Filter
open scoped Topology

open BSD

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {S T : Finset (FPlace K)} {X a b : ℝ} {g : ℕ} {θ : ℚ}

private lemma sample_exists (a b : ℝ) :
    ∃ T, Sample (standard K) a b T :=
  ⟨(finite_routeSet a b).toFinset, fun _ => (finite_routeSet a b).mem_toFinset⟩

private lemma prefix_exists (X : ℝ) : ∃ S, Prefix (standard K) X S := by
  have fiber (n : ℕ) : {v : FPlace K | v.p.val = n}.Finite := by
    rcases eq_empty_or_nonempty {v : FPlace K | v.p.val = n} with e | ⟨v, hv⟩
    · rw [e]; exact finite_empty
    obtain ⟨S, _, hs⟩ := above_exists (K := K) ∅ v.p
    exact S.finite_toSet.subset (fun w hw => hs w (hw.trans (Eq.symm hv)))
  let b := max 2 (log X)
  have h : {v : FPlace K | (v.p.val : ℝ) ≤ b}.Finite :=
    ((finite_Iic ⌊b⌋₊).preimage' (f := fun v : FPlace K => v.p.val) (fun n _ => fiber n)).subset
      fun _ h => Nat.le_floor h
  exact ⟨h.toFinset, fun _ => h.mem_toFinset⟩

private lemma margin (h : RangeOK g θ) :
    (2 * (θ : ℝ) * m g) ∈ Ico (0:ℝ) 1 := by
  have hm : 0 < m g := by unfold m; positivity
  have ht : 0 ≤ (θ : ℝ) := by exact_mod_cast h.1
  refine ⟨by positivity, ?_⟩
  rw [mul_comm 2, mul_assoc]
  exact_mod_cast (lt_div_iff₀ (by positivity)).mp h.2

private lemma certify (hx : 0 < X) (hl : Low S X) (ha : X ≤ a)
    (hT : Sample (standard K) a b T)
    (hf : Frequent S (2^m g) (2*θ*m g) a b) :
    Cert (standard K) g S T θ := by
  have he : (T : Set (FPlace K)) = routeSet K a b := Set.ext fun _ => hT _
  constructor
  · change Disjoint S T
    rw [← Finset.disjoint_coe, he]
    exact hl.disjoint hx ha
  · intro L hL C hn hc
    let t : Test S (2^m g) := ⟨L, hL, C, hn, hc⟩
    have hp : t.places a b = Subtype.val '' {v : T | geo (standard K) L v ∈ C} := by
      ext v
      constructor
      · exact fun h => ⟨⟨v, show v ∈ (T : Set (FPlace K)) from he.symm ▸ h.1⟩, h.2, rfl⟩
      · rintro ⟨⟨v, hv⟩, h, rfl⟩
        exact ⟨he ▸ (show v ∈ (T : Set (FPlace K)) from hv), h⟩
    have hlt := hf t
    rw [← he, ncard_coe_finset, hp, ncard_image_of_injective _ Subtype.val_injective] at hlt
    unfold Test.ratio at hlt
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    exact hlt

private lemma long (h : RangeOK g θ) :
    ∀ᶠ X in atTop, ∀ S : Finset (FPlace K), Low S X →
      ∀ T, Full (standard K) X T → Cert (standard K) g S T θ := by
  filter_upwards [eventually_gt_atTop 0,
    frequent_full K (2^m g) _ (margin h)] with X hx hf S hl T hT
  exact certify hx hl le_rfl hT (hf S hl)

private lemma shorter (S : Finset (FPlace K)) (h : RangeOK g θ)
    (ε δ : ℝ) (he : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, 0 < k → (k : ℝ) ≤ X^(1-ε) →
      ({i : Fin k | ∃ T, InCell (standard K) X i T ∧
        ¬ Cert (standard K) g S T θ}.ncard : ℝ) ≤ δ * k := by
  filter_upwards [eventually_gt_atTop 0, eventually_low S,
    frequent_shorter S (2^m g) _ (margin h) ε δ he hδ] with X hx hl hf k hk hk'
  apply le_trans _ (hf k hk hk')
  rw [Nat.cast_le]
  refine ncard_le_ncard ?_
  rintro i ⟨T, hT, hbad⟩ hf
  exact hbad (certify hx hl (lo_ge hx i) hT hf)

variable {d : ℕ}

private def classTest (L : Ext K) (h : Family (standard K) S d L) (σ : Gal(L/K)) :
    Test S d :=
  ⟨L, h, {x | IsConj x σ}, ⟨σ, IsConj.refl _⟩, fun _ hx _ hc => hc.symm.trans hx⟩

private lemma hits (S : Finset (FPlace K)) (L : Ext K) (h : Clear (standard K) S L)
    (σ : Gal(L/K)) : ∃ v ∉ S, IsConj (geo (standard K) L v) σ := by
  let d := Nat.card Gal(L/K)
  obtain ⟨X, hx, hl, hf⟩ := ((eventually_gt_atTop 0).and
    ((eventually_low S).and (frequent_full K d 0 ⟨le_rfl, zero_lt_one⟩))).exists
  let t : Test S d := classTest L ⟨h, le_rfl⟩ σ
  have hp : 0 < (t.places X (X + √X * (log X)^2)).ncard := by
    simpa using hf S hl t
  obtain ⟨v, hv, hc⟩ := nonempty_of_ncard_ne_zero hp.ne'
  exact ⟨v, fun hs => Set.disjoint_left.mp (hl.disjoint hx le_rfl) hs hv, hc⟩

private abbrev Class (S : Finset (FPlace K)) (g : ℕ) :=
  {t : Test S (2^m g) // ∃ σ, t.C = {x | IsConj x σ}}

private lemma sparse (S : Finset (FPlace K)) (g : ℕ) :
    ∃ N : ℕ, ∀ T : Finset (FPlace K), Cert (standard K) g S T 0 →
      ∃ T' : Finset (FPlace K), T' ⊆ T ∧ T'.card ≤ N ∧ Cert (standard K) g S T' 0 := by
  classical
  let := Fintype.ofFinite (Class S g)
  refine ⟨Fintype.card (Class S g), fun T hT => ?_⟩
  have each (i : Class S g) :
      ∃ v : FPlace K, v ∈ T ∧ geo (standard K) i.val.L v ∈ i.val.C := by
    let t := i.val
    have hp : 0 < {v : T | geo (standard K) t.L v ∈ t.C}.ncard := by
      simpa using hT.hits t.L t.ok t.C t.nonempty t.central
    obtain ⟨⟨v, hv⟩, hc⟩ := nonempty_of_ncard_ne_zero hp.ne'
    exact ⟨v, hv, hc⟩
  choose f hf hc using each
  let T' := Finset.univ.image f
  have sub : T' ⊆ T := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hf i
  refine ⟨T', sub, Finset.card_image_le.trans_eq (Finset.card_univ),
    hT.disjoint.mono_right sub, ?_⟩
  intro L hL C hn hcentral
  obtain ⟨σ, hσ⟩ := hn
  let i : Class S g := ⟨classTest L hL σ, σ, rfl⟩
  have ht : f i ∈ T' := Finset.mem_image_of_mem f (Finset.mem_univ _)
  have h : IsConj (geo (standard K) L (f i)) σ := hc i
  have hw : {v : T' | geo (standard K) L v ∈ C}.Nonempty :=
    ⟨⟨_, ht⟩, hcentral _ hσ _ h.symm⟩
  simpa using hw.ncard_pos

lemma result (K : Type) [Field K] [NumberField K] [Places K] :
    RouteResult (standard K) where
  sample_exists := sample_exists
  full_exists _ := sample_exists _ _
  prefix_exists := prefix_exists
  fixed g θ h S := by
    filter_upwards [eventually_low S, long (K := K) h] with X hl h
    exact h S hl
  sparse g S := sparse S g
  unknown g θ h := by
    filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 2),
      long (K := K) h] with X hx h S hs
    apply h
    intro v hv
    exact ((hs v).mp hv).trans (max_le hx le_rfl)
  shorter _ _ h S := shorter S h
  hits := hits

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Route
