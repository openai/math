module

public import OAI.NumberTheory.Langlands.WireSys.Act
import OAI.CategoryTheory.Langlands.Witness.Plateau
import OAI.CategoryTheory.Langlands.Witness.Haar
public import OAI.NumberTheory.Langlands.WireTransverse
import OAI.NumberTheory.Langlands.Meter.Finite
public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.MeasureTheory.Langlands.HaarProb
import OAI.NumberTheory.Langlands.WireSys.RankHom
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Approximate regular label

* Treat the system as a `Witness.Family`. For disjoint compact pairs,
  obtain a cut whose cloud meets the pair cost bounds, relative to some
  positive-rank span. By a transverse projection and cylinder we can
  arrange the span is the entire wire of mass one.
* Split the spanning cloud elements, choosing from each a piece so that
  these constitute an independent decomposition of the wire (after
  further cylinder). Use this as a genuine label with values in the group.
* The cost bounds imply uniform approximate equivariance on test sets,
  by comparing even to a *third*, Haar-averaged translate.
-/

open Filter (Tendsto)
open scoped Topology

namespace OAI.CategoryTheory.Langlands.Witness

open MeasureTheory.Langlands NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C}
  {G : Type*} [Group G] (r : S.RightAct G)

/-- The translate family of a cut. -/
def cloud {X : C} (p : S.pred X) (g : G) : S.pred X :=
  r.act g p

section
variable [TopologicalSpace G] [S.Independent]

structure Probe (S : WireSys C) where
  X : C
  p : S.pred X
  pos : 0 < rk p

noncomputable def probes (hc : r.IsContinuous) (hi : Function.Injective r.act) :
    Family G (fun i : Probe S => S.pred i.X) where
  rk_bot _ := S.rk_bot
  p i := rk i.p
  pos i := i.pos
  x i := cloud r i.p
  rk_x i g := (r.act g).rk_app i.p
  mix i j := ⟨i.X ⊗ₒ j.X, S.ten.rect i.p j.p,
    (S.rk_rect ..).symm ▸ mul_pos i.pos j.pos⟩
  pair i j := S.pair i.X j.X
  p_mix i j := S.rk_rect i.p j.p
  x_mix i j g := (r.act g).app_rect i.p j.p
  unit := ⟨tUnit C, ⊤, by simp⟩
  p_unit := S.mass_unit
  top_unit := S.mass_unit
  x_unit g := (r.act g).app_top
  detect {a b} hab := by
    obtain ⟨X, p, hp⟩ : ∃ X, ∃ p : S.pred X, r.act a p ≠ r.act b p := by
      by_contra! h
      exact hab (hi (WireSys.Emb.ext (fun p => h _ p)))
    have hx : rk (r.act a p ⊓ r.act b p) < rk p := by
      by_contra! h
      exact hp ((eq_of_le_of_rk_ge inf_le_left (by simpa using h)).symm.trans
        (eq_of_le_of_rk_ge inf_le_right (by simpa using h)))
    exact ⟨⟨X, p, (S.rk_nonneg _).trans_lt hx⟩, hx⟩
  tendsto i a := by
    have h : Tendsto (fun b => dist (r.act b i.p) (r.act a i.p)) (𝓝 a) (𝓝 0) := by
      simpa using ((hc i.p).dist continuous_const (g := fun _ => r.act a i.p)).tendsto a
    exact squeeze_zero (fun _ => gap_nonneg ..)
      (fun _ => (gap_le_rdist ..).trans_eq (dist_eq_rdist ..).symm) h

theorem exists_cloud [CompactSpace G] (hc : r.IsContinuous)
    (hi : Function.Injective r.act)
    {ι : Type*} [Finite ι] (A D : ι → Set G)
    (hA : ∀ j, IsCompact (A j)) (hD : ∀ j, IsCompact (D j)) (h : ∀ j, Disjoint (A j) (D j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X, ∃ p : S.pred X, ∃ l : Finset G,
      0 < rk (l.sup (cloud r p)) ∧
      ∀ j, PairBound (cloud r p) l.card (A j) (D j) ((1+ε) * rk (l.sup (cloud r p))) := by
  obtain ⟨i, l, hl⟩ := (probes r hc hi).exists_bound A D hA hD h hε
  exact ⟨i.X, i.p, l, hl⟩

end

section
variable [S.HasTransverse] {X : C}

/-- Transverse promotion and normalization. -/
theorem promote (p : S.pred X) (l : Finset G) (hl : 0 < rk (l.sup (cloud r p))) :
    ∃ Y, ∃ q : S.pred Y, S.mass Y = 1 ∧
      ∀ u : Finset G, rk (u.sup (cloud r q)) =
        min (rk (u.sup (cloud r p))) (rk (l.sup (cloud r p))) * (rk (l.sup (cloud r p)))⁻¹ := by
  classical
  obtain ⟨Z, hZ⟩ := S.exists_mass _ hl.le
  obtain ⟨W, f, hw, hf⟩ := S.transverse X Z
  obtain ⟨D, hD⟩ := S.exists_mass _ (inv_nonneg.mpr hl.le)
  let act (x : S.pred X) := S.ten.cyl D (S.map f (S.ten.cyl W x))
  refine ⟨_, act p, by simp [hZ, hw, hD, hl.ne'], fun u => ?_⟩
  have hh : u.sup (cloud r (act p)) = act (u.sup (cloud r p)) := by
    induction u using Finset.induction_on with
    | empty => simp [act]
    | @insert g u _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, ih]
      unfold act
      rw [S.ten.cyl_sup, S.map_sup, S.ten.cyl_sup]
      unfold cloud
      rw [(r.act g).app_cyl, (r.act g).app_map, (r.act g).app_cyl]
  rw [hh]
  unfold act
  rw [S.rk_cyl, hf, hZ, hD]

/-- Split off from `p` the precise extra mass it contributes to `q`. -/
theorem carve (p q : S.pred X) :
    ∃ W : C, ∃ d : S.pred (X ⊗ₒ W),
      S.mass W = 1 ∧ d ≤ S.rankCyl W p ∧ Disjoint d (S.rankCyl W q) ∧
      d ⊔ S.rankCyl W q = S.rankCyl W (p ⊔ q) := by
  obtain ⟨Z, hZ⟩ := S.exists_mass _ (S.rk_nonneg (p ⊓ q))
  obtain ⟨W, f, hw, hf⟩ := S.transverse X Z
  let e := S.rankCyl W (X := X)
  let d := e p ⊓ S.pre f ⊥
  have he (x) : rk (e x) = rk x := by simp only [RankHom.rk_apply, e, WireSys.rankCyl_scale,
    hw, one_mul]
  have cost (x) (h : p ⊓ q ≤ x) : rk (e x ⊓ S.pre f ⊥) = rk x - rk (p ⊓ q) := by
    have eq : rk (S.map f (e x)) = rk (p ⊓ q) :=
      (hf x).trans (by rw [hZ, min_eq_right (rk_mono h)])
    rw [S.rk_map_eq_sub, he] at eq
    linarith only [eq]
  have dd : Disjoint d (e q) := by
    rw [disjoint_iff]
    refine (eq_of_le_of_rk_ge bot_le ?_).symm
    unfold d
    rw [inf_right_comm, ← map_inf, cost _ le_rfl, sub_self, S.rk_bot]
  have hd : d ≤ e p := inf_le_left
  refine ⟨W, d, hw, hd, dd, ?_⟩
  change d ⊔ e q = e (p ⊔ q)
  refine eq_of_le_of_rk_ge (by rw [map_sup]; exact sup_le_sup_right hd _) ?_
  have h := rk_sup_add_rk_inf d (e q)
  have hd' : rk d = _ := cost _ inf_le_left
  rw [dd.eq_bot, S.rk_bot, hd', he] at h
  rw [he]
  linarith only [h, rk_sup_add_rk_inf p q]

theorem decompose (p : S.pred X) (l : Finset G) :
    ∃ Y, ∃ q : S.pred Y,
      S.mass Y = S.mass X ∧
      (∀ u : Finset G, rk (u.sup (cloud r q)) = rk (u.sup (cloud r p))) ∧
      ∃ b, (∀ g ∈ l, b g ≤ cloud r q g) ∧ l.sup b = l.sup (cloud r q) ∧ l.SupIndep b := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    exact ⟨_, p, rfl, fun _ => rfl, _, fun _ _ => le_rfl, rfl, Finset.supIndep_empty _⟩
  | @insert g l hg ih =>
    obtain ⟨Y, q, hY, hq, b, hb, hs, hi⟩ := ih
    obtain ⟨W, d, hw, hd, dd, sd⟩ := carve (cloud r q g) (l.sup b)
    let e := S.rankCyl W (X := Y)
    have he (h) : cloud r (e q) h = e (cloud r q h) := (r.act h).app_cyl W q
    have span (u : Finset G) : u.sup (cloud r (e q)) = e (u.sup (cloud r q)) := by
      rw [map_finset_sup]
      exact Finset.sup_congr rfl fun h _ => he h
    refine ⟨_, e q, by rw [S.mass_tensor, hw, mul_one, hY], fun u => ?_, ?_⟩
    · rw [span, RankHom.rk_apply, show e.scale = 1 from hw, one_mul, hq]
    let b' := Function.update (e ∘ b) g d
    have bg : b' g = d := Function.update_self ..
    have bl (h) (hl : h ∈ l) : b' h = e (b h) := Function.update_of_ne (by rintro rfl; exact hg hl) ..
    have bsl {t} (ht : t ⊆ l) : t.sup b' = e (t.sup b) := by
      rw [map_finset_sup]
      exact Finset.sup_congr rfl fun h hh => bl h (ht hh)
    refine ⟨b', fun h hh => ?_, ?_, ?_⟩
    · rw [he]
      rcases Finset.mem_insert.mp hh with rfl|hh
      · exact bg.le.trans hd
      · exact (bl _ hh).le.trans (e.monotone (hb _ hh))
    · rw [span, Finset.sup_insert, Finset.sup_insert, bg, bsl le_rfl, ← hs]
      exact sd
    · refine Finset.SupIndep.insert ?_ (by rw [bg, bsl le_rfl]; exact dd)
      intro t ht i hil hit
      rw [bl _ hil, bsl ht, disjoint_iff, ← map_inf, (hi ht hil hit).eq_bot, map_bot]

end

variable [MeasurableSpace G]

/-- Orbit of a label, moved covariantly with the right action. -/
@[expose] public def slice {X : C} (m : S.Label X G) (U : Set G) (g : G) : S.pred X :=
  r.act g (m.cell ((· * g) ⁻¹' U))

@[simp] public theorem slice_one {X : C} (m : S.Label X G) (U : Set G) :
    slice r m U 1 = m.cell U := by simp [slice]

public theorem slice_mul {X : C} (m : S.Label X G) (U : Set G) (g h : G) :
    slice r m U (g*h) = r.act h (slice r m ((· * h) ⁻¹' U) g) := by
  have hset : (· * (g*h)) ⁻¹' U = (· * g) ⁻¹' ((· * h) ⁻¹' U) := by ext; simp [mul_assoc]
  rw [slice, hset, r.act_mul_app]
  rfl

open _root_.MeasureTheory

variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]

theorem slice_finite {X : C} (p : S.pred X) (l : Finset G) (b : G → S.pred X)
    (hb : ∀ g ∈ l, b g ≤ cloud r p g) (hi ht)
    (U : Set G) (hU : MeasurableSet U) (g : G) :
    ∃ u : Finset G, (u : Set G) ⊆ U ∧ u.card ≤ l.card ∧
      slice r (Meter.ofFinite l b hi ht id) U g ≤ u.sup (cloud r p) := by
  classical
  let V := ((· * g) ⁻¹' U)
  let t := l.filter (id · ∈ V)
  let e := (r.act g).rankHom X
  refine ⟨t.image (· * g), ?_, Finset.card_image_le.trans (Finset.card_filter_le ..), ?_⟩
  · intro _ hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp ha).2
  have hV : MeasurableSet V := hU.preimage (by fun_prop)
  rw [slice, Meter.cell_ofFinite hV]
  change e (t.sup b) ≤ _
  rw [map_finset_sup, Finset.sup_image]
  refine Finset.sup_mono_fun fun a ha => (e.monotone (hb a (Finset.mem_filter.mp ha).1)).trans ?_
  exact (r.act_mul_app a g p).ge

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
public theorem prob_of_mass {X : C} (hX : S.mass X = 1) (m : S.Label X G) :
    IsProbabilityMeasure m.measure := ⟨by simp [m.measure_univ, hX]⟩

public theorem rk_slice {X : C} (m : S.Label X G) {U} (hU : MeasurableSet U) (g) :
    rk (slice r m U g) = m.measure.real ((· * g) ⁻¹' U) := by
  simp [slice, m.measureReal_apply (hU.preimage (measurable_mul_const g))]

variable [CompactSpace G] [SecondCountableTopology G]

/-- A pair bound controls the rank of two slices from `U` together with
one from `D`. Keep the first two fixed while averaging the third. -/
theorem two_le {X : C} (hX : S.mass X = 1) (p : S.pred X) (m : S.Label X G)
    (k : ℕ)
    (hs : ∀ U : Set G, MeasurableSet U → ∀ g : G,
      ∃ u : Finset G, (u : Set G) ⊆ U ∧ u.card ≤ k ∧ slice r m U g ≤ u.sup (cloud r p))
    (U D : Set G) (hU : MeasurableSet U) (hD : MeasurableSet D)
    (c : ℝ) (hc : PairBound (cloud r p) k (closure U) D c) (a b : G) :
    rk (slice r m U a ⊔ slice r m U b) ≤ c - (haarProb G).real D := by
  classical
  obtain ⟨u, hu, hu', ha⟩ := hs U hU a
  obtain ⟨v, hv, hv', hb⟩ := hs U hU b
  have := prob_of_mass hX m
  rw [le_sub_comm]
  apply haar_le_of_all m.measure hD
  intro g
  obtain ⟨w, hw, hw', hg⟩ := hs D hD g
  rw [← rk_slice r m hD, le_sub_iff_add_le']
  refine (add_le_add (rk_mono (sup_le_sup ha hb)) (rk_mono hg)).trans ?_
  rw [← Finset.sup_union]
  exact hc _ _ (by rw [Finset.coe_union]; exact (Set.union_subset hu hv).trans subset_closure)
    hw (by have := Finset.card_union_le u v; omega)

variable [T2Space G] [S.Independent] [S.HasTransverse]
  {ι : Type*} [Finite ι]

theorem approx_upper (hc : r.IsContinuous) (hi : Function.Injective r.act)
    (U : ι → Set G) (hm : ∀ i, MeasurableSet (U i))
    (hf : ∀ i, haarProb G (frontier (U i)) = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ Y, S.mass Y = 1 ∧ ∃ m : S.Label Y G, ∀ i a b,
      rk (slice r m (U i) a ⊔ slice r m (U i) b) ≤ (haarProb G).real (U i) + ε := by
  have he' : 0 < ε / 2 := half_pos he
  choose D hD hd hd' using fun i => exists_buffer (hf i) he'
  obtain ⟨X, p, l, hl, h⟩ := exists_cloud r hc hi (fun i => closure (U i)) D
    (fun _ => isClosed_closure.isCompact) hD hd he'
  obtain ⟨Z, q₀, hZ, hq₀⟩ := promote r p l hl
  obtain ⟨Y, q, hY, hq, b, hb, hs, hb'⟩ := decompose r q₀ l
  replace hY := hY.trans hZ
  have ht : l.sup b = ⊤ := eq_of_le_of_rk_ge le_top (by
    rw [S.rk_top, hY, hs, hq, hq₀, min_self, mul_inv_cancel₀ hl.ne'])
  let m := Meter.ofFinite l b hb' ht id
  refine ⟨_, hY, m, fun i a b' => ?_⟩
  have hp : PairBound (cloud r q) l.card (closure (U i)) (D i) (1 + ε / 2) := by
    have hp := (h i).map (cloud r q) (inv_nonneg.mpr hl.le) (fun u => by
      rw [hq, hq₀]
      exact mul_le_mul_of_nonneg_right (min_le_left ..) (inv_nonneg.mpr hl.le))
    rwa [mul_assoc, mul_inv_cancel₀ hl.ne', mul_one] at hp
  refine (two_le r hY q m l.card (slice_finite r q l b hb hb' ht)
    _ _ (hm i) (hD i).measurableSet _ hp a b').trans ?_
  linarith only [hd' i]

/-- Approximate regular label. The defect on each specified
Haar-continuity set is small *uniformly* over the group. -/
public theorem approx (hc : r.IsContinuous) (hi : Function.Injective r.act)
    (U : ι → Set G) (hm : ∀ i, MeasurableSet (U i))
    (hf : ∀ i, haarProb G (frontier (U i)) = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ Y, S.mass Y = 1 ∧ ∃ m : S.Label Y G, ∀ i g,
      dist (slice r m (U i) g) (m.cell (U i)) ≤ ε := by
  obtain ⟨Y, hY, m, hu⟩ := approx_upper r hc hi
    (Sum.elim U (fun i => (U i)ᶜ))
    (by rintro (i|i); exact hm i; exact (hm i).compl)
    (by rintro (i|i); exact hf i; simp [hf])
    (ε / 4) (by positivity)
  refine ⟨Y, hY, m, fun i g => ?_⟩
  have := prob_of_mass hY m
  have lower (x) : (haarProb G).real (U i) - ε / 4 ≤ rk (slice r m (U i) x) := by
    have h := hu (.inr i) x x
    rw [sup_idem, Sum.elim_inr, rk_slice _ _ (hm i).compl,
      Set.preimage_compl, probReal_compl_eq_one_sub (hm i),
      probReal_compl_eq_one_sub ((hm i).preimage (measurable_mul_const x)),
      ← rk_slice r m (hm i)] at h
    linarith only [h]
  have h := hu (.inl i) g 1
  rw [Sum.elim_inl] at h
  rw [← slice_one r m, dist_eq_rdist, rdist_eq]
  linarith only [lower g, lower 1, h,
    rk_sup_add_rk_inf (slice r m (U i) g) (slice r m (U i) 1)]

end OAI.CategoryTheory.Langlands.Witness
