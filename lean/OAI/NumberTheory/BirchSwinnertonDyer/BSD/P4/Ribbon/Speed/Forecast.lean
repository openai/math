module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.NestTariff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Relief

/-!
# Tariff criterion for extension

The desired action on global columns (rule) should admit total-rank
approximation at every precision; the approximant is a sections
column, paying the tariff and tame in budget + precision. Quantify
over high moderate anchors and moderate precisions; test on every
reindexing, allowing polynomial enlargement of the budget.

Here and in the construction this is phrased for Ribbon families,
to streamline the bookkeeping incl exceptional places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Atlantic Wide Rays

variable {C : Context} {I J : Type} {u v m : I → ℝ} {N : I → ℕ}
  {X : I → Ribbon} (hx : Speed C u v X)
  {a b : I → Pole (Place ℚ)}

/-- Budget for the cost of producing approximants. -/
abbrev noon (u : I → ℝ) (N : I → ℕ) (i : I) := |u i| + (N i : ℝ)

lemma poly_noon (u : I → ℝ) (N : I → ℕ) : Poly (noon u N) u :=
  (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma poly_noon_right (u : I → ℝ) (N : I → ℕ) : Poly (noon u N) (fun i => N i) :=
  (Poly.refl _).of_le' fun _ => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_add_of_nonneg_left (abs_nonneg _)

abbrev High (a : I → Pole (Place ℚ)) : Prop :=
  ∀ i, (hx.valid i).atl.wide.High (a i)

abbrev Rules := ∀ i, Rule (hx.valid i).atl (hx.valid i).atl
abbrev Arrows := ∀ i, (hx.valid i).atl ⟶ (hx.valid i).atl

/-- Tame total-error approximation on one column. -/
structure Day (N : I → ℕ) {R : I → Raw C.R.A}
    (y : ∀ i, (hx.valid i).atl.G (R i))
    {b : I → Pole (Place ℚ)} (H : ∀ i, R i ⟶ (hx.valid i).atl.wide.E (b i)) : Prop where
  high : hx.High b
  tame : C.tame.GoodMap (noon u N) H
  error : Relief u (fun i => N i) (fun i =>
    dist (G.plant (hx.valid i).atl (high i) (H i)) (y i))

/-- Criterion, at given displacement m and rate constant c. -/
structure Forecast (m : I → ℝ) (c : ℝ) (F : hx.Rules) : Prop where
  dayTest {J : Type} (r : J → I) {w} (larger : Poly w (fun j => u (r j)))
    {N : J → ℕ} (mn : Moderate w (fun j => N j))
    {a b : _} (ma : SmallPole Place.sizeR w a) (mb : SmallPole Place.sizeR w b)
    (ha : (hx.test r larger).High a)
    (pays : ∀ j, a j + tariff (.infinite ()) (X (r j)).reefTwo
      (v (r j)) c (m (r j)) (N j) ≤ b j) :
    ∃ H, (hx.test r larger).Day N (fun j => (F _).put (ha j)) (b := b) H

/-- Criterion on actual arrows. -/
def OnTime (m : I → ℝ) (f : hx.Arrows) : Prop :=
  ∃ c, hx.Forecast m c (fun i => rule (f i))

include hx in
lemma small_fee (c : ℝ) (mm : Moderate u m) (mn : Moderate u (fun i => N i)) :
    SmallPole Place.sizeR u (fun i =>
      tariff (.infinite ()) (X i).reefTwo (v i) c (m i) (N i)) :=
  small_tariff hx.small_reefTwo hx.poly c mm mn

variable {hx} {c : ℝ} {F : hx.Rules} {f g : hx.Arrows}

namespace Forecast

lemma day (h : hx.Forecast m c F)
    (mn : Moderate u (fun i => N i))
    (ma : SmallPole Place.sizeR u a) (mb : SmallPole Place.sizeR u b)
    (ha : hx.High a)
    (pays : ∀ i, a i + tariff (.infinite ()) (X i).reefTwo
      (v i) c (m i) (N i) ≤ b i) :
    ∃ H, hx.Day N (fun i => (F i).put (ha i)) (b := b) H :=
  h.dayTest id (.refl _) mn ma mb ha pays

lemma exact_fee (h : hx.Forecast m c F)
    (mm : Moderate u m) (mn : Moderate u (fun i => N i))
    (ma : SmallPole Place.sizeR u a) (ha : hx.High a) :
    ∃ H, hx.Day N (fun i => (F i).put (ha i)) (b := fun i =>
      a i + tariff (.infinite ()) (X i).reefTwo (v i) c (m i) (N i)) H :=
  h.day mn ma (ma.add (hx.small_fee c mm mn)) ha (fun _ => le_rfl)

lemma test (h : hx.Forecast m c F) (r : J → I)
    {w} (e : Poly w (fun j => u (r j))) :
    (hx.test r e).Forecast (fun j => m (r j)) c (fun j => F (r j)) := by
  constructor
  intro _ s _ l
  exact h.dayTest (r ∘ s) ((e.comp s).mono l)

lemma mono (h : hx.Forecast m c F) {d} (e : c ≤ d) :
    hx.Forecast m d F := by
  constructor
  intro _ r _ l _ mn _ _ ma mb ha pays
  exact h.dayTest r l mn ma mb ha fun _ =>
    (add_le_add le_rfl (tariff_costlier e)).trans (pays _)

lemma displace (h : hx.Forecast m c F) {m' : I → ℝ} (e : ∀ i, |m i| ≤ |m' i|) :
    hx.Forecast m' c F := by
  constructor
  intro _ r _ l _ mn _ _ ma mb ha pays
  exact h.dayTest r l mn ma mb ha fun _ =>
    (add_le_add le_rfl (tariff_mono le_rfl le_rfl (e _) le_rfl)).trans (pays _)

end Forecast
namespace OnTime

lemma test (h : hx.OnTime m f) (r : J → I)
    {w} (e : Poly w (fun j => u (r j))) :
    (hx.test r e).OnTime (fun j => m (r j)) (fun j => f (r j)) :=
  let ⟨_,h⟩ := h; ⟨_, h.test r e⟩

lemma reindex (h : hx.OnTime m f) (r : J → I) :
    (hx.comp r).OnTime (fun j => m (r j)) (fun j => f (r j)) :=
  h.test r (.refl _)

lemma congr (h : hx.OnTime m f) (e : ∀ i, f i = g i) :
    hx.OnTime m g :=
  funext e ▸ h

lemma displace (h : hx.OnTime m f) {m' : I → ℝ} (e : ∀ i, |m i| ≤ |m' i|) :
    hx.OnTime m' f :=
  let ⟨_,h⟩ := h; ⟨_, h.displace e⟩

lemma exists_nonneg (h : hx.OnTime m f) :
    ∃ c, 0 ≤ c ∧ hx.Forecast m c (fun i => rule (f i)) :=
  let ⟨_,h⟩ := h
  ⟨_, le_max_left .., h.mono (le_max_right ..)⟩

end OnTime
namespace Day

variable {R : I → Raw C.R.A} {y z : ∀ i, (hx.valid i).atl.G (R i)}
  {H K : ∀ i, R i ⟶ (hx.valid i).atl.wide.E (a i)}

lemma congr (d : hx.Day N y H) (e : ∀ i, H i = K i) :
    hx.Day N y K :=
  funext e ▸ d

lemma change (d : hx.Day N y H) (e : ∀ i, y i = z i) :
    hx.Day N z H :=
  funext e ▸ d

lemma test (d : hx.Day N y H) (r : J → I)
    {w} (e : Poly w (fun j => u (r j))) :
    (hx.test r e).Day (fun j => N (r j)) (fun j => y (r j)) (fun j => H (r j)) where
  high _ := d.high _
  tame := (d.tame.reindex r).mono (((e.mono (poly_noon ..)).abs).add (poly_noon_right ..))
  error := d.error.reindex r e

lemma close (d : hx.Day N y H)
    (e : Relief u (fun i => N i) (fun i => dist (y i) (z i))) :
    hx.Day N z H :=
  ⟨d.high,d.tame,(d.error.add e).of_le fun _ => dist_triangle ..⟩

lemma post_inc (d : hx.Day N y H)
    (ma : SmallPole Place.sizeR u a) (mb : SmallPole Place.sizeR u b)
    (le : ∀ i, a i ≤ b i) :
    hx.Day N y (fun i => H i ≫ (hx.valid i).atl.wide.inc (d.high i) (le i)) where
  high i := (d.high i).mono (le i)
  tame := d.tame.comp ((hx.wide_tame.here.inc ma mb d.high le).mono (poly_noon ..))
  error := d.error.congr fun _ => by rw [G.plant_inc]

lemma earlier (d : hx.Day N y H) {M : I → ℕ}
    (le : ∀ i, M i ≤ N i) (k : Poly (noon u M) (fun i => N i)) :
    hx.Day M y H :=
  ⟨d.high, d.tame.mono ((poly_noon ..).abs.add k),
    d.error.shift fun i => Nat.cast_le.mpr (le i)⟩

lemma sub (d : hx.Day N y H) (d' : hx.Day N z K) :
    hx.Day N (fun i => y i - z i) (fun i => H i - K i) where
  high := d.high
  tame := d.tame.sub d'.tame
  error := (d.error.add d'.error).of_le fun _ => by
    rw [map_sub]
    exact dist_sub_sub_le ..

private lemma doesNotIncrease {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {f : A → B} (k : LipschitzWith 1 f) (x y : A) : dist (f x) (f y) ≤ dist x y := by
  simpa using k.dist_le_mul x y

lemma comp (d : hx.Day N y H)
    {L : ∀ i, (hx.valid i).atl.wide.E (a i) ⟶ (hx.valid i).atl.wide.E (b i)}
    (d' : hx.Day N (fun i => (rule (f i)).put (d.high i)) L) :
    hx.Day N (fun i => G.act (f i) (y i)) (fun i => H i ≫ L i) where
  high := d'.high
  tame := d.tame.comp d'.tame
  error := (d'.error.add d.error).of_le fun i => by
    rw [← G.pre_plant]
    refine (dist_triangle ..).trans (add_le_add (doesNotIncrease (G.lip_pre (H i)) _ _) ?_)
    rw [rule_put, G.pre_act, G.pre_plant, Category.comp_id]
    exact doesNotIncrease (G.lip_act _) _ _

lemma glue (p : I → Prop)
    (d : (hx.comp (Subtype.val (p := p))).Day (fun i => N i) (fun i => y i) (fun i => H i))
    (e : (hx.comp (Subtype.val (p := fun i => ¬ p i))).Day
      (fun i => N i) (fun i => y i) (fun i => H i)) :
    hx.Day N y H where
  high i := by
    by_cases hi : p i
    · exact d.high ⟨i,hi⟩
    exact e.high ⟨i,hi⟩
  tame := .glue p d.tame e.tame
  error := .cases p d.error e.error

end Day

namespace OnTime

lemma identity (hx : Speed C u v X) : hx.OnTime m (fun _ => 𝟙 _) := by
  refine ⟨0, ⟨?_⟩⟩
  intro J r w e N mn a b ma mb ha pays
  have le (j) : a j ≤ b j := (le_add_of_nonneg_right tariff_nonneg).trans (pays j)
  refine ⟨_, fun j => (ha j).mono (le j),
    ((hx.test r e).wide_tame.here.inc ma mb ha le).mono (poly_noon ..),
    (Relief.zero ..).congr fun j => ?_⟩
  rw [rule_put, G.act_id, ← G.plant_inc _ (le j), Category.id_comp, dist_self]

lemma sub (h : hx.OnTime m f) (k : hx.OnTime m g) :
    hx.OnTime m (fun i => f i - g i) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  refine ⟨max c d, ⟨?_⟩⟩
  intro J r w e N mn a b ma mb ha pays
  obtain ⟨_,d₁⟩ := (h.mono (le_max_left c d)).dayTest r e mn ma mb ha pays
  obtain ⟨_,d₂⟩ := (k.mono (le_max_right c d)).dayTest r e mn ma mb ha pays
  refine ⟨_,(d₁.sub d₂).change fun _ => ?_⟩
  rw [rule_put, rule_put, rule_put, G.act_sub]

lemma comp (h : hx.OnTime 0 f) (k : hx.OnTime 0 g) :
    hx.OnTime 0 (fun i => f i ≫ g i) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  obtain ⟨b,_,rate⟩ := le_rate ((rate_expLin v c).add (rate_expLin v d))
  refine ⟨b, ⟨?_⟩⟩
  intro J r w e N mn a _ ma mb ha pays
  obtain ⟨_,d₁⟩ := (h.test r e).exact_fee (.const ..) mn ma ha
  obtain ⟨_,d₂⟩ := k.dayTest r e mn (ma.add ((hx.test r e).small_fee c (.const ..) mn)) mb
    d₁.high fun _ => by
      rw [add_assoc]
      exact (add_le_add le_rfl (tariff_append (rate _))).trans (pays _)
  refine ⟨_,(d₁.comp d₂).change fun _ => ?_⟩
  rw [rule_put, rule_put, G.act_comp]

lemma glue (p : I → Prop)
    (h : (hx.comp (Subtype.val (p := p))).OnTime (fun i => m i) (fun i => f i))
    (k : (hx.comp (Subtype.val (p := fun i => ¬ p i))).OnTime (fun i => m i) (fun i => f i)) :
    hx.OnTime m f := by
  classical
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  refine ⟨max c d, ⟨?_⟩⟩
  intro J r w e N mn a b ma mb ha pays
  obtain ⟨A,d₁⟩ := (h.mono (le_max_left c d)).dayTest
    (fun j : {j // p (r j)} => ⟨r j, j.property⟩) (e.comp Subtype.val)
    (mn.comp Subtype.val) (ma.comp Subtype.val) (mb.comp Subtype.val)
    (fun j => ha j) (fun j => pays j)
  obtain ⟨B,d₂⟩ := (k.mono (le_max_right c d)).dayTest
    (fun j : {j // ¬ p (r j)} => ⟨r j, j.property⟩) (e.comp Subtype.val)
    (mn.comp Subtype.val) (ma.comp Subtype.val) (mb.comp Subtype.val)
    (fun j => ha j) (fun j => pays j)
  refine ⟨fun j => if h : p (r j) then A ⟨j,h⟩ else B ⟨j,h⟩, .glue (fun j => p (r j)) ?_ ?_⟩
  · exact d₁.congr (fun j => by simp only [j.property, ↓reduceDIte])
  · exact d₂.congr (fun j => by simp only [j.property, ↓reduceDIte])

end OnTime
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
