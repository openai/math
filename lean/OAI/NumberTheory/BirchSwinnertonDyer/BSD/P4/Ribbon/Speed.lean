module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cruise
import Mathlib.NumberTheory.Bertrand

/-!
# Two-parameter geometric control

Ordinary tameness cost parameter `u` and possibly smaller
geometric rate-cost parameter `v`.
* Geometry (`Ribbon.Geo`) at v, with v polynomial in u.
* Arity (even full support cardinality) polynomial in u and
  exp-linear in v. No bound on u in terms of v.

Also track the bad places (`reef`): ∞ together with primes
where some spoke is not short. This finite set has exp-linear
height in v, and we can find a place outside the reef within
this budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {I J : Type}

/-- Control for joint propagation estimates. -/
structure Speed (C : Context) (u v : I → ℝ) (X : I → Ribbon) : Prop extends Geo v X where
  poly : Poly u v
  valid (i) : (X i).Valid C
  card : Poly u (fun i => ((X i).support C.R.ref).card)
  card_v : ExpLin v (fun i => ((X i).support C.R.ref).card)

variable {C : Context} {X Y : I → Ribbon} {u v : I → ℝ}

namespace Speed

lemma comp (h : Speed C u v X) (s : J → I) :
    Speed C (fun j => u (s j)) (fun j => v (s j)) (fun j => X (s j)) :=
  ⟨h.toGeo.comp s, h.poly.comp s, fun _ => h.valid _, h.card.comp s, h.card_v.comp s⟩

lemma mono (h : Speed C u v X) {w} (hw : Poly w u) : Speed C w v X :=
  ⟨h.toGeo, h.poly.mono hw, h.valid, h.card.mono hw, h.card_v⟩

lemma mono_v (h : Speed C u v X) {w} (hw : Poly u w) (e : Lin w v) : Speed C u w X :=
  ⟨h.toGeo.mono e, hw, h.valid, h.card, h.card_v.mono e⟩

lemma congr (h : Speed C u v X) (e : ∀ i, X i = Y i) : Speed C u v Y :=
  funext e ▸ h

lemma ite (h : Speed C u v X) (p : I → Prop) [DecidablePred p] (k : Speed C u v Y) :
    Speed C u v (fun i => if p i then X i else Y i) := by
  refine ⟨h.toGeo.ite k.toGeo p, h.poly, fun i => ?_,
    (h.card.ite p k.card).congr ?_, (h.card_v.ite p k.card_v).congr ?_⟩
  · split
    · exact h.valid _
    exact k.valid _
  all_goals intro; split <;> rfl

lemma ctrl (h : Speed C u v X) {w} (hu : Poly w u) (hv : Lin w v) :
    Ctrl C w X :=
  ⟨h.toGeo.mono hv, h.valid, h.card.mono hu⟩

lemma ctrl_boost (h : Speed C u v X) :
    ∀ᶠ w in boost u, Ctrl C w X := by
  filter_upwards [boost_lin u, h.poly.boost] using fun _ a b => h.ctrl a.poly b

lemma exists_ctrl (h : Speed C u v X) :
    ∃ w, Poly u w ∧ Ctrl C w X :=
  ((boost_poly u).and h.ctrl_boost).exists

lemma const {x : Ribbon} (hx : x.Valid C) (hu : Poly u v) :
    Speed C u v (fun _ => x) :=
  ⟨.const _ hx, hu, fun _ => hx, .const .., .const ..⟩

lemma fixed {x : Ribbon} (hx : x.Valid C) :
    Speed C (0 : I → ℝ) 0 (fun _ => x) :=
  const hx (.refl _)

lemma ell (gx : Geo (fun i => Bound.ell (u i)) X)
    (vx : ∀ i, (X i).Valid C)
    (c : Poly u (fun i => ((X i).support C.R.ref).card)) :
    Speed C u (fun i => Bound.ell (u i)) X :=
  ⟨gx, (Poly.refl u).moderate.ell, vx, c, c.expLin_ell⟩

lemma of_axes (h : Speed C u v X) (geo : Geo v Y) (valid : ∀ i, (Y i).Valid C)
    (sub : ∀ i, (Y i).axes C ⊆ (X i).axes C) :
    Speed C u v Y := by
  have z i : |(((Y i).support C.R.ref).card : ℝ)| ≤ ((X i).support C.R.ref).card := by
    rw [abs_of_nonneg (by positivity), Nat.cast_le]
    apply Finset.card_le_card
    rw [← Finset.coe_subset, (valid i).coe_support, (h.valid i).coe_support]
    exact sub i
  exact ⟨geo, h.poly, valid, h.card.of_le' z, h.card_v.of_le' z⟩

private lemma face_le (h : Speed C u v X) (i : I) :
    |((X i).star.face.card : ℝ)| ≤ ((X i).support C.R.ref).card := by
  rw [abs_of_nonneg (by positivity), Nat.cast_le]
  exact Finset.card_le_card (h.valid i).face_support

lemma face_card (h : Speed C u v X) :
    Poly u (fun i => (X i).star.face.card) :=
  h.card.of_le' h.face_le

lemma face_card_v (h : Speed C u v X) :
    ExpLin v (fun i => (X i).star.face.card) :=
  h.card_v.of_le' h.face_le

end Speed

lemma Ctrl.speed (h : Ctrl C u X) : Speed C u u X :=
  ⟨h.toGeo, .refl _, h.valid, h.card, h.card.expLin⟩

/-- Threshold pulling all spokes short. -/
lemma Geo.short_radius (g : Geo u X) :
    ∃ R, Lin u R ∧ (∀ i, 0 ≤ R i) ∧ (∀ i, (X i).Short (R i)) := by
  obtain ⟨c,hc,b⟩ := g.edges.span
  refine ⟨_, ((((Lin.const u 1).add (Lin.refl _).abs).const_mul c).add (Lin.const u 1)),
    fun _ => by positivity, fun i j hj => ?_⟩
  rw [← edge_of_mem _ hj]
  apply ((g.edges.valid (i,j)).span_lt_iff _ (by positivity)).mp
  exact ((le_abs_self _).trans (b (i,j))).trans_lt (lt_add_one _)

/-- Places where sectors respect every real-depth interval.
We record the places exempted by the geometric rule (there may
be further places, e.g. for trivial sectors). -/
def ReefFree (x : Ribbon) : Place ℚ → Prop
  | .infinite _ => False
  | .finite p => x.ShortAt p

variable {x y : Ribbon}

lemma clear_of_large {R} (hR : 0 ≤ R) (hx : x.Short R) (t : Place ℚ)
    (ht : Real.exp R < t.sizeR) : x.ReefFree t := by
  cases t with
  | infinite j =>
    rw [Place.sizeR, Place.size_infinite, Nat.cast_one] at ht
    exact ((Real.one_le_exp hR).not_gt ht).elim
  | finite p =>
    exact hx.mono ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans ht)).mpr ht.le)

/-- The finite list of places not clear. Includes ∞. -/
def reef (x : Ribbon) : Finset (Place ℚ) := by
  classical
  exact if h : {t | ¬ x.ReefFree t}.Finite then h.toFinset else ∅

lemma mem_reef_of_short {R} (hR : 0 ≤ R) (hx : x.Short R) {t} :
    t ∈ x.reef ↔ ¬ x.ReefFree t := by
  have f : {t | ¬ x.ReefFree t}.Finite :=
    (Place.small (Real.exp R)).finite_toSet.subset
      (fun t ht => Place.mem_small.mpr (le_of_not_gt (fun e => ht (clear_of_large hR hx t e))))
  simp [reef, f]

lemma Valid.mem_reef (hx : x.Valid C) {t} :
    t ∈ x.reef ↔ ¬ x.ReefFree t := by
  obtain ⟨R,hr,h⟩ := ((Filter.eventually_ge_atTop 0).and
    (eventually_short hx.arithmetic)).exists
  exact mem_reef_of_short hr h

lemma Valid.infinite_mem_reef (hx : x.Valid C) :
    .infinite () ∈ x.reef :=
  hx.mem_reef.mpr not_false

lemma Valid.off_reef (hx : x.Valid C) {p} :
    .finite p ∉ x.reef ↔ x.ShortAt p := by
  rw [hx.mem_reef, not_not]
  rfl

lemma Shrink.reef (h : x.Shrink y) (hx : x.Valid C) (hy : y.Valid C) :
    y.reef ⊆ x.reef := by
  rintro (p|_) e
  · exact hx.mem_reef.mpr fun g => hy.mem_reef.mp e
      (Short.shrink (show x.ShortAt p from g) h)
  exact hx.infinite_mem_reef

lemma Geo.reef_height (g : Geo u X) :
    ExpLin u (fun i => Wide.placeHeight Place.sizeR (X i).reef) := by
  obtain ⟨R,r,r₀,sh⟩ := g.short_radius
  refine (r.exp.mul ((ExpLin.const u 1).add r.exp)).of_le' fun i => ?_
  rw [abs_of_nonneg (Wide.placeHeight_nonneg ..)]
  have bound (v) (hv : v ∈ (X i).reef) : v.sizeR ≤ Real.exp (R i) :=
    le_of_not_gt fun e =>
      (mem_reef_of_short (r₀ i) (sh i)).mp hv (clear_of_large (r₀ i) (sh i) v e)
  have sub : (X i).reef ⊆ Place.small (Real.exp (R i)) :=
    fun v h => Place.mem_small.mpr (bound v h)
  have card : ((X i).reef.card : ℝ) ≤ Real.exp (R i) :=
    (Nat.cast_le.mpr ((Finset.card_le_card sub).trans (Place.card_small_le _))).trans
      (Nat.floor_le (Real.exp_pos _).le)
  refine (Finset.sum_le_card_nsmul _ _ (1 + Real.exp (R i)) ?_).trans ?_
  · intro t ht
    rw [abs_of_nonneg (by unfold Place.sizeR; positivity)]
    gcongr
    exact bound t ht
  · rw [nsmul_eq_mul]
    gcongr

lemma Speed.small_reef (h : Speed C u v X) :
    Wide.SmallSet Place.sizeR u (fun i => (X i).reef) :=
  h.toGeo.reef_height.moderate.mono h.poly

/-- Bertrand in terms of size. -/
private lemma pick (R : ℝ) (hr : 1 ≤ R) :
    ∃ p : Nat.Primes, R < (Place.finite p).sizeR ∧ (Place.finite p).sizeR ≤ 2 * R := by
  obtain ⟨p,hp,lt,le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul _ (Nat.floor_pos.mpr hr).ne'
  refine ⟨⟨p,hp⟩, Nat.lt_of_floor_lt lt, (Nat.cast_le (α:=ℝ)).mpr le |>.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact Nat.floor_le (by linarith)

lemma Geo.exists_short_prime (g : Geo u X) :
    ∃ p : I → Nat.Primes, (∀ i, (X i).ShortAt (p i)) ∧
      ExpLin u (fun i => (Place.finite (p i)).sizeR) := by
  obtain ⟨R,r,r₀,sh⟩ := g.short_radius
  choose p lt le using fun i => pick _ (Real.one_le_exp (r₀ i))
  refine ⟨p, fun i => clear_of_large (r₀ i) (sh i) _ (lt i),
    ((ExpLin.const u 2).mul r.exp).of_le' fun i => ?_⟩
  rw [abs_of_nonneg (by unfold Place.sizeR; positivity)]
  exact le i

lemma Valid.exists_short_prime (hx : x.Valid C) : ∃ p, x.ShortAt p :=
  let ⟨_,e,_⟩ := (Geo.const (0 : Unit → ℝ) hx).exists_short_prime
  ⟨_,e ()⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
