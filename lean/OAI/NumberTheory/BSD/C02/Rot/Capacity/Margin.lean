module
public import OAI.NumberTheory.BSD.C02.Rot.Capacity.Lens
import OAI.NumberTheory.EllipticRank.Star.Screen.Margin
import OAI.NumberTheory.RankCircuits.Bose.Assembly
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Width estimates; the marginal loss in a tangent half-space

A second zoom, centered at an *interior* point of the half-space
from Lens.lean, gives a full flat whose widths are Gaussian. Use this
to bound the marginal loss from including a boundary point to the width
of a translated cube.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Capacity
open Filter Topology Transcendence.Tensor ExtendedRiemannHypothesis WireGeometry
open EllipticRank.Star.Screen (widen diminishing)
open scoped Classical

section

variable {S I J : Type} {W : Finset S → ℝ} (r : Rate W) [Fintype I] [Fintype J]

def im (x : I → S) := Finset.univ.image x

lemma mem_im {x : I → S} {a : S} : a ∈ im x ↔ ∃ i, x i = a := by simp [im]

lemma sub_im {x : I → S} {y : J → S} (h : ∀ i, ∃ j, y j = x i) : im x ⊆ im y := by
  intro _ ha
  obtain ⟨i,rfl⟩ := mem_im.mp ha
  exact mem_im.mpr (h i)

lemma join (x : I → S) (y : J → S) :
    im x ∪ im y = im (Sum.elim x y) := by ext; simp [mem_im, Sum.exists]

lemma margin_def (a : S) (x : I → S) :
    margin r a x = W (insert a (im x)) - W (im x) := by
  have e : im (plus a x) = insert a (im x) := by
    ext; simp [mem_im, Option.exists, plus, eq_comm]
  rw [← e]
  rfl

variable [Nonempty I]

lemma ne_im (x : I → S) : (im x).Nonempty := Finset.univ_nonempty.image _

public lemma cloud_extends {T : Type} {V : Finset T → ℝ}
    {q : Rate V} {j : S → T} (h : q.Extends j r) (x : I → S) :
    cloud q (j ∘ x) = cloud r x := by
  rw [cloud, ← Finset.image_image]
  exact h.width (ne_im x)

lemma mono {x : I → S} {y : J → S} (h : ∀ i, ∃ j, y j = x i) :
    cloud r x ≤ cloud r y :=
  widen r (ne_im x) (sub_im h)

lemma insert_le (a : S) (x : I → S) {c : Finset S} (h : im x ⊆ c) :
    W (insert a c) - W c ≤ margin r a x := by
  rw [margin_def]
  simpa using diminishing r (ne_im _) h {a}

-- Adapted from EllipticRank/Star/Screen/Tangent.lean
lemma blend (x y z : I → S) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (h : ∀ i, Between r.d (x i) (y i) (z i) t) :
    cloud r z ≤ (1-t)*cloud r x + t*cloud r y := by
  let L := Layout.shared (id : I → I) (Fin 2)
  let T := shared I (Fin 2) ℚ
  have val (f : I → S) :
      r.real (L.map f) T = cloud r f * Real.log 2 := by
    rw [show L.map f = Layout.shared f (Fin 2) by
        simp [L, Layout.shared, Layout.map_pi, Layout.map_atom]]
    simpa [cloud, FlexPrice.real, T] using congrArg (WithBot.unbotD 0) (r.val_shared f (Fin 2))
  have hi := r.real_between L T x y z ht (fun i _ => h i)
  rw [val, val, val, ← mul_assoc, ← mul_assoc, ← add_mul] at hi
  exact le_of_mul_le_mul_right hi (Real.log_pos one_lt_two)

lemma shadow (x : I → S) (y : J → S) {t} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, ∃ j k, Between r.d (y j) (y k) (x i) t) :
    cloud r x ≤ cloud r y := by
  choose a b hab using h
  refine (blend r (y ∘ a) (y ∘ b) x ht hab).trans ?_
  have le (j : I → J) : cloud r (y ∘ j) ≤ cloud r y :=
    mono r (fun i => ⟨j i,rfl⟩)
  cash [ht.1, ht.2, le a, le b]

lemma cloud_congr {x y : I → S} (h : ∀ i, r.d (x i) (y i) = 0) :
    cloud r x = cloud r y := by
  have ht : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  exact le_antisymm
    (shadow r x y ht fun i => ⟨i,i,by simp [Between, r.d_comm (y i), h i]⟩)
    (shadow r y x ht fun i => ⟨i,i,by simp [Between, r.d_comm (y i), h i]⟩)

omit [Nonempty I] in
lemma margin_move (a b : S) (x : I → S) :
    margin r a x ≤ margin r b x + r.d a b := by
  rw [margin_def, margin_def]
  let c := insert b (im x)
  have sub : {b} ⊆ c := by simp [c]
  have step : W (insert a c) - W c ≤ r.d a b := by
    have h := diminishing r (Finset.singleton_nonempty _) sub {a}
    rwa [Finset.union_singleton, Finset.union_singleton, r.width_singleton, sub_zero] at h
  have le : W (insert a (im x)) ≤ W (insert a c) :=
    widen r (Finset.insert_nonempty ..)
      (Finset.insert_subset_insert _ (Finset.subset_insert ..))
  cash unfold [c]

variable [Nonempty J]

omit [Nonempty I] in
/-- To upper bound a marginal increase we may replace the original
cloud by an interpolation in it. -/
lemma margin_sub (a : S) (x : I → S) (y : J → S)
    {t} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ j, ∃ i k, Between r.d (x i) (x k) (y j) t) :
    margin r a x ≤ margin r a y := by
  let c := im x ∪ im y
  have hu : W c ≤ W (im x) := by
    unfold c
    rw [join]
    apply shadow r _ _ ht
    rintro (i|j)
    · exact ⟨i,i,by simp [Between]⟩
    · exact h j
  rw [margin_def]
  refine le_trans ?_ (insert_le r a y (show im y ⊆ c from Finset.subset_union_right))
  exact sub_le_sub (widen r (Finset.insert_nonempty ..)
    (Finset.insert_subset_insert _ Finset.subset_union_left)) hu

omit [Nonempty I] in
/-- One-sided slope bound: on the segment from a to x i, the
marginal increase from adding b to x is controlled by the
marginal increase from adding a to a local shadow. -/
lemma margin_slope (a b : S) (x : I → S) (y : J → S)
    {t} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : I) (h : Between r.d a (x i) b t)
    {u} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ j, ∃ k l, Between r.d (plus b x k) (plus b x l) (y j) u) :
    t * margin r b x ≤ (1-t) * margin r a y := by
  have chord := blend r (plus a x) (plus (x i) x) (plus b x) ht (by
    rintro (_|_)
    · exact h
    · simp [plus, Between])
  have free : cloud r (plus (x i) x) ≤ cloud r x :=
    mono r (by rintro (_|j); exact ⟨i,rfl⟩; exact ⟨j,rfl⟩)
  have larger : cloud r (plus a x) ≤ cloud r (plus a (plus b x)) :=
    mono r (by rintro (_|j); exact ⟨none,rfl⟩; exact ⟨some (some j),rfl⟩)
  have sub := margin_sub r a _ y hu hy
  unfold margin at sub ⊢
  cash [ht.1, ht.2]


lemma cover (x : I → S) (z : I → J → S) :
    cloud r x - cloud r (Function.uncurry z) ≤ ∑ i, margin r (x i) (z i) := by
  let c := im (Function.uncurry z)
  have le (s : Finset I) :
      W (c ∪ s.image x) - W c ≤ ∑ i ∈ s, margin r (x i) (z i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert h]
      refine le_trans ?_ (add_le_add (insert_le r (x i) (z i)
        (show im (z i) ⊆ c ∪ s.image x from
          Finset.Subset.trans (show im (z i) ⊆ c from
            sub_im (fun j => ⟨(i,j),rfl⟩)) Finset.subset_union_left)) ih)
      rw [sub_add_sub_cancel]
  exact le_trans (sub_le_sub (widen r (ne_im x) Finset.subset_union_right) le_rfl)
    (le Finset.univ)

/-- Loss estimate via an array z interpolating between a shadow of
x and sites y. -/
public lemma loss (x y : I → S) (z w : I → J → S)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {u} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ i j, ∃ k l, Between r.d (x k) (x l) (w i j) u)

    (hz : ∀ i j, Between r.d (w i j) (y i) (z i j) t) :
    cloud r x - cloud r y ≤ ∑ i, margin r (x i) (z i) / t := by
  rw [← Finset.sum_div, le_div_iff₀ ht]
  have a := blend r (Function.uncurry w) (y ∘ Prod.fst) (Function.uncurry z)
    ⟨ht.le,ht'⟩ (fun p => hz p.1 p.2)
  have b := shadow r (Function.uncurry w) x hu (fun p => hw p.1 p.2)
  have c : cloud r (y ∘ (Prod.fst : I × J → I)) ≤ cloud r y :=
    mono r fun p => ⟨p.1,rfl⟩
  cash [cover r x z]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

public lemma flat_width (f : E → S)
    (h : ∀ x y, r.d (f x) (f y) = dist x y) (x : I → E) :
    cloud r (f ∘ x) = gw x := by
  rw [cloud, ← Finset.image_image, gw_eq]
  exact RankCircuits.Bose.width_formula r _ h _ (ne_im x)

end

variable {n : ℕ}

lemma full_width {I : Type} [Fintype I] [Nonempty I] {W : Finset (Label n) → ℝ}
    (q : Rate W) (v : Room n)
    (h : ∀ x y, q.d x y = dist (view v x) (view v y))
    (x : I → Label n) :
    cloud q x = gw (view v ∘ x) := by
  let U := LinearMap.range (view v)
  choose s hs using fun y : U => (show ∃ a, view v a = y from y.property)
  have d a b : q.d (s a) (s b) = dist a b := by
    rw [h, hs, hs]; rfl
  let y (i) : U := ⟨view v (x i), x i, rfl⟩
  have eq : cloud q x = cloud q (s ∘ y) :=
    cloud_congr q (fun i => by rw [h, Function.comp_apply, hs]; exact dist_self _)
  exact eq.trans ((flat_width q s d y).trans (gw_sub U y))

/-- Check a metric interpolation from three distances. -/
public lemma between_of {E S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : S → S → ℝ} {a b c : S} {t} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (x y z : E)
    (ab : d a b = dist x y) (ac : d a c = dist x z) (cb : d c b = dist z y)
    (e : z = x + t • (y - x)) :
    Between d a b c t := by
  have h : y-z = (1-t) • (y-x) := by rw [e, sub_smul, one_smul]; abel
  rw [Between, ab, ac, cb, dist_comm x y, dist_comm x z, dist_comm z y,
    dist_eq_norm, dist_eq_norm, dist_eq_norm, h, e, add_sub_cancel_left, norm_smul,
    norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact ⟨rfl,rfl⟩

/-- The first zoom target fan. -/
@[expose] public def fan (i : Bits n) (R : ℝ) (j : Bits n) : Label n :=
  (R • (corner j - corner i), 1)

namespace Half

variable {V : Finset (Label n) → ℝ} {q : Rate V} {v : Room n} (H : Half q v)

def close (p : Label n) (t : ℝ) (x : Label n) := p + t • x

include H in
lemma bet {x y z : Label n} {t} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x.2) (hy : 0 ≤ y.2) (e : z = x + t • (y-x)) :
    Between q.d x y z t := by
  have hz : 0 ≤ z.2 := by
    simp [e]
    cash [ht.1, ht.2]
  exact between_of ht _ _ _ (H.dist_eq hx hy) (H.dist_eq hx hz)
    (H.dist_eq hz hy) (by rw [e,map_add,map_smul,map_sub])

include H in
lemma close_dist (p : Label n) (hp : 0 < p.2) (x y) :
    Tendsto (fun t => q.d (close p t x) (close p t y) / t)
      sliver (𝓝 (dist (view v x) (view v y))) := by
  have ev (x) : ∀ᶠ t in sliver, 0 ≤ (close p t x).2 :=
    (tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto (f := fun t => p.2 + t * x.2) (by fun_prop) 0)).eventually
      (le_mem_nhds (by simpa))
  apply tendsto_const_nhds.congr'
  filter_upwards [ev x, ev y, self_mem_nhdsWithin] with t hx hy ht
  change 0 < t at ht
  rw [H.dist_eq hx hy, close, close, map_add, map_add, map_smul, map_smul,
    dist_add_left, dist_smul₀, Real.norm_of_nonneg ht.le, mul_div_cancel_left₀ _ ht.ne']

def pole (a : ℝ) : Label n := (0,a)

lemma view_pole (v : Room n) (a) : view v (pole a) = a • v := by
  simp [view,pole]

variable (i : Bits n) (R : ℝ)

def patch (a : ℝ) : Option (Bits n) → Label n :=
  plus 0 fun j => fan i R j - pole a

lemma patch_eq (v : Room n) (a) :
    view v ∘ patch i R a = base i v (1-a) R := by
  funext j
  cases j
  · exact map_zero _
  · simp [patch, base, plus, view, fan, pole]

include H

lemma bump_limit {a} (ha : 0 < a) :
    Tendsto (fun t =>
      margin q (close (pole a) t (pole (-1))) (close (pole a) t ∘ patch i R a) / t)
      focus (𝓝 (bump i v (1-a) R)) := by
  obtain ⟨_,r,d,z⟩ := zoom q _ _ (H.close_dist (pole a) ha)
  have e : margin r (pole (-1)) (patch i R a) = bump i v (1-a) R := by
    rw [margin, full_width r v d, full_width r v d, bump, ← patch_eq]
    rw [show view v ∘ plus (pole (-1)) (patch i R a) =
        plus (-v) (view v ∘ patch i R a) by
      funext j; cases j
      · simp [plus,view_pole]
      · rfl]
  rw [← e]
  exact z.limit ..

lemma central {a} (ha : 0 < a) (ha' : a < 1) :
    margin q (pole a) (fan i R) ≤ (1-a) * bump i v (1-a) R := by
  apply ge_of_tendsto ((H.bump_limit i R ha).const_mul (1-a))
  apply Ultrafilter.of_le
  filter_upwards [Ioc_mem_nhdsGT ha] with t ht
  obtain ⟨ht,ht'⟩ := ht
  have hu : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.le, ht'.trans ha'.le⟩
  have pos : 0 < 1-a+t := by cash
  let s := t / (1-a+t)
  have hs : s ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.le pos.le, (div_le_one pos).mpr (by cash)⟩
  have es : s * (1-a+t) = t := div_mul_cancel₀ _ pos.ne'
  have ei : fan i R i = pole 1 := by simp [fan,pole]
  have bet : Between q.d (close (pole a) t (pole (-1))) (fan i R i) (pole a) s := by
    apply H.bet hs _ zero_le_one
    · rw [ei]
      apply Prod.ext
      · simp [close,pole]
      · simp [close,pole]
        cash only [es]
    · simpa [close,pole] using sub_nonneg.mpr ht'
  have slope := margin_slope q _ _ (fan i R) (close (pole a) t ∘ patch i R a)
    hs i bet hu (by
      rintro (_|j)
      · exact ⟨none,none,by simp [close,patch,plus,Between]⟩
      · exact ⟨none,some j,H.bet hu ha.le zero_le_one rfl⟩)
  have es' : (1-s) * (1-a+t) = 1-a := by rw [sub_mul, es, one_mul, add_sub_cancel_right]
  rw [← mul_div_assoc, le_div_iff₀ ht]
  calc
    _ = (s * margin q (pole a) (fan i R)) * (1-a+t) := by
      rw [mul_comm s, mul_assoc, es]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right slope pos.le).trans_eq ?_
      rw [mul_right_comm, es']

/-- Marginal loss for the translated fan in the tangent half-space. -/
public lemma marginal {a} (ha : 0 < a) (ha' : a < 1) :
    margin q 0 (fan i R) ≤ (1-a) * major i v (1-a) R + a * ‖v‖ := by
  have e : q.d 0 (pole a) = a * ‖v‖ := by
    rw [H.dist_eq (x:=0) (y:=pole a) le_rfl ha.le, map_zero, view_pole, dist_zero_left,
      norm_smul, Real.norm_of_nonneg ha.le]
  rw [← e]
  exact (margin_move ..).trans (add_le_add ((H.central i R ha ha').trans
    (mul_le_mul_of_nonneg_left (bump_le_major ..) (sub_nonneg.mpr ha'.le))) le_rfl)

end Half

end OAI.NumberTheory.BSD.C02.Rot.Capacity
