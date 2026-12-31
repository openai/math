module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Bill
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Local

/-!
# Tame products

Through order `k ≤ 2*d + 1` every differentiated product has a low
factor (order `≤ d`); only one factor needs to pay a high derivative
premium. We implement this arithmetic also for difference estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Arithmetic -/

section
variable {T U r s : Hy ℝ} {a b : Bool}

lemma one_boost : 1 ≲ boost T := by
  refine Bound.of_abs_le (Filter.Eventually.of_forall fun _ => ?_)
  rw [abs_one, boost]
  exact (le_add_of_nonneg_right (abs_nonneg T)).trans (le_abs_self _)

lemma self_boost : T ≲ boost T := by
  refine Bound.of_abs_le (Filter.Eventually.of_forall fun _ => ?_)
  exact (le_add_of_nonneg_left zero_le_one).trans (le_abs_self _)

lemma boost_bound (h : 1 ≲ U) (h' : T ≲ U) : boost T ≲ U := h.add h'.abs

lemma boost_mono (h : T ≲ U) : boost T ≲ boost U :=
  boost_bound one_boost (h.trans self_boost)

/-- Price of a particular term at derivative order `m`. This is useful
also when applying the tame product rule directly to derivatives, e.g.
in commutator terms. -/
structure Tag (d m : ℕ) (T : Hy ℝ) (b : Bool) (x r : Hy ℝ) : Prop where
  lo : m ≤ d → x ≲{b} r
  hi : x ≲{b} r*T

variable {d m n : ℕ} {x y : Hy ℝ}

/-- Tame product rule. `T` can be small, and only one factor has to have
its strict price; we also call the high estimate on low terms in this case. -/
lemma Tag.mul (hx : Tag d m U a x r) (hy : Tag d n T b y s)
    (hlen : m+n ≤ 2*d+1) (hU : U ≲ boost T) :
    Tag d (m+n) T (a || b) (x*y) (r*s) := by
  constructor
  · exact fun h => Rel.mul (hx.lo (by omega)) (hy.lo (by omega))
  by_cases h : m ≤ d
  · simpa only [mul_assoc] using Rel.mul (hx.lo h) hy.hi
  rcases bound_total 1 T with hT|hT
  · have h₁ := hx.hi.trans (Bound.rfl.mul (hU.trans (boost_bound hT .rfl)))
    simpa only [mul_right_comm] using Rel.mul h₁ (hy.lo (by omega))
  · have h₁ : x ≲{a} r := by
      simpa only [mul_one] using hx.hi.trans (Bound.rfl.mul (hU.trans (boost_bound .rfl hT)))
    simpa only [mul_assoc] using Rel.mul h₁ hy.hi

/-- An improved *high* price on `y` survives factors with strictly
lower high cost. No improved low price is needed. -/
lemma Tag.mul_improved {S : Hy ℝ} (hx : Tag d m (boost S) false x r)
    (hy : Tag d n T false y s) (hy' : y ≺₀ s*T)
    (hlen : m+n ≤ 2*d+1) (hS : S ≺₀ T) :
    x*y ≺₀ r*s*T := by
  by_cases h : m ≤ d
  · simpa only [mul_assoc] using (Rel.bound (hx.lo h)).mul_little hy'
  by_cases hT : T ≲ 1
  · have hx' : x ≲ r := by
      simpa only [mul_one] using (Rel.bound hx.hi).trans <|
        Bound.rfl.mul (boost_bound .rfl (hS.bound.trans hT))
    simpa only [mul_assoc] using hx'.mul_little hy'
  · have : boost S ≺₀ T :=
      (StrictBound.little hT).add ((abs_same S).bound.trans_little hS)
    have hx' := (Rel.bound hx.hi).trans_little (Bound.rfl.mul_little this)
    simpa only [mul_right_comm] using hx'.mul_bound (Rel.bound (hy.lo (by omega)))

end

/-! ## Bills -/

variable {z : Zone} {ι : Type*} {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {c : Counter z ι} {T U r s ε : Hy ℝ} {a b : Bool}
variable {f f' : Jet z E} {g g' : Jet z F}

lemma Bill.tag (h : Bill c T b f r) (l : List ι) (hl : l.length ≤ c.k) :
    Tag c.d l.length T b ‖Ds c.Z l f c.x‖ r :=
  ⟨h.lo l, h.hi l hl⟩

lemma Bill.of_tag
    (h : ∀ l : List ι, l.length ≤ c.k → Tag c.d l.length T b ‖Ds c.Z l f c.x‖ r) :
    Bill c T b f r :=
  ⟨fun l hl => (h l (hl.trans c.le)).lo hl, fun l hl => (h l hl).hi⟩

lemma Bill.congr (h : Bill c T b f r) (he : Around c.x f f') : Bill c T b f' r :=
  ⟨h.lo.congr he, h.hi.congr he⟩

lemma Bill.scale (h : Bill c T b f r) (h₁ : T ≲ U) (h₂ : r ≲ s) : Bill c U b f s :=
  ⟨h.lo.trans h₂, h.hi.trans (h₂.mul h₁)⟩

lemma Bill.grow (h : Bill c T b f r) (h' : T ≲ U) : Bill c U b f r :=
  h.scale h' .rfl

lemma Bill.trans (h : Bill c T b f r) (h' : r ≲ s) : Bill c T b f s :=
  h.scale .rfl h'

lemma Bill.gain (h : Bill c T false f r) (h' : r ≺₀ s) : Bill c T true f s :=
  ⟨fun l hl => (h.lo l hl).bound.trans_little h',
    fun l hl => (h.hi l hl).bound.trans_little (h'.mul_bound .rfl)⟩

lemma Bill.bound (h : Bill c T b f r) : Bill c T false f r :=
  ⟨h.lo.bound, h.hi.bound⟩

lemma Cap.bill (h : Cap c.Z c.x c.k b f r) : Bill c 1 b f r :=
  ⟨h.mono c.le, by simpa only [mul_one] using h⟩

lemma Bill.pred (h : Bill c.succ T b f r) : Bill c T b f r :=
  ⟨h.lo.mono (Nat.le_succ _), h.hi.mono (Nat.le_succ _)⟩

lemma Bill.D (h : Bill c.succ T b f r) (i : ι) : Bill c T b (D (c.Z i) f) r :=
  ⟨h.lo.D i, h.hi.D i⟩

lemma Bill.zero : Bill c T b (0 : Jet z E) r :=
  ⟨.zero, .zero⟩

lemma Bill.add (h : Bill c T b f r) (k : Bill c T b f' r) : Bill c T b (f+f') r :=
  ⟨h.lo.add k.lo, h.hi.add k.hi⟩

lemma Bill.sub (h : Bill c T b f r) (k : Bill c T b f' r) : Bill c T b (f-f') r :=
  ⟨h.lo.sub k.lo, h.hi.sub k.hi⟩

lemma Bill.map (h : Bill c T b f r) (L : E →L[ℝ] F) : Bill c T b (map L f) r :=
  ⟨h.lo.map L, h.hi.map L⟩

lemma Bill.pair (h : Bill c T b f r) (k : Bill c T b g r) : Bill c T b (pair f g) r :=
  ⟨h.lo.pair k.lo, h.hi.pair k.hi⟩

/-- Transfer tagged prices through the higher-order product rule. -/
lemma tag_bilin {d m : ℕ} (L : E →L[ℝ] F →L[ℝ] G) {l : List ι}
    (h : ∀ p q : List ι, p.length + q.length = l.length →
      Tag d m T b (‖Ds c.Z p f c.x‖ * ‖Ds c.Z q g c.x‖) r) :
    Tag d m T b ‖Ds c.Z l (bilin L f g) c.x‖ r :=
  ⟨fun hd => Ds_bilin_bound L l (fun p q he => (h p q he).lo hd),
    Ds_bilin_bound L l (fun p q he => (h p q he).hi)⟩

lemma Bill.bilin (h : Bill c U a f r) (k : Bill c T b g s)
    (L : E →L[ℝ] F →L[ℝ] G) (hU : U ≲ boost T) :
    Bill c T (a || b) (bilin L f g) (r*s) := by
  refine .of_tag fun l hl => tag_bilin L ?_
  intro p q he
  rw [← he]
  exact (h.tag p (by omega)).mul (k.tag q (by omega))
    ((he.le.trans hl).trans c.half) hU

lemma Bill.ap {f : Jet z (F →L[ℝ] G)} (h : Bill c U a f r) (k : Bill c T b g s)
    (hU : U ≲ boost T) : Bill c T (a || b) (ap f g) (r*s) :=
  h.bilin k (.id ℝ _) hU

lemma Bill.ap_improved {f : Jet z (F →L[ℝ] G)}
    (h : Bill c (boost U) false f r) (k : Bill c T false g s)
    (k' : Cap c.Z c.x c.k true g (s*T)) (hU : U ≺₀ T) :
    Cap c.Z c.x c.k true (Jet.ap f g) (r*s*T) :=
  fun l hl => Ds_bilin_bound (.id ℝ _) l fun p q he => by
    have hp : p.length ≤ c.k := by omega
    have hq : q.length ≤ c.k := by omega
    exact (h.tag p hp).mul_improved (k.tag q hq) (k' q hq) ((he.le.trans hl).trans c.half) hU

/-! ## Difference estimates -/

lemma Quote.congr {g g' : Jet z E} (h : Quote c ε T b f f' r)
    (he : Around c.x f g) (he' : Around c.x f' g') : Quote c ε T b g g' r :=
  ⟨h.left.congr he, h.right.congr he', h.diff.congr (he.sub he')⟩

lemma Quote.scale (h : Quote c ε T b f f' r) (h₁ : T ≲ U) (h₂ : r ≲ s) :
    Quote c ε U b f f' s :=
  ⟨h.left.scale h₁ h₂, h.right.scale h₁ h₂, h.diff.scale h₁ (Bound.rfl.mul h₂)⟩

lemma Quote.grow (h : Quote c ε T b f f' r) (h' : T ≲ U) : Quote c ε U b f f' r :=
  h.scale h' .rfl

lemma Quote.trans (h : Quote c ε T b f f' r) (h' : r ≲ s) : Quote c ε T b f f' s :=
  h.scale .rfl h'

lemma Quote.gain (h : Quote c ε T false f f' r) (h' : r ≺₀ s) : Quote c ε T true f f' s :=
  ⟨h.left.gain h', h.right.gain h', (h.trans h'.bound).diff⟩

lemma Quote.bound (h : Quote c ε T b f f' r) : Quote c ε T false f f' r :=
  ⟨h.left.bound, h.right.bound, h.diff⟩

lemma Bill.quote (h : Bill c T b f r) : Quote c ε T b f f r :=
  ⟨h, h, by rw [sub_self]; exact .zero⟩

lemma Quote.pair (h : Quote c ε T b f f' r) (k : Quote c ε T b g g' r) :
    Quote c ε T b (pair f g) (pair f' g') r :=
  ⟨h.left.pair k.left, h.right.pair k.right, h.diff.pair k.diff⟩

lemma Quote.map (h : Quote c ε T b f f' r) (L : E →L[ℝ] F) :
    Quote c ε T b (map L f) (map L f') r := by
  refine ⟨h.left.map L, h.right.map L, ?_⟩
  have he : Jet.map L f - Jet.map L f' = Jet.map L (f-f') := Jet.ext fun _ => (map_sub L _ _).symm
  rw [he]
  exact h.diff.map L

lemma sub_bilin (L : E →L[ℝ] F →L[ℝ] G) (f f' : Jet z E) (g g' : Jet z F) :
    bilin L f g - bilin L f' g' =
      bilin L f (g-g') + bilin L (f-f') g' := by
  refine Jet.ext fun x => ?_
  change L (f x) (g x) - L (f' x) (g' x) =
    L (f x) (g x-g' x) + L (f x-f' x) (g' x)
  rw [map_sub, map_sub, sub_apply, sub_add_sub_cancel]

lemma sub_ap (f f' : Jet z (F →L[ℝ] G)) (g g' : Jet z F) :
    ap f g - ap f' g' = ap f (g-g') + ap (f-f') g' :=
  sub_bilin (.id ℝ _) f f' g g'

lemma Quote.bilin (h : Quote c ε U a f f' r) (k : Quote c ε T b g g' s)
    (L : E →L[ℝ] F →L[ℝ] G) (hU : U ≲ boost T) :
    Quote c ε T (a || b) (bilin L f g) (bilin L f' g') (r*s) := by
  refine ⟨h.left.bilin k.left L hU, h.right.bilin k.right L hU, ?_⟩
  rw [sub_bilin]
  apply Bill.add
  · simpa only [mul_left_comm, Bool.false_or] using h.left.bound.bilin k.diff L hU
  · simpa only [mul_assoc, Bool.false_or] using h.diff.bilin k.right.bound L hU

lemma Quote.ap {f f' : Jet z (F →L[ℝ] G)}
    (h : Quote c ε U a f f' r) (k : Quote c ε T b g g' s) (hU : U ≲ boost T) :
    Quote c ε T (a || b) (ap f g) (ap f' g') (r*s) :=
  h.bilin k (.id ℝ _) hU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
