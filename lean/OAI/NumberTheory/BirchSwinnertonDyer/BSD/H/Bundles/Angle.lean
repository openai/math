module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree.Bins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.CylTensor
public import Mathlib.CategoryTheory.Linear.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Pricing and centering
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

universe u

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Degree

variable {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
  {a b : L} {s t r ε : ℝ}

section Bounds

variable {d : Degree L}

theorem support_iff : d.Supported s t ↔ ∀ a : L, d.Rat a →
    s * (size (⊤ : L) - size a) ≤ d.val ⊤ - d.val a ∧ d.val a ≤ t * size a := by
  constructor
  · intro h a ha
    have : d.Wins s ⊤ := wins_top.mpr h.put
    constructor
    · linarith only [le_call ha s, this.2]
    · exact sub_nonpos.mp ((le_call ha t).trans h.call.le)
  · intro h
    constructor
    · apply wins_top.mp
      apply wins_of_ge d.rat_top
      apply call_le
      intro a ha
      linarith only [(h a ha).1]
    · refine le_antisymm (call_le ?_) (call_nonneg ..)
      exact fun a ha ↦ sub_nonpos.mpr (h a ha).2

theorem support_interval_iff [Fact (a ≤ b)] (ha : d.Rat a) (hb : d.Rat b) :
    (d.interval ha hb).Supported s t ↔ ∀ x : L, a ≤ x → x ≤ b → d.Rat x →
      s * (size b - size x) ≤ d.val b - d.val x ∧
      d.val x - d.val a ≤ t * (size x - size a) := by
  rw [support_iff]
  simp only [interval_rat, interval_top, size_Icc, Set.Icc.coe_top,
    sub_sub_sub_cancel_right]
  constructor
  · intro h x hax hxb hx
    let y : Set.Icc a b := ⟨x,hax,hxb⟩
    specialize h y hx
    rw [interval_val (hx := hx), sub_sub_sub_cancel_right] at h
    exact h
  · intro h x hx
    rw [interval_val (hx := hx), sub_sub_sub_cancel_right]
    exact h x x.2.1 x.2.2 hx

end Bounds

section Cost

variable {d e : Degree L}

theorem CostLe.support (h : d.CostLe e r) (hd : d.Supported s t) :
    e.Supported (s-r) (t+r) := by
  rw [support_iff]
  intro a ha
  have ha' := (h.rat _).mpr ha
  obtain ⟨h₁,h₂⟩ := support_iff.mp hd a ha'
  constructor
  · linarith only [h₁, (abs_le.mp <| h.bound le_top ha' d.rat_top).2]
  · have h₃ := (abs_le.mp <| h.bound bot_le d.rat_bot ha').1
    rw [val_bot, val_bot, size_bot] at h₃
    linarith only [h₂,h₃]

theorem CostLe.dist (h : d.CostLe e r) (ha : d.Rat a) (hb : d.Rat b) :
    |(d.val a - e.val a) - (d.val b - e.val b)| ≤ r * dist a b := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.bound inf_le_left (ha.inf hb) ha)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h.bound inf_le_right (ha.inf hb) hb)
  have := congrArg (fun z ↦ r*z) (size_inf_add_size_sup a b)
  rw [LengthLattice.dist_eq, abs_le]
  constructor <;> linarith

end Cost

section Tax

variable (d : Degree L)

/-- Subtract `s` times size. -/
def tax (s : ℝ) : Degree L :=
  d.adjust id continuous_id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) d.rat_top
    (fun a ↦ -(s * size a)) (continuous_size.const_mul s).neg
    ⟨|s| * size (⊤ : L), fun a ↦ by
      rw [← neg_mul]
      exact mul_le_mul (neg_le_abs _) (size_mono le_top) (size_nonneg _) (abs_nonneg _)⟩
    (fun a b ↦ by
      rw [← neg_add, ← mul_add, ← neg_add, ← mul_add, size_inf_add_size_sup])
    (by simp)

theorem tax_apply (s : ℝ) (a : L) : d.tax s a = d a + ↑(-(s * size a)) := rfl

@[simp] theorem tax_rat (s : ℝ) (a : L) : (d.tax s).Rat a ↔ d.Rat a := by
  rw [Rat, tax_apply, WithBot.add_ne_bot, and_iff_left WithBot.coe_ne_bot]
  rfl

variable {d} in
theorem Rat.tax (ha : d.Rat a) (s : ℝ) : (d.tax s).Rat a :=
  (d.tax_rat s a).mpr ha

theorem tax_val (s : ℝ) (ha : d.Rat a) :
    (d.tax s).val a = d.val a - s * size a := by
  rw [← WithBot.coe_eq_coe, (ha.tax s).coe, tax_apply, sub_eq_add_neg,
    WithBot.coe_add, ha.coe]

@[simp] theorem tax_zero : d.tax 0 = d := by
  ext; simp [tax_apply]

theorem tax_call (s t : ℝ) : (d.tax s).call t = d.call (s+t) := by
  apply le_antisymm <;> apply call_le <;> intro a ha
  · rw [tax_rat] at ha
    rw [tax_val _ _ ha]
    linarith only [le_call ha (s+t)]
  · have h := le_call (ha.tax s) t
    rw [tax_val _ _ ha] at h
    linarith only [h]

theorem tax_tilt (s : ℝ) (p : Tilt L) :
    (d.tax s).tilt p = (d.tilt p).tax s := by
  ext
  rw [tilt_apply, tax_apply, tax_apply, tilt_apply, add_right_comm]

end Tax

/-- Centered small slope band. Kept as inequalities to avoid dependent
projections from interval types. The interval-support lemmas convert. -/
structure Band (d : Degree L) (a b : L) (ε : ℝ) : Prop where
  le : a ≤ b
  low : d.Rat a
  high : d.Rat b
  center : d.val a = d.val b
  bound (x : L) : a ≤ x → x ≤ b → d.Rat x →
    -ε * (size b - size x) ≤ d.val b - d.val x ∧
    d.val x - d.val a ≤ ε * (size x - size a)

variable {d : Degree L}

theorem Band.support [Fact (a ≤ b)] (h : d.Band a b ε) :
    (d.interval h.low h.high).Supported (-ε) ε :=
  (support_interval_iff ..).mpr h.bound

theorem Band.via {M : Type*} [Lattice M] [BoundedOrder M] [MetricSpace M] [LengthLattice M]
    [CompleteSpace L] [CompleteSpace M] {e : Degree M} (f : L → M)
    (h : d.Band a b ε)
    (hm : Monotone f) (hs : ∀ x, size (f x) = size x * r)
    (hr : ∀ x, d.Rat x → e.Rat (f x))
    (hv : ∀ x, d.Rat x → e.val (f x) = d.val x * r)
    (hu : ∀ p t, (e.tilt (Tilt.via p f)).call t ≤ (d.tilt p).call t * r) :
    e.Band (f a) (f b) ε where
  le := hm h.le
  low := hr _ h.low
  high := hr _ h.high
  center := by rw [hv _ h.low, hv _ h.high, h.center]
  bound := by
    have : Fact (a ≤ b) := ⟨h.le⟩
    have : Fact (f a ≤ f b) := ⟨hm h.le⟩
    apply (support_interval_iff (hr _ h.low) (hr _ h.high)).mp
    apply Supported.via f (r := r) h.support
    · rw [hv _ h.low, mul_comm]
    · rw [hv _ h.high, mul_comm]
    · rw [hs, mul_comm]
    · rw [hs, mul_comm]
    · simpa only [mul_comm r] using hu

theorem Bins.Fine.band {B : d.Bins} {i : ℕ} (h : B.Fine s t ε) (hi : i < B.n) :
    (d.tax (B.mid i)).Band (B.p i) (B.p (i+1)) ε where
  le := (B.lt hi).le
  low := (B.rat _).tax _
  high := (B.rat _).tax _
  center := by
    rw [tax_val _ _ (B.rat _), tax_val _ _ (B.rat _)]
    have := B.len_mid hi
    unfold Bins.len at this
    linarith only [this]
  bound x h₁ h₂ hx := by
    have : Fact (B.p i ≤ B.p (i+1)) := ⟨(B.lt hi).le⟩
    rw [tax_rat] at hx
    rw [tax_val _ _ (B.rat _), tax_val _ _ (B.rat _), tax_val _ _ hx]
    obtain ⟨h₃,h₄⟩ := (support_interval_iff ..).mp (h.supported hi) x h₁ h₂ hx
    constructor <;> linarith only [h₃,h₄]

theorem band_full (h : ∀ x, d x ≤ 0) (e : d ⊤ = 0) (he : 0 ≤ ε) :
    d.Band ⊥ ⊤ ε := by
  have top : d.val ⊤ = 0 := by rw [← WithBot.coe_eq_coe, d.rat_top.coe, e, WithBot.coe_zero]
  refine ⟨bot_le, d.rat_bot, d.rat_top, by rw [val_bot, top], fun x h₁ h₂ hx ↦ ?_⟩
  have nonpos : d.val x ≤ 0 := hx.ge_iff.mp (h x)
  rw [val_bot, top]
  constructor
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he)
      (sub_nonneg.mpr (size_mono h₂))).trans (sub_nonneg.mpr nonpos)
  · exact (sub_nonpos.mpr nonpos).trans (mul_nonneg he (sub_nonneg.mpr (size_mono h₁)))

end Degree
end BSD.H.Bundles

end

/-!
# Adjusted expressions and extension by spectator
-/

@[expose] public noncomputable section

universe u

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

/-- Fixed input to conditioning. -/
structure Setup where
  R : Type u
  [catR : SmallCategory R]
  [addR : Preadditive R]
  [sumR : HasBinaryBiproducts R]
  [monR : MonoidalCategory R]
  [symR : SymmetricCategory R]
  [preR : MonoidalPreadditive R]
  D : Decoration R
  G : Type u
  [catG : SmallCategory G]
  [abG : Abelian G]
  [lenG : Length G]
  [monG : MonoidalCategory G]
  [symG : SymmetricCategory G]
  [exactG : TensorExact G]
  [linG : Linear ℚ G]
  [completeG : Length.Complete G]
  [multG : Length.Multiplicative G]
  F : R ⥤ G
  [addF : F.Additive]
  [braidF : F.Braided]
  scheme : Scheme D F
  ready : Ready scheme

attribute [instance] Setup.catR Setup.addR Setup.sumR Setup.monR Setup.symR Setup.preR
  Setup.catG Setup.abG Setup.lenG Setup.monG Setup.symG Setup.exactG Setup.linG
  Setup.completeG Setup.multG Setup.addF Setup.braidF

namespace Setup

variable (P : Setup) {X Y : P.R}

abbrev Mark := P.D.Mark
abbrev mul := P.D.mul (X := X) (Y := Y)
abbrev base := P.ready.base
abbrev Cut (X : P.R) := Subobject (P.F.obj X)
abbrev d := P.scheme.degree (X := X)
abbrev c := Cyl.ofBraided P.F

def m (X : P.R) := len (P.F.obj X)

theorem size_top (X : P.R) : size (⊤ : P.Cut X) = P.m X := SharedCat.size_top _

theorem nn (X : P.R) : 0 ≤ P.m X := len_nonneg _

theorem unit : P.m (𝟙_ P.R) = 1 := by
  rw [m, ← len_iso (Functor.Monoidal.εIso P.F), len_unit]

theorem rect (a : P.Cut X) (b : P.Cut Y) :
    size (P.c.rect a b) = size a * size b :=
  Cyl.size_ofBraided_rect ..

theorem left (Y : P.R) (a : P.Cut X) :
    size (P.c.left Y a) = size a * P.m Y := by
  rw [← Cyl.rect_top, P.rect, P.size_top]

theorem right (X : P.R) (b : P.Cut Y) :
    size (P.c.right X b) = P.m X * size b := by
  rw [← Cyl.top_rect, P.rect, P.size_top]

theorem base_top (X : P.R) : (P.d (P.base X)).val ⊤ = 0 := by
  rw [← WithBot.coe_eq_coe, (P.d (P.base X)).rat_top.coe, P.ready.base_top, WithBot.coe_zero]

end Setup

/-- An expression with degree adjusted by a tilt and a tax. -/
structure Angle (P : Setup) (X : P.R) where
  mark : P.Mark X
  tilt : Tilt (P.Cut X)
  rate : ℝ

namespace Angle

variable {P : Setup} {X Y Z : P.R} (g : Angle P X)

def d : Degree (P.Cut X) := ((P.d g.mark).tilt g.tilt).tax g.rate

theorem rat (a : P.Cut X) : g.d.Rat a ↔ (P.d g.mark).Rat a := by
  rw [d, Degree.tax_rat, Degree.tilt_rat]

def cost (a : P.Cut X) := g.tilt.score a - g.rate * size a

theorem apply (a : P.Cut X) : g.d a = P.d g.mark a + ↑(g.cost a) := by
  rw [d, Degree.tax_apply, Degree.tilt_apply, cost, sub_eq_add_neg, WithBot.coe_add, add_assoc]

theorem val {a} (ha : g.d.Rat a) : g.d.val a = (P.d g.mark).val a + g.cost a := by
  rw [← WithBot.coe_eq_coe, ha.coe, apply, WithBot.coe_add, ((g.rat a).mp ha).coe]

/-- Add another tilt and another tax. -/
def bump (p : Tilt (P.Cut X)) (r : ℝ) : Angle P X :=
  ⟨g.mark, g.tilt ++ p, g.rate + r⟩

theorem bump_d (p : Tilt (P.Cut X)) (r : ℝ) :
    (g.bump p r).d = (g.d.tilt p).tax r := by
  unfold d
  rw [Degree.tax_tilt, Degree.tilt_tilt]
  ext
  simp only [Degree.tax_apply, bump, add_mul, neg_add, WithBot.coe_add, add_assoc]

/-- Product with another expression. -/
def times (y : P.Mark Y) : Angle P (X ⊗ Y) :=
  ⟨P.mul g.mark y, g.tilt.via (P.c.left Y), g.rate⟩

theorem bump_times (y : P.Mark Y) (p : Tilt (P.Cut X)) (r : ℝ) :
    (g.bump p r).times y = (g.times y).bump (p.via (P.c.left Y)) r := by
  simp only [bump, times, Tilt.via_append]

private theorem via_iso (f : X ⟶ Y) [IsIso f] (p : Tilt (P.Cut X)) (a : P.Cut X) :
    (p.via (Subobject.push (P.F.map f))).score (a.push (P.F.map f)) = p.score a := by
  induction p <;> simp_all [← Subobject.push_inf, size_push_of_mono]

theorem invariant {g : Angle P X} {h : Angle P Y} {i : X ≅ Y}
    (hi : P.D.Structural g.mark h.mark i)
    (ht : g.tilt.via (Subobject.push (P.F.map i.hom)) = h.tilt) (hr : g.rate = h.rate)
    (a : P.Cut X) :
    h.d (a.push (P.F.map i.hom)) = g.d a := by
  rw [apply, apply, P.scheme.invariant hi, cost, cost, ← ht, via_iso, hr, size_push_of_mono]

theorem times_assoc (y : P.Mark Y) (z : P.Mark Z) (a) :
    (g.times (P.mul y z)).d (a.push (P.F.map (α_ X Y Z).hom)) =
      ((g.times y).times z).d a := by
  refine invariant (g := (g.times y).times z) (h := g.times (P.mul y z))
    (P.D.alpha g.mark y z) ?_ rfl a
  simp only [times, Tilt.via_via, Function.comp_def, Cyl.left_assoc]

theorem times_invariant {y : P.Mark Y} {z : P.Mark Z} {i : Y ≅ Z}
    (hi : P.D.Structural y z i) (a) :
    (g.times z).d (a.push (P.F.map (X ◁ i.hom))) = (g.times y).d a := by
  refine invariant (g := g.times y) (h := g.times z) (P.ready.mul_left g.mark hi) ?_ rfl a
  simp only [times, Tilt.via_via, Function.comp_def, whiskerLeftIso_hom,
    Cyl.left_iso_whiskerLeft]

/-! ## Rectangle equality -/

private theorem rect_inf_left (a c : P.Cut X) (b : P.Cut Y) :
    P.c.rect a b ⊓ P.c.left Y c = P.c.rect (a ⊓ c) b := by
  rw [Cyl.rect, Cyl.rect, Cyl.left_inf]
  ac_rfl

private theorem via_rect (p : Tilt (P.Cut X)) (a : P.Cut X) (b : P.Cut Y) :
    (p.via (P.c.left Y)).score (P.c.rect a b) = p.score a * size b := by
  induction p with
  | nil => simp
  | cons i p ih =>
    rw [Tilt.via_cons, Tilt.score_cons, Tilt.score_cons, ih, rect_inf_left, P.rect]
    ring

theorem cost_rect (y : P.Mark Y) (a : P.Cut X) (b : P.Cut Y) :
    (g.times y).cost (P.c.rect a b) = g.cost a * size b := by
  simp only [cost, times, via_rect, P.rect]
  ring

theorem times_rect (y : P.Mark Y) {a b} (ha : g.d.Rat a) (hb : (P.d y).Rat b) :
    (g.times y).d (P.c.rect a b) =
      ↑(g.d.val a * size b + size a * (P.d y).val b) := by
  rw [apply, cost_rect, Cyl.rect, Cyl.ofBraided_left, Cyl.ofBraided_right]
  change P.d (P.mul g.mark y) _ + _ = _
  rw [P.ready.rect g.mark y ((g.rat _).mp ha) hb, val g ha, ← WithBot.coe_add,
    WithBot.coe_eq_coe]
  ring

theorem left (y : P.Mark Y) {a} (ha : g.d.Rat a) :
    (g.times y).d (P.c.left Y a) = ↑(g.d.val a * P.m Y + size a * (P.d y).val ⊤) := by
  rw [← Cyl.rect_top, times_rect g y ha (P.d y).rat_top, P.size_top]

theorem rat_left (y : P.Mark Y) {a} (ha : g.d.Rat a) :
    (g.times y).d.Rat (P.c.left Y a) := Degree.rat_of_le (left g y ha).ge

theorem val_left (y : P.Mark Y) {a} (ha : g.d.Rat a) :
    (g.times y).d.val (P.c.left Y a) = g.d.val a * P.m Y + size a * (P.d y).val ⊤ := by
  rw [← WithBot.coe_eq_coe, (g.rat_left y ha).coe, g.left y ha]

theorem rat_right (y : P.Mark Y) {b} (hb : (P.d y).Rat b) :
    (g.times y).d.Rat (P.c.right X b) := by
  rw [← Cyl.top_rect]
  exact Degree.rat_of_le (g.times_rect y g.d.rat_top hb).ge

theorem val_rect (y : P.Mark Y) {a b} (ha : g.d.Rat a) (hb : (P.d y).Rat b) :
    (g.times y).d.val (P.c.rect a b) =
      g.d.val a * size b + size a * (P.d y).val b := by
  have h : (g.times y).d.Rat (P.c.rect a b) := (g.rat_left y ha).inf (g.rat_right y hb)
  rw [← WithBot.coe_eq_coe, h.coe, g.times_rect y ha hb]

/-! ## Rectangle modular pair -/

private theorem size_sup (a : P.Cut X) (b : P.Cut Y) :
    size (P.c.left Y a ⊔ P.c.right X b) =
      size a * P.m Y + P.m X * size b - size a * size b := by
  rw [← P.left, ← P.right, ← P.rect, Cyl.rect, ← size_inf_add_size_sup]
  ring

private theorem pair_meet (a : P.Cut X) (b : P.Cut Y) (w : P.Cut X) :
    let A := P.c.left Y a
    let B := P.c.right X b
    let W := P.c.left Y w
    size ((A ⊓ B) ⊓ W) + size ((A ⊔ B) ⊓ W) = size (A ⊓ W) + size (B ⊓ W) := by
  dsimp only
  have h := size_inf_add_size_sup (P.c.left Y a ⊔ P.c.right X b) (P.c.left Y w)
  rw [size_sup, P.left, sup_right_comm, ← Cyl.left_sup, size_sup] at h
  rw [← Cyl.rect, rect_inf_left, P.rect, ← Cyl.left_inf, P.left,
    inf_comm (P.c.right ..), ← Cyl.rect, P.rect]
  have e : size (a ⊔ w) = size a + size w - size (a ⊓ w) := by
    rw [← size_inf_add_size_sup]; ring
  rw [e] at h
  linarith only [h]

private theorem pair_score (a : P.Cut X) (b : P.Cut Y) (p : Tilt (P.Cut X)) :
    let A := P.c.left Y a
    let B := P.c.right X b
    let f := (p.via (P.c.left Y)).score
    f (A ⊓ B) + f (A ⊔ B) = f A + f B := by
  dsimp only
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [Tilt.via_cons]
    simp only [Tilt.score_cons]
    rw [add_add_add_comm, ← mul_add, pair_meet, mul_add, ih]
    exact add_add_add_comm _ _ _ _

theorem cost_pair (y : P.Mark Y) (a : P.Cut X) (b : P.Cut Y) :
    let A := P.c.left Y a
    let B := P.c.right X b
    let f := (g.times y).cost
    f (A ⊓ B) + f (A ⊔ B) = f A + f B := by
  simp only [cost, times]
  rw [sub_add_sub_comm, pair_score, ← mul_add, size_inf_add_size_sup, mul_add,
    ← sub_add_sub_comm]

theorem pair (y : P.Mark Y) {a b} (ha : g.d.Rat a) (hb : (P.d y).Rat b) :
    let A := P.c.left Y a
    let B := P.c.right X b
    let f := (g.times y).d.val
    f (A ⊓ B) + f (A ⊔ B) = f A + f B := by
  dsimp only
  have hA := g.rat_left y ha
  have hB := g.rat_right y hb
  have e :
      let A := P.c.left Y a
      let B := P.c.right X b
      let f := P.d (g.times y).mark
      f (A ⊓ B) + f (A ⊔ B) = f A + f B := by
    dsimp only
    rw [Cyl.ofBraided_left, Cyl.ofBraided_right]
    exact P.ready.join g.mark y ((g.rat _).mp ha) hb
  rw [← WithBot.coe_eq_coe, WithBot.coe_add, WithBot.coe_add, hA.coe, hB.coe,
    (hA.inf hB).coe, (hA.sup hB).coe, apply, apply, apply, apply,
    add_add_add_comm, e, ← WithBot.coe_add, cost_pair, WithBot.coe_add]
  exact add_add_add_comm _ _ _ _

private theorem pair_sub {L : Type*} [Lattice L] [BoundedOrder L]
    [MetricSpace L] [IsModularLattice L] {d : Degree L} {A B C : L}
    (lo : A ⊓ B ≤ C) (hi : C ≤ B)
    (hA : d.Rat A) (hB : d.Rat B) (hC : d.Rat C)
    (e : d.val (A ⊓ B) + d.val (A ⊔ B) = d.val A + d.val B) :
    d.val (A ⊔ C) - d.val A = d.val C - d.val (A ⊓ B) := by
  have h₁ := Degree.val_super hA hC
  have h₂ := Degree.val_super (hA.sup hC) hB
  have : A ⊓ C = A ⊓ B :=
    le_antisymm (inf_le_inf le_rfl hi) (le_inf inf_le_left lo)
  rw [this] at h₁
  rw [sup_assoc, sup_of_le_right hi, sup_comm A C, sup_inf_assoc_of_le _ hi,
    sup_of_le_left lo, sup_comm C A] at h₂
  linarith only [e, h₁, h₂]

/-- Attach a rectangle over an interval to the cylinder of the lower
endpoint. Its degree increment is the exact product-rule increment, also
for adjusted expressions. -/
theorem tile (y : P.Mark Y) {l u b} (le : l ≤ u)
    (hl : g.d.Rat l) (hu : g.d.Rat u) (hb : (P.d y).Rat b) :
    let base := P.c.left Y l
    let f := (g.times y).d
    f.Rat (base ⊔ P.c.rect u b) ∧
    f.val (base ⊔ P.c.rect u b) - f.val base =
      (g.d.val u - g.d.val l) * size b + (size u - size l) * (P.d y).val b := by
  dsimp only
  have hA := g.rat_left y hl
  have hB := g.rat_right y hb
  have hC : (g.times y).d.Rat (P.c.rect u b) :=
    (g.rat_left y hu).inf hB
  refine ⟨hA.sup hC, ?_⟩
  rw [pair_sub (P.c.rect_mono le le_rfl) (P.c.rect_le_right ..) hA hB hC
      (g.pair y hl hb),
    ← Cyl.rect, val_rect g y hu hb, val_rect g y hl hb]
  ring

/-! ## Stabilization and bands -/

theorem stable (Y : P.R) (p : Tilt (P.Cut X)) (z : ℝ) :
    ((g.times (P.base Y)).d.tilt (p.via (P.c.left Y))).call z ≤
      (g.d.tilt p).call z * P.m Y := by
  simp only [times, d, Degree.tax_tilt, Degree.tax_call, Degree.tilt_tilt, ← Tilt.via_append]
  rw [show P.c.left (X := X) Y = leftCut P.F Y from funext fun _ ↦ Cyl.ofBraided_left ..]
  exact P.ready.stable g.mark Y _ _

theorem band (Y : P.R) {l u ε} (h : g.d.Band l u ε) :
    (g.times (P.base Y)).d.Band (P.c.left Y l) (P.c.left Y u) ε := by
  refine h.via _ (P.c.left_mono _) (P.left Y) (fun _ ↦ g.rat_left _) ?_ (g.stable Y)
  intro a ha
  rw [val_left g _ ha, P.base_top, mul_zero, add_zero]

theorem costLe (y z : P.Mark Y) {r}
    (h : (P.d (P.mul g.mark y)).CostLe (P.d (P.mul g.mark z)) r) :
    (g.times y).d.CostLe (g.times z).d r := by
  have hr (a) : (g.times y).d.Rat a ↔ (g.times z).d.Rat a := by
    rw [rat, rat]
    exact h.rat a
  refine ⟨hr, fun {a b} le ha hb ↦ ?_⟩
  rw [val _ hb, val _ ha, val _ ((hr a).mp ha), val _ ((hr b).mp hb),
    show (g.times y).cost = (g.times z).cost from rfl,
    add_sub_add_comm, add_sub_add_comm _ _ (Degree.val (P.d (g.times z).mark) a),
    add_sub_add_right_eq_sub]
  exact h.bound le ((rat _ _).mp ha) ((rat _ _).mp hb)

end Angle
end Election
end BSD.H.Bundles

end
end OAI.NumberTheory.BirchSwinnertonDyer
