module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Motion.Film
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.Script
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.LetterAlgebra

/-!
# Assembling readings across levels and costs

`warranty_of_film` reduces Motion to readings at one quotient ℓ
(see Film). Films give detection on bounded streams; we use
cost-free moves for testing on tame streams. We also go high
in Lie quotients to accommodate all coefficients. We actually
get a module over a function algebra: the scalar action via
precomposition on a dual.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Capstone.Motion

open Studio Gait Concerto Amp Pixel _root_.Filter

lemma letter_post {K : Type} [Group K] [TopologicalSpace K]
    {ℓ : LieQuotient K} {f : TimeGroup K → ℝ}
    (hf : Letter ℓ f) {c} {g : ℝ → ℝ} (lip : LipschitzWith c g) :
    Letter ℓ (g ∘ f) := by
  obtain ⟨C,h⟩ := hf
  have C0 := le_trans zero_le_one h.one_le
  let D := |g 0| + (c:ℝ)*C + C
  have le : C ≤ D := le_add_of_nonneg_left (by positivity)
  have eg (x y : ℝ) : |g x - g y| ≤ c * |x - y| := by
    simpa only [Real.dist_eq] using lip.dist_le_mul x y
  have wage (r) (hr : 0 ≤ r) :
      |g 0| + c * (C * Real.exp (C*r)) ≤ D * Real.exp (D*r) := by
    rw [← mul_assoc]
    refine le_trans (b := D * Real.exp (C*r)) ?_
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right le hr)) (C0.trans le))
    unfold D
    rw [add_mul,add_mul]
    exact le_add_of_le_of_nonneg (add_le_add
      (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))) le_rfl)
      (by positivity)
  refine ⟨D,h.one_le.trans le,lip.continuous.comp h.continuous,fun x => ?_,?_⟩
  · have h' := abs_add_le (g 0) (g (f x) - g 0)
    rw [add_sub_cancel] at h'
    refine h'.trans
      (le_trans (add_le_add le_rfl ?_) (wage _ (abs_nonneg _)))
    refine (eg _ _).trans (mul_le_mul_of_nonneg_left ?_ c.coe_nonneg)
    simpa using h.bound x
  · intro x y X e
    refine (eg _ _).trans (le_trans
      (mul_le_mul_of_nonneg_left (h.lip x y X e) c.coe_nonneg) ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (wage _ (by positivity))) (by positivity)

section Dual

variable {G : Type} (P : Subalgebra ℝ (G → ℝ)) (support : G → Prop) (Z : Type) [AddCommGroup Z]

/-- Additive functionals respecting restriction to the support,
with values in Z. Module action by precomposition with multiplication. -/
def dual : AddSubgroup (P → Z) where
  carrier := {v | (∀ f g, v (f + g) = v f + v g) ∧
    (∀ f g : P, (∀ z, support z → f.val z = g.val z) → v f = v g)}
  zero_mem' := ⟨fun _ _ => (zero_add _).symm,fun _ _ _ => rfl⟩
  add_mem' hv hw :=
    ⟨fun f g => (congrArg₂ (· + · : Z → Z → Z) (hv.1 f g) (hw.1 f g)).trans (add_add_add_comm ..),
    fun f g h => congrArg₂ (· + · : Z → Z → Z) (hv.2 f g h) (hw.2 f g h)⟩
  neg_mem' hv := ⟨fun f g => (congrArg (Neg.neg : Z → Z) (hv.1 f g)).trans (neg_add ..),
    fun f g h => congrArg (Neg.neg : Z → Z) (hv.2 f g h)⟩

variable {P support Z}

abbrev dualSMul : SMul P (dual P support Z) where
  smul f w := ⟨fun g => w.val (g * f),
    fun _ _ => (congrArg w.val (add_mul _ _ _)).trans (w.2.1 ..),
    fun _ _ h => w.2.2 _ _ (fun z hz => congrArg (· * _) (h z hz))⟩

attribute [local instance] dualSMul

abbrev dualModule : Module P (dual P support Z) :=
  Module.ofMinimalAxioms (fun _ _ _ => rfl)
    (fun f g w => Subtype.ext (funext fun h =>
      (congrArg w.val (mul_add h f g)).trans (w.2.1 ..)))
    (fun _ _ w => Subtype.ext (funext fun _ => congrArg w.val (mul_assoc ..).symm))
    (fun w => Subtype.ext (funext fun _ => congrArg w.val (mul_one _)))

end Dual

attribute [local instance] dualSMul dualModule

/-- Lift a level to a band with definitionally equal weights. -/
def bandOf {v : X.Level} (tiny : v.tiny) : Band := by
  refine ⟨v.w, ?_,?_,?_,?_⟩
  all_goals obtain ⟨b,hb⟩ := X.Level.band tiny; rw [← hb]
  · exact b.one
  · exact b.mono
  · exact b.mild
  · exact b.covers

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {J : Type} [Fintype J] [DecidableEq J]

variable (K) in
abbrev Lights (S : Finset (Place ℚ)) :=
  {ℓ : LieQuotient K // Taxed ℓ S}

variable {S : Finset (Place ℚ)}

lemma arrivals {Y : K → Matrix J J ℝ} (act : Action Y) (permit : Permit Y S) :
    (atTop : Filter (Lights K S)).NeBot ∧
      ∀ᶠ ℓ : Lights K S in atTop, Sailing (asRotor Y) ℓ.val := by
  obtain ⟨ℓ,hℓ,p⟩ := act.lift permit
  let x : Lights K S := ⟨ℓ,p⟩
  have : Nonempty (Lights K S) := ⟨x⟩
  have : IsDirectedOrder (Lights K S) :=
    ⟨fun a b => ⟨⟨_,sup_paid a.2 b.2⟩,le_sup_left (a := a.val),le_sup_right (b := b.val)⟩⟩
  exact ⟨atTop_neBot,(eventually_ge_atTop x).mono fun _ le => ⟨act.sound,hℓ.mono le⟩⟩

/-- Eligible algebra: continuous and a letter at all sufficiently high
taxed Lie quotients. -/
def spectrum (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    (S : Finset (Place ℚ)) : Subalgebra ℝ (TimeGroup K → ℝ) where
  carrier := {f | Continuous f ∧ ∀ᶠ ℓ : Lights K S in atTop, Letter ℓ.val f}
  algebraMap_mem' c := ⟨continuous_const,.of_forall fun _ => .const _ c⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,(hf.2.and hg.2).mono fun _ h => h.1.plus h.2⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1,(hf.2.and hg.2).mono fun _ h => h.1.times h.2⟩

abbrev palette (S : Finset (Place ℚ)) (glyph : GlyphAPI K) : Palette K S where
  A := spectrum K S
  cont hf := hf.1
  lipschitz hf _ _ lg := ⟨lg.continuous.comp hf.1,hf.2.mono fun _ h => letter_post h lg⟩
  reverse hf := ⟨hf.1.comp continuous_inv,hf.2.mono fun _ h => h.inv⟩
  entry act permit i j := by
    have h := arrivals act permit
    have ev := h.2.mono fun ℓ sa => glyph.letter sa.sound sa.lesser i j
    have := h.1
    obtain ⟨_,hl⟩ := ev.exists
    exact ⟨hl.continuous,ev⟩

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (R : Rates K) (S : Finset (Place ℚ)) (d : Desk K)
  {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E) (x y : ℕ) (l : Label K)

/-- Films at every eligible quotient, for one label. -/
structure Archive where
  film (ℓ : Lights K S) : Film R S d B T ℓ.val x y l

namespace Archive

variable {R S d B T x y l} (F : Archive R S d B T x y l)

/- Test index: quotient ℓ, monoid element m, and Letter g.
We use test-indexed values modulo the relation: for high ℓ, for
cost-free m, for all g. In effect the m index makes tame elements bounded;
the ℓ index accommodates all required coefficients.

The map to the target is 'read at f' for each eligible f, giving
a functional. Its value on f is such an array class, obtained from
an observation at g*f on the stream moved by m. Equality between records
(even with coefficients, as in a matrix relation)
is already detected by asking for equality at f = 1: to test with f we go
high enough that f is a Letter too, then use changes to g (`row`).
-/

/-- Additive group of arrays indexed by ℓ, m and g. -/
abbrev Slot :=
  (ℓ : Lights K S) → T.target.M → {g // Letter ℓ.val g} → (F.film ℓ).H

def null : AddSubgroup F.Slot where
  carrier := {h | ∀ᶠ ℓ in atTop, ∀ᶠ m in free T.target, h ℓ m = 0}
  zero_mem' := .of_forall fun _ => .of_forall fun _ => rfl
  add_mem' hu hv := (hu.and hv).mono fun _ h =>
    (h.1.and h.2).mono fun _ h => (congrArg₂ _ h.1 h.2).trans (zero_add _)
  neg_mem' hu := hu.mono fun _ h => h.mono fun _ h => neg_eq_zero.mpr h

abbrev Q := F.Slot ⧸ F.null

abbrev clas : F.Slot →+ F.Q := QuotientAddGroup.mk' _

lemma eq_iff (a b : F.Slot) :
    F.clas a = F.clas b ↔ ∀ᶠ ℓ in atTop, ∀ᶠ m in free T.target, a ℓ m = b ℓ m := by
  refine QuotientAddGroup.eq.trans ?_
  exact eventually_congr (.of_forall fun _ => eventually_congr (.of_forall fun _ =>
    neg_add_eq_zero))

/-- The module with coefficient action. -/
abbrev obj := dual (spectrum K S) (fun z => 0 < l.e z) F.Q

lemma local_action (f g : spectrum K S) (h : ∀ z, 0 < l.e z → f.val z = g.val z)
    (w : F.obj) : f • w = g • w :=
  Subtype.ext (funext fun _ => w.2.2 _ _ (fun z hz => congrArg (_ * ·) (h z hz)))

variable {n : ℕ}
    (pick : ∀ ℓ : Lights K S, Observation R S d B T ℓ.val n l (F.film ℓ).H)

def raw (u : Packet d B T n) (f : spectrum K S) : F.Slot :=
  fun ℓ m g => (pick ℓ).val (g.val * f.val) (m • u)

/-- Read a scalar stream via observations. -/
def record (u : Packet d B T n) : F.obj := by
  refine ⟨fun f => F.clas (F.raw pick u f),fun f h => ?_,fun f h e => ?_⟩
  · refine Eq.trans ?_ (map_add F.clas _ _)
    apply (F.eq_iff ..).mpr
    filter_upwards [f.2.2,h.2.2] with ℓ lf lh
    refine .of_forall fun m => funext fun g => ?_
    exact (congrArg (fun k => (pick ℓ).val k (m • u)) (mul_add _ f.val h.val)).trans
      ((pick ℓ).plus (g.2.times lf) (g.2.times lh) _)
  · apply (F.eq_iff ..).mpr
    filter_upwards [f.2.2,h.2.2] with ℓ lf lh
    exact .of_forall fun _ => funext fun g =>
      (pick ℓ).same (g.2.times lf) (g.2.times lh) (fun z hz => congrArg (_ * ·) (e z hz)) _

lemma works (glyph : GlyphAPI K) :
    Works R S d B T n (palette S glyph) (F.record pick) := by
  intro v tiny
  let C := note R S d B T n (bandOf tiny)
  constructor
  · intro u hu w hw
    refine Subtype.ext (funext fun f => Eq.trans ?_ (map_add F.clas _ _))
    apply (F.eq_iff ..).mpr
    refine .of_forall fun ℓ => ?_
    filter_upwards [free_bound C hu,free_bound C hw] with m ⟨_,h⟩ ⟨_,h'⟩
    exact funext fun g => (congrArg ((pick ℓ).val (g.val * f.val)) (smul_add ..)).trans
      ((pick ℓ).add h h' _)
  · intro c u
    change C.tame at u
    refine Subtype.ext (funext fun f => (F.eq_iff ..).mpr ?_)
    filter_upwards [f.2.2] with ℓ lf
    filter_upwards [free_bound C u.2] with m ⟨_,h⟩
    funext g
    change (pick ℓ).val (g.val * f.val) (T.target.of m • C.action c u).val =
      (pick ℓ).val (g.val * (f.val * fun _ => c)) (m • u.val)
    rw [← LinearMap.map_smul, ← mul_assoc]
    exact (pick ℓ).scale (b := bandOf tiny) (u := T.target.of m • u) h (g.2.times lf) c

abbrev X (ℓ : Lights K S) := (F.film ℓ).X
abbrev Y (ℓ : Lights K S) := (F.film ℓ).Y

omit [DecidableEq J] in
/-- Detection criterion for a row of coefficients. -/
lemma row (u : Packet d B T x) (v : J → Packet d B T y) (M : J → spectrum K S) :
    F.record F.X u = ∑ j, M j • F.record F.Y (v j) ↔
    ∀ᶠ ℓ in atTop, ∀ᶠ m in free T.target, ∀ g, Letter ℓ.val g →
      (F.X ℓ).val g (m • u) = ∑ j, (F.Y ℓ).val (g * (M j).val) (m • v j) := by
  rw [Subtype.ext_iff]
  change _ = F.obj.subtype _ ↔ _
  rw [map_sum,funext_iff]
  simp only [Finset.sum_apply]
  change (∀ f, F.clas (F.raw F.X u f) = ∑ j, F.clas (F.raw F.Y (v j) (f * M j))) ↔ _
  simp only [← map_sum,eq_iff,funext_iff,Finset.sum_apply,raw,Subalgebra.coe_mul,← mul_assoc]
  constructor
  · intro h
    filter_upwards [h 1] with ℓ h
    filter_upwards [h] with m h
    intro g hg
    simpa using h ⟨g,hg⟩
  · intro h f
    filter_upwards [h,f.2.2] with ℓ h lf
    filter_upwards [h] with m h
    intro g
    exact h _ (g.2.times lf)

include F in
/-- Movement by assembly: record both vertices via film readings;
a row equality is detected eventually (by `row`), so the matrix
equality means the eventual matches, in turn equivalent to the
equation by `Film.tame`. -/
lemma movement (glyph : GlyphAPI K) (ne : x ≠ y) (valid : l.Valid) :
    Movement R S d B T x y l (palette S glyph) := by
  refine ⟨F.obj, inferInstance, inferInstance, F.record F.X, F.record F.Y,
    F.local_action,F.works _ glyph,F.works _ glyph,?_⟩
  intro J _ _ Y act permit v tiny M O u hu w hw
  obtain ⟨_,arr⟩ := arrivals act permit
  have eqn := arr.mono fun ℓ sa => (F.film ℓ).tame ne valid sa
    (b := bandOf tiny) (u := u) (v := w) hu hw
  refine ((eventually_const (f := (atTop : Filter (Lights K S)))).symm.trans
    (eventually_congr eqn)).trans ?_
  refine Iff.trans ?_ (forall_congr' fun i => (F.row
    (fun k _ => u k i) (fun j k _ => w k j) (M i)).symm)
  simp only [← eventually_all]
  rfl

end Archive

variable {R}

public theorem warranty_of_film
    (glyph : GlyphAPI K)
    (film : ∀ S (d : Desk K), d.Plays D S →
      ∀ (B : Braid D dye) T x y, x ≠ y →
        ∀ l : Label K, l.Valid → ∀ ℓ, Taxed ℓ S →
          Nonempty (Film R S d B T ℓ x y l)) :
    Warranty R dye := by
  intro S
  refine ⟨palette S glyph,?_⟩
  intro d plays B T x y ne l valid
  exact Archive.movement ⟨fun ℓ =>
    (film S d plays B T x y ne l valid _ ℓ.2).some⟩ glyph ne valid
