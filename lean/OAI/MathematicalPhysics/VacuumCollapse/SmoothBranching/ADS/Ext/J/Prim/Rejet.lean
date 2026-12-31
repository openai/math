module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim.Lever
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetAMABlocks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Returning to actual fields in primitive responses

ADS jbelt. In a sandbox and at the primitive inks (`Chord`, `Concert`),
we can really read off a field expansion. Use one variable per leaf,
and optionally one more for an infinitesimal velocity. After dressing
at the coherent frequencies and restoring the infinitesimal phases,
the formal density projects to the density with **true** jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Pod Det Det.Code
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {ι : Type} [Finite ι]

/-- Sandbox and list of leaves in a primitive interaction. -/
structure Score (s : Stage) (b : Book) (ι : Type) [Finite ι] where
  prism : Prism s b
  v : b.Wave → KC
  side : ℤˣ
  atom : ι → Atom b
  lift : Lifts v
  same (i) : b.side (atom i).2 = side
  concert : Concert prism ((MI.letters ι).val.map atom)

namespace Score

variable (S : Score s b ι)

/-- Ink at leaf index. -/
def ink (I : Code ι) : Ink b.Wave :=
  I.weight (fun | some i => {S.atom i} | none => 0)

def degree (I : Code ι) : Degree Empty :=
  waves b (S.ink I) + I none • Degree.ofToken (.pace S.side)

variable {I J : Code ι}

@[simp] theorem ink_zero : S.ink 0 = 0 := by simp [ink]

@[simp] theorem ink_add (I J) : S.ink (I + J) = S.ink I + S.ink J := by simp [ink]

@[simp] theorem ink_leg (i) : S.ink (leg i) = {S.atom i} := by simp [ink, leg]

@[simp] theorem ink_mark : S.ink mark = 0 := by simp [ink, mark]

theorem ink_code (f : Finset ι) : S.ink (code f) = f.val.map S.atom := by
  classical
  induction f using Finset.induction with
  | empty => simp
  | @insert i f h ih =>
    rw [code_insert h, ink_add, ink_leg, ih]
    simp [h]

theorem ink_war : S.ink war = (MI.letters ι).val.map S.atom :=
  by rw [← code_letters, ink_code]

@[simp] theorem ink_bout : S.ink bout = S.ink war := by simp [bout]

theorem music : Concert S.prism (S.ink war) :=
  S.ink_war.symm ▸ S.concert

theorem ink_mono : Monotone S.ink := by
  intro I J h
  obtain ⟨K, rfl⟩ := exists_add_of_le h
  rw [ink_add]; exact le_self_add

theorem ink_card (h : I ≤ war) : (S.ink I).card = I.size := by
  rw [← code_leaves h, ink_code, Multiset.card_map, size_code]
  rfl

theorem ink_strict (h : J ≤ war) (l : I < J) : S.ink I < S.ink J :=
  lt_of_le_of_ne (S.ink_mono l.le) fun e =>
    (MI.size_lt_size l).ne (by rw [← S.ink_card h, ← S.ink_card (l.le.trans h), e])

theorem injective : Function.Injective S.atom := fun i j =>
  (Multiset.nodup_map_iff_inj_on (MI.letters ι).nodup).mp S.concert.clean
    i (MI.mem_letters _) j (MI.mem_letters _)

theorem mem_ink {a : Atom b} (h : a ∈ S.ink I) : a ∈ Set.range S.atom := by
  induction I using MI.induction with
  | zero => simp at h
  | step I k ih =>
    rw [ink_add, Multiset.mem_add] at h
    rcases h with t | t
    · exact ih t
    cases k with
    | none => rw [S.ink_mark] at t; simp at t
    | some i =>
      rw [S.ink_leg, Multiset.mem_singleton] at t
      exact ⟨i, t.symm⟩

theorem mem_war {a : Atom b} : a ∈ S.ink war ↔ a ∈ Set.range S.atom := by
  simp [ink_war, Set.mem_range]

theorem count_ink [DecidableEq (Atom b)] (I : Code ι) (i : ι) :
    (S.ink I).count (S.atom i) = I (some i) := by
  classical
  induction I using MI.induction with
  | zero => simp
  | step I k ih =>
    rw [ink_add, Multiset.count_add, ih, Pi.add_apply]
    cases k with
    | none => rw [S.ink_mark]; simp [MI.basis_apply]
    | some j =>
      rw [S.ink_leg]
      simp [MI.basis_apply, Multiset.count_singleton, S.injective.eq_iff]

@[simp] theorem degree_zero : S.degree 0 = 0 := by simp [degree]

@[simp] theorem degree_add (I J) : S.degree (I+J) = S.degree I + S.degree J := by
  rw [degree, degree, degree, ink_add, waves_add, Pi.add_apply, add_smul]
  exact add_add_add_comm ..

theorem degree_bare (h : I ≤ war) : S.degree I = waves b (S.ink I) := by
  simp [degree, none_eq_zero h]

@[simp] theorem degree_leg (i) : S.degree (leg i) = toll b (S.atom i) := by
  rw [S.degree_bare (leg_le_war _), ink_leg, waves_singleton]

@[simp] theorem degree_mark : S.degree mark = Degree.ofToken (.pace S.side) := by
  rw [degree, ink_mark, waves_zero, zero_add, mark, MI.basis_self, one_smul]

@[simp] theorem degree_size (I : Code ι) : (S.degree I).size = I.size := by
  induction I using MI.induction with
  | zero => simp
  | step I k ih =>
    rw [degree_add, MI.size_add, ih, MI.size_add, MI.size_basis]
    cases k with
    | none => rw [S.degree_mark, Degree.ofToken, MI.size_basis]
    | some i => rw [S.degree_leg, toll, Degree.ofToken, MI.size_basis]

@[simp] theorem degree_eq_zero : S.degree I = 0 ↔ I = 0 := by
  rw [← MI.size_eq_zero, degree_size, MI.size_eq_zero]

theorem degree_count (I) : Count b (S.degree I) (S.ink I) := by
  induction I using MI.induction with
  | zero => rw [degree_zero, ink_zero]; exact .zero
  | step I k ih =>
    rw [degree_add, ink_add]
    refine ih.add ?_
    cases k with
    | none => rw [S.degree_mark, S.ink_mark]; exact .token _ (by simp)
    | some i => rw [S.degree_leg, S.ink_leg]; exact .strike _

theorem pace (I) : S.degree I (.inl (.pace S.side)) = I none := by
  simp [degree, waves_support, Degree.ofToken]

theorem no (I) {t : Token} (hw : ∀ w, t ≠ .wave w) (hp : t ≠ .pace S.side) :
    S.degree I (.inl t) = 0 := by
  rw [degree, Pi.add_apply, waves_support b _ (fun _ => by simpa using hw _)]
  simp [Degree.ofToken, MI.basis_apply, hp]

theorem ext_degree (d : S.degree I = S.degree J) (m : S.ink I = S.ink J) :
    I = J := by
  classical
  apply funext
  rintro (_|i)
  · rw [← S.pace I, ← S.pace J, d]
  · rw [← S.count_ink I, ← S.count_ink J, m]

theorem face {d} {m} (hd : d ≤ S.degree I) (hm : m ≤ S.ink I) (c : Count b d m) :
    ∃ J, S.degree J = d ∧ S.ink J = m := by
  classical
  let J : Code ι
    | none => d (.inl (.pace S.side))
    | some i => m.count (S.atom i)
  have e : S.ink J = m := by
    ext a
    by_cases h : a ∈ Set.range S.atom
    · obtain ⟨i, rfl⟩ := h
      exact S.count_ink J i
    rw [Multiset.count_eq_zero.mpr (mt S.mem_ink h), Multiset.count_eq_zero.mpr
      (fun t => h (S.mem_ink (Multiset.mem_of_le hm t)))]
  refine ⟨J, funext ?_, e⟩
  rintro (t|k)
  · by_cases hw : ∃ w, t = .wave w
    · obtain ⟨w, rfl⟩ := hw
      exact (S.degree_count J w).trans (e ▸ (c w).symm)

    push Not at hw
    by_cases hp : t = .pace S.side
    · subst t; exact S.pace J
    rw [S.no J hw hp]
    exact le_antisymm (Nat.zero_le _) ((hd _).trans_eq (S.no I hw hp))
  · exact k.elim

theorem split (I : Code ι)
    (f : Deg → Deg → Ink b.Wave → Ink b.Wave → KC)
    (h : ∀ {d d' m m'}, d + d' = S.degree I → m + m' = S.ink I →
      f d d' m m' ≠ 0 → Count b d m ∧ Count b d' m') :
    ∑ k ∈ (S.degree I).split, ∑ p ∈ tears (S.ink I), f k.1 k.2 p.1 p.2 =
    ∑ k ∈ I.split, f (S.degree k.1) (S.degree k.2) (S.ink k.1) (S.ink k.2) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_of_injOn (fun k => ((S.degree k.1, S.degree k.2), (S.ink k.1, S.ink k.2)))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k _ l _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (S.ext_degree e.1.1 e.2.1) (S.ext_degree e.1.2 e.2.2)
  · intro k hk
    simp [← ink_add, ← degree_add, MI.mem_split.mp hk]
  · rintro ⟨⟨d, d'⟩, ⟨m, m'⟩⟩ hk nh
    simp only [Finset.mem_product, MI.mem_split, mem_tears] at hk
    by_contra ne
    obtain ⟨c, c'⟩ := h hk.1 hk.2 ne
    obtain ⟨J, rfl, rfl⟩ := S.face (le_self_add.trans_eq hk.1) (le_self_add.trans_eq hk.2) c
    obtain ⟨K, rfl, rfl⟩ := S.face (le_add_self.trans_eq hk.1) (le_add_self.trans_eq hk.2) c'
    rw [← degree_add, ← ink_add] at hk
    exact nh ⟨(J,K), MI.mem_split.mpr (S.ext_degree hk.1 hk.2), rfl⟩

include S in
theorem size : 2 ≤ (war : Code ι).size := by
  rw [← S.ink_card le_rfl]
  exact S.music.size

/-- Indices of interest; always includes `war`. -/
def range (_S : Score s b ι) : Set (Code ι) :=
  {I | I ≤ bout ∧ I.size ≤ s.shelves}

theorem down : MI.Down S.range :=
  ⟨⟨zero_le, by simp⟩, fun h l => ⟨l.trans h.1, (MI.size_mono l).trans h.2⟩⟩

theorem unmarked (h : I ≤ war) : I ∈ S.range :=
  ⟨h.trans war_le_bout,
    (MI.size_mono h).trans ((S.ink_card le_rfl) ▸ S.music.cap)⟩

theorem part (h : I ∈ S.range) : S.ink I ≤ S.ink war :=
  (S.ink_mono h.1).trans_eq S.ink_bout

theorem cap (h : I ∈ S.range) : (S.degree I).size ≤ s.shelves :=
  (S.degree_size _).trans_le h.2

end Score

/-! ## Pure-DC support -/

/-- Encoded coefficient supported on exact wave counts and zero offset. -/
structure Drop (s : Stage) (b : Book) (d : Deg) (x : Coil) : Prop extends Spun s b d.size x where
  off (m i) : ¬ (Count b d m ∧ i = 0) → monitor s b x m i = 0

namespace Drop
variable {x y : Coil} {d e : Deg}

theorem zero : Drop s b d 0 :=
  ⟨.zero, by simp⟩

theorem add (h : Drop s b d x) (g : Drop s b d y) : Drop s b d (x+y) := by
  refine ⟨h.toSpun.add g.toSpun, fun m i u => ?_⟩
  simp [monitor_add, h.off m i u, g.off m i u]

theorem neg (h : Drop s b d x) : Drop s b d (-x) := by
  refine ⟨h.toSpun.neg, fun m i u => ?_⟩
  simp [monitor_neg, h.off m i u]

theorem sum {α : Type} {f : α → Coil} {u : Finset α}
    (hf : ∀ i ∈ u, Drop s b d (f i)) : Drop s b d (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem count (h : Drop s b d x) {m i}
    (u : monitor s b x m i ≠ 0) : Count b d m ∧ i = 0 := of_not_not (mt (h.off m i) u)

variable [RecipeTheory] [GenericTheory] (hs : s.Valid)
variable (h : Drop s b d x) (g : Drop s b e y) (l : d.size + e.size ≤ s.shelves)
include hs h g l

theorem product (m i) : monitor s b (x*y) m i =
    ∑ p ∈ tears m, monitor s b x p.1 0 * monitor s b y p.2 i := by
  rw [h.monitor_mul hs g.toSpun l, cask, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun p _ => fuse_ac (fun j ne => h.off p.1 j (ne ∘ And.right)) ..)

theorem mul : Drop s b (d+e) (x*y) := by
  refine ⟨by rw [MI.size_add]; exact h.toSpun.mul hs g.toSpun l, fun m i n => ?_⟩
  rw [product hs h g l]
  apply Finset.sum_eq_zero
  intro p hp
  by_contra ne
  obtain ⟨a, _⟩ := h.count (left_ne_zero_of_mul ne)
  obtain ⟨c, rfl⟩ := g.count (right_ne_zero_of_mul ne)
  exact n ⟨mem_tears.mp hp ▸ a.add c, rfl⟩

end Drop

def Spilled (s : Stage) (b : Book) (x : Wire Empty) :=
  ∀ d, d.size ≤ s.shelves → Drop s b d (x d)

variable [RecipeTheory] [GenericTheory]

theorem Spilled.mul {x y} (hs : s.Valid) (h : Spilled s b x) (g : Spilled s b y) :
    Spilled s b (x*y) := by
  intro d hd
  rw [Series.mul_apply]
  refine Drop.sum fun k hk => ?_
  rw [← MI.mem_split.mp hk, MI.size_add] at hd
  rw [← MI.mem_split.mp hk]
  exact Drop.mul hs (h _ (by omega)) (g _ (by omega)) hd

omit [RecipeTheory] [GenericTheory] in
private theorem monitor_sum {α : Type} (f : α → Coil) (u : Finset α) :
    monitor s b (∑ i ∈ u, f i) = ∑ i ∈ u, monitor s b (f i) := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | @insert i u h ih => rw [Finset.sum_insert h, Finset.sum_insert h, monitor_add, ih]

namespace Score
variable (S : Score s b ι) {I : Code ι}

theorem sample_mul {x y} (hx : Spilled s b x) (hy : Spilled s b y)
    (h : I ∈ S.range) (X : K4) :
    unspool s b (x*y) (S.degree I) (S.ink I) 0 X =
      ∑ k ∈ I.split, unspool s b x (S.degree k.1) (S.ink k.1) 0 X *
        unspool s b y (S.degree k.2) (S.ink k.2) 0 X := by
  simp only [unspool, Series.mul_apply, monitor_sum, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl ?_) (S.split I
    (fun d e m n => monitor s b (x d) m 0 X * monitor s b (y e) n 0 X) ?_)
  · intro k hk
    have := S.cap h
    rw [← MI.mem_split.mp hk, MI.size_add] at this
    rw [Drop.product S.music.valid.stage (hx _ (by omega)) (hy _ (by omega)) this, Finset.sum_apply]
    rfl
  · intro d e m n ed _ nz
    have := S.cap h
    rw [← ed, MI.size_add] at this
    exact ⟨((hx d (by omega)).count (mt (congrFun · X) (left_ne_zero_of_mul nz))).1,
      ((hy e (by omega)).count (mt (congrFun · X) (right_ne_zero_of_mul nz))).1⟩

section
omit [RecipeTheory] [GenericTheory]

/-! ## Projection -/

abbrev drive := Drive.mk S.prism (sandbox b S.v)

def phase (I : Code ι) (X : K4) := KC.phase (S.prism.roll (S.ink I) * s.frame.t X)

def speed (I : Code ι) := S.drive.velocity S.side (S.ink I) 0

def shear (I : Code ι) (X : K4) : KC := KC.I * s.frame.t X * S.speed I

section

variable {A : Type} [AddCommGroup A] [Module KC A] (f : Shelf Empty b (K4 → A))

def clean (I : Code ι) (X : K4) : A := S.phase I X • f (S.degree I) (S.ink I) 0 X

/-- Read out the dressed coefficient; also reinsert infinitesimal phase at marked indices. -/
def read (I : Code ι) (X : K4) : A :=
  S.clean f I X +
    (if 0 < I none then S.shear (I-mark) X • S.clean f (I-mark) X else 0)

theorem read_bare (h : I ≤ war) : S.read f I = S.clean f I := by
  funext X; simp [read, none_eq_zero h]

theorem read_mark (I) (X) :
    S.read f (I+mark) X = S.clean f (I+mark) X + S.shear I X • S.clean f I X := by
  rw [read, add_tsub_cancel_right, ite_eq_left (by simp [mark])]

end

theorem phase_add (I J) (X) :
    S.phase (I+J) X = S.phase I X * S.phase J X := by
  rw [phase, ink_add, S.prism.roll_add, add_mul, KC.phase_add]
  rfl

theorem phase_mark (I) : S.phase (I+mark) = S.phase I := by
  funext X; simp [phase]

@[simp] theorem phase_zero (X) : S.phase 0 X = 1 := by
  simp [phase, Prism.roll]

theorem speed_add (I J) : S.speed (I+J) = S.speed I + S.speed J := by
  simp [speed, Drive.velocity]

@[simp] theorem speed_zero : S.speed 0 = 0 := by simp [speed, Drive.velocity]

theorem shear_add (I J) (X) : S.shear (I+J) X = S.shear I X + S.shear J X := by
  simp [shear, speed_add, mul_add]

@[simp] theorem shear_zero (X) : S.shear 0 X = 0 := by simp [shear]

abbrev Keys (ι : Type) := Series (Option ι) KC

variable (X : K4)

def reveal (f : Wick Empty b) : Keys ι := ⟨fun I => S.read f I X⟩

def project (x : Wire Empty) : Keys ι := S.reveal X (unspool s b x)

private def raw (x : Wire Empty) : Keys ι := ⟨fun I => S.clean (unspool s b x) I X⟩

private def E (u : Keys ι) : Keys ι := ⟨fun I => S.shear I X * u I⟩

private theorem proj (x : Wire Empty) :
    S.project X x = S.raw X x + Series.X none * S.E X (S.raw X x) := by
  apply Series.ext
  intro I
  rw [Series.add_apply, Series.X_mul_apply]
  rfl

private theorem euler (u v) :
    S.E X (u*v) = S.E X u * v + u * S.E X v := by
  apply Series.ext
  intro I
  simp only [E, Series.mul_apply, Finset.mul_sum, Series.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [← MI.mem_split.mp hk, shear_add]
  ring

private theorem nil (u : Keys ι) (h : I ∈ S.range) :
    (Series.X none * (Series.X none * u)).coeff I = 0 := by
  rw [Series.X_mul_apply, Series.X_mul_apply]
  have l := h.1 none
  rw [bout_apply] at l
  simp [not_lt_of_ge l]

end
variable (X : K4)

private theorem raw_mul {x y} (hx : Spilled s b x) (hy : Spilled s b y) :
    Series.Agree S.range (S.raw X (x*y)) (S.raw X x * S.raw X y) := by
  intro I h
  simp only [raw, clean, S.sample_mul hx hy h, smul_eq_mul, Finset.mul_sum, Series.mul_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← MI.mem_split.mp hk, phase_add]
  exact mul_mul_mul_comm ..

theorem project_mul {x y} (hx : Spilled s b x) (hy : Spilled s b y) :
    Series.Agree S.range (S.project X (x*y)) (S.project X x * S.project X y) := by
  have z := S.raw_mul X hx hy
  have ze : Series.Agree S.range (S.E X (S.raw X (x*y))) (S.E X (S.raw X x * S.raw X y)) :=
    fun _ h => congrArg (_ * ·) (z h)
  rw [euler] at ze
  rw [proj, proj, proj]
  refine (z.add (Series.Agree.mul S.down (.refl _) ze)).trans ?_
  generalize S.raw X x = u, S.raw X y = v
  generalize S.E X u = p, S.E X v = q
  rw [show (u + Series.X none * p) * (v + Series.X none * q) =
    (u*v + Series.X none * (p*v + u*q)) + Series.X none * (Series.X none * (p*q)) by ring]
  intro I h
  rw [Series.add_apply _ (Series.X _ * (Series.X _ * _)), S.nil _ h, add_zero]

section
omit [RecipeTheory] [GenericTheory]

theorem project_add (x y) :
    S.project X (x+y) = S.project X x + S.project X y := by
  apply Series.ext
  intro I
  simp only [project, reveal, read, clean, unspool, Series.add_apply, monitor_add,
    Pi.add_apply, smul_add]
  split
  · exact add_add_add_comm ..
  · simp

theorem project_neg (x) : S.project X (-x) = -S.project X x := by
  apply Series.ext
  intro I
  simp only [project, reveal, read, clean, unspool, Series.neg_apply, monitor_neg,
    Pi.neg_apply, smul_neg, neg_add]
  split
  · rfl
  · simp

theorem reveal_congr {f g : Wick Empty b} (e : ∀ d : Deg, d.size ≤ s.shelves → f d = g d) :
    Series.Agree S.range (S.reveal X f) (S.reveal X g) := by
  intro I h
  simp only [reveal, read, clean, e _ (S.cap h)]
  rw [e (S.degree (I-mark))]
  · rw [degree_size]
    exact (MI.size_mono tsub_le_self).trans h.2

theorem reveal_unit (f : K4 → KC) :
    S.reveal X (Pod.unit b f) = Series.C (f X) := by
  classical
  apply Series.ext
  intro I
  change S.read (Pod.unit b f) I X = _
  have aux : S.shear (I-mark) X • S.clean (Pod.unit b f) (I-mark) X = 0 := by
    by_cases h : I-mark = 0
    · simp [h]
    · simp [clean, Pod.unit, Resting, h]
  rw [read, aux, ite_self, add_zero, clean, Series.C_apply]
  by_cases h : I = 0 <;> simp [Pod.unit, Resting, h]
end

/-! ## Trench -/

def Echo (x : Wire Empty) (u : Keys ι) :=
  Spilled s b x ∧ Series.Agree S.range (S.project X x) u

omit [GenericTheory] in
theorem echo_C (z : KC) : S.Echo X (Series.C (fun _ _ => z)) (Series.C z) := by
  let f := fun _ : K4 => z
  have lf : Lifts f := .const _
  change S.Echo X (Series.C (fun _ => f)) (Series.C (f X))
  have hs := S.music.valid.stage
  constructor
  · intro d _
    by_cases h : d = 0
    · subst d
      rw [Series.C_zero]
      refine ⟨Spun.static hs lf, fun m i n => ?_⟩
      rw [monitor_static hs lf]
      by_cases hm : m = 0
      · subst m
        exact (ground_zero ..) ▸ dc_ne _ (fun e => n ⟨.zero, e⟩)
      · rw [ground_ne b _ hm]; rfl
    rw [Series.C_ne _ h]
    exact .zero
  · rw [← S.reveal_unit]
    refine S.reveal_congr X (fun d _ => ?_)
    unfold unspool
    by_cases h : d = 0
    · subst d
      rw [Series.C_zero, monitor_static hs lf]
      funext m i
      by_cases t : m = 0 <;> simp [t, ground, dc, Pod.unit, Resting]
    rw [Series.C_ne _ h, monitor_zero]
    funext m i
    simp [Pod.unit, Resting, h]

def tunnel : EE.Rel (Wire Empty) (Keys ι) where
  r _ := S.Echo X
  one := S.echo_C X 1
  half := S.echo_C X EE.half
  zero := by
    constructor
    · exact fun _ _ => Drop.zero
    · have : S.project X 0 = 0 := by simpa using S.project_add X 0 0
      rw [this]
      exact .refl _
  mono h _ := h
  add h g := ⟨fun d hd => (h.1 d hd).add (g.1 d hd), S.project_add X _ _ ▸ (h.2.add g.2)⟩
  neg h := ⟨fun d hd => (h.1 d hd).neg, S.project_neg X _ ▸ h.2.neg⟩
  mul h g := ⟨h.1.mul S.music.valid.stage g.1, (S.project_mul X h.1 g.1).trans
    (Series.Agree.mul S.down h.2 g.2)⟩

theorem trench : Trench (S.tunnel X) := by
  intro p x u h
  obtain ⟨y, v, ⟨sp, proj⟩, hy, hv⟩ := h s.shelves
  constructor
  · exact fun d hd => hy hd ▸ sp d hd
  · intro I h
    have a : Series.Agree S.range (S.project X x) (S.project X y) :=
      S.reveal_congr X fun d hd => by unfold unspool; rw [hy hd]
    exact ((a.trans proj) h).trans (hv h.2)

/-- Through the tunnel, encoding a pure DC field is simply projecting it. -/
theorem sends {f : Wick Empty b} (ready : ReadyToShip s f)
    (dc : ∀ d : Deg, d.size ≤ s.shelves → ∀ m i, f d m i ≠ 0 → Count b d m ∧ i = 0)
    {u : Keys ι} (eqn : Series.Agree S.range (S.reveal X f) u) :
    (S.tunnel X).r 0 (send s f) u := by
  have hs := S.music.valid.stage
  constructor
  · intro d hd
    refine ⟨ready.shipped hs d hd, fun m i n => ?_⟩
    change unspool _ _ _ d m i = _
    rw [ready.read hs hd]
    exact of_not_not (mt (dc d hd m i) n)
  · exact (S.reveal_congr X fun d hd => ready.read hs hd).trans eqn

/-! ## True jets -/

section
omit [RecipeTheory] [GenericTheory]

theorem dtime (j : Fin 4) : s.frame.t (Pi.single j 1) = dt s j := by
  fin_cases j <;> simp [Frame.t, dt, Stage.frame]

theorem dt_has (j : Fin 4) (X : K4) :
    HasDifZ s.frame.t X (Pi.single j 1) (dt s j) := by
  rw [← dtime]
  exact HasDifZ.id.linear s.frame.tLin

theorem dt_eq (j : Fin 4) (X : K4) :
    Cal.D j s.frame.t X = dt s j := (dt_has j X).difZ

theorem shear_reg (I) : Reg (S.shear I) :=
  ((Reg.const _).mul s.frame.reg_t.ofK).mul (.const _)

theorem shear_D (I) (j) (X) :
    Cal.D j (S.shear I) X = dt s j * KC.I * S.speed I := by
  have hs : HasDifZ (S.shear I) X (Pi.single j 1) _ :=
    ((HasDifZ.const KC.I).mul ((dt_has j X).linear (Algebra.linearMap K KC))).mul (.const _)
  simp only [zero_mul, mul_zero, add_zero, zero_add] at hs
  rw [mul_comm _ KC.I]
  exact hs.difZ

variable [ElemTheory]

theorem phase_reg (I) : Reg (S.phase I) :=
  s.frame.reg_phase _

theorem phase_D (I) (j) (X) :
    Cal.D j (S.phase I) X =
    S.phase I X * (dt s j * KC.I * (S.prism.roll (S.ink I))) := by
  have hs : HasDifZ (S.phase I) X (Pi.single j 1) _ :=
    ((HasDifZ.const _).mul (dt_has j X)).phase
  refine hs.difZ.trans ?_
  simp [phase]
  ring

end

section
omit [RecipeTheory]

variable (f : Wick Empty b)

theorem propel (m) (g : Bin) (X) :
    S.drive.propel S.side m g 0 X = S.drive.velocity S.side m 0 * g 0 X := by
  rw [Drive.propel, s.counts_beats.single (Stage.Allows.zero.mem_beats le_rfl)]
  · simp [pulse, s.sound_zero]
  · intro i _ ne
    have e : S.drive.velocity S.side m i = 0 := by
      simp [Drive.velocity, sandbox, ne]
      exact Word.dot_zero _
    simp [e]

omit [GenericTheory] in
private theorem fringe_form (I) :
    S.drive.fringe f (S.degree I) =
      Pod.tag (.pace S.side) (fun d m => S.drive.propel S.side m (f d m)) (S.degree I) := by
  have vanish {t : Token} (hw : ∀ w, t ≠ .wave w) (hp : t ≠ .pace S.side) (u : Wick Empty b) :
      Pod.tag t u (S.degree I) = 0 := by
    simp [Pod.tag, Degree.ofToken, S.no I hw hp]
  rw [Drive.fringe, Pi.add_apply, vanish (by simp) (by simp), zero_add,
      Finset.sum_apply, Finset.sum_eq_single_of_mem S.side (Finset.mem_univ _)]
  exact fun e _ ne => vanish (by simp) (ne ∘ Token.pace.inj) _

omit [GenericTheory] in
theorem fringe_zero (h : I ≤ war) : S.drive.fringe f (S.degree I) = 0 := by
  simp [S.fringe_form, Pod.tag, Degree.ofToken, pace, none_eq_zero h]

theorem fringe_mark (I) (X) :
    S.drive.fringe f (S.degree (I+mark)) (S.ink (I+mark)) 0 X =
      S.speed I * f (S.degree I) (S.ink I) 0 X := by
  rw [S.fringe_form, degree_add, ink_add, degree_mark, ink_mark,
      tag_ofToken, add_zero, S.propel]
  rfl

variable {f}
variable {w : ℝ} {e : ℤˣ} (hf : Paint s S.drive.row w e f)
include hf

variable [ElemTheory]

omit [GenericTheory] in
theorem clean_reg (h : I ∈ S.range) : Reg (S.clean f I) :=
  (S.phase_reg I).smul ((hf _ (S.cap h)).cane ..).reg

variable [Cal.Laws K KC]

omit [GenericTheory] in
theorem clean_D (j) (h : I ∈ S.range) (X) :
    S.clean (S.drive.D j f) I X = Cal.D j (S.clean f I) X +
      S.phase I X * ((dt s j * KC.I) * S.drive.fringe f (S.degree I) (S.ink I) 0 X) := by
  have e : S.drive.damp (lens s (S.degree I)) (S.ink I) 0 = S.prism.roll (S.ink I) :=
    S.music.damp (Degree.dry_empty _) (S.part h)
  have r := ((hf _ (S.cap h)).cane (S.ink I) 0).reg
  unfold clean
  simp only [Drive.D, Pi.add_apply, Pi.smul_apply, Drive.diagonal, smul_eq_mul, e]
  rw [Cal.D_mul ((S.phase_reg I).nice X) (r.nice X), S.phase_D]
  ring

omit [GenericTheory] in
private theorem clean_D₀ (j) (h : I ≤ war) (X) :
    S.clean (S.drive.D j f) I X = Cal.D j (S.clean f I) X := by
  rw [S.clean_D hf j (S.unmarked h), S.fringe_zero f h]
  simp

omit [Cal.Laws K KC] [GenericTheory] in
theorem read_reg (h : I ∈ S.range) : Reg (S.read f I) := by
  rcases cases_bout h.1 with bare | ⟨J, l, rfl⟩
  · rw [S.read_bare _ bare]
    exact S.clean_reg hf h
  rw [funext (S.read_mark f J)]
  exact (S.clean_reg hf h).add ((S.shear_reg J).mul (S.clean_reg hf (S.unmarked l)))

theorem read_D (j) (h : I ∈ S.range) :
    S.read (S.drive.D j f) I = Cal.D j (S.read f I) := by
  funext X
  rcases cases_bout h.1 with bare | ⟨J, l, rfl⟩
  · rw [S.read_bare _ bare, S.read_bare f bare, S.clean_D₀ hf j bare]
  have a := S.clean_reg hf (S.unmarked l)
  have c := S.shear_reg J
  rw [S.read_mark, funext (S.read_mark f J), S.clean_D hf j h, S.fringe_mark, S.phase_mark,
      S.clean_D₀ hf j l]
  simp only [smul_eq_mul]
  have z : Reg (fun Y => S.shear J Y * S.clean f J Y) := c.mul a
  rw [Cal.D_add ((S.clean_reg hf h).nice X) (z.nice X), Cal.D_mul (c.nice X) (a.nice X),
      S.shear_D]
  unfold clean
  simp only [smul_eq_mul]
  ring

end

section
omit [RecipeTheory] [GenericTheory]

variable {A : Type} [AddCommGroup A] [Module KC A]
variable (f g : Shelf Empty b (K4 → A))

theorem read_add (I) :
    S.read (f+g) I = S.read f I + S.read g I := by
  funext X
  simp only [read, clean, Pi.add_apply, smul_add]
  split
  · exact add_add_add_comm ..
  · simp

theorem read_sub (I) :
    S.read (f-g) I = S.read f I - S.read g I := by
  rw [eq_sub_iff_add_eq, ← S.read_add, sub_add_cancel]

theorem read_smul (c : KC) (I) :
    S.read (c • f) I = c • S.read f I := by
  funext X
  simp only [read, clean, Pi.smul_apply, smul_add, smul_comm _ c]
  split <;> simp

theorem read_cord (u : Shelf Empty b MF) (I) (X) (i j) :
    S.read (cord u i j) I X = S.read u I X i j := by
  simp only [read, Matrix.add_apply]
  split <;> rfl
end

omit [RecipeTheory] in
theorem read_DD [ElemTheory] [Cal.Laws K KC]
    {e w} (c : S.drive.Cargo w Empty)
    {f : Wick Empty b} (hf : Paint s S.drive.row w e f)
    (j k) (h : I ∈ S.range) :
    S.read (S.drive.DD j k f) I = Cal.D j (Cal.D k (S.read f I)) := by
  rw [Drive.DD, read_smul, read_add, S.read_D (c.D hf _) _ h, S.read_D (c.D hf _) _ h,
      S.read_D hf _ h, S.read_D hf _ h]
  funext X
  rw [Pi.smul_apply, Pi.add_apply, Cal.D_comm ((S.read_reg hf h).nice X) j k,
      smul_add, ← add_smul, EE.half_add_half, one_smul]

end Score
end

section

open ZoomCalc Pod Det Det.Code
open scoped ZoomCalc.Tablet FastAdd

/-! ## Sheet for field series -/

variable [Zoom]

section
variable {σ : Type} [Finite σ]

def lay (f : Invoice.File σ KC) : Sheet (Series σ KC) where
  g := f.g.v
  dg := f.g.d
  ddg := f.g.dd
  di := f .di
  base := f .vol
  lam := f .lam

private theorem den_lay {f : Invoice.File σ KC} (h : f.Ready) :
    (lay f).density = f.density := by
  rw [Sheet.density_eq, Invoice.File.density, h.inv_eq, h.mu_eq]
  rfl

/-- Actual metric sheet. -/
def page (G : Rest) (u : Series σ MF) (X : K4) :=
  lay (G.post G.rate u X)

variable {G : Rest} {u : Series σ MF}

theorem det_ne (h : G.Valid) (X) : (G.gc X).det ≠ 0 := by
  unfold Rest.gc
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).mpr (h.neg X).ne

theorem page_good (h : G.Valid) (head : u 0 = G.gc) (X) : (page G u X).Good := by
  let a := page G u X
  have g : Series.head.mapMatrix a.g = G.gc X := by
    exact Matrix.ext fun i j => congrArg (fun v : MF => v X i j) head
  change Series.C (σ := σ) ((G.gc X).det⁻¹) 0 * Series.head a.g.det = 1
  rw [Series.C_zero, RingHom.map_det, g, inv_mul_cancel₀ (det_ne h X)]

theorem page_hit {X} (h : (page G u X).Good) (i j I) :
    (page G u X).density i j I = G.hit u I X i j := by
  have hf : (G.post G.rate u X).Ready := h
  rw [page, den_lay hf]
  rfl

end

/-! ## The projection identities -/

namespace Score

variable [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {ι : Type} [Finite ι]
variable (S : Score s b ι)

abbrev pen := S.prism.pen
abbrev tape := S.prism.brew (sandbox b S.v)

theorem pen_valid [ProfileTheory] : S.pen.Valid :=
  (Seat.penCoat S.music.valid.stage S.music.valid.pilot.timber).toValid

/-- World fields for a raw expansion. -/
def fields (u : Shelf Empty b MF) : Duel ι := ⟨S.read u⟩

theorem head {u : Shelf Empty b MF} (hu : u 0 0 0 = S.pen.gc) :
    S.fields u 0 = S.pen.gc := by
  funext X
  change S.read u 0 X = _
  rw [S.read_bare u zero_le, clean, phase_zero, degree_zero, ink_zero, hu, one_smul]

section
variable {w : ℝ} (c : S.drive.Cargo w Empty)
variable {e : ℤˣ} {u : Shelf Empty b MF}
variable (h : S.drive.Manifest w e u) (hu : u 0 0 0 = S.pen.gc)
variable (X : K4)

theorem dc_of_paint {f : Wick Empty b} (p : Paint s S.drive.row w e f)
    (d : Deg) (hd : d.size ≤ s.shelves) (m i) (nz : f d m i ≠ 0) :
    Count b d m ∧ i = 0 :=
  let g := (p d hd).stock m i nz
  ⟨g.count, g.dc (Degree.dry_empty _) (sandbox_dc ..)⟩

variable [RecipeTheory] [GenericTheory]
include c

private theorem ships {f : Wick Empty b} {v : Keys ι}
    (p : Paint s S.drive.row w e f)
    (eqn : ∀ I ∈ S.range, S.read f I X = v I) :
    (S.tunnel X).r 0 (send s f) v :=
  S.sends X (c.ship p) (S.dc_of_paint p) (fun I => eqn I)

private theorem ships_unit {f : K4 → KC}
    (p : Paint s S.drive.row w e (Pod.unit (σ := Empty) b f)) :
    (S.tunnel X).r 0 (send s (Pod.unit b f)) (Series.C (f X)) :=
  S.sends X (c.ship p) (S.dc_of_paint p) (by rw [reveal_unit]; exact .refl _)

include h hu
variable [ProfileTheory] [ElemTheory] [Cal.Laws K KC]

theorem booklet :
    Trench.Booklet (S.tunnel X) 0 (S.drive.station u) (page S.pen (S.fields u) X) where
  ga := h.good
  gb := page_good S.pen_valid (S.head hu) X
  di := S.ships_unit c X h.paint.di
  base := S.ships_unit c X h.paint.base
  lam := S.ships_unit c X h.paint.lam
  g i j := S.ships c X (h.paint.g i j) (fun I _ => S.read_cord u I X i j)
  dg k i j := by
    refine S.ships c X (h.paint.dg k i j) (fun I hi => ?_)
    change S.read (S.drive.D _ _) I X = _
    rw [S.read_D (f := cord u i j) (h.paint.g i j) k hi]
    rw [show S.read _ I = (fun Y => S.read u I Y i j) from
      funext (fun Y => S.read_cord u I Y i j)]
    rfl
  ddg k l i j := by
    refine S.ships c X (h.paint.ddg k l i j) (fun I hi => ?_)
    change S.read (S.drive.DD _ _ _) I X = _
    rw [S.read_DD (f := cord u i j) c (h.paint.g i j) k l hi]
    rw [show S.read _ I = (fun Y => S.read u I Y i j) from
      funext (fun Y => S.read_cord u I Y i j)]
    rfl

theorem read_den {I} (hi : I ∈ S.range) :
    S.read (S.drive.den u) I = S.pen.hit (S.fields u) I := by
  ext Y i j : 2
  have pass := S.booklet c h hu Y
  have pair : (S.tunnel Y).mat 0 (S.drive.station u).density
      (page S.pen (S.fields u) Y).density := by
    rw [Sheet.density_eq, Sheet.density_eq]
    exact Trench.den (S.trench Y) (rebate_zero _) pass
  rw [← S.read_cord, ← page_hit pass.gb]
  exact (pair i j).2 hi

end

/-- Rotation operator on a coefficient series. -/
def tilt (l : b.Wave → K) (u : Keys ι) : Keys ι :=
  ⟨fun I => rollBy b l (S.ink I) * u I⟩

private theorem read_roll (l : b.Wave → K) (f : Wick Empty b) {I} (hi : I ∈ S.range) (X) :
    S.read (roll l f) I X = rollBy b l (S.ink I) * S.read f I X := by
  rcases cases_bout hi.1 with bare | ⟨J, _, rfl⟩
  · rw [S.read_bare _ bare, S.read_bare _ bare]
    exact mul_left_comm ..
  rw [S.read_mark, S.read_mark]
  simp only [clean, roll, ink_add, ink_mark, add_zero, Pi.smul_apply, smul_eq_mul]
  ring

section
variable [RecipeTheory] [GenericTheory]
variable {w : ℝ} (c : S.drive.Cargo w Empty) {e : ℤˣ} {l} (hl : Rot s b l)
include c hl

private theorem sends_roll (X : K4) {f : Wick Empty b} {v : Keys ι}
    (p : Paint s S.drive.row w e f) (h : (S.tunnel X).r 0 (send s f) v) :
    (S.tunnel X).r 0 (send s (roll l f)) (S.tilt l v) := by
  have r := c.ship p
  have a := S.reveal_congr X (fun d hd => r.read S.music.valid.stage hd)
  refine S.sends X (c.roll r hl) ?_ (fun I hi => ?_)
  · intro d hd m i nz
    refine S.dc_of_paint p d hd m i (fun z => nz ?_)
    simp [roll, z]
  · change S.read _ I X = _ * v I
    rw [S.read_roll _ _ hi]
    exact congrArg (_ * ·) ((a.symm.trans h.2) hi)

variable [ProfileTheory] [ElemTheory] [Cal.Laws K KC]

private theorem read_bare_current {u : Spool Empty b} (h : S.drive.Manifest w e (u e))
    (hu : u e 0 0 0 = S.pen.gc) {I} (hi : I ∈ S.range) (X) (j) :
    let a := page S.pen (S.fields (u e)) X
    S.read (fun d m i Y => S.drive.bare u l e d m i Y j) I X =
      a.current (a.toMJ.map (S.tilt l)) j I := by
  intro a
  have pass := S.booklet c h hu X
  have pair : (S.tunnel X).vec 0 ((S.drive.station (u e)).current
      ((S.drive.turn l (u e)).map (send s))) (a.current (a.toMJ.map (S.tilt l))) := by
    rw [Sheet.current_eq, Sheet.current_eq]
    exact Trench.theta (S.trench X) (rebate_zero _) pass
      (fun i j => S.sends_roll c hl X (h.paint.g i j) (pass.g i j))
      (fun k i j => S.sends_roll c hl X (h.paint.dg k i j) (pass.dg k i j))
  exact (pair j).2 hi

end

end Score

section
variable {σ : Type} [Finite σ]

theorem hit_vanish_at (G : Rest) (u : Series σ MF)
    {I : MI σ} {a : σ} (pos : 0 < I a) {X : K4}
    (h : ∀ J : MI σ, J ≤ I → 0 < J a → jet4 (u J) X = 0) :
    G.hit u I X = 0 := by
  refine Matrix.ext fun i j =>
    (Invoice.density I i j).vanish (G.post G.rate u X) a ?_ pos
  intro J l p b
  rw [G.post_pos _ _ (fun e => by simp [e] at p), h J l p]
  cases b <;> rfl

theorem hit_vanish (G : Rest) (u : Series σ MF)
    {I : MI σ} {a : σ} (pos : 0 < I a) (h : ∀ J : MI σ, J ≤ I → 0 < J a → u J = 0) :
    G.hit u I = 0 := by
  funext X
  exact hit_vanish_at G u pos (fun J l p => by rw [h J l p, jet4_zero]; rfl)
end

namespace Score

variable [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {ι : Type} [Finite ι]
variable (S : Score s b ι)

abbrev kiln := S.drive.kiln

/-- Fields of the sandbox solution on its team side. -/
def play := S.fields (S.tape.g S.side)

def defect := S.kiln.defect S.tape.g S.side

theorem exterior (e d m) : S.drive.exterior (σ := Empty) e d m = 0 := by
  simp [Drive.exterior, sandbox]

theorem through (e) {d : Deg} (h : d ≠ 0) : S.drive.through e d = 0 := by
  funext m i
  simp [Drive.through, S.exterior, Drive.active_def, Drive.constant_def, h, sandbox]

theorem stub (e) {d : Deg} (h : d ≠ 0) : S.drive.stub e d = 0 := by
  funext m i X
  simp [Drive.stub, S.exterior, S.through e h]

private theorem hit_through (e) {I} (hi : I ≠ 0) :
    S.pen.hit (S.fields (S.drive.through e)) I = 0 := by
  obtain ⟨a, p⟩ := MI.exists_basis_le hi
  apply hit_vanish _ _ (MI.basis_le_iff.mp p)
  intro J _ q
  have n : J ≠ 0 := by rintro rfl; simp at q
  funext X
  change S.read _ J X = 0
  rw [read, clean, S.through _ (S.degree_eq_zero.not.mpr n)]
  by_cases z : J - mark = 0
  · simp [z]
  · simp [clean, S.through _ (S.degree_eq_zero.not.mpr z)]

variable [ColdTheory]
open Pod.Prism.Valid (sandboxWidth)

theorem valid : S.drive.Valid (sandboxWidth s) :=
  ⟨S.music.valid, sandbox_valid S.music.valid.stage S.music.valid.book S.lift
    ⟨by eprice [s.weight_pos], le_rfl⟩⟩

theorem sound : Cold.Sound S.prism (sandbox b S.v) (sandboxWidth s) :=
  S.music.valid.sandbox_sound S.lift

theorem cut : S.kiln.Cut (sandboxWidth s) S.tape.g :=
  S.sound.cut _ le_rfl

theorem barrel {I} (hi : I ∈ S.range) :
    S.kiln.Barrel (sandboxWidth s) s.shelves (S.degree I) :=
  S.sound.barrel _ (S.cap hi)

theorem top (e) : S.tape.g e 0 0 0 = S.pen.gc := by
  rw [S.cut.base, Drive.constant_zero]; rfl

theorem head_play : S.play 0 = S.pen.gc := S.head (S.top _)

variable [CargoTheory]

theorem manifest (e) : S.drive.Manifest (sandboxWidth s) e (S.tape.g e) :=
  S.cut.manifest S.valid e

variable [RecipeTheory] [GenericTheory] [ProfileTheory] [ElemTheory] [Cal.Laws K KC]
variable {I : Code ι}

/-- The station defect projects to the density of the true fields. -/
theorem read_defect (hi : I ∈ S.range) (nz : I ≠ 0) :
    S.read S.defect I = S.pen.hit S.play I := by
  have de : S.defect = S.drive.den (S.tape.g S.side) - S.drive.den (S.drive.through S.side) :=
    funext fun _ => add_zero _
  unfold play
  rw [de, S.read_sub, S.read_den S.valid.cargo (S.manifest _) (S.top _) hi,
      S.read_den S.valid.cargo (S.valid.through_manifest _) _ hi, S.hit_through _ nz, sub_zero]
  rw [Drive.through_zero, Drive.constant_zero]

/-- The bare current likewise projects to the boundary expression
on the true jets, with infinitesimal variation rolling the amplitudes. -/
theorem theta {l} (hl : Rot s b l) (hi : I ≤ war) (X : K4) (j) :
    let a := page S.pen S.play X
    S.phase I X * S.tape.theta l S.side (S.degree I) (S.ink I) 0 X j =
      a.current (a.toMJ.map (S.tilt l)) j I := by
  have e : S.tape.theta l S.side = S.drive.bare S.tape.g l S.side :=
    funext fun _ => add_zero _
  rw [e]
  unfold play
  have z := S.read_bare_current S.valid.cargo hl (S.manifest S.side) (S.top _)
    (S.unmarked hi) X j
  dsimp only at z
  rw [S.read_bare _ hi] at z
  exact z

end Score
end

/-! ## Single coefficients

Here we use also the slot equations, both with and without the
infinitesimal phase corrections. The unmarked hard coefficients
solve (including pinning and observations) with their density
coefficients; the softer exits have the correct sources for Green
identities. These laws will also be used at singleton-plus-mark
and pair-plus-mark indices for speed responses.
-/

namespace Score

open ZoomCalc Pod Det Det.Code
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {ι : Type} [Finite ι]
variable (S : Score s b ι)
variable {I : Code ι}

/-- Field coefficient without dressing. -/
def field (I : Code ι) := S.tape.g S.side (S.degree I) (S.ink I) 0

/-- Provisional response (before fixing the soft constraints). -/
def draft (I : Code ι) :=
  (S.kiln.casted S.side (S.degree I) (S.ink I) 0).1

def residual (I : Code ι) :=
  (S.kiln.casted S.side (S.degree I) (S.ink I) 0).2

def goal (I : Code ι) :=
  S.drive.goal S.side (S.degree I) (S.ink I) 0

/-- Finite shift (not including shear). -/
def dress (I : Code ι) := s.frame.modulate (S.prism.roll (S.ink I))

def pin (I : Code ι) := S.dress I (S.prism.pin (S.ink I) 0)

def label (I : Code ι) := S.prism.actual (S.ink I)

def voice (I : Code ι) := S.dress I (S.field I)

def input (I : Code ι) :=
  S.kiln.source S.side (S.degree I) (S.ink I) 0

def source (I : Code ι) := S.dress I (S.input I)

abbrev glass (I : Code ι) := lens s (S.degree I)

/-- Hard index. -/
def Loud (I : Code ι) := ¬SoftInk b (S.ink I)

/-- Nominal note per leaf. -/
def note (i : ι) := S.prism.played (S.atom i)

abbrev keys := s.keys S.prism.G

/-! ### Algebraic identifications -/

theorem dry (I) : (S.glass I).dry := Degree.dry_empty _

theorem live (h : I ∈ S.range) : Live s b (S.ink I) 0 :=
  S.music.live (S.part h)

theorem damp (h : I ∈ S.range) :
    S.prism.damp (S.glass I) (S.ink I) 0 = S.prism.roll (S.ink I) :=
  S.music.damp (S.dry I) (S.part h)

theorem prism_dress (h : I ∈ S.range) :
    S.prism.dress (S.glass I) (S.ink I) 0 = S.dress I := by
  rw [Prism.dress, S.damp h]; rfl

theorem dress_undress (h : I ∈ S.range) (f) :
    S.dress I (S.prism.undress (S.glass I) (S.ink I) 0 f) = f := by
  rw [dress, Prism.undress, S.damp h, s.frame.modulate_modulate, add_neg_cancel, s.frame.zero_modulate]

theorem prism_label (h : I ∈ S.range) :
    S.prism.label (S.glass I) (S.ink I) 0 = S.label I :=
  S.music.label (S.dry I) (S.part h)

def Square (I : Code ι) : Prop := I ≤ war ∨ S.speed I = 0

theorem square_read (sq : S.Square I) (u : Shelf Empty b MF) :
    S.read u I = S.dress I (u (S.degree I) (S.ink I) 0) := by
  rcases sq with h|z
  · exact S.read_bare u h
  funext X
  rw [read]
  split
  next p =>
    have e := tsub_add_cancel_of_le (show mark ≤ I from MI.basis_le_iff.mpr p)
    have : S.ink (I-mark) = S.ink I := by simpa using congrArg S.ink e
    have v : S.speed (I-mark) = 0 := by rwa [speed, this]
    rw [shear, v, mul_zero, zero_smul, add_zero]
    rfl
  rw [add_zero]
  rfl

theorem play_eq (sq : S.Square I) : S.play I = S.voice I :=
  S.square_read sq _

theorem play_marked (I) (X) :
    S.play (I+mark) X = S.voice (I+mark) X + S.shear I X • S.voice I X :=
  S.read_mark _ _ _

include S in
theorem live_leg (i : ι) : Active (leg i) := by
  refine ⟨MI.basis_ne_zero _, lt_of_le_of_ne (leg_le_war i) ?_⟩
  intro e
  have := S.size
  rw [← e, leg, MI.size_basis] at this
  omega

theorem loud_leg (i) : S.Loud (leg i) := by
  intro h
  have a := S.live_leg i
  have b := S.music.balanced S.music.valid.book (S.ink_strict le_rfl a.2) h
  rw [ink_leg] at b
  have := Ink.word_zero_cost b (by simp)
  simp at this

theorem loud_ne (h : S.Loud I) : I ≠ 0 := by
  rintro rfl
  apply h
  rw [ink_zero, SoftInk, Ink.word_zero, b.charge_zero]; rfl

include S in
theorem war_ne : (war : Code ι) ≠ 0 := by
  rw [← MI.size_pos]; exact lt_of_lt_of_le (by decide) S.size

theorem goal_leg (i) : S.goal (leg i) = 1 := by
  rw [goal, degree_leg, ink_leg, ← S.same i, S.drive.goal_strike]
  simp [sandbox]

theorem goal_zero (h : I.size ≠ 1) : S.goal I = 0 := by
  rcases S.drive.goal_cases S.side (S.degree I) (S.ink I) with z|⟨a,_,e,_⟩
  · rw [goal, z]; rfl
  · exact False.elim (h (by rw [← S.degree_size, e, toll, Degree.ofToken, MI.size_basis]))

theorem stitch_zero (I) :
    S.drive.stitch S.side (S.degree I) (S.ink I) 0 = 0 := by
  unfold Drive.stitch
  rw [ite_eq_right]
  intro h
  have z := S.no I (t := .needle) (by simp) (by simp)
  rw [h.1, Degree.ofToken, MI.basis_self] at z
  cases z

attribute [local irreducible] Prism.cast Prism.bind

variable [ColdTheory]

theorem entry (h : I ∈ S.range) :
    Entry s b (S.glass I) (S.ink I) 0 (S.input I) (S.goal I) :=
  (S.barrel h).entry ..

theorem exit (h : I ∈ S.range) :
    S.prism.Exit (S.glass I) S.side (S.ink I) 0 (S.input I) (S.goal I)
      (S.draft I) (S.residual I) :=
  (S.barrel h).exit ..

theorem field_eq (h : I ∈ S.range) (nz : I ≠ 0) :
    S.field I = S.prism.bind (S.glass I) (S.ink I) 0 (S.draft I) := by
  have a := S.barrel h
  change S.kiln.run s.shelves _ _ _ _ = _
  rw [a.fill, Engine.fill, a.dry _ (Degree.dry_empty _)]
  change S.drive.stub _ _ _ _ + (_ + S.drive.stitch _ _ _ _) = _
  rw [S.stitch_zero, S.stub _ (S.degree_eq_zero.not.mpr nz), add_zero,
      Pi.zero_apply, Pi.zero_apply, zero_add]
  rfl

theorem bound (h : I ∈ S.range) (nz : I ≠ 0) :
    S.prism.Bound (S.glass I) (S.ink I) 0 (S.draft I) (S.field I) := by
  have z := (S.barrel h).bound S.side (S.ink I) 0
  rw [(S.barrel h).dry _ (Degree.dry_empty _)] at z
  rw [S.field_eq h nz]
  exact z

theorem tine (h : I ∈ S.range) (nz : I ≠ 0) :
    Tine s b (S.ink I) 0 (S.field I) :=
  (S.bound h nz).tine

theorem short (nz : I ≠ 0) :
    ShortAt s b (S.glass I) (S.glass I).rim (S.ink I) (S.field I) := by
  have a := S.cut.short S.side (S.degree I) (S.ink I) 0
  have z : S.kiln.through S.side (S.degree I) = 0 :=
    S.through _ (S.degree_eq_zero.not.mpr nz)
  rw [z, Pi.zero_apply, Pi.zero_apply, sub_zero] at a
  exact a

theorem fall (h : I ∈ S.range) (nz : I ≠ 0) (soft : SoftInk b (S.ink I)) :
    Soft.EvenFall s (S.field I) := by
  have a := (S.barrel h).fall S.side _ 0 soft
  have z : S.kiln.stub S.side (S.degree I) = 0 :=
    S.stub _ (S.degree_eq_zero.not.mpr nz)
  rw [z, Pi.zero_apply, Pi.zero_apply, sub_zero] at a
  exact a

theorem solution (h : I ∈ S.range) (l : S.Loud I) :
    S.pen.Clean (S.label I) (S.pin I) (S.source I) (S.goal I)
      (S.voice I) (S.residual I) := by
  have a := (S.exit h).clean (S.live h) l
  rw [S.prism_label h, S.prism_dress h] at a
  rw [voice, S.field_eq h (S.loud_ne l), Prism.bind, ite_eq_right l]
  exact a

theorem field_mark : S.field mark = 0 := by
  by_contra nz
  have inv := (S.cut.fine S.side (S.degree mark)).stock _ _ nz
  have a := (inv.side (Degree.dry_empty _)).pace S.side
  simp at a

theorem play_mark : S.play mark = 0 := by
  have z : S.speed mark = 0 := by simpa [speed] using S.speed_zero
  rw [S.play_eq (.inr z), voice, S.field_mark, dress, s.frame.modulate_zero]

theorem hard [PrismTheory] (h : I ∈ S.range) (l : S.Loud I) :
    s.hard (S.label I) (S.voice I) := by
  have x := (S.music.valid.laws.hard_band (S.glass I) (S.live h) l).hard
    (S.tine h (S.loud_ne l)).toCane
  rw [S.prism_label h, S.prism_dress h] at x
  exact x

attribute [local irreducible] Rest.L

/-- Dressed defect coefficient (without shear). -/
theorem dressed (h : I ∈ S.range) (nz : I ≠ 0) :
    S.clean S.defect I = S.pen.L (S.voice I) + S.source I := by
  have e : S.defect (S.degree I) (S.ink I) 0 = S.input I +
      S.prism.Ld (S.glass I) (S.ink I) 0
        (S.field I - S.drive.stub S.side (S.degree I) (S.ink I) 0) :=
    (S.barrel h).equation ..
  rw [S.stub _ (S.degree_eq_zero.not.mpr nz), Pi.zero_apply, Pi.zero_apply, sub_zero] at e
  change S.dress I _ = _
  rw [e, add_comm, dress, s.frame.modulate_add]
  change S.dress I _ + _ = _
  rw [Prism.Ld, S.dress_undress h, S.prism_dress h]
  rfl

def sounder := S.pen.hit S.play

section

variable [CargoTheory] [RecipeTheory] [GenericTheory] [ProfileTheory] [ElemTheory] [Cal.Laws K KC]

theorem hit (h : I ∈ S.range) (nz : I ≠ 0) (sq : S.Square I) :
    S.sounder I = S.pen.L (S.play I) + S.source I := by
  rw [sounder, ← S.read_defect h nz, S.play_eq sq, S.square_read sq]
  exact S.dressed h nz

theorem hit_marked (h : I+mark ∈ S.range) (bare : I ≤ war) (nz : I ≠ 0) (X) :
    S.sounder (I+mark) X =
      (S.pen.L (S.voice (I+mark)) X + S.source (I+mark) X) +
      S.shear I X • S.sounder I X := by
  have n : I + mark ≠ 0 := by simp [mark]
  rw [sounder, ← S.read_defect h n, ← S.read_defect (S.unmarked bare) nz, S.read_mark,
      S.dressed h n, S.read_bare _ bare]; rfl

theorem source_leg (i) : S.source (leg i) = 0 := by
  have l := leg_le_war i
  have t : S.sounder (leg i) = S.pen.L (S.play (leg i)) :=
    S.pen_valid.hit_basis S.head_play (some i)
  rwa [S.hit (S.unmarked l) (S.live_leg i).1 (.inl l), add_eq_left] at t

end

section
omit [ColdTheory]

theorem board [ModeTheory] : Mode.Board s S.keys :=
  (ModeTheory.ensemble S.music.valid.stage).keys S.music.valid.pilot.timber

variable [BookTheory]

theorem tuned (i) : s.Tuned (S.note i) :=
  S.music.valid.tuned_played _

theorem pin_leg (i) : S.pin (leg i) = S.keys.pin (S.note i) := by
  rw [pin, dress, ink_leg]
  exact S.music.pin_leaf _

theorem playing [ModeTheory] (i) : Mode.Playing s S.keys (S.note i) :=
  S.board.playing (S.tuned i)

end

theorem leg_exact [CargoTheory] [RecipeTheory] [GenericTheory] [ProfileTheory] [ElemTheory]
    [Cal.Laws K KC] [BookTheory] [ModeTheory] (i) :
    S.play (leg i) = S.keys.X (S.note i) ∧
      S.residual (leg i) = (S.keys.d (S.note i) : KC) := by
  have h := S.solution (S.unmarked (leg_le_war i)) (S.loud_leg i)
  rw [S.source_leg, S.goal_leg, S.pin_leg] at h
  rw [S.play_eq (.inl (leg_le_war i))]
  have t := S.pen_valid.field
  exact Prod.mk.inj ((t.answer_of_clean h).symm.trans (t.answer_of_clean (S.playing i).clean))

omit [ColdTheory]

theorem co (i) :
    S.ink war = S.ink (war-leg i) + {S.atom i} := by
  rw [← S.ink_leg, ← S.ink_add, tsub_add_cancel_of_le (leg_le_war i)]

/-- The stationary-exit payment at a leaf equals the complementary pin residual. -/
theorem pay [GenericTheory] [BookTheory]
    {T : Code ι} (tm : S.ink T = S.ink war) {i} (e : T = I + leg i) :
    S.tape.pay (S.degree T) (S.ink war) 0 (S.atom i) =
      if (b.cue (S.ink war)).1 = 0 then S.residual I else 0 := by
  have m : S.ink war = S.ink I + {S.atom i} := by rw [← tm, e, ink_add, ink_leg]
  change S.drive.pay S.tape.sec _ _ _ _ = _
  rw [e, degree_add, degree_leg, m, Drive.pay_add, ← m, tone, zero_add]
  simp only [S.music.clear, true_and]
  split
  next h =>
    rw [s.counts_beats.single (Stage.Allows.zero.mem_beats le_rfl), sub_zero,
        show S.drive.row.strike (S.atom i) 0 = 1 by simp [sandbox], one_mul]
    · have r : reader s b (S.ink I) 0 = S.side := by
        rw [reader, S.music.slot_co m h]; exact S.same i
      exact congrArg (fun k => (S.kiln.casted k _ _ _).2) r
    · intro j _ ne; simp [sandbox, ne]
  · rfl

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim
