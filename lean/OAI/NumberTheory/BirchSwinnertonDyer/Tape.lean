module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Grain and tape calculus

The tape is a reduction stream in Δ.  Arrow cells (slot-to-slot
components) determine continuous (`Tidy`) arrows: on sections
bounded below, use finite windows; then use exhaustion.

We also provide additive structure and composition `≫₉` on
integral grain maps, for cell computations simultaneously at the
real and reduced levels.

Includes material adapted from `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Cure`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Preadditive BSDSpec Laurent Ports
variable {P : Plaza} {L : Alphabet P}

namespace BSDSpec.Ports.Grain.Map

variable {B : Board L ℝ} {X Y Z : Grain B} {f g : X.Map Y}

lemma disc_ext (hd : f.disc = g.disc) : f = g := by
  have ha : f.arch = g.arch := X.spans _ _ (by rw [← f.square, ← g.square, hd])
  have hr : f.red = g.red := by
    funext p n
    rw [← cancel_epi (X.reduce p n), ← f.natural, ← g.natural, hd]
  cases f
  cases g
  cases hd; cases ha; cases hr; rfl

lemma arch_ext (h : f.arch = g.arch) : f = g :=
  disc_ext (by rw [← cancel_mono Y.incl, square, square, h])

lemma red_ext (p) (h : ∀ n, f.red p n = g.red p n) : f = g :=
  disc_ext (Y.separates p _ _ fun n => by rw [natural, natural, h])

@[reassoc]
lemma red_cut (f : X.Map Y) (p) {m n : ℕ} (h : m ≤ n) :
    f.red p n ≫ Y.cut p h = X.cut p h ≫ f.red p m := by
  rw [← cancel_epi (X.reduce p n), ← Category.assoc, ← f.natural, Category.assoc, reduce_cut,
    natural, ← Category.assoc, reduce_cut]

def chain (f : X.Map Y) (g : Y.Map Z) : X.Map Z where
  arch := f.arch ≫ g.arch
  disc := f.disc ≫ g.disc
  red p n := f.red p n ≫ g.red p n
  square := by rw [Functor.map_comp, Category.assoc, g.square,
    ← Category.assoc, f.square, Category.assoc]
  natural _ _ := by rw [Category.assoc, g.natural, ← Category.assoc, f.natural, Category.assoc]

def id (X : Grain B) : X.Map X where
  arch := 𝟙 _
  disc := 𝟙 _
  red _ _ := 𝟙 _
  square := by simp
  natural _ _ := by simp

instance : Zero (X.Map Y) := ⟨⟨0, 0, (fun _ _ => 0), by simp, fun _ _ => by simp⟩⟩

instance : Add (X.Map Y) :=
  ⟨fun f g => ⟨f.arch + g.arch, f.disc + g.disc, fun p n => f.red p n + g.red p n,
    by rw [Functor.map_add, add_comp, square, square, comp_add],
    fun _ _ => by rw [add_comp, natural, natural, comp_add]⟩⟩

instance : Neg (X.Map Y) :=
  ⟨fun f => ⟨-f.arch, -f.disc, fun p n => -f.red p n,
    by rw [Functor.map_neg, neg_comp, square, comp_neg],
    fun _ _ => by rw [neg_comp, natural, comp_neg]⟩⟩

instance : AddCommGroup (X.Map Y) where
  add_assoc f g h := arch_ext (add_assoc f.arch g.arch h.arch)
  add_comm f g := arch_ext (add_comm f.arch g.arch)
  add_zero f := arch_ext (add_zero f.arch)
  zero_add f := arch_ext (zero_add f.arch)
  neg_add_cancel f := arch_ext (neg_add_cancel f.arch)
  nsmul := nsmulRec
  zsmul := zsmulRec

variable (f g) (p : Nat.Primes) (n : ℕ)

@[simp] lemma arch_id : (id X).arch = 𝟙 _ := rfl
@[simp] lemma arch_chain (g : Y.Map Z) :
    (f.chain g).arch = f.arch ≫ g.arch := rfl

@[simp] lemma arch_zero : (0 : X.Map Y).arch = 0 := rfl
@[simp] lemma arch_add : (f + g).arch = f.arch + g.arch := rfl
@[simp] lemma arch_neg : (-f).arch = -f.arch := rfl

def archHom : X.Map Y →+ (X.arch ⟶ Y.arch) := ⟨⟨fun f => f.arch, rfl⟩, fun _ _ => rfl⟩

@[simp] lemma arch_sub : (f - g).arch = f.arch - g.arch :=
  map_sub archHom _ _
@[simp] lemma arch_sum {ι : Type*} (s : Finset ι) (f : ι → X.Map Y) :
    (∑ i ∈ s, f i).arch = ∑ i ∈ s, (f i).arch :=
  map_sum archHom _ _
@[simp] lemma arch_nsmul (m : ℕ) : (m • f).arch = m • f.arch :=
  map_nsmul archHom _ _
@[simp] lemma arch_zsmul (m : ℤ) : (m • f).arch = m • f.arch :=
  map_zsmul archHom _ _

@[simp] lemma disc_id : (id X).disc = 𝟙 _ := rfl
@[simp] lemma disc_chain (g : Y.Map Z) :
    (f.chain g).disc = f.disc ≫ g.disc := rfl

@[simp] lemma disc_zero : (0 : X.Map Y).disc = 0 := rfl
@[simp] lemma disc_add : (f + g).disc = f.disc + g.disc := rfl
@[simp] lemma disc_neg : (-f).disc = -f.disc := rfl

def discHom : X.Map Y →+ (X.disc ⟶ Y.disc) := ⟨⟨fun f => f.disc, rfl⟩, fun _ _ => rfl⟩

@[simp] lemma disc_sub : (f - g).disc = f.disc - g.disc :=
  map_sub discHom _ _
@[simp] lemma disc_sum {ι : Type*} (s : Finset ι) (f : ι → X.Map Y) :
    (∑ i ∈ s, f i).disc = ∑ i ∈ s, (f i).disc :=
  map_sum discHom _ _
@[simp] lemma disc_nsmul (m : ℕ) : (m • f).disc = m • f.disc :=
  map_nsmul discHom _ _
@[simp] lemma disc_zsmul (m : ℤ) : (m • f).disc = m • f.disc :=
  map_zsmul discHom _ _

@[simp] lemma red_id : (id X).red p n = 𝟙 _ := rfl
@[simp] lemma red_chain (g : Y.Map Z) (p n) :
    (f.chain g).red p n = f.red p n ≫ g.red p n := rfl

@[simp] lemma red_zero : (0 : X.Map Y).red p n = 0 := rfl
@[simp] lemma red_add : (f + g).red p n = f.red p n + g.red p n := rfl
@[simp] lemma red_neg : (-f).red p n = -f.red p n := rfl

def redHom : X.Map Y →+ (X.red p n ⟶ Y.red p n) := ⟨⟨fun f => f.red p n, rfl⟩, fun _ _ => rfl⟩

@[simp] lemma red_sub : (f - g).red p n = f.red p n - g.red p n :=
  map_sub (redHom p n) _ _
@[simp] lemma red_sum {ι : Type*} (s : Finset ι) (f : ι → X.Map Y) (p n) :
    (∑ i ∈ s, f i).red p n = ∑ i ∈ s, (f i).red p n :=
  map_sum (redHom p n) _ _
@[simp] lemma red_nsmul (m : ℕ) (p n) : (m • f).red p n = m • f.red p n :=
  map_nsmul (redHom p n) _ _
@[simp] lemma red_zsmul (m : ℤ) (p n) : (m • f).red p n = m • f.red p n :=
  map_zsmul (redHom p n) _ _

end BSDSpec.Ports.Grain.Map

variable {C : Chamber L} {D : Dock C.Z}
variable {X Y Z : Reel C D} {p q r : Nat.Primes} {m n o : ℕ}

namespace BSD.P4.Armor

scoped infixr:80 " ≫₉ " => Grain.Map.chain

abbrev two : Nat.Primes := ⟨2, by decide⟩
abbrev three : Nat.Primes := ⟨3, by decide⟩

variable {U V : P.Δ} {k k' l l' : ℤ} {x y : U ⟶ X.tape p n}

/-- Lower depth bound on an element. -/
def Deep (k : ℤ) (x : U ⟶ X.tape p n) : Prop :=
  ∀ i, X.d i < k → x ≫ X.read p n i = 0

lemma Deep.mono (h : Deep k x) (hk : k' ≤ k) : Deep k' x :=
  fun i hi ↦ h i (hi.trans_le hk)

lemma Deep.sub (hx : Deep k x) (hy : Deep k y) : Deep k (x - y) :=
  fun i hi ↦ by rw [sub_comp, hx i hi, hy i hi, sub_self]

lemma Deep.pre (hx : Deep k x) (z : V ⟶ U) : Deep k (z ≫ x) :=
  fun i hi ↦ by rw [Category.assoc, hx i hi, comp_zero]

lemma deep_above : Deep k (X.above p n k) :=
  fun _ hi ↦ (X.above_read ..).trans (_root_.ite_eq_right hi.not_ge)

lemma deep_iff : Deep k x ↔ imageSubobject x ≤ X.depth p n k := by
  constructor
  · intro hx
    have eq : x ≫ X.above p n k = x := by
      refine X.separates p n _ _ (fun i => ?_)
      rw [Category.assoc, X.above_read]
      split_ifs with hi
      · rfl
      · rw [comp_zero, hx i (lt_of_not_ge hi)]
    rw [← eq, Subobject.image_comp]
    exact Subobject.push_le_image ..
  · intro h i hi
    rw [← Subobject.image_le_kernel_iff]
    exact h.trans (Subobject.image_le_kernel_iff.mpr (deep_above i hi))

/-- Takes depth ≥ k to depth ≥ l. -/
def Sends (f : X.tape p n ⟶ Y.tape q m) (k l : ℤ) : Prop :=
  ∀ ⦃U⦄ ⦃x : U ⟶ X.tape p n⦄, Deep k x → Deep l (x ≫ f)

/-- Continuity. -/
def Tidy (f : X.tape p n ⟶ Y.tape q m) : Prop :=
  ∀ l, ∃ k, Sends f k l

variable {f g : X.tape p n ⟶ Y.tape q m} {h : Y.tape q m ⟶ Z.tape r o}

lemma sends_iff : Sends f k l ↔ X.depth p n k ≤ (Y.depth q m l).pull f := by
  rw [← Subobject.push_le_iff_le_pull]
  refine ⟨fun hf ↦ ?_, fun hf U x hx ↦ ?_⟩
  · rw [Reel.depth, ← Subobject.image_comp]
    exact deep_iff.mp (hf deep_above)
  · rw [deep_iff, Subobject.image_comp]
    exact ((deep_iff.mp hx).trans (Subobject.push_le_iff_le_pull.mp hf)) |>
      Subobject.push_le_iff_le_pull.mpr

lemma Sends.mono (hf : Sends f k l) (hk : k ≤ k') (hl : l' ≤ l) : Sends f k' l' :=
  fun _ _ hx ↦ (hf (hx.mono hk)).mono hl

lemma Sends.comp (hf : Sends f k l) (hh : Sends h l k') : Sends (f ≫ h) k k' := by
  intro _ _ hx
  rw [← Category.assoc]
  exact hh (hf hx)

lemma Tidy.comp (hf : Tidy f) (hh : Tidy h) : Tidy (f ≫ h) := by
  intro l
  obtain ⟨k', hh⟩ := hh l
  obtain ⟨k, hf⟩ := hf k'
  exact ⟨k, hf.comp hh⟩

lemma Sends.agree (hf : Sends f k l)
    (hx : ∀ i, X.d i < k → x ≫ X.read p n i = y ≫ X.read p n i)
    {j} (hj : Y.d j < l) :
    x ≫ f ≫ Y.read q m j = y ≫ f ≫ Y.read q m j := by
  rw [← sub_eq_zero, ← sub_comp, ← Category.assoc]
  exact hf (fun i hi => by rw [sub_comp, hx i hi, sub_self]) j hj

lemma sends_reduce (h : m ≤ n) : Sends (X.reduce p h) k k := by
  intro _ x hx i hi
  rw [Category.assoc, X.reduce_read, ← Category.assoc, hx i hi, zero_comp]

lemma tidy_reduce (h : m ≤ n) : Tidy (X.reduce p h) := fun _ ↦ ⟨_, sends_reduce h⟩

variable (X p n)
open Classical

lemma single_exists (i : X.ι) :
    ∃ u : (X.slot i).red p n ⟶ X.tape p n,
      u ≫ X.read p n i = 𝟙 _ ∧ ∀ i', i ≠ i' → u ≫ X.read p n i' = 0 := by
  obtain ⟨u, hu⟩ := X.writes p n (X.d i)
    (fun t => if e : i = t then eqToHom (congrArg (fun x => (X.slot x).red p n) e) else 0)
    (fun t ht => _root_.dite_eq_right (fun he => ht.ne (congrArg X.d he.symm)))
  exact ⟨u, by rw [hu, _root_.dite_eq_left rfl]; rfl, fun t h => (hu t).trans (_root_.dite_eq_right h)⟩

def one (i : X.ι) := (single_exists X p n i).choose

variable {X p n}

@[reassoc] lemma same (i : X.ι) : one X p n i ≫ X.read p n i = 𝟙 _ :=
  (single_exists X p n i).choose_spec.1

@[reassoc] lemma diff {i i' : X.ι} (h : i ≠ i') :
    one X p n i ≫ X.read p n i' = 0 :=
  (single_exists X p n i).choose_spec.2 i' h

lemma deep_one (i : X.ι) : Deep (X.d i) (one X p n i) :=
  fun _ h => diff (fun e => h.ne (congrArg X.d e.symm))

@[reassoc]
lemma one_reduce (i : X.ι) (h : m ≤ n) :
    one X p n i ≫ X.reduce p h = (X.slot i).cut p h ≫ one X p m i := by
  apply X.separates
  intro i'
  rw [Category.assoc, Category.assoc, X.reduce_read]
  by_cases e : i = i'
  · subst i'
    rw [same_assoc, same, Category.comp_id]
  · rw [diff_assoc e, zero_comp, diff e, comp_zero]

/-- Cell of an arrow of tapes; indices are in input-output order. -/
abbrev cell (f : X.tape p n ⟶ Y.tape q m) (i : X.ι) (j : Y.ι) :=
  one X p n i ≫ f ≫ Y.read q m j

lemma Sends.cell_eq_zero (hf : Sends f k l) {i j} (hi : k ≤ X.d i) (hj : Y.d j < l) :
    cell f i j = 0 := by
  rw [cell, ← Category.assoc]
  exact hf ((deep_one i).mono hi) j hj

lemma finite_window : Set.Finite {i | X.d i ∈ Set.Ico k l} := by
  have h : Set.Finite {i | (X.d i).natAbs ≤ k.natAbs + l.natAbs} :=
    Set.finite_coe_iff.mp ((D.small X.room).1 _)
  exact h.subset (by
    intro i
    simp only [_root_.Set.mem_ofPred, Set.mem_Ico]
    omega)

/-- Half-open depth window. -/
def window (X : Reel C D) (k l : ℤ) : Finset X.ι :=
  (finite_window (k := k) (l := l)).toFinset

lemma mem_window {i} : i ∈ window X k l ↔ X.d i ∈ Set.Ico k l :=
  finite_window.mem_toFinset

lemma Sends.sum (hf : Sends f k' l) (hx : Deep k x) {j} (hj : Y.d j < l) :
    x ≫ f ≫ Y.read q m j = ∑ i ∈ window X k k', x ≫ X.read p n i ≫ cell f i j := by
  let y := ∑ i ∈ window X k k', x ≫ X.read p n i ≫ one X p n i
  rw [hf.agree (y := y) _ hj]
  · simp only [y, cell, sum_comp, Category.assoc]
  intro i hi
  unfold y
  simp only [sum_comp, Category.assoc]
  rw [Finset.sum_eq_single i]
  · rw [same, Category.comp_id]
  · intro t _ h
    rw [diff h, comp_zero, comp_zero]
  · intro h
    rw [mem_window, Set.mem_Ico] at h
    rw [same, Category.comp_id, hx i (by omega)]

lemma Tidy.sends_iff (hf : Tidy f) :
    Sends f k l ↔ ∀ i j, k ≤ X.d i → Y.d j < l → cell f i j = 0 := by
  refine ⟨fun h _ _ hi hj ↦ h.cell_eq_zero hi hj, fun h _ x hx j hj ↦ ?_⟩
  obtain ⟨k', hf⟩ := hf l
  rw [Category.assoc, hf.sum hx hj]
  exact Finset.sum_eq_zero fun i hi => by
    rw [h i j (mem_window.mp hi).1 hj, comp_zero, comp_zero]

lemma Tidy.ext (hf : Tidy f) (hg : Tidy g) (h : ∀ i j, cell f i j = cell g i j) :
    f = g := by
  apply X.exhaust
  intro k
  apply Y.separates
  intro j
  have hj : Y.d j < Y.d j + 1 := by omega
  obtain ⟨a, hf⟩ := hf (Y.d j + 1)
  obtain ⟨b, hg⟩ := hg (Y.d j + 1)
  rw [Category.assoc, Category.assoc,
    (hf.mono (le_max_left a b) le_rfl).sum deep_above hj,
    (hg.mono (le_max_right a b) le_rfl).sum deep_above hj]
  simp only [h]

lemma Sends.sum' (hf : Sends f k l) (hh : Sends h l' k') {i j}
    (hi : k ≤ X.d i) (hj : Z.d j < k') :
    cell (f ≫ h) i j = ∑ t ∈ window Y l l', cell f i t ≫ cell h t j := by
  simpa only [cell, Category.assoc] using hh.sum (hf ((deep_one i).mono hi)) hj

end BSD.P4.Armor

namespace BSDSpec.Ports.Roll

open BSD.P4.Armor

variable (f : Roll X Y) (p : Nat.Primes) (n : ℕ) {k l : ℤ}

@[reassoc] lemma cell (i j) : cell (f.map p n) i j = (f.entry j i).red p n := by
  obtain ⟨s, h, hs⟩ := f.literal p n _ _ j (deep_one i)
  rw [BSD.P4.Armor.cell, hs, Finset.sum_eq_single i]
  · rw [same_assoc]
  · intro t _ e
    rw [diff_assoc e.symm, zero_comp]
  · exact h i

lemma sends_iff : Sends (f.map p n) k l ↔
    ∀ j i, k ≤ X.d i → Y.d j < l → (f.entry j i).red p n = 0 := by
  refine ⟨?_, fun h _ x hx j hj ↦ ?_⟩
  · intro h j i hi hj
    rw [← f.cell, h.cell_eq_zero hi hj]
  · obtain ⟨s, _, he⟩ := f.literal p n k x j hx
    rw [Category.assoc, he]
    apply Finset.sum_eq_zero
    intro i _
    by_cases e : k ≤ X.d i
    · rw [h j i e hj, comp_zero, comp_zero]
    · rw [← Category.assoc, hx i (lt_of_not_ge e), zero_comp]

lemma sends (h : ∀ j i, k ≤ X.d i → Y.d j < l → (f.entry j i).arch = 0) :
    Sends (f.map p n) k l := by
  rw [sends_iff]
  intro j i hi hj
  rw [show f.entry j i = 0 from Grain.Map.arch_ext (h j i hi hj)]
  rfl

lemma tidy : Tidy (f.map p n) := fun l ↦
  (f.higher l).imp (fun _ h ↦ f.sends p n h)

variable {n}

@[reassoc] lemma reduce (h : m ≤ n) :
    f.map p n ≫ Y.reduce p h = X.reduce p h ≫ f.map p m := by
  refine ((f.tidy p n).comp (tidy_reduce h)).ext ((tidy_reduce h).comp (f.tidy p m)) ?_
  intro i j
  have e := (f.entry j i).red_cut p h
  rw [← f.cell, ← f.cell] at e
  simpa only [BSD.P4.Armor.cell, Category.assoc, Y.reduce_read, one_reduce_assoc]
    using e

end BSDSpec.Ports.Roll

namespace BSD.P4.Armor

/-! ## Arch reflection

An equation between composites of rolls may be checked on
reductions at a single prime. In each cell, composition uses
a common finite window in *both* realizations.
-/

private def Traces (p) (f : X.room ⟶ Y.room)
    (t : ∀ n, X.tape p n ⟶ Y.tape p n) : Prop :=
  ∀ i j, (∀ k, D.entry f j i (k+1) = 0) ∧
    ∃ g : (X.slot i).Map (Y.slot j),
      eqToHom (X.fits i) ≫ D.entry f j i 0 = C.cplx.map g.arch ≫ eqToHom (Y.fits j) ∧
      ∀ n, cell (t n) i j = g.red p n

private lemma Traces.unique {f f'} {t t' : ∀ n, X.tape p n ⟶ Y.tape p n}
    (h : Traces p f t) (h' : Traces p f' t')
    (e : ∀ n, t n = t' n) : f = f' := by
  apply D.entry_ext
  intro j i
  obtain ⟨c, g, a, r⟩ := h i j
  obtain ⟨c', g', a', r'⟩ := h' i j
  have hg : g = g' := Grain.Map.red_ext p fun n ↦ by rw [← r, ← r', e]
  rintro (_|k)
  · rw [← cancel_epi (eqToHom (X.fits i)), a, a', hg]
  · rw [c, c']

private lemma traces (f : Roll X Y) (p) : Traces p f.arch (f.map p) :=
  fun i j ↦ ⟨f.arch_const j i, _, f.arch_entry j i, fun n ↦ f.cell p n i j⟩

private lemma traces_comp (f : Roll X Y) (g : Roll Y Z) (p) :
    Traces p (f.arch ≫ g.arch) (fun n ↦ f.map p n ≫ g.map p n) := by
  intro i j
  have h := D.entry_comp f.arch g.arch j i
  constructor
  · intro k
    apply (h (k+1)).unique
    refine hasSum_zero.congr_fun ?_
    intro t
    apply Finset.sum_eq_zero
    rintro ⟨_|a, b⟩ e
    · have h' : 0 + b = k+1 := Finset.mem_antidiagonal.mp e
      rw [zero_add] at h'
      subst b
      rw [g.arch_const, comp_zero]
    · rw [f.arch_const, zero_comp]
  obtain ⟨k, hf⟩ := f.lower (X.d i)
  have hj : Z.d j < Z.d j + 1 := by omega
  obtain ⟨l, hg⟩ := g.higher (Z.d j + 1)
  refine ⟨∑ t ∈ window Y k l, f.entry t i ≫₉ g.entry j t, ?_, fun n ↦ ?_⟩
  swap
  · rw [(f.sends p n hf).sum' (g.sends p n hg) le_rfl hj]
    simp only [Roll.cell, Grain.Map.red_sum, Grain.Map.red_chain]
  specialize h 0
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
  have fact (t) : eqToHom (X.fits i) ≫ D.entry f.arch t i 0 ≫ D.entry g.arch j t 0 =
      C.cplx.map (f.entry t i ≫₉ g.entry j t).arch ≫ eqToHom (Z.fits j) := by
    rw [← Category.assoc, f.arch_entry, Category.assoc, g.arch_entry,
      Grain.Map.arch_chain, Functor.map_comp, Category.assoc]
  rw [h.unique (hasSum_sum_of_ne_finset_zero (s := window Y k l) _)]
  · simp only [comp_sum, fact, Grain.Map.arch_sum, Functor.map_sum, sum_comp]
  · intro t ht
    rw [mem_window, Set.mem_Ico] at ht
    have e : (f.entry t i ≫₉ g.entry j t).arch = 0 := by
      rw [Grain.Map.arch_chain]
      by_cases ht' : Y.d t < k
      · rw [hf t i le_rfl ht', zero_comp]
      · rw [hg j t (by omega) hj, comp_zero]
    rw [← cancel_epi (eqToHom (X.fits i)), fact, e, Functor.map_zero, zero_comp, comp_zero]

lemma arch_square {Y' : Reel C D} (f : Roll X Y) (g : Roll Y Z)
    (f' : Roll X Y') (g' : Roll Y' Z) (p)
    (h : ∀ n, f.map p n ≫ g.map p n = f'.map p n ≫ g'.map p n) :
    f.arch ≫ g.arch = f'.arch ≫ g'.arch :=
  (traces_comp f g p).unique (traces_comp f' g' p) h

lemma arch_triangle (f : Roll X Y) (g : Roll Y Z) (u : Roll X Z) (p)
    (h : ∀ n, f.map p n ≫ g.map p n = u.map p n) :
    f.arch ≫ g.arch = u.arch :=
  (traces_comp f g p).unique (traces u p) h

lemma roll_ext {f g : Roll X Y} (p) (h : ∀ n, f.map p n = g.map p n) : f = g := by
  have ha := (traces f p).unique (traces g p) h
  have he : f.entry = g.entry := by
    funext j i
    exact Grain.Map.red_ext p fun n ↦ by rw [← f.cell, ← g.cell, h]
  have hm : f.map = g.map := by
    funext q n
    exact (f.tidy q n).ext (g.tidy q n) fun i j ↦ by rw [f.cell, g.cell, he]
  cases f
  cases g
  cases he; cases hm; cases ha; rfl

end BSD.P4.Armor

end OAI.NumberTheory.BirchSwinnertonDyer
