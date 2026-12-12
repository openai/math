import OAI.RepresentationTheory.Algebraic.TensorWords
import OAI.RepresentationTheory.Graded.MatrixLabels

/-!
Products of labelled words describe coordinates in a coproduct indexed by two families.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

section

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

structure LabelledWord (h : PhaseMode) (V : Type) where
  w : Word h
  label : Fin w.n → V
  balance : h = .lifted → ∀ g : V → ℤ, ∑ i, chargeSign (w.sign i) * g (label i) = 0

namespace LabelledWord
variable {h : PhaseMode} {V W U : Type}

abbrev cols (x : LabelledWord h V) := x.w.cols

def empty : LabelledWord h V where
  w := Word.nil
  label := Fin.elim0
  balance _ _ := show ∑ _i : Fin 0, _ = _ from Finset.sum_of_isEmpty _

def point (w : Word h) (v : V) : LabelledWord h V where
  w := w
  label _ := v
  balance e g := by
    rw [← Finset.sum_mul]
    change w.weight * g v = 0
    rw [w.balanced e, zero_mul]

instance : Inhabited (LabelledWord h V) := ⟨empty⟩

def append (x y : LabelledWord h V) : LabelledWord h V where
  w := x.w.append y.w
  label := Fin.append x.label y.label
  balance e g := by
    change ∑ i : Fin (x.w.n + y.w.n),
      chargeSign (Fin.append x.w.sign y.w.sign i) * g (Fin.append x.label y.label i) = 0
    simp [Fin.sum_univ_add, x.balance e, y.balance e]

theorem ext {x y : LabelledWord h V} (e : x.w.n = y.w.n)
    (b : ∀ i, x.w.sign i = y.w.sign (Fin.cast e i))
    (p : ∀ i, x.label i = y.label (Fin.cast e i)) :
    x = y := by
  rcases x with ⟨⟨⟨m, u⟩, _⟩, r, _⟩
  rcases y with ⟨⟨⟨n, v⟩, _⟩, s, _⟩
  change m = n at e
  subst n
  have : u = v := funext b
  have : r = s := funext p
  subst v s
  rfl

theorem eq_empty {x : LabelledWord h V} (e : x.w.n = 0) : x = empty :=
  ext e (fun i => Fin.elim0 (Fin.cast e i)) fun i => Fin.elim0 (Fin.cast e i)

theorem point_empty (v : V) : point (Word.nil (h := h)) v = empty :=
  eq_empty rfl

instance empty_cols_unique : Unique (empty : LabelledWord h V).cols :=
  inferInstanceAs (Unique (Fin 0 → BasisIndex))

instance [IsEmpty V] : Unique (LabelledWord h V) where
  uniq x := eq_empty (by by_contra a; exact isEmptyElim (x.label ⟨0, Nat.pos_of_ne_zero a⟩))

def erase (x : LabelledWord h V) : LabelledWord .bare V where
  w := ⟨x.w.toSigns, fun e => by cases e⟩
  label := x.label
  balance e := by cases e

def push (x : LabelledWord h V) (f : V → W) : LabelledWord h W where
  w := x.w
  label i := f (x.label i)
  balance e g := x.balance e (g ∘ f)

theorem push_id (x : LabelledWord h V) : x.push id = x := rfl

theorem push_comp (x : LabelledWord h V) (f : V → W) (g : W → U) :
    x.push (g ∘ f) = (x.push f).push g := rfl

theorem push_empty (f : V → W) : (empty (h := h)).push f = empty :=
  eq_empty rfl

theorem point_w [Subsingleton V] (x : LabelledWord h V) (v : V) :
    point x.w v = x :=
  ext rfl (fun _ => rfl) fun _ => Subsingleton.elim ..

theorem push_append (x y : LabelledWord h V) (f : V → W) :
    (x.append y).push f = (x.push f).append (y.push f) := by
  refine ext rfl (fun _ => rfl) ?_
  change ∀ i : Fin (x.w.n + y.w.n), f (Fin.append _ _ i) = Fin.append _ _ i
  intro i
  cases i using Fin.addCases
  · erw [Fin.append_left, Fin.append_left]
    rfl
  · erw [Fin.append_right, Fin.append_right]
    rfl

abbrev IndexedWord (h : PhaseMode) (V : Type) := Σ x : LabelledWord h V, x.cols

def pushP (x : IndexedWord h V) (f : V → W) : IndexedWord h W :=
  ⟨x.1.push f, x.2⟩

/-- Explicit restriction along a partial function. -/
structure Subword (x : LabelledWord h V) (f : V → Option W) (y : LabelledWord h W) where
  pick : Fin y.w.n → Fin x.w.n
  strict : StrictMono pick
  orientation (a) : x.w.sign (pick a) = y.w.sign a
  loc (a) : f (x.label (pick a)) = some (y.label a)
  cover (a) : f (x.label a) ≠ none → a ∈ Set.range pick

namespace Subword
variable {x : LabelledWord h V} {f : V → Option W} {y : LabelledWord h W}

def col (p : Subword x f y) (i : x.cols) : y.cols :=
  i ∘ p.pick

theorem mem (p : Subword x f y) (a) :
    a ∈ Set.range p.pick ↔ f (x.label a) ≠ none := by
  refine ⟨?_, p.cover a⟩
  rintro ⟨i, rfl⟩
  rw [p.loc]
  exact Option.some_ne_none _

theorem same (p : Subword x f y) {z} (q : Subword x f z) : y = z := by
  have e : Set.range p.pick = Set.range q.pick := by ext; rw [p.mem,q.mem]
  have h₁ := (Equiv.ofInjective _ p.strict.injective)
  have h₂ := (Equiv.ofInjective _ q.strict.injective)
  have n : y.w.n = z.w.n := by
    simpa using Fintype.card_congr (h₁.trans ((Equiv.subtypeEquivRight (Set.ext_iff.mp e)).trans
          h₂.symm))
  have k := (p.strict.range_inj_of_wellFoundedLT (q.strict.comp (Fin.castOrderIso n).strictMono)).mp
    (e.trans ((Fin.castOrderIso n).surjective.range_comp q.pick).symm)
  have b (i) : p.pick i = q.pick (Fin.cast n i) := congrFun k i
  apply ext n
  · intro i; rw [← p.orientation, b, q.orientation]
  · intro i; apply Option.some.inj; rw [← p.loc, b, q.loc]

instance : Subsingleton (Subword x f y) where
  allEq p q := by
    have e : p.pick = q.pick := (p.strict.range_inj_of_wellFoundedLT q.strict).mp (by ext; rw [p.mem, q.mem])
    cases p; cases q
    congr

theorem sameP (p : Subword x f y) {z} (q : Subword x f z) (i : x.cols) :
    (⟨y, p.col i⟩ : IndexedWord h W) = ⟨z, q.col i⟩ := by
  cases p.same q
  rw [Subsingleton.elim p q]

def total (x : LabelledWord h V) (f : V → Option W) (g : V → W)
    (hf : ∀ v, f v = some (g v)) :
    Subword x f (x.push g) :=
  ⟨id, strictMono_id, fun _ => rfl, fun a => hf (x.label a), fun a _ => ⟨a, rfl⟩⟩

def emptyOfDisjoint (x : LabelledWord h V) (f : V → Option W) (hf : ∀ i, f (x.label i) = none) :
    Subword x f empty :=
  ⟨Fin.elim0, fun {i} => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun a e => (e (hf a)).elim⟩

def comp {g : W → Option U} {z}
    (p : Subword x f y) (q : Subword y g z)
    (k : V → Option U) (hk : ∀ v, k v = (f v).bind g) :
    Subword x k z where
  pick i := p.pick (q.pick i)
  strict := p.strict.comp q.strict
  orientation i := (p.orientation _).trans (q.orientation _)
  loc i := by rw [hk, p.loc, Option.bind_some, q.loc]
  cover a ha := by
    rw [hk] at ha
    obtain ⟨b, rfl⟩ := p.cover a fun e => ha (by rw [e]; rfl)
    rw [p.loc] at ha
    obtain ⟨c, rfl⟩ := q.cover b ha
    exact ⟨c, rfl⟩

def erase (p : Subword x f y) : Subword x.erase f y.erase :=
  ⟨p.pick, p.strict, p.orientation, p.loc, p.cover⟩

end Subword

theorem subword_exists (x : LabelledWord h V) (f : V → Option W) :
    ∃ y, Nonempty (Subword x f y) := by
  let e := Fintype.orderIsoFinOfCardEq {i // f (x.label i) ≠ none} rfl
  let r := fun i => (e i).val
  have hr : StrictMono r := fun _ _ hij => e.strictMono hij
  have cover (a) (ha : f (x.label a) ≠ none) : a ∈ Set.range r :=
    ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have loc (i) : ∃ w, some w = f (x.label (r i)) :=
    Option.ne_none_iff_exists.mp (e i).property
  choose p hp using loc
  let b : Signs := ⟨_, x.w.sign ∘ r⟩
  have balance (l : h = .lifted) (g : W → ℤ) : ∑ i, chargeSign (b.sign i) * g (p i) = 0 := by
    refine Eq.trans ?_ (x.balance l (fun v => (f v).elim 0 g))
    apply Fintype.sum_of_injective r hr.injective
    · intro a ha
      have : f (x.label a) = none := by by_contra n; exact ha (cover a n)
      rw [this, Option.elim_none, mul_zero]
    · intro i
      rw [← hp]
      rfl
  have charged (l : h = .lifted) : b.weight = 0 := by
    simpa only [Signs.weight, mul_one] using balance l (fun _ => 1)
  exact ⟨⟨⟨b, charged⟩, p, balance⟩, ⟨⟨r, hr, fun _ => rfl, fun i => (hp i).symm, cover⟩⟩⟩

def part (x : LabelledWord h V) (f : V → Option W) : LabelledWord h W :=
  (subword_exists x f).choose

def subword (x : LabelledWord h V) (f : V → Option W) : Subword x f (x.part f) :=
  Classical.choice (subword_exists x f).choose_spec

def indexedSubword (x : IndexedWord h V) (f : V → Option W) : IndexedWord h W :=
  ⟨x.1.part f, (x.1.subword f).col x.2⟩

theorem Subword.eq {x : LabelledWord h V} {f : V → Option W} {y} (p : Subword x f y) :
    x.part f = y :=
  (x.subword f).same p

theorem Subword.eqP {x : LabelledWord h V} {f : V → Option W} {y} (p : Subword x f y)
    (i : x.cols) : indexedSubword ⟨x, i⟩ f = ⟨y, p.col i⟩ :=
  (x.subword f).sameP p i

theorem part_total (x : LabelledWord h V) (f : V → Option W) (g : V → W)
    (hf : ∀ v, f v = some (g v)) :
    x.part f = x.push g :=
  (Subword.total x f g hf).eq

theorem part_totalP (x : IndexedWord h V) (f : V → Option W) (g : V → W)
    (hf : ∀ v, f v = some (g v)) :
    indexedSubword x f = pushP x g :=
  (Subword.total x.1 f g hf).eqP x.2

theorem part_comp (x : LabelledWord h V) (f : V → Option W) (g : W → Option U)
    (k : V → Option U) (hk : ∀ v, k v = (f v).bind g) :
    x.part k = (x.part f).part g :=
  ((x.subword f).comp (subword _ g) k hk).eq

theorem part_compP (x : IndexedWord h V) (f : V → Option W) (g : W → Option U)
    (k : V → Option U) (hk : ∀ v, k v = (f v).bind g) :
    indexedSubword x k = indexedSubword (indexedSubword x f) g :=
  ((x.1.subword f).comp (subword _ g) k hk).eqP x.2

theorem part_empty (f : V → Option W) : (empty (h := h)).part f = empty :=
  (Subword.emptyOfDisjoint _ _ (fun i => Fin.elim0 i)).eq

theorem part_erase (x : LabelledWord h V) (f : V → Option W) :
    x.erase.part f = (x.part f).erase :=
  (x.subword f).erase.eq

namespace Subword
variable {x : LabelledWord h V} {f : V → Option W} {g : V → Option U} {y : LabelledWord h W}
  {z : LabelledWord h U}

theorem col_bijective (p : Subword x f y) (hf : ∀ v, f v ≠ none) :
    Bijective p.col := by
  let e := Equiv.ofBijective p.pick
    ⟨p.strict.injective, fun i => p.cover i (hf _)⟩
  exact (e.symm.arrowCongr (Equiv.refl _)).bijective

theorem picks_bijective (p : Subword x f y) (q : Subword x g z)
    (c : ∀ v, f v = none ↔ g v ≠ none) :
    Bijective (Sum.elim p.pick q.pick) := by
  have ne (a b) (e : p.pick a = q.pick b) : False := by
    have := c (x.label (p.pick a))
    rw [p.loc, e, q.loc] at this
    exact Option.some_ne_none _ (this.mpr (Option.some_ne_none _))
  constructor
  · rintro (a|a) (b|b) e
    · rw [p.strict.injective e]
    · exact (ne _ _ e).elim
    · exact (ne _ _ e.symm).elim
    · rw [q.strict.injective e]
  · intro i
    by_cases h : f (x.label i) = none
    · obtain ⟨b, rfl⟩ := q.cover i ((c _).mp h)
      exact ⟨.inr b, rfl⟩
    · obtain ⟨a, rfl⟩ := p.cover i h
      exact ⟨.inl a, rfl⟩

theorem cols_bijective (p : Subword x f y) (q : Subword x g z)
    (c : ∀ v, f v = none ↔ g v ≠ none) :
    Bijective (fun i => (p.col i, q.col i)) := by
  let e := Equiv.ofBijective _ (p.picks_bijective q c)
  exact ((e.symm.arrowCongr (Equiv.refl BasisIndex)).trans
    (Equiv.sumArrowEquivProdArrow ..)).bijective

def left (y : LabelledWord h W) (z : LabelledWord h U) (l : W → V) (r : U → V) (f : V → Option W)
    (hl : ∀ w, f (l w) = some w) (hr : ∀ u, f (r u) = none) :
    Subword ((y.push l).append (z.push r)) f y where
  pick := Fin.castAdd _
  strict := Fin.strictMono_castAdd _
  orientation i := Fin.append_left y.w.sign z.w.sign i
  loc i := by
    change f (Fin.append (l ∘ y.label) (r ∘ z.label) (Fin.castAdd _ i)) = _
    rw [Fin.append_left]; exact hl _
  cover := by
    change ∀ i : Fin (y.w.n + z.w.n), f (Fin.append (l ∘ y.label) (r ∘ z.label) i) ≠ none → _
    intro i hi
    cases i using Fin.addCases
    · exact ⟨_, rfl⟩
    · rw [Fin.append_right] at hi
      exact (hi (hr _)).elim

def right (y : LabelledWord h W) (z : LabelledWord h U) (l : W → V) (r : U → V) (g : V → Option U)
    (hl : ∀ w, g (l w) = none) (hr : ∀ u, g (r u) = some u) :
    Subword ((y.push l).append (z.push r)) g z where
  pick := Fin.natAdd _
  strict := Fin.strictMono_natAdd _
  orientation i := Fin.append_right y.w.sign z.w.sign i
  loc i := by
    change g (Fin.append (l ∘ y.label) (r ∘ z.label) (Fin.natAdd _ i)) = _
    rw [Fin.append_right]; exact hr _
  cover := by
    change ∀ i : Fin (y.w.n + z.w.n), g (Fin.append (l ∘ y.label) (r ∘ z.label) i) ≠ none → _
    intro i hi
    cases i using Fin.addCases
    · rw [Fin.append_left] at hi
      exact (hi (hl _)).elim
    · exact ⟨_, rfl⟩

theorem left_col (l : W → V) (r : U → V) (f : V → Option W) (hl hr)
    (i : y.cols) (j : z.cols) :
    (left y z l r f hl hr).col (Fin.append i j) = i :=
  funext fun a => Fin.append_left i j a

theorem right_col (l : W → V) (r : U → V) (g : V → Option U) (hl hr)
    (i : y.cols) (j : z.cols) :
    (right y z l r g hl hr).col (Fin.append i j) = j :=
  funext fun a => Fin.append_right i j a

end Subword

end LabelledWord
end

section

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords
  OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2

namespace LabelledWord
variable {h : PhaseMode} {V W U : Type}

def gaugeMatrix (x : LabelledWord h V) (g : V → G) : RepHom x.w x.w :=
  kron fun i => letter (x.w.sign i) (g (x.label i))

theorem gaugeMatrix_apply (x : LabelledWord h V) (g : V → G) (i j : x.cols) :
    x.gaugeMatrix g i j = ∏ a, letter (x.w.sign a) (g (x.label a)) (i a) (j a) :=
  kron_apply ..

theorem gaugeMatrix_mul (x : LabelledWord h V) (g k : V → G) :
    x.gaugeMatrix (g*k) = x.gaugeMatrix g * x.gaugeMatrix k := by
  simp only [gaugeMatrix, Pi.mul_apply, letter_mul, kron_mul]

theorem gaugeMatrix_constant (x : LabelledWord h V) (g : G) :
    x.gaugeMatrix (fun _ => g) = act x.w g :=
  (act_eq_kron ..).symm

theorem gaugeMatrix_one (x : LabelledWord h V) :
    x.gaugeMatrix 1 = 1 :=
  (x.gaugeMatrix_constant _).trans (act_one _)

theorem gaugeMatrix_push (x : LabelledWord h V) (f : V → W) (g : W → G) :
    (x.push f).gaugeMatrix g = x.gaugeMatrix (g ∘ f) := rfl

theorem gaugeMatrix_erase (x : LabelledWord h V) (g : V → G) :
    x.erase.gaugeMatrix g = x.gaugeMatrix g := rfl

theorem gaugeMatrix_empty_apply (g : V → G) (i j) :
    (empty : LabelledWord h V).gaugeMatrix g i j = 1 :=
  (gaugeMatrix_apply ..).trans (Finset.prod_of_isEmpty (ι := Fin 0) _)

theorem gaugeMatrix_point (w : Word h) (v : V) (g : V → G) :
    (point w v).gaugeMatrix g = act w (g v) :=
  (act_eq_kron w (g v)).symm

theorem gaugeMatrix_append_apply (x y : LabelledWord h V) (g : V → G) (i j : x.cols)
    (k l : y.cols) :
    (x.append y).gaugeMatrix g (Fin.append i k) (Fin.append j l) =
      x.gaugeMatrix g i j * y.gaugeMatrix g k l := by
  erw [gaugeMatrix_apply, gaugeMatrix_apply, gaugeMatrix_apply]
  change ∏ a : Fin (x.w.n + y.w.n), letter (Fin.append x.w.sign y.w.sign a)
    (g (Fin.append x.label y.label a)) (Fin.append i k a) (Fin.append j l a) = _
  simp [Fin.prod_univ_add]

namespace Subword
variable {x : LabelledWord h V} {f : V → Option W} {y : LabelledWord h W}

theorem gaugeMatrix_filter (p : Subword x f y)
    (g : V → G) (k : W → G)
    (h : ∀ v w, f v = some w → g v = k w)
    (P : V → Prop) [DecidablePred P] (hP : ∀ v, P v ↔ f v ≠ none)
    (i j : x.cols) :
    y.gaugeMatrix k (p.col i) (p.col j) =
      ∏ a with P (x.label a), letter (x.w.sign a) (g (x.label a)) (i a) (j a) := by
  rw [gaugeMatrix_apply]
  refine Finset.prod_bij (fun b _ => p.pick b) ?_
    (fun _ _ _ _ e => p.strict.injective e) ?_ ?_
  · intro b _
    simp [hP, p.loc]
  · intro a ha
    obtain ⟨b, rfl⟩ := p.cover a ((hP _).mp (Finset.mem_filter.mp ha).2)
    exact ⟨b, Finset.mem_univ b, rfl⟩
  · intro b _
    rw [p.orientation, h _ _ (p.loc b)]
    rfl

theorem gaugeMatrix_total (p : Subword x f y) (ht : ∀ v, f v ≠ none)
    (g : V → G) (k : W → G)
    (h : ∀ v w, f v = some w → g v = k w)
    (i j : x.cols) :
    x.gaugeMatrix g i j = y.gaugeMatrix k (p.col i) (p.col j) := by
  rw [gaugeMatrix_apply, p.gaugeMatrix_filter g k h (fun _ => True)
      (fun v => ⟨fun _ => ht v, fun _ => trivial⟩)]
  simp

theorem gaugeMatrix_split {r : V → Option U} {z}
    (p : Subword x f y) (q : Subword x r z)
    (c : ∀ v, f v = none ↔ r v ≠ none)
    (g : V → G) (k : W → G) (l : U → G)
    (h₁ : ∀ v w, f v = some w → g v = k w)
    (h₂ : ∀ v u, r v = some u → g v = l u)
    (i j : x.cols) :
    x.gaugeMatrix g i j = y.gaugeMatrix k (p.col i) (p.col j) * z.gaugeMatrix l (q.col i)
      (q.col j) := by
  rw [gaugeMatrix_apply, p.gaugeMatrix_filter g k h₁ (fun v => f v ≠ none) (fun _ => Iff.rfl),
    q.gaugeMatrix_filter g l h₂ (fun v => ¬ f v ≠ none) (fun v => not_not.trans (c v))]
  exact (Finset.prod_filter_mul_prod_filter_not _ (fun a => f (x.label a) ≠ none) _).symm

end Subword

abbrev gaugeGroup (h : PhaseMode) (V : Type) := CoordinateRing.pi (fun _ : V => wordCoordinates h)

theorem gaugeMatrix_regular (x : LabelledWord h V) (i j : x.cols) :
    (fun g => x.gaugeMatrix g i j) ∈ gaugeGroup h V := by
  have m : ∀ a ∈ Finset.univ, x.label a ∈ Finset.univ.image x.label :=
    fun a => Finset.mem_image_of_mem x.label
  simp_rw [gaugeMatrix_apply, ← Finset.prod_fiberwise_of_maps_to m]
  rw [← Finset.prod_fn]
  apply (gaugeGroup h V).prod_mem
  intro v _
  let f := fun u => if u = v then some () else none
  let p := x.subword f
  have e (g : V → G) := p.gaugeMatrix_filter g (fun _ => g v)
    (fun u w h => by
      by_cases e : u = v
      · rw [e]
      · simp [f, e] at h)
    (fun u => u = v) (by intro u; simp [f]) i j
  simp_rw [← e, gaugeMatrix_constant]
  exact IsRegular.eval (fun _ => wordCoordinates h) v
    ((wordMat (x.part f).w).regular (p.col i) (p.col j))

def mat (x : LabelledWord h V) : MatrixRep (gaugeGroup h V) x.cols where
  m := x.gaugeMatrix
  one' := by convert x.gaugeMatrix_one
  mul := x.gaugeMatrix_mul
  regular := x.gaugeMatrix_regular

def reductive (h : PhaseMode) (V : Type) : Reductive (gaugeGroup h V) :=
  Reductive.pi fun _ => GL2.reductive _

theorem gaugeMatrix_span (h : PhaseMode) (V : Type) :
    (gaugeGroup h V).toSubmodule =
      Submodule.span ℂ {f | ∃ (x : LabelledWord h V) (i j : x.cols), f = fun g => x.gaugeMatrix g i j} := by
  apply le_antisymm
  · intro f hf
    induction hf using Algebra.adjoin_induction with
    | algebraMap z =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨empty, default, default, funext fun _ => (gaugeMatrix_empty_apply ..).symm⟩)
    | mem f hf =>
      obtain ⟨⟨v, ⟨f, hf⟩⟩, rfl⟩ := hf
      change f ∈ (wordCoordinates h).toSubmodule at hf
      change (fun g : V → G => f (g v)) ∈ Submodule.span ℂ _
      rw [coeff_word_span] at hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨w, i, j, rfl⟩ := hf
        exact Submodule.subset_span ⟨point w v, i, j, by simp only [gaugeMatrix_point]⟩
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul _ _ _ ha => exact Submodule.smul_mem _ _ ha
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mul _ _ _ _ ha hb =>
      have hab := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at hab
      refine Submodule.span_mono ?_ hab
      rintro _ ⟨_, ⟨x, i, j, rfl⟩, _, ⟨y, k, l, rfl⟩, rfl⟩
      exact ⟨x.append y, Fin.append i k, Fin.append j l,
        funext fun g => (gaugeMatrix_append_apply x y g i j k l).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, i, j, rfl⟩
    exact gaugeMatrix_regular x i j

end LabelledWord
end

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords
  OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Graded DG _root_.CategoryTheory

namespace LabelledWord
universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {h : PhaseMode} {V W : Type}

def representation (x : LabelledWord h V) : MatrixModule (gaugeGroup h V) where
  indices := x.cols
  matrixRep := x.mat

def wordRepresentations (h : PhaseMode) (L : SlotSystem J) :
    MatrixLabels L (wordCoordinates h) where
  Label a := LabelledWord h (L.slotsAt a)
  tag f x := x.part (L.loc f)
  tag_id x := x.part_total _ id L.loc_id
  tag_comp f g x := x.part_comp _ _ _ (L.loc_comp f g)
  unique_of_empty ha := by
    have := L.empty_of_empty ha
    exact ⟨inferInstance⟩
  matrixModule x := x.representation
  col f x := (x.subword (L.loc f)).col
  col_id {a} {x} i := part_totalP ⟨x, i⟩ _ id L.loc_id
  col_comp f g x i := part_compP ⟨x, i⟩ _ _ _ (L.loc_comp f g)
  col_active hf x := (x.subword _).col_bijective fun v => by rw [L.loc_active hf]; simp
  col_cuts c x := (x.subword _).cols_bijective (x.subword _) (L.cuts c)
  col_blank ha x := by
    have := L.empty_of_empty ha
    rw [Subsingleton.elim x LabelledWord.empty]
    exact ⟨empty_cols_unique⟩
  m_active {a b f} hf g x i j :=
    ((x.subword (L.loc f)).gaugeMatrix_total (fun v => by rw [L.loc_active hf]; simp)
      (L.pull hf g) g
      (fun v w h => congrArg g (Option.some.inj ((L.loc_active hf v).symm.trans h))) i j).symm
  m_cuts {a l r p q} c g x i j :=
    (x.subword (L.loc p)).gaugeMatrix_split (x.subword (L.loc q)) (L.cuts c)
      g (L.part c.fst g) (L.part c.snd g)
      (fun v w h => congrArg g ((L.loc_projects c.fst v w).mp h))
      (fun v w h => congrArg g ((L.loc_projects c.snd v w).mp h)) i j

def Subword.push {V' W' : Type} {x : LabelledWord h V} {y : LabelledWord h W} {f : V → Option W}
    (p : Subword x f y)
    (i : V → V') (j : W → W') (g : V' → Option W')
    (e : ∀ v, g (i v) = (f v).map j) :
    Subword (x.push i) g (y.push j) where
  pick := p.pick
  strict := p.strict
  orientation := p.orientation
  loc a := (e _).trans (congrArg (Option.map j) (p.loc a))
  cover a h := p.cover a fun n => h ((e _).trans (congrArg (Option.map j) n))

variable {L M : SlotSystem J}

def wordRepresentationsPush (h : PhaseMode) (u : L.Hom M) :
    MatrixLabels.Hom u (wordRepresentations h L) (wordRepresentations h M) where
  app a x := push x (u.app a)
  natural f x :=
    ((subword x (L.loc f)).push _ _ _ (u.natural f)).eq.symm
  idx x := Equiv.refl (cols x)
  col f x i :=
    ((subword x (L.loc f)).push _ _ _ (u.natural f)).eqP i
  m _ _ _ _ := rfl

def wordRepresentationsErase (h : PhaseMode) (L : SlotSystem J) :
    MatrixLabels.Hom (SlotSystem.id L) (wordRepresentations h L) (wordRepresentations .bare L) where
  app _ := erase
  natural f x := (part_erase x (L.loc f)).symm
  idx x := Equiv.refl (cols x)
  col f x i := (subword x (L.loc f)).erase.eqP i
  m g x i j := congrArg (fun a => a i j) (gaugeMatrix_erase x g)

variable {a b c : J}

theorem tag_active (L : SlotSystem J) {f : a ⟶ b} (hf : Active f)
    (x : LabelledWord h (L.slotsAt a)) :
    (wordRepresentations h L).tag f x = x.push (L.targetSlot hf) :=
  part_total x _ _ (L.loc_active hf)

theorem tag_empty (h : PhaseMode) (L : SlotSystem J) (f : a ⟶ b) :
    (wordRepresentations h L).tag f empty = empty :=
  part_empty _

variable (L : SlotSystem J) {p : a ⟶ b} {q : a ⟶ c}

theorem Subword.tag_eq {x : LabelledWord h (L.slotsAt a)} {y : LabelledWord h (L.slotsAt b)}
    (e : Subword x (L.loc p) y) :
    (wordRepresentations h L).tag p x = y :=
  e.eq

theorem Subword.col_eq {x : LabelledWord h (L.slotsAt a)} {y : LabelledWord h (L.slotsAt b)}
    (e : Subword x (L.loc p) y) (i : x.cols) :
    (wordRepresentations h L).col p (s := x) i =
      (wordRepresentations h L).transportIndex (e.tag_eq L).symm (e.col i) := by
  let P := wordRepresentations h L
  apply P.index_injective
  exact (e.eqP i).trans (P.index_cast (e.tag_eq L).symm _).symm

def assemble (d : Cuts p q) (y : LabelledWord h (L.slotsAt b)) (z : LabelledWord h (L.slotsAt c)) :
    LabelledWord h (L.slotsAt a) :=
  (y.push (L.sourceSlot d.fst)).append (z.push (L.sourceSlot d.snd))

def assembleL (d : Cuts p q) (y : LabelledWord h (L.slotsAt b)) (z : LabelledWord h (L.slotsAt c)) :
    Subword (assemble L d y z) (L.loc p) y :=
  Subword.left _ _ _ _ _ (L.loc_sourceSlot _) (L.disjoint d.flip)

def assembleR (d : Cuts p q) (y : LabelledWord h (L.slotsAt b)) (z : LabelledWord h (L.slotsAt c)) :
    Subword (assemble L d y z) (L.loc q) z :=
  Subword.right _ _ _ _ _ (L.disjoint d) (L.loc_sourceSlot _)

theorem assembleL_col (d : Cuts p q) (y : LabelledWord h (L.slotsAt b))
    (z : LabelledWord h (L.slotsAt c))
    (i : y.cols) (j : z.cols) :
    (assembleL L d y z).col (Fin.append i j) = i :=
  Subword.left_col _ _ _ _ _ i j

theorem assembleR_col (d : Cuts p q) (y : LabelledWord h (L.slotsAt b))
    (z : LabelledWord h (L.slotsAt c))
    (i : y.cols) (j : z.cols) :
    (assembleR L d y z).col (Fin.append i j) = j :=
  Subword.right_col _ _ _ _ _ i j

theorem tag_surjective (h : PhaseMode) (d : Cuts p q) :
    Surjective (fun x => ((wordRepresentations h L).tag p x, (wordRepresentations h L).tag q x)) :=
  fun (y, z) => ⟨assemble L d y z, Prod.ext ((assembleL L d y z).tag_eq L)
    ((assembleR L d y z).tag_eq L)⟩

end LabelledWord

end

end OAI.CategoryTheory.GroupoidCoefficients
