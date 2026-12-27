module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Array
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.EntropyLaw


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open Filter Topology

open Classical in
/-- Read a score off a family, with 0 fallback. -/
def read {L : Type*} [CompleteLattice L] (f : ℝ → L) : Score L :=
  if h : ∃ g : Score L, g.level = f then h.choose else 0

section

variable {L : Type*} [CompleteLattice L]

lemma read_eq (f : Score L) : read f.level = f := by
  have h : ∃ g : Score L, g.level = f.level := ⟨f,rfl⟩
  rw [read, _root_.dite_eq_left h]
  exact Score.level_injective h.choose_spec

variable [MetricSpace L] [LengthLattice L]

lemma eq_by_size {a b : L} (h : a ≤ b) (g : size b ≤ size a) : a = b :=
  h.eq_or_lt.resolve_right fun n => g.not_gt (size_strictMono n)

lemma level_read (f : ℝ → L) (h : Antitone f)
    (hc : ∀ t, ContinuousWithinAt (size ∘ f) (Set.Iio t) t)
    (l : ∃ t, f t = ⊤) (u : ∃ t, f t = ⊥) :
    (read f).level = f := by
  let S : Score L :=
    { level := f
      left t := eq_by_size (le_iInf₂ fun _ ht => h ht.le)
        (ge_of_tendsto (hc t) (mem_of_superset self_mem_nhdsWithin
          (fun _ ht => size_strictMono.monotone (iInf₂_le _ ht))))
      exhaustive := by
        obtain ⟨t, ht⟩ := l
        exact top_unique (ht.ge.trans (le_iSup _ t))
      separates := by
        obtain ⟨t, ht⟩ := u
        exact bot_unique ((iInf_le _ t).trans ht.le) }
  exact congrArg Score.level (read_eq S)

namespace Blueprint

variable (P : Blueprint)

def flags (f : P.U → L) (x : P.F) := read (f ∘ P.level x)

structure HasFlags (f : P.U → L) : Prop where
  anti (x : P.F) : Antitone (f ∘ P.level x)
  lengths (x : P.F) (t) :
    size (f (P.level x t)) = size (⊤ : L) * P.one (P.level x t)

def lo (x : P.F) := (P.level_full x).choose
def hi (x : P.F) := (P.level_empty x).choose

namespace HasFlags

variable {P} {f : P.U → L} (h : P.HasFlags f) (x : P.F)
include h

lemma full : f (P.level x (P.lo x)) = ⊤ :=
  eq_by_size le_top (by rw [h.lengths, lo, (P.level_full x).choose_spec, mul_one])

lemma empty : f (P.level x (P.hi x)) = ⊥ :=
  (eq_by_size bot_le (by rw [h.lengths, hi, (P.level_empty x).choose_spec, mul_zero, size_bot])).symm

lemma level (t) : (P.flags f x).level t = f (P.level x t) := by
  refine congrFun (level_read _ (h.anti x) ?_ ⟨_, h.full x⟩ ⟨_, h.empty x⟩) t
  simpa only [Function.comp_def, h.lengths] using
    fun t => (P.level_left x t).const_mul (size (⊤ : L))


lemma lo_le : Score.const (P.lo x) ≤ P.flags f x := by
  rw [Score.const_le_iff, h.level, h.full]

lemma le_hi : P.flags f x ≤ Score.const (P.hi x) := by
  rw [Score.le_const_iff]
  apply bot_unique
  exact ((P.flags f x).strict_le_level _).trans ((h.level ..).trans (h.empty x)).le

lemma bounded : (P.flags f x).Bounded :=
  ⟨_, _, h.lo_le x, h.le_hi x⟩

end HasFlags
end Blueprint
end

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Interpretation of labels as cuts. -/
structure Model (P : Blueprint) (A : Type) (X : C) where
  val : P.Label A → Subobject X

/-- No torsion on an object. -/
def Free (X : C) : Prop :=
  ∀ n : ℕ, n ≠ 0 → Mono (n • 𝟙 X)

variable {P : Blueprint} {A A' : Type} {X : C}

instance : CoeFun (Model P A X) (fun _ => P.Label A → Subobject X) := ⟨Model.val⟩

namespace Model

variable (M : Model P A X)

def rename (f : A' → A) : Model P A' X := ⟨M ∘ Lab.rename f⟩

omit [Abelian C] in
@[simp] lemma rename_apply (f : A' → A) (l) : M.rename f l = M (l.rename f) := rfl

def one (i : A) (l : P.U) := M (.one i l)

variable [Length C] [Length.Complete C]

def flags (k : A × P.F) : Score (Subobject X) :=
  P.flags (M.one k.1) k.2


def HasFlags : Prop := ∀ i, P.HasFlags (M.one i)

/-- Prescriptions apart from the entropy inequality. -/
structure Laws : Prop where
  lengths (l) : size (M l) = len X * P.fraction l
  anti (i : A) (x : P.F) : Antitone (M.one i ∘ P.level x)
  square {D : Type} [Finite D] (f : D ↪ A) {l m i s : P.Label D} : P.sq l m i s →
    Square (M (l.rename f)) (M (m.rename f)) (M (i.rename f)) (M (s.rename f))

/-- Also spectator and rationality (in rational mode). -/
structure Valid : Prop extends M.Laws where
  spectator (l : P.Label A) {I : Type} [Finite I] (a : Fml (P.Label A) I) :
    Disjoint l.axes a.axes →
      size (PCut.copies I (M l) ⊓ a.eval M) = size (a.eval M) * P.fraction l
  free : P.rational → Free X

structure Legal : Prop extends M.Valid where
  entropy : EntropyLaw M.flags

def Exchange : Prop :=
  ∀ {I : Type} [Finite I] (a : Fml (P.Label A) I) (σ : Equiv.Perm A),
    size (a.eval (M.rename σ)) = size (a.eval M)

structure Balanced : Prop extends M.Legal where
  exchange : M.Exchange

/-- Independence for arbitrary PP cuts on disjoint sets of axes.
This normalization is for models of length 1. -/
def Pure : Prop :=
  ∀ {I J : Type} [Finite I] [Finite J] (a : Fml (P.Label A) I) (b : Fml (P.Label A) J),
    Disjoint a.axes b.axes →
      size (PCut.box (a.eval M) (b.eval M)) = size (a.eval M) * size (b.eval M)


@[simp] lemma rename_flags (f : A' → A) (k) :
    (M.rename f).flags k = M.flags (f k.1, k.2) := rfl

omit [Length C] [Length.Complete C] in
lemma eval_rename {I : Type} [Finite I] (a : Fml (P.Label A') I) (f : A' → A) :
    a.eval (M.rename f) = (a.map (Lab.rename f)).eval M :=
  (a.eval_map (Lab.rename f) M).symm

variable {M}

lemma Laws.hasFlags (h : M.Laws) : M.HasFlags :=
  fun i => ⟨h.anti i, fun x t => by
    rw [one, size_top, h.lengths, P.fraction_one]⟩

lemma HasFlags.level (h : M.HasFlags) (k) (t) :
    (M.flags k).level t = M (.one k.1 (P.level k.2 t)) :=
  (h k.1).level k.2 t

lemma HasFlags.lo_le (h : M.HasFlags) (k) :
    Score.const (P.lo k.2) ≤ M.flags k :=
  (h k.1).lo_le k.2

lemma HasFlags.le_hi (h : M.HasFlags) (k) :
    M.flags k ≤ Score.const (P.hi k.2) :=
  (h k.1).le_hi k.2

lemma HasFlags.bounded (h : M.HasFlags) (k) : (M.flags k).Bounded :=
  (h k.1).bounded k.2

lemma HasFlags.rename (h : M.HasFlags) (f : A' → A) :
    (M.rename f).HasFlags := fun i => h (f i)

lemma Legal.entropy_rename (h : M.Legal) (f : A' → A) :
    EntropyLaw (M.rename f).flags :=
  h.entropy.reindex (Prod.map f id)


namespace Valid

omit [Length.Complete C]

lemma lengths_rename (h : M.Valid) (f : A' → A) (l : P.Label A') (hf : l.axes.InjOn f) :
    size (M.rename f l) = len X * P.fraction l := by
  rw [rename_apply, h.lengths, P.fraction_rename_of_injOn f l hf]

lemma square_rename (h : M.Valid) (f : A' → A) {D : Type} [Finite D] (p : D ↪ A')
    (hf : Function.Injective (f ∘ p))
    {l m i s : P.Label D} (sq : P.sq l m i s) :
    Square (M.rename f (l.rename p)) (M.rename f (m.rename p))
      (M.rename f (i.rename p)) (M.rename f (s.rename p)) := by
  simp only [rename_apply, Lab.rename_rename]
  exact h.square ⟨_, hf⟩ sq

lemma spectator_rename (h : M.Valid) (f : A' → A) (l : P.Label A')
    {I : Type} [Finite I] (a : Fml (P.Label A') I)
    (d : Disjoint l.axes a.axes) (hf : (l.axes ∪ a.axes).InjOn f) :
    size (PCut.copies I (M.rename f l) ⊓ a.eval (M.rename f)) =
      size (a.eval (M.rename f)) * P.fraction l := by
  rw [rename_apply, eval_rename, h.spectator,
    P.fraction_rename_of_injOn f l (hf.mono Set.subset_union_left)]
  rw [Lab.axes_rename, Fml.axes_map]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, he⟩
  obtain rfl := hf (.inr hj) (.inl hi) he
  exact Set.disjoint_left.mp d hi hj


lemma rename (h : M.Valid) {f : A' → A} (hf : Function.Injective f) :
    (M.rename f).Valid where
  lengths l := h.lengths_rename f l hf.injOn
  anti i := h.anti (f i)
  square p := h.square_rename f p (hf.comp p.injective)
  spectator l _ _ a d := h.spectator_rename f l a d hf.injOn
  free := h.free

end Valid

lemma Legal.rename (h : M.Legal) {f : A' → A} (hf : Function.Injective f) :
    (M.rename f).Legal := ⟨h.toValid.rename hf, h.entropy_rename _⟩

omit [Length.Complete C] in
lemma Exchange.size_rename (h : M.Exchange)
    {I : Type} [Finite I] (a : Fml (P.Label A') I) (f g : A' → A)
    (hf : a.axes.InjOn f) (hg : a.axes.InjOn g) :
    size (a.eval (M.rename f)) = size (a.eval (M.rename g)) := by
  obtain ⟨σ, e⟩ := agree_perm a.axes_finite f g hf hg
  rw [eval_rename, eval_rename, ← h _ σ, eval_rename, Fml.map_map]
  have : Lab.rename (U := P.U) (B := P.B) (K := P.K) σ ∘ Lab.rename f = Lab.rename (σ ∘ f) :=
    funext fun _ => Lab.rename_rename ..
  rw [this, a.map_axes_congr e]

end Model


namespace Free

variable {Y : C}

lemma natural (n : ℕ) (f : X ⟶ Y) : (n • 𝟙 X) ≫ f = f ≫ (n • 𝟙 Y) := by
  simp

lemma mono (h : Free Y) (f : X ⟶ Y) [Mono f] : Free X := by
  intro n hn
  have := h n hn
  have : Mono ((n • 𝟙 X) ≫ f) := by rw [natural]; infer_instance
  exact mono_of_mono _ f

lemma epi [Length C] (h : Free X) (f : X ⟶ Y) [Epi f] : Free Y := by
  intro n hn
  have := h n hn
  have := isIso_of_mono_of_len_le (n • 𝟙 X) le_rfl
  have : Epi (f ≫ (n • 𝟙 Y)) := by rw [← natural]; infer_instance
  have := epi_of_epi f (n • 𝟙 Y)
  have := isIso_of_epi_of_len_le (n • 𝟙 Y) le_rfl
  infer_instance

lemma biproduct {I : Type} [Finite I] {Y : I → C}
    (h : ∀ i, Free (Y i)) : Free (⨁ Y) := by
  intro n hn
  constructor
  intro _ _ _ e
  apply biproduct.hom_ext
  intro i
  have := h i n hn
  rw [← cancel_mono (n • 𝟙 (Y i)), Category.assoc, Category.assoc, ← natural,
    ← Category.assoc, ← Category.assoc, e]


lemma power (h : Free X) (I : Type) [Finite I] :
    Free (Power X I) :=
  biproduct (fun _ => h)

lemma torsionFree (h : Free X) : IsAddTorsionFree (FM.El X) := by
  have e (n : ℕ) (x : FM.El X) : FM.ap (n • 𝟙 X) x = n • x := by
    induction n with
    | zero => simp
    | succ n ih => simp [succ_nsmul, ih]
  constructor
  intro n hn x y hxy
  have := h n hn
  exact FM.injective_ap (n • 𝟙 X) (by rw [e, e]; exact hxy)

end Free


/-- Bundle only at existential interfaces. -/
structure Pack (P : Blueprint.{0}) (A : Type) where
  C : Type 1
  [cat : Category.{v} C]
  [ab : Abelian C]
  [length : Length C]
  [complete : Length.Complete C]
  X : C
  M : Model P A X

attribute [instance] Pack.cat Pack.ab Pack.length Pack.complete


/-- Input to purification. -/
def FiniteModels (P : Blueprint.{0}) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ m : Pack.{0} P (Fin n), m.M.Legal ∧ 0 < len m.X

/-- Target: normalized model with full independence. -/
def PureModel (P : Blueprint.{0}) : Prop :=
  ∃ m : Pack.{1} P ℕ, m.M.Balanced ∧ len m.X = 1 ∧ m.M.Pure

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
