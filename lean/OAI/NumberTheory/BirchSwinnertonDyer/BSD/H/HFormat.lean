module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

/-!
# Placed array formats

Based on `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Format`. Tuple indexing definitionally
compatible with product and re-grouping of points, useful also for
restriction/kernel lemmas. A tuple has one coordinate per point, given by
quotient by an equivalence relation. Any two tuples differ finitely, tuple
equality is detected by jointly checking all points, and coordinates can
be spliced together freely across any cut. Equivalently, fixing a tuple,
the set of tuples is the restricted product of the sets of coordinates
based at the fixed tuple.

For ordinary finite, nonempty arrays this is precisely a Cartesian product
of finite alphabets, all but finitely many trivial. But we allow empty, and
infinite e.g. for pressures on infinite arrays.
-/

/-- A format over places `P` and tuple type `I`. -/
@[ext]
structure Format (P I : Type*) where
  agrees : P → I → I → Prop
  equivalence (p : P) : Equivalence (agrees p)
  sep {i j} : (∀ p, agrees p i j) → i = j
  exists_mix (s : Set P) (i j) :
    ∃ k, (∀ p ∈ s, agrees p k i) ∧ (∀ p ∉ s, agrees p k j)
  finite (i j) : {p | ¬ agrees p i j}.Finite

namespace Format

variable {P Q I J K : Type*}

section
variable (F : Format P I)

theorem refl (p : P) (i : I) : F.agrees p i i := (F.equivalence p).refl i

theorem symm {p : P} {i j} (h : F.agrees p i j) : F.agrees p j i :=
  (F.equivalence p).symm h

theorem trans {p : P} {i j k} (h : F.agrees p i j) (h' : F.agrees p j k) :
    F.agrees p i k := (F.equivalence p).trans h h'

/-- Sets containing all positions with nontrivial alphabet -/
def On (t : Set P) : Prop := ∀ p ∉ t, ∀ i j, F.agrees p i j

def support : Set P := {p | ¬ ∀ i j, F.agrees p i j}

theorem on_iff {t} : F.On t ↔ F.support ⊆ t := by
  simp only [Set.subset_def, support, _root_.Set.mem_ofPred_eq, On]
  exact forall_congr' fun _ => not_imp_comm

theorem on_support : F.On F.support := F.on_iff.mpr le_rfl

theorem finite_support [Finite I] : F.support.Finite := by
  simpa [support, ← _root_.Set.ofPred_exists] using
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => F.finite i j)

/-- Splice, taking from `i` on `s` and `j` elsewhere. -/
def mix (s : Set P) (i j : I) : I := (F.exists_mix s i j).choose

theorem mix_in {s} {p} (h : p ∈ s) {i j} : F.agrees p (F.mix s i j) i :=
  (F.exists_mix s i j).choose_spec.1 p h

theorem mix_out {s} {p} (h : p ∉ s) {i j} : F.agrees p (F.mix s i j) j :=
  (F.exists_mix s i j).choose_spec.2 p h

theorem eq_mix {s i j k} (h : ∀ p ∈ s, F.agrees p k i)
    (g : ∀ p ∉ s, F.agrees p k j) : k = F.mix s i j := by
  refine F.sep fun p => ?_
  by_cases hp : p ∈ s
  · exact F.trans (h p hp) (F.symm (F.mix_in hp))
  · exact F.trans (g p hp) (F.symm (F.mix_out hp))

@[simp]
theorem mix_self (s i) : F.mix s i i = i :=
  (F.eq_mix (fun _ _ => F.refl ..) (fun _ _ => F.refl ..)).symm

@[simp]
theorem mix_mix (s i j) :
    F.mix s (F.mix s i j) (F.mix s j i) = i :=
  (F.eq_mix (fun _ h => F.symm (F.mix_in h))
    (fun _ h => F.symm (F.mix_out h))).symm

/-- The alphabet at one point -/
def Class (p : P) : Type _ := Quotient (⟨_, F.equivalence p⟩ : Setoid I)

instance [Finite I] (p : P) : Finite (F.Class p) := by unfold Class; infer_instance

/-- Coordinate map -/
def coord (p : P) : I → F.Class p := Quotient.mk _

instance [h : Nonempty I] (p : P) : Nonempty (F.Class p) := h.map (F.coord p)

theorem coord_surjective (p : P) : Function.Surjective (F.coord p) :=
  Quotient.mk_surjective

@[simp]
theorem coord_eq {p i j} : F.coord p i = F.coord p j ↔ F.agrees p i j :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- Function depends only on coordinate at `p` -/
def Local (p : P) {A : Sort*} (f : I → A) : Prop :=
  ∀ ⦃i j⦄, F.agrees p i j → f i = f j

/-- Pointwise map of tuples -/
def Morph (G : Format P J) (f : I → J) : Prop :=
  ∀ ⦃p i j⦄, F.agrees p i j → G.agrees p (f i) (f j)

theorem coord_local (p) : F.Local p (F.coord p) := fun _ _ h => F.coord_eq.mpr h

end

variable {F : Format P I} {G : Format P J}

theorem Local.mix_in {p} {A : Sort*} {f} (h : F.Local p (A := A) f)
    {s} (hp : p ∈ s) {i j} : f (F.mix s i j) = f i :=
  h (F.mix_in hp)

theorem Local.mix_out {p} {A : Sort*} {f} (h : F.Local p (A := A) f)
    {s} (hp : p ∉ s) {i j} : f (F.mix s i j) = f j :=
  h (F.mix_out hp)

theorem Morph.mix {f} (h : F.Morph G f) (s i j) :
    f (F.mix s i j) = G.mix s (f i) (f j) :=
  G.eq_mix (fun _ hp => h (F.mix_in hp)) (fun _ hp => h (F.mix_out hp))

theorem On.mono {t t'} (h : F.On t) (g : t ⊆ t') : F.On t' :=
  fun p hp => h p (mt (@g p) hp)

namespace On

theorem inject {t} (h : F.On t) :
    Function.Injective (fun i (p : t) => F.coord p i) := by
  intro i j he
  exact F.sep fun p => by
    by_cases hp : p ∈ t
    · exact F.coord_eq.mp (congrFun he ⟨p,hp⟩)
    · exact h p hp i j

end On

theorem surject (F : Format P I) {t : Set P} [Nonempty I] (ht : t.Finite) :
    Function.Surjective (fun i (p : t) => F.coord p i) := by
  induction t, ht using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨Classical.ofNonempty, funext fun p => p.2.elim⟩
  | @insert p t hp _ ih =>
    intro g
    obtain ⟨i,hi⟩ := ih (fun q => g ⟨q, Set.mem_insert_of_mem p q.2⟩)
    obtain ⟨j,hj⟩ := F.coord_surjective p (g ⟨p,Set.mem_insert _ _⟩)
    refine ⟨F.mix t i j, funext ?_⟩
    rintro ⟨q,rfl|hq⟩
    · exact (F.coord_local q |>.mix_out hp).trans hj
    · exact (F.coord_local q |>.mix_in hq).trans (congrFun hi ⟨q,hq⟩)

/-- Cartesian product description -/
def On.equiv [Nonempty I] {t} (h : F.On t) (ht : t.Finite) :
    I ≃ ((p : t) → F.Class p) :=
  Equiv.ofBijective _ ⟨h.inject,F.surject ht⟩

@[simp]
theorem On.equiv_apply [Nonempty I] {t} (h : F.On t) (ht) (i p) :
    h.equiv ht i p = F.coord p i := rfl

/-- Single leg -/
def leg (p : P) (I : Type*) : Format P I where
  agrees q i j := p = q → i = j
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h g e => (h e).trans (g e)⟩
  sep h := h p rfl
  exists_mix s i j := by
    by_cases hp : p ∈ s
    · exact ⟨i, fun _ _ _ => rfl, by rintro _ h rfl; exact (h hp).elim⟩
    · exact ⟨j, by rintro _ h rfl; exact (hp h).elim, fun _ _ _ => rfl⟩
  finite _ _ := (Set.finite_singleton p).subset fun q h =>
    (of_not_not fun hp => h (fun e => (hp e.symm).elim))

@[simp]
theorem leg_agrees {p q : P} {i j : I} :
    (leg p I).agrees q i j ↔ (p = q → i = j) := Iff.rfl

theorem leg_on {p : P} {t} (hp : p ∈ t) (I : Type*) : (leg p I).On t := by
  rintro q h _ _ rfl; exact (h hp).elim

/-- Trivial, e.g. tuple type Unit -/
def tiny (P I : Type*) [Subsingleton I] : Format P I where
  agrees _ _ _ := True
  equivalence _ := ⟨fun _ => True.intro, fun _ => True.intro, fun _ _ => True.intro⟩
  sep _ := Subsingleton.elim ..
  exists_mix _ i _ := ⟨i, by simp⟩
  finite _ _ := by simp

@[simp]
theorem tiny_agrees [Subsingleton I] (p : P) (i j : I) : (tiny P I).agrees p i j := trivial

instance [Subsingleton I] : Subsingleton (Format P I) := by
  constructor; intro F G; ext p i j; cases Subsingleton.elim i j
  exact iff_of_true (F.refl ..) (G.refl ..)

/-- Binary product -/
def prod (F : Format P I) (G : Format P J) : Format P (I × J) where
  agrees p a b := F.agrees p a.1 b.1 ∧ G.agrees p a.2 b.2
  equivalence _ :=
    ⟨fun _ => ⟨F.refl .., G.refl ..⟩,
     fun h => ⟨F.symm h.1,G.symm h.2⟩,
     fun h k => ⟨F.trans h.1 k.1,G.trans h.2 k.2⟩⟩
  sep h := Prod.ext (F.sep fun p => (h p).1) (G.sep fun p => (h p).2)
  exists_mix s a b :=
    ⟨(F.mix s a.1 b.1,G.mix s a.2 b.2),
     fun _ hp => ⟨F.mix_in hp,G.mix_in hp⟩,
     fun _ hp => ⟨F.mix_out hp,G.mix_out hp⟩⟩
  finite i j :=
    ((F.finite i.1 j.1).union (G.finite i.2 j.2)).subset fun _ h => not_and_or.mp h

@[simp]
theorem prod_agrees {p a b} :
    (F.prod G).agrees p a b ↔ F.agrees p a.1 b.1 ∧ G.agrees p a.2 b.2 := Iff.rfl

theorem morph_fst : (F.prod G).Morph F Prod.fst := fun _ _ _ h => h.1
theorem morph_snd : (F.prod G).Morph G Prod.snd := fun _ _ _ h => h.2

@[simp]
theorem prod_mix (s a b) :
    (F.prod G).mix s a b = (F.mix s a.1 b.1,G.mix s a.2 b.2) :=
  Prod.ext (morph_fst.mix s a b) (morph_snd.mix s a b)

theorem On.prod {t} (h : F.On t) (g : G.On t) : (F.prod G).On t :=
  fun _ hp _ _ => ⟨h _ hp ..,g _ hp ..⟩

section
variable {L : Type*} [Finite L] {ι : L → Type*}

/-- Finite family product -/
def pi (F : ∀ l, Format P (ι l)) : Format P (∀ l, ι l) where
  agrees p a b := ∀ l, (F l).agrees p (a l) (b l)
  equivalence _ :=
    ⟨fun _ l => (F l).refl ..,
     fun h l => (F l).symm (h l),
     fun h g l => (F l).trans (h l) (g l)⟩
  sep h := funext fun l => (F l).sep fun p => h p l
  exists_mix s a b :=
    ⟨fun l => (F l).mix s (a l) (b l),
     fun _ hp l => (F l).mix_in hp,
     fun _ hp l => (F l).mix_out hp⟩
  finite a b := by
    simpa only [not_forall, _root_.Set.ofPred_exists] using
      Set.finite_iUnion fun l => (F l).finite (a l) (b l)

@[simp]
theorem pi_agrees {F : ∀ l, Format P (ι l)} {p a b} :
    (pi F).agrees p a b ↔ ∀ l, (F l).agrees p (a l) (b l) := Iff.rfl

theorem morph_apply {F : ∀ l, Format P (ι l)} (l) :
    (pi F).Morph (F l) (fun a => a l) := fun _ _ _ h => h l

@[simp]
theorem pi_mix {F : ∀ l, Format P (ι l)} (s a b l) :
    (pi F).mix s a b l = (F l).mix s (a l) (b l) :=
  (morph_apply l).mix ..

theorem pi_on {F : ∀ l, Format P (ι l)} {t} (h : ∀ l, (F l).On t) :
    (pi F).On t := fun _ hp _ _ l => h l _ hp ..

/-- Family of legs at indicated positions -/
def legs (x : L → P) : Format P (∀ l, ι l) := pi (fun l => leg (x l) (ι l))

@[simp]
theorem legs_agrees {x : L → P} {a b : ∀ l, ι l} {p} :
    (legs x).agrees p a b ↔ ∀ l, x l = p → a l = b l := Iff.rfl

theorem legs_on {x : L → P} {t} (h : ∀ l, x l ∈ t) :
    (legs (ι := ι) x).On t := pi_on fun l => leg_on (h l) _

end

/-- Relocate all points (grouping coincident images). -/
def map (F : Format P I) (f : P → Q) : Format Q I where
  agrees q i j := ∀ p, f p = q → F.agrees p i j
  equivalence _ :=
    ⟨fun _ _ _ => F.refl ..,
     fun h _ e => F.symm (h _ e),
     fun h g _ e => F.trans (h _ e) (g _ e)⟩
  sep h := F.sep fun _ => h _ _ rfl
  exists_mix s i j :=
    ⟨F.mix (f ⁻¹' s) i j,
     by rintro _ hp p rfl; exact F.mix_in hp,
     by rintro _ hp p rfl; exact F.mix_out hp⟩
  finite i j := by
    apply ((F.finite i j).image f).subset
    intro q h
    obtain ⟨p,h⟩ := not_forall.mp h
    exact ⟨p,(Classical.not_imp.mp h).2,(Classical.not_imp.mp h).1⟩

@[simp]
theorem map_agrees {f : P → Q} {q i j} :
    (F.map f).agrees q i j ↔ ∀ p, f p = q → F.agrees p i j := Iff.rfl

@[simp]
theorem map_mix (f : P → Q) (s i j) :
    (F.map f).mix s i j = F.mix (f ⁻¹' s) i j := by
  symm
  apply eq_mix
  · rintro _ hp _ rfl; exact F.mix_in hp
  · rintro _ hp _ rfl; exact F.mix_out hp

@[simp]
theorem map_id (F : Format P I) : F.map id = F := by ext; simp

@[simp]
theorem map_map {R : Type*} (f : P → Q) (g : Q → R) :
    (F.map f).map g = F.map (fun p => g (f p)) := by
  ext
  exact ⟨fun h p e => h _ e p rfl, by rintro h _ e p rfl; exact h p e⟩

@[simp]
theorem map_prod (f : P → Q) :
    (F.prod G).map f = (F.map f).prod (G.map f) := by ext; simp [forall_and]

@[simp]
theorem map_leg (p : P) (I : Type*) (f : P → Q) :
    (leg p I).map f = leg (f p) I := by
  ext
  exact ⟨fun h e => h p e rfl, by rintro h _ e rfl; exact h e⟩

@[simp]
theorem map_pi {L : Type*} [Finite L] {ι : L → Type*}
    (F : ∀ l, Format P (ι l)) (f : P → Q) :
    (pi F).map f = pi (fun l => (F l).map f) := by
  ext
  exact ⟨fun h l p e => h p e l, fun h p e l => h l p e⟩

@[simp]
theorem map_legs {L : Type*} [Finite L] {ι : L → Type*}
    (x : L → P) (f : P → Q) :
    (legs (ι := ι) x).map f = legs (fun l => f (x l)) := by simp [legs]

theorem On.map {t s} {f : P → Q} (h : F.On t) (hf : Set.MapsTo f t s) :
    (F.map f).On s := by
  rintro _ hp _ _ p rfl; exact h p (mt (@hf p) hp) ..

theorem Morph.map {u} (h : F.Morph G u) (f : P → Q) :
    (F.map f).Morph (G.map f) u := fun _ _ _ e _ g => h (e _ g)

theorem Local.map {A : Sort*} {x : P} {u} (h : F.Local x (A := A) u)
    (f : P → Q) : (F.map f).Local (f x) u := fun _ _ e => h (e _ rfl)

/-- Separability across points via the rank-one equations for every cut.
In multiplicative fields, on finite tuples or finite support this means
exactly a product of local factors and a scalar (`Sep.factor` below).
Use `ASep` in additive groups (e.g. scores). -/
@[to_additive ASep /-- Additive separability across points, e.g. a sum of scores on legs. -/]
def Sep (F : Format P I) {R : Type*} [CommMonoid R] (u : I → R) : Prop :=
  ∀ s i j, u (F.mix s i j) * u (F.mix s j i) = u i * u j

section
variable {R : Type*} [CommMonoid R]

@[to_additive]
theorem Sep.mul {u v : I → R} (h : F.Sep u) (g : F.Sep v) :
    F.Sep (fun i => u i * v i) := by
  intro s i j
  rw [mul_mul_mul_comm, h, g, mul_mul_mul_comm]

@[to_additive Local.asep]
theorem Local.sep {p} {u : I → R} (h : F.Local p u) : F.Sep u := by
  intro s i j
  by_cases hp : p ∈ s
  · rw [h.mix_in hp, h.mix_in hp]
  · rw [h.mix_out hp, h.mix_out hp, mul_comm]

@[to_additive]
theorem Sep.const (a : R) : F.Sep (fun _ => a) := fun _ _ _ => rfl

@[to_additive]
theorem Sep.comp {u : J → R} (h : G.Sep u) (f) (hf : F.Morph G f) :
    F.Sep (fun i => u (f i)) := by
  intro s i j; dsimp only; rw [hf.mix,hf.mix,h]

@[to_additive]
theorem Sep.map {u : I → R} (h : F.Sep u) (f : P → Q) : (F.map f).Sep u := by
  intro s i j; rw [map_mix,map_mix,h]

@[to_additive]
theorem Sep.prod {α : Type*} {s : Finset α} {u : α → I → R}
    (h : ∀ a ∈ s, F.Sep (u a)) :
    F.Sep (fun i => ∏ a ∈ s, u a i) := by
  intro t i j
  simpa only [← Finset.prod_mul_distrib] using Finset.prod_congr
    (s₁ := s) rfl (fun a ha => h a ha t i j)

@[to_additive]
theorem Sep.congr {u v : I → R} (h : F.Sep u) (e : ∀ i, u i = v i) :
    F.Sep v := funext e ▸ h

@[to_additive]
theorem Sep.fst {u : I → R} (h : F.Sep u) :
    (F.prod G).Sep (fun z => u z.1) := h.comp _ morph_fst

@[to_additive]
theorem Sep.snd {u : J → R} (h : G.Sep u) :
    (F.prod G).Sep (fun z => u z.2) := h.comp _ morph_snd
end

/-- Equality test of pointwise maps -/
theorem Sep.delta {R : Type*} [CommMonoidWithZero R] [DecidableEq J]
    (f g) (hf : F.Morph G f) (hg : F.Morph G g) :
    F.Sep (fun i => if f i = g i then (1:R) else 0) := by
  intro s i j
  dsimp only
  rw [hf.mix,hf.mix,hg.mix,hg.mix]
  simp only [ite_mul, one_mul, zero_mul, ← ite_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨h,e⟩
    exact ⟨by simpa using congrArg₂ (G.mix s) h e, by simpa using congrArg₂ (G.mix s) e h⟩
  · rintro ⟨h,e⟩; rw [h,e]; exact ⟨rfl,rfl⟩

/-- Contraction preserves separation (no fields needed). Applies to
composition of kernels by preceding with `comp` and `mul`. -/
theorem Sep.sum_right {R : Type*} [CommSemiring R] [Fintype J]
    {u : I × J → R} (h : (F.prod G).Sep u) :
    F.Sep (fun i => ∑ j, u (i,j)) := by
  intro s i i'
  simp only [Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
  let e : J × J ≃ J × J :=
    { toFun := fun a => (G.mix s a.1 a.2, G.mix s a.2 a.1)
      invFun := fun a => (G.mix s a.1 a.2, G.mix s a.2 a.1)
      left_inv := by intro a; simp
      right_inv := by intro a; simp }
  exact Eq.symm (Fintype.sum_equiv e _ _ fun a => by
    simpa [e] using (h s (i,a.2) (i',a.1)).symm)

theorem local_shot (F : Format P I) (p : P) (b : I) :
    F.Local p (fun i => F.mix {p} i b) := by
  rintro i j h
  apply eq_mix
  · rintro _ rfl
    exact F.trans (F.mix_in (Set.mem_singleton _)) h
  · exact fun _ h => F.mix_out h

/-- Normalized separated function is product of local factors -/
@[to_additive /-- Normalized additively separated function is sum of local factors -/]
theorem Sep.normalized {R : Type*} [CommMonoid R] {u : I → R} (h : F.Sep u)
    (b) (hb : u b = 1) (s : Finset P) (i)
    (hi : ∀ p ∉ s, F.agrees p i b) :
    u i = ∏ p ∈ s, u (F.mix {p} i b) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    rw [F.sep (fun p => hi p (by simp)),hb,Finset.prod_empty]
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have H := h {p} i b
    rw [hb,mul_one] at H
    rw [← H, ih (F.mix _ b i)]
    · apply congrArg
      refine Finset.prod_congr rfl fun q hq => ?_
      have he : q ∉ ({p} : Set P) := fun e => hp ((Set.mem_singleton_iff.mp e) ▸ hq)
      exact congrArg u (F.local_shot _ _ (F.mix_out he))
    · intro q hq
      by_cases he : q = p
      · exact F.mix_in (Set.mem_singleton_iff.mpr he)
      · exact F.trans (F.mix_out (mt Set.mem_singleton_iff.mp he)) (hi _ (by simp [he,hq]))

theorem Sep.factor {R : Type*} [CommGroupWithZero R] {u : I → R} (h : F.Sep u)
    (b) (hb : u b ≠ 0) (s : Finset P) (i)
    (hi : ∀ p ∉ s, F.agrees p i b) :
    u i = u b * ∏ p ∈ s, ((u b)⁻¹ * u (F.mix {p} i b)) := by
  have e := ((Sep.const (u b)⁻¹).mul h).normalized b (inv_mul_cancel₀ hb) s i hi
  rw [← e, mul_inv_cancel_left₀ hb]

theorem ASep.factor {R : Type*} [AddCommGroup R] {u : I → R} (h : F.ASep u)
    (b) (s : Finset P) (i)
    (hi : ∀ p ∉ s, F.agrees p i b) :
    u i = u b + ∑ p ∈ s, (-u b + u (F.mix {p} i b)) := by
  have e := ((ASep.const (-u b)).add h).normalized b (neg_add_cancel _) s i hi
  rw [← e, add_neg_cancel_left]

end Format
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
