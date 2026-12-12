import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.PUnit
import OAI.CategoryTheory.DG.SubstitutionSystem

/-!
A color consists of finitely many directed edges. Words in edges and marked generators describe
operations between colors.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open Function

/-- Pair of vertices. -/
@[ext] structure DirectedEdge (V : Type u) where
  src : V
  dst : V

@[simps]
def DirectedEdge.map {V : Type u} {V' : Type u'} (f : V → V') (a : DirectedEdge V) :
    DirectedEdge V' :=
  ⟨f a.src, f a.dst⟩

structure EdgeLabels (V : Type u) where
  Label : Type
  [monoid : Monoid Label]
  fits (l : Label) (from_ into : DirectedEdge V) : Prop
  one (a : DirectedEdge V) : fits 1 a a
  comp {l l'} {a b c} : fits l b c → fits l' a b → fits (l * l') a c
  before : Label → Label → Prop
  before_mul_left (l) {a b} : before a b → before (l * a) (l * b)
  before_mul_right {a b} (x y) : before a b → before (a * x) (b * y)

attribute [instance] EdgeLabels.monoid

@[simps]
def EdgeLabels.plain (V : Type u) : EdgeLabels V where
  Label := Unit
  fits _ _ _ := True
  one _ := trivial
  comp _ _ := trivial
  before _ _ := True
  before_mul_left _ {_ _} _ := trivial
  before_mul_right _ _ _ := trivial

class WordGrammar (C : Type u) where
  Vertex : Type u
  Key : Type u
  Edge : C → Type
  [finite (c : C) : Fintype (Edge c)]
  arc {c} : Edge c → DirectedEdge Vertex
  path : Key → DirectedEdge Vertex

  charge : Set (Key → ℤ) := {0}
  zero : 0 ∈ charge := by simp
  edgeLabels : EdgeLabels Vertex := EdgeLabels.plain Vertex

attribute [implicit_reducible] WordGrammar.finite
attribute [instance] WordGrammar.finite

namespace WordGrammar

abbrev Label (C : Type u) [WordGrammar C] := (edgeLabels (C := C)).Label

section
variable {V : Type u} {S : Type u'}

/-- Word forms a path. -/
def Runs (profile : S → DirectedEdge V) (a : DirectedEdge V) : List S → Prop
  | [] => a.src = a.dst
  | i :: l => a.src = (profile i).src ∧
     Runs profile ⟨(profile i).dst, a.dst⟩ l

namespace Runs
variable {profile : S → DirectedEdge V}

theorem one (i : S) : Runs profile (profile i) [i] := ⟨rfl, rfl⟩

theorem append {p q r : V} {l m} (h : Runs profile ⟨p, q⟩ l) (h' : Runs profile ⟨q, r⟩ m) :
    Runs profile ⟨p, r⟩ (l ++ m) := by
  induction l generalizing p with
  | nil => cases (show p = q from h); exact h'
  | cons i l ih => exact ⟨h.1, ih h.2⟩

variable {T : Type u''} {form : T → DirectedEdge V}

theorem flatMap {a : DirectedEdge V} {l} (h : Runs profile a l)
    (f : S → List T) (g : ∀ i, Runs form (profile i) (f i)) :
    Runs form a (l.flatMap f) := by
  induction l generalizing a with
  | nil => exact h
  | cons i l ih =>
    rcases a with ⟨p, q⟩
    cases (show p = _ from h.1).symm
    exact (g i).append (ih h.2)

theorem map_iff (f : S → T) (g : ∀ i, form (f i) = profile i) (a : DirectedEdge V) (l : List S) :
    Runs form a (l.map f) ↔ Runs profile a l := by
  induction l generalizing a with
  | nil => exact .rfl
  | cons i l ih => simp only [List.map_cons, Runs, g, ih]

theorem map {V' : Type v} {form : T → DirectedEdge V'} {a l} (h : Runs profile a l)
    (f : S → T) (r : V → V') (g : ∀ i, form (f i) = (profile i).map r) :
    Runs form (a.map r) (l.map f) := by
  induction l generalizing a with
  | nil => exact congrArg r h
  | cons i l ih =>
    rw [List.map_cons, Runs, g]
    exact ⟨congrArg r h.1, ih h.2⟩

end Runs
end

variable {C : Type u} [WordGrammar C] {x y z : TermContext C} {c : C}

inductive Symbol (x : TermContext C)
  | var (i : x.Pos) (e : Edge (x.color i))
  | key (k : Key C)

@[simp]
def Symbol.profile : Symbol x → DirectedEdge (Vertex C)
  | .var _ e => arc e
  | .key k => path k

@[ext]
structure Letter (x : TermContext C) where
  sym : Symbol x
  label : Label C := 1

namespace Letter

abbrev var (i : x.Pos) (e : Edge (x.color i)) : Letter x := ⟨.var i e, 1⟩

abbrev key (k : Key C) : Letter x := ⟨.key k, 1⟩

abbrev profile (a : Letter x) := a.sym.profile

@[simps]
def inside (l : Label C) (a : Letter x) : Letter x :=
  ⟨a.sym, l * a.label⟩

@[simp] theorem inside_one (a : Letter x) : a.inside 1 = a := by
  simp [inside]

theorem inside_mul (a : Letter x) (l l') :
    a.inside (l * l') = (a.inside l').inside l := by
  simp [inside, mul_assoc]

end Letter

abbrev Word (x : TermContext C) := List (Letter x)

/-- One valid word for one output edge. -/
structure Spans (a : DirectedEdge (Vertex C)) (l : Word x) : Prop where
  runs : Runs Letter.profile a l
  fits : ∀ i ∈ l, edgeLabels.fits i.label i.profile a
  order : l.Pairwise fun i j => edgeLabels.before i.label j.label

namespace Spans

theorem one (s : Symbol x) : Spans s.profile [⟨s, 1⟩] where
  runs := Runs.one _
  fits := by
    intro i h
    cases List.mem_singleton.mp h
    exact edgeLabels.one _
  order := by simp

end Spans

def weight (w : Symbol x → ℤ) : Word x → ℤ
  | [] => 0
  | i :: l => w i.sym + weight w l

@[simp] theorem weight_nil (w : Symbol x → ℤ) : weight w [] = 0 := rfl

@[simp] theorem weight_cons (w : Symbol x → ℤ) (i) (l) :
    weight w (i :: l) = w i.sym + weight w l := rfl

@[simp] theorem weight_append (w : Symbol x → ℤ) (l m) :
    weight w (l ++ m) = weight w l + weight w m := by
  induction l <;> simp [*, add_assoc]

theorem weight_map {D : Type u'} [WordGrammar D] {z : TermContext D}
    (w : Symbol x → ℤ) (w' : Symbol z → ℤ) (f : Letter x → Letter z)
    (hf : ∀ a, w' (f a).sym = w a.sym) (l : Word x) :
    weight w' (l.map f) = weight w l := by
  induction l <;> simp [*]

/-- Replace terms by words. -/
def expandOne (f : Symbol x → Word y) (a : Letter x) : Word y :=
  (f a.sym).map (Letter.inside a.label)

def expand (f : Symbol x → Word y) (l : Word x) : Word y :=
  l.flatMap (expandOne f)

theorem Spans.expand {a : DirectedEdge (Vertex C)} {l : Word x} (h : Spans a l)
    (f : Symbol x → Word y) (hf : ∀ s, Spans s.profile (f s)) :
    Spans a (expand f l) where
  runs := h.runs.flatMap _ fun i =>
    (Runs.map_iff _ (fun _ => rfl) _ _).mpr (hf i.sym).runs
  fits := by
    intro j hj
    obtain ⟨i, hi, hj⟩ := List.mem_flatMap.mp hj
    obtain ⟨j, k, rfl⟩ := List.mem_map.mp hj
    exact edgeLabels.comp (h.fits i hi) ((hf i.sym).fits j k)
  order := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      apply List.pairwise_map.mpr
      exact (hf i.sym).order.imp fun hh => edgeLabels.before_mul_left i.label hh
    · apply h.order.imp
      intro i i' hii' j hj j' hj'
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hj
      obtain ⟨j', -, rfl⟩ := List.mem_map.mp hj'
      exact edgeLabels.before_mul_right _ _ hii'

theorem weight_expand (w : Symbol y → ℤ) (f : Symbol x → Word y) (l : Word x) :
    weight w (expand f l) = weight (fun s => weight w (f s)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change weight _ (expandOne _ _ ++ expand _ _) = _
    rw [weight_append, ih, weight_cons, expandOne, weight_map w w (Letter.inside _) (fun _ => rfl)]

theorem expand_atom (f : Symbol x → Word y) (s : Symbol x) :
    expand f [⟨s, 1⟩] = f s := by
  simp [expand, expandOne, show Letter.inside (x := y) 1 = id from funext fun a => a.inside_one]

theorem expand_map_inside (t : Label C) (f : Symbol x → Word y) (l : Word x) :
    expand f (l.map (Letter.inside t)) =
      (expand f l).map (Letter.inside t) := by
  simp only [expand, List.flatMap_map, List.map_flatMap, expandOne, List.map_map,
    Letter.inside_sym, Letter.inside_label]
  congr 1
  funext i
  congr 1
  funext j
  exact Letter.inside_mul _ _ _

theorem expand_expand (f : Symbol x → Word y) (g : Symbol y → Word z) (l : Word x) :
    expand g (expand f l) = expand (fun s => expand g (f s)) l := by
  simp only [expand, List.flatMap_assoc]
  congr 1
  funext i
  exact expand_map_inside _ _ _

theorem expand_map (s : Symbol x → Symbol y) (f : Symbol x → Word y)
    (h : ∀ i, f i = [⟨s i, 1⟩]) (l : Word x) :
    expand f l = l.map (fun i => ⟨s i.sym, i.label⟩) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change expandOne f i ++ expand f l = _
    simp [expandOne, h, Letter.inside, ih]

@[ext]
structure Expr (x : TermContext C) (c : C) where
  support : Finset x.Pos
  word (e : Edge c) : Word x
  spans (e) : Spans (arc e) (word e)
  linear (w : Symbol x → ℤ) (hw : (fun k => w (.key k)) ∈ charge) :
    ∑ e, weight w (word e) = ∑ i ∈ support, ∑ e, w (.var i e)

namespace Expr

def used (t : Expr x c) : Set x.Pos := ↑t.support

def var (x : TermContext C) (i : x.Pos) : Expr x (x.color i) where
  support := {i}
  word e := [.var i e]
  spans e := Spans.one (.var i e)
  linear _ _ := by simp [Letter.var]

/-- Open a symbol using a tuple of terms. -/
def write (f : ∀ i, Expr y (x.color i)) : Symbol x → Word y
  | .var i e => (f i).word e
  | .key k => [.key k]

def sub (t : Expr x c) (f : ∀ i, Expr y (x.color i))
    (hf : DisjointSupports fun i => (f i).used) : Expr y c where
  support := t.support.biUnion fun i => (f i).support
  word e := expand (write f) (t.word e)
  spans e := (t.spans e).expand _ fun
    | .var i e => (f i).spans e
    | .key k => Spans.one (.key k)
  linear w hw := by
    simp_rw [weight_expand]
    rw [t.linear, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun i _ => (f i).linear w hw
    · intro i _ j _ ne
      exact Finset.disjoint_left.mpr fun _ h k => ne (hf h k)
    · simpa only [write, weight_cons, weight_nil, add_zero] using hw

theorem var_sub (i : x.Pos) (f : ∀ i, Expr y (x.color i)) (hf) :
    (var x i).sub f hf = f i := by
  refine Expr.ext ?_ (funext fun e => expand_atom (write f) (.var i e))
  simp [sub, var]

theorem sub_vars (t : Expr x c) (h) : t.sub (var x) h = t := by
  refine Expr.ext ?_ ?_
  · ext; simp [sub, var]
  · funext e
    exact (expand_map id (write (var x)) (by rintro (_|_) <;> rfl) (t.word e)).trans
      (List.map_id _)

theorem sub_sub (t : Expr x c) (f : ∀ i, Expr y (x.color i)) (hf)
    (g : ∀ i, Expr z (y.color i)) (hg) (h) :
    (t.sub f hf).sub g hg = t.sub (fun i => (f i).sub g hg) h := by
  refine Expr.ext (Finset.biUnion_biUnion ..) (funext fun e => ?_)
  have hw : (fun s => expand (write g) (write f s)) =
      write (fun i => (f i).sub g hg) := by
    funext s
    cases s with
    | var => rfl
    | key k => exact expand_atom (write g) (.key k)
  exact (expand_expand (write f) (write g) _).trans (congrArg (expand · (t.word e)) hw)

end Expr

theorem weight_eq (w : Symbol x → ℤ) (l : Word x) :
    weight w l = ∑ i : Fin l.length, w (l.get i).sym := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [weight_cons, ih]
    exact (Fin.sum_univ_succ (n := l.length) (fun j => w ((i :: l).get j).sym)).symm

namespace Expr
variable (t : Expr x c)

/-- Positions across all words. -/
abbrev Occ := (e : Edge c) × Fin (t.word e).length

def letter (o : t.Occ) : Letter x := (t.word o.1).get o.2

theorem sum_occ (w : Symbol x → ℤ) (hw : (fun k => w (.key k)) ∈ charge) :
    ∑ o : t.Occ, w (t.letter o).sym =
      ∑ i ∈ t.support, ∑ e, w (.var i e) := by
  rw [Fintype.sum_sigma, ← t.linear w hw]
  exact Finset.sum_congr rfl fun e _ => (weight_eq _ _).symm

open Classical in
def count (s : Symbol x) : ℕ :=
  Finset.card {o : t.Occ | (t.letter o).sym = s}

open Classical in
theorem count_var (i : x.Pos) (e : Edge (x.color i)) :
    t.count (.var i e) = if i ∈ t.support then 1 else 0 := by
  let w (s : Symbol x) : ℤ := if s = .var i e then 1 else 0
  have h (j : x.Pos) : (∑ d, w (.var j d)) = if j = i then 1 else 0 := by
    by_cases he : j = i
    · subst j
      simp only [w, Symbol.var.injEq, heq_eq_eq, true_and, ↓reduceIte]
      rw [Fintype.sum_ite_eq']
    · simp [w, he]
  have hw : (fun k => w (.key k)) ∈ charge := by
    simp only [w, reduceCtorEq, ↓reduceIte]
    exact zero
  have hh := t.sum_occ w hw
  simp_rw [h] at hh
  rw [Finset.sum_ite_eq'] at hh
  simp only [w] at hh
  rw [Finset.sum_boole] at hh
  change (t.count _ : ℤ) = _ at hh
  split at hh <;> rename_i hc <;> simp [hc] <;> omega

/-- Each used variable-edge occurs exactly once. -/
theorem unique_occ (i : x.Pos) (hi : i ∈ t.support) (e : Edge (x.color i)) :
    ∃! o : t.Occ, (t.letter o).sym = .var i e := by
  classical
  have h := t.count_var i e
  rw [ite_eq_left hi, count, Finset.card_eq_one] at h
  obtain ⟨o, h⟩ := h
  have key (p : t.Occ) : (t.letter p).sym = .var i e ↔ p = o := by
    simpa using Finset.ext_iff.mp h p
  exact ⟨o, (key o).mpr rfl, fun p => (key p).mp⟩

theorem support_of_occ (i : x.Pos) (e : Edge (x.color i)) (o : t.Occ)
    (ho : (t.letter o).sym = .var i e) : i ∈ t.support := by
  classical
  by_contra hn
  have h := t.count_var i e
  rw [ite_eq_right hn, count, Finset.card_eq_zero] at h
  have := Finset.ext_iff.mp h o
  simp [ho] at this

theorem support_iff (i : x.Pos) (e : Edge (x.color i)) :
    i ∈ t.support ↔ ∃ d l, (⟨.var i e, l⟩ : Letter x) ∈ t.word d := by
  constructor
  · intro hi
    obtain ⟨⟨d, j⟩, hj⟩ := (t.unique_occ i hi e).exists
    refine ⟨d, ((t.word d).get j).label, ?_⟩
    rw [← hj]
    exact List.get_mem ..
  · rintro ⟨d, l, h⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp h
    exact t.support_of_occ i e ⟨d, j⟩ (congrArg Letter.sym hj)

theorem ext_word [∀ c : C, Nonempty (Edge c)] {t s : Expr x c} (h : t.word = s.word) :
    t = s := by
  refine Expr.ext (Finset.ext fun i => ?_) h
  obtain ⟨e⟩ := (inferInstance : Nonempty (Edge (x.color i)))
  rw [t.support_iff i e, s.support_iff i e, h]

end Expr

section
variable {m : ℕ} (r : Fin m → x.Pos)

def Symbol.weaken : Symbol (x.pre r) → Symbol x
  | .var i e => .var (r i) e
  | .key k => .key k

theorem Symbol.weaken_injective (hr : Injective r) :
    Injective (Symbol.weaken r) := by
  rintro (⟨i,e⟩|_) (⟨j,f⟩|_) h
  · obtain ⟨h₁, h₂⟩ := Symbol.var.inj h
    cases hr h₁
    cases eq_of_heq h₂
    rfl
  · cases h
  · cases h
  · cases h
    rfl

def Letter.weaken (i : Letter (x.pre r)) : Letter x :=
  ⟨i.sym.weaken r, i.label⟩

theorem Letter.weaken_injective (hr : Injective r) :
    Injective (Letter.weaken r) := fun _ _ h =>
  Letter.ext (Symbol.weaken_injective r hr (congrArg Letter.sym h))
    (congrArg (Letter.label (x := x)) h)

theorem Letter.weaken_profile (i : Letter (x.pre r)) :
    (i.weaken r).profile = i.profile := by
  rcases i with ⟨_|_,_⟩ <;> rfl

theorem weaken_spans (a : DirectedEdge (Vertex C)) (l : Word (x.pre r)) :
    Spans a (l.map (Letter.weaken r)) → Spans a l := fun h => {
  runs := (Runs.map_iff _ (Letter.weaken_profile r) ..).mp h.runs
  fits := by
    intro i hi
    rw [← Letter.weaken_profile r i]
    exact h.fits (i.weaken r) (List.mem_map.mpr ⟨_, hi, rfl⟩)
  order := by
    have hh := List.pairwise_map.mp h.order
    exact hh
}

namespace Expr

private theorem list_lift {α β : Type u} (f : α → β) (l : List β)
    (h : ∀ i ∈ l, i ∈ Set.range f) :
    ∃ l', List.map f l' = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨i, rfl⟩ := h _ List.mem_cons_self
    obtain ⟨l, rfl⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨i :: l, rfl⟩

theorem word_lift (t : Expr x c) (ht : t.used ⊆ Set.range r)
    (e : Edge c) : ∃ l, List.map (Letter.weaken r) l = t.word e := by
  apply list_lift
  rintro ⟨(⟨i,d⟩|k),b⟩ h
  · obtain ⟨j, rfl⟩ := ht ((t.support_iff i d).mpr ⟨e, b, h⟩)
    exact ⟨⟨.var j d, b⟩, rfl⟩
  · exact ⟨⟨.key k, b⟩, rfl⟩

theorem lift (hr : Injective r) (t : Expr x c) (ht : t.used ⊆ Set.range r) :
    ∃ t' : Expr (x.pre r) c, t'.support.image r = t.support ∧
      ∀ e, (t'.word e).map (Letter.weaken r) = t.word e := by
  choose l hl using t.word_lift r ht
  let s : Finset (Fin m) := {i | r i ∈ t.support}
  have hs : s.image r = t.support := by
    ext i
    simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨j, h, rfl⟩; exact h
    · obtain ⟨j, rfl⟩ := ht h; exact ⟨j, h, rfl⟩
  have sp (e) : Spans (arc e) (l e) := by
    apply weaken_spans r
    rw [hl]
    exact t.spans e
  refine ⟨⟨s, l, sp, ?_⟩, hs, hl⟩
  intro w hw
  let w' := extend (Symbol.weaken r) w (fun _ => 0)
  have eq (p : Symbol (x.pre r)) : w' (p.weaken r) = w p :=
    (Symbol.weaken_injective r hr).extend_apply ..
  have hw' : (fun k => w' (.key k)) ∈ charge := by
    rw [show (fun k => w' (.key k)) = (fun k => w (.key k)) by
      funext k; exact eq (.key k)]
    exact hw
  have h₁ (e) : weight w (l e) = weight w' (t.word e) := by
    rw [← hl]
    exact (weight_map _ _ _ (fun i => eq i.sym) _).symm
  simp_rw [h₁]
  rw [t.linear _ hw', ← hs, Finset.sum_image hr.injOn]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => eq (.var j d)

def weak (t : Expr (x.pre r) c) (hr : Injective r) : Expr x c :=
  t.sub (fun i => var x (r i)) <| by
    intro i j k
    simp only [used, var, Finset.coe_singleton, Set.mem_singleton_iff]
    exact fun h h' => hr (h.symm.trans h')

theorem weak_support (t : Expr (x.pre r) c) (hr : Injective r) :
    (t.weak r hr).support = t.support.image r := by
  ext
  simp [weak, sub, var, eq_comm]

theorem weak_word (t : Expr (x.pre r) c) (hr : Injective r) (e : Edge c) :
    (t.weak r hr).word e = (t.word e).map (Letter.weaken r) :=
  expand_map (Symbol.weaken r) _ (by rintro (_|_) <;> rfl) _

theorem weak_injective (hr : Injective r) :
    Injective (fun t : Expr (x.pre r) c => t.weak r hr) := by
  intro t s h
  beta_reduce at h
  refine Expr.ext ?_ (funext fun e => ?_)
  · apply Finset.image_injective hr
    rw [← weak_support _ _ hr, ← weak_support _ _ hr, h]
  · apply List.map_injective_iff.mpr (Letter.weaken_injective r hr)
    rw [← weak_word _ _ hr, ← weak_word _ _ hr, h]

theorem existsUnique_of_used_subset_range (hr : Injective r) (t : Expr x c)
    (ht : t.used ⊆ Set.range r) :
    ∃! s, weak r s hr = t := by
  obtain ⟨s, h₁, h₂⟩ := t.lift r hr ht
  have h : weak r s hr = t := Expr.ext ((weak_support ..).trans h₁)
    (funext fun e => (weak_word ..).trans (h₂ e))
  exact ⟨s, h, fun _ g => weak_injective r hr (g.trans h.symm)⟩

end Expr
end

instance (priority := low) : SubstitutionSystem C where
  Term := Expr
  used := Expr.used
  var := Expr.var
  sub := Expr.sub
  used_var _ _ := Finset.coe_singleton _
  used_sub _ _ _ := Set.ext fun _ => Finset.mem_biUnion
  var_sub := Expr.var_sub
  sub_vars := Expr.sub_vars
  sub_sub := Expr.sub_sub
  restrictSupport _ {_} r hr _ t ht _ := t.existsUnique_of_used_subset_range r hr ht

theorem hom_ext [∀ c : C, Nonempty (Edge c)] {f g : x ⟶ y}
    (h : ∀ i, (f.term i).word = (g.term i).word) : f = g :=
  TermContext.hom_ext fun i => Expr.ext_word (h i)

end WordGrammar

variable {C : Type u} {D : Type u'} [WordGrammar C] [WordGrammar D]
  {x y : TermContext C} {c : C}

open WordGrammar

structure EdgeLabels.Map {V : Type u} {V' : Type u'} (v : V → V') (b : EdgeLabels V)
    (d : EdgeLabels V') where
  label : b.Label →* d.Label
  fits {a a' : DirectedEdge V} {l} :
    b.fits l a a' → d.fits (label l) (a.map v) (a'.map v)
  before {l l'} : b.before l l' → d.before (label l) (label l')

def EdgeLabels.erase {V : Type u} {V' : Type u'} (v : V → V') (b : EdgeLabels V) :
    b.Map v (EdgeLabels.plain V') where
  label := 1
  fits _ := trivial
  before _ := trivial

structure WordMap (p : C → D) where
  vertex : Vertex C → Vertex D
  key : Key C → Key D
  edge (c : C) : Edge c ≃ Edge (p c)
  key_path (k) : path (key k) = (path k).map vertex
  edge_arc (c : C) (e) : arc (edge c e) = (arc e).map vertex
  preservesCharge {w} : w ∈ charge → (fun k => w (key k)) ∈ charge
  edgeLabelsMap : EdgeLabels.Map vertex edgeLabels edgeLabels

namespace WordMap
variable {p : C → D} (r : WordMap p)

def symbol : Symbol x → Symbol (x.post p)
  | .var i e => .var i (r.edge _ e)
  | .key k => .key (r.key k)

@[simps]
def letter (i : Letter x) : Letter (x.post p) :=
  ⟨r.symbol i.sym, r.edgeLabelsMap.label i.label⟩

theorem letter_profile (i : Letter x) :
    (r.letter i).profile = i.profile.map r.vertex := by
  rcases i with ⟨(⟨i,e⟩|k),_⟩
  · exact r.edge_arc _ e
  · exact r.key_path k

theorem spans {a : DirectedEdge (Vertex C)} {l : Word x} (h : Spans a l) :
    Spans (a.map r.vertex) (l.map r.letter) where
  runs := h.runs.map _ _ (r.letter_profile)
  fits := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [r.letter_profile]
    exact r.edgeLabelsMap.fits (h.fits j hj)
  order := List.pairwise_map.mpr <| h.order.imp fun hi => r.edgeLabelsMap.before hi

def expr (t : Expr x c) : Expr (x.post p) (p c) where
  support := t.support
  word e := (t.word ((r.edge _).symm e)).map r.letter
  spans e := by
    convert r.spans (t.spans ((r.edge _).symm e)) using 1
    rw [← r.edge_arc, Equiv.apply_symm_apply]
  linear w hw := by
    simp_rw [weight_map (fun s => w (r.symbol s)) w r.letter (fun _ => rfl)]
    rw [Equiv.sum_comp (r.edge _).symm
      (fun e => weight (fun s => w (r.symbol s)) (t.word e)), t.linear _ (r.preservesCharge hw)]
    exact Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp (r.edge _) (fun e => w (.var i e))

theorem expr_word (t : Expr x c) (e : Edge c) :
    (r.expr t).word (r.edge c e) = (t.word e).map r.letter := by
  simp [expr]

theorem letter_one (s : Symbol x) :
    r.letter ⟨s, 1⟩ = ⟨r.symbol s, 1⟩ :=
  Letter.ext rfl (map_one _)

theorem expandSymbol_symbol (f : ∀ i, Expr y (x.color i)) (s : Symbol x) :
    Expr.write (x := x.post p) (fun i => r.expr (f i)) (r.symbol s) =
      (Expr.write f s).map r.letter := by
  cases s with
  | var i e => exact r.expr_word (f i) e
  | key k => exact (congrArg (fun a => [a]) (r.letter_one (.key k))).symm

theorem map_expand (f : ∀ i, Expr y (x.color i)) (l : Word x) :
    (expand (Expr.write f) l).map r.letter =
      expand (Expr.write (x := x.post p) (fun i => r.expr (f i))) (l.map r.letter) := by
  simp only [expand, List.map_flatMap, List.flatMap_map, expandOne,
    letter_sym, letter_label, expandSymbol_symbol, List.map_map]
  congr 1
  funext i
  congr 1
  funext j
  exact Letter.ext rfl (map_mul r.edgeLabelsMap.label i.label j.label)

def rename : SubstitutionMap p where
  term := r.expr
  support _ := rfl
  variable_eq x i := by
    change r.expr (Expr.var x i) = Expr.var (x.post p) i
    refine Expr.ext rfl (funext ?_)
    intro e
    obtain ⟨e, rfl⟩ := (r.edge (x.color i)).surjective e
    exact (r.expr_word _ e).trans (congrArg (fun a => [a]) (r.letter_one (.var i e)))
  substitution t f hf h :=
    Expr.ext rfl (funext fun e => r.map_expand f _)

end WordMap

end

end OAI.CategoryTheory.DG
