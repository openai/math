import OAI.CategoryTheory.DG.IndexedSubstitution
import OAI.Geometry.Skein.WeightedTangle.Subdivision

/-!
Partial operations use a specified subset of the inputs in an enumerated family. They admit
pullback, substitution and a restriction to one chosen input.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open OAI.CategoryTheory.DG

/-- Color geometry at a site. -/
structure EnumeratedSiteFamily (M : Manifold.Collars.CollaredPiece 2) (P : Topology.Prism) where
  s : P → WeightedTangle.Site M
  plot : SitePlot s
  n : ℕ
  weight : Fin n → ℝ
  side : Fin n → Bool
  count (p) : n = (s p).count
  data (i : Fin n) (p) :
    let v := (s p).port (i.cast (count p))
    v.weight = weight i ∧ v.out = side i

namespace EnumeratedSiteFamily

variable (x : EnumeratedSiteFamily M P)

def pull (f : Q ⟶ P) : EnumeratedSiteFamily M Q where
  s q := x.s (f q)
  plot := x.plot.reindex f
  n := x.n
  weight := x.weight
  side := x.side
  count _ := x.count _
  data i q := x.data i (f q)

def pin (i : Fin x.n) (p : P) : Port M := (x.s p).port (i.cast (x.count p))

lemma wt_pin (i : Fin x.n) (p) : (x.pin i p).weight = x.weight i := (x.data i p).1

lemma out_pin (i : Fin x.n) (p) : (x.pin i p).out = x.side i := (x.data i p).2

lemma runs (i : Fin x.n) : IsPortSection x.s (x.pin i) :=
  ⟨fun p => i.cast (x.count p), fun _ _ => rfl, fun _ => rfl⟩

lemma pin_injective : Injective x.pin := by
  intro i j e
  exact Fin.ext (congrArg (@Fin.val (x.s P.point).count) ((x.s P.point).injective_center
    (congrArg Port.center (congrFun e P.point))))

lemma pins {v} (h : IsPortSection x.s v) : ∃ i, x.pin i = v := by
  obtain ⟨j, hj, e⟩ := h
  exact ⟨(j P.point).cast (x.count _).symm, funext fun p => by
    rw [e, pin]
    exact congrArg _ (Fin.ext (hj P.point p))⟩

lemma ext (y : EnumeratedSiteFamily M P) (e : x.s = y.s) : x = y := by
  rcases x with ⟨s, _, n, c, b, h, k⟩
  rcases y with ⟨s', _, n', c', b', h', k'⟩
  cases e
  obtain rfl := (h P.point).trans (h' _).symm
  obtain rfl : c = c' := funext fun i => (k i P.point).1.symm.trans (k' i _).1
  obtain rfl : b = b' := funext fun i => (k i P.point).2.symm.trans (k' i _).2
  rfl

def ofPlot (s : P → WeightedTangle.Site M) (h : SitePlot s) : EnumeratedSiteFamily M P where
  s := s
  plot := h
  n := (s P.point).count
  weight i := ((s P.point).port i).weight
  side i := ((s P.point).port i).out
  count := h.count P.point
  data i p := ((h.portSection_runs i).plot h).1 p P.point

abbrev const (s : WeightedTangle.Site M) : EnumeratedSiteFamily M P :=
  ofPlot (fun _ => s) (.const s)

end EnumeratedSiteFamily

structure PartialOp (x : ∀ i, EnumeratedSiteFamily (L i) P) (s : EnumeratedSiteFamily M P) where
  dom : Set I
  admissibleOp (p : P) : RegularOp (fun i : dom => (x i).s p) (s.s p)
  plot : RegularOpPlot admissibleOp
  finiteNonzeroFibers (p) : FiniteNonzeroFibers (admissibleOp p).toColoredOp

namespace PartialOp

variable {s : EnumeratedSiteFamily M P} {x : ∀ i, EnumeratedSiteFamily (L i) P} {J : Type}
  {R : J → Manifold.Collars.CollaredPiece 2}
  {y : ∀ j, EnumeratedSiteFamily (R j) P}
  {K : Type} {T : K → Manifold.Collars.CollaredPiece 2} {z : ∀ k, EnumeratedSiteFamily (T k) P}

def pull (A : PartialOp x s) (f : Q ⟶ P) :
    PartialOp (fun i => (x i).pull f) (s.pull f) where
  dom := A.dom
  admissibleOp q := A.admissibleOp (f q)
  plot := A.plot.reindex f
  finiteNonzeroFibers _ := A.finiteNonzeroFibers _

abbrev leg (A : PartialOp x s) (p : P) {i : I} (hi : i ∈ A.dom) :=
  ((A.admissibleOp p).placements ⟨i, hi⟩).f

abbrev Values (x : ∀ i, EnumeratedSiteFamily (L i) P) (p : P) := ∀ i, ColoredTangle ((x i).s p)

def read [Finite I] (A : PartialOp x s) (p : P) (a : Values x p) : ColoredTangle (s.s p) :=
  (A.admissibleOp p).regularOp (fun i => a i)

lemma ext (A B : PartialOp x s) (d : A.dom = B.dom)
    (l : ∀ p i (h : i ∈ A.dom) (k : i ∈ B.dom), A.leg p h = B.leg p k)
    (w : ∀ p, (A.admissibleOp p).profile = (B.admissibleOp p).profile) : A = B := by
  rcases A with ⟨_, A, _⟩
  rcases B with ⟨_, B, _⟩
  cases d
  obtain rfl : A = B := funext fun p => RegularOp.ext (AdmissibleOp.ext
    (ColoredOp.ext (fun i => l p i i.prop i.prop) (w p)))
  rfl

lemma test [Finite I] (A B : PartialOp x s) (d : A.dom = B.dom)
    (l : ∀ p i (h : i ∈ A.dom) (k : i ∈ B.dom), A.leg p h = B.leg p k)
    (r : ∀ p a, A.read p a = B.read p a) : A = B := by
  refine ext _ _ d l (fun p => ?_)
  have e : Exterior (A.admissibleOp p).placements = Exterior (B.admissibleOp p).placements := by
    revert d l
    rcases A with ⟨a, _, _⟩
    rcases B with ⟨_, _, _⟩
    rintro rfl l
    unfold Exterior
    congr 1
    refine iUnion_congr fun i => ?_
    exact congrArg _ (l p i i.prop i.prop)
  let a : Values x p := fun i => ((x i).s p).exists_regularTangle.some.toColoredTangle
  funext c y
  by_cases h : y ∈ Exterior (A.admissibleOp p).placements
  · exact ((A.admissibleOp p).exterior (fun i => a i) c h).symm.trans
      ((congrArg (fun g => g.profile c y) (r p a)).trans
        ((B.admissibleOp p).exterior (fun i => a i) c (e ▸ h)))
  · rw [(A.admissibleOp p).erased _ h, (B.admissibleOp p).erased _ (e ▸ h)]

def var (x : ∀ i, EnumeratedSiteFamily (L i) P) (i : I) : PartialOp x (x i) where
  dom := {i}
  admissibleOp p := .var (fun j : ({i} : Set I) => (x j).s p) ⟨i, rfl⟩
  plot := AdmissibleOpPlot.var _ (x i).plot
  finiteNonzeroFibers _ := .var _

lemma dom_var (i : I) : (var x i).dom = {i} := rfl

section

variable (A : PartialOp x s) (B : ∀ i : A.dom, PartialOp y (x i))
  (h : DisjointSupports fun i => (B i).dom)

def substitutionDomain : Set J := {j | ∃ i, j ∈ (B i).dom}

abbrev subtermInclusion (i) : (B i).dom → A.substitutionDomain B := fun j => ⟨j, i, j.prop⟩

include h in
lemma subtermInclusion_splits : InputPartition (A.subtermInclusion B) := by
  constructor
  · rintro ⟨i, j⟩ ⟨i', j'⟩ e
    have a : j.val = j'.val := congrArg Subtype.val e
    obtain rfl := h j.prop (a.symm ▸ j'.prop)
    cases Subtype.ext a
    rfl
  · rintro ⟨j, i, e⟩; exact ⟨⟨i, j, e⟩, rfl⟩

variable [Finite I] [Finite J]

def plug : PartialOp y s where
  dom := A.substitutionDomain B
  admissibleOp p := (A.admissibleOp p).graft _ (A.subtermInclusion_splits B h) (fun i => (B i).admissibleOp p)
  plot := A.plot.graft _ (fun i => (B i).plot)
  finiteNonzeroFibers p := (A.finiteNonzeroFibers p).graft _ (fun i => (B i).finiteNonzeroFibers p)

lemma dom_plug : (A.plug B h).dom = {j | ∃ i, j ∈ (B i).dom} := rfl

lemma leg_plug (p : P) (i) {j} (hj : j ∈ (B i).dom) :
    (A.plug B h).leg p ⟨i, hj⟩ = A.leg p i.prop ∘ (B i).leg p hj :=
  funext ((A.admissibleOp p).toColoredOp.nested (fun j : A.substitutionDomain B => (y j).s p)
      (A.subtermInclusion_splits B h) (fun i => (B i).admissibleOp p |>.toColoredOp)
    i ⟨j, hj⟩)

end

section Full
variable [Finite I] [Finite J]
variable (A : PartialOp x s) (B : ∀ i : I, PartialOp y (x i))
  (h : DisjointSupports fun i => (B i).dom)

def sub : PartialOp y s :=
  A.plug (fun i => B i) (fun _ _ _ p q => Subtype.ext (h p q))

lemma mem_sub {j : J} :
    j ∈ (A.sub B h).dom ↔ ∃ i ∈ A.dom, j ∈ (B i).dom :=
  ⟨fun ⟨i, hj⟩ => ⟨_, i.prop, hj⟩, fun ⟨i, hi, hj⟩ => ⟨⟨i, hi⟩, hj⟩⟩

lemma in_sub {i : I} {j : J} (hi : i ∈ A.dom) (hj : j ∈ (B i).dom) :
    j ∈ (A.sub B h).dom :=
  ⟨⟨i, hi⟩, hj⟩

lemma leg_sub (p : P) {j : J} {i} (hi : i ∈ A.dom) (hj : j ∈ (B i).dom) :
    (A.sub B h).leg p (A.in_sub B h hi hj) = A.leg p hi ∘ (B i).leg p hj :=
  A.leg_plug (fun i => B i) _ p ⟨i, hi⟩ hj

lemma var_sub (i : I) : (var x i).sub B h = B i := by
  refine test _ _
    (Set.ext fun j => by simp only [mem_sub, dom_var, mem_singleton_iff, exists_eq_left])
    (fun p j _ k => ?_) (fun _ _ => rfl)
  exact leg_sub (var x i) B h p (i := i) rfl k

lemma sub_vars (h) : A.sub (var x) h = A := by
  refine test _ _ (Set.ext fun j => by simp [mem_sub, dom_var])
    (fun p j _ k => ?_) (fun _ _ => rfl)
  exact leg_sub A _ h p k (j := j) rfl

lemma sub_sub [Finite K] (C : ∀ j : J, PartialOp z (y j)) (g) (e) :
    (A.sub B h).sub C g = A.sub (fun i => (B i).sub C g) e := by
  refine test _ _ (Set.ext fun k => ?_) (fun p k hk h' => ?_) (fun _ _ => rfl)
  · simp only [mem_sub]
    exact ⟨fun ⟨j, ⟨i, hi, hj⟩, hk⟩ => ⟨i, hi, j, hj, hk⟩,
      fun ⟨i, hi, j, hj, hk⟩ => ⟨j, ⟨i, hi, hj⟩, hk⟩⟩
  obtain ⟨j, hj, hk⟩ := (mem_sub ..).mp hk
  obtain ⟨i, hi, hj'⟩ := (mem_sub ..).mp hj
  rw [leg_sub _ _ _ _ hj hk, leg_sub _ _ _ _ hi hj',
    leg_sub _ _ _ _ hi ((B i).in_sub C g hj' hk), leg_sub _ _ _ _ hj' hk]
  rfl

end Full

variable [Finite I] [Finite J] {r : J → I}

def send (A : PartialOp (fun j => x (r j)) s) (inj : Injective r) : PartialOp x s :=
  A.sub (fun j => var x (r j)) (by
    simp only [DisjointSupports, dom_var, mem_singleton_iff]
    exact fun _ _ _ p q => inj (p.symm.trans q))

variable (A : PartialOp (fun j => x (r j)) s) (inj : Injective r)

lemma dom_send : (A.send inj).dom = r '' A.dom := by
  ext i; unfold send
  simp [mem_sub, dom_var, eq_comm]

lemma in_send {j} (h : j ∈ A.dom) : r j ∈ (A.send inj).dom :=
  (dom_send A inj).symm ▸ mem_image_of_mem _ h

lemma leg_send (p : P) {j} (h : j ∈ A.dom) :
    (A.send inj).leg p (A.in_send inj h) = A.leg p h :=
  A.leg_sub (fun j => var x (r j)) _ p h (j := r j) rfl

lemma w_send (p : P) : ((A.send inj).admissibleOp p).profile = (A.admissibleOp p).profile := by
  funext c y
  change (A.admissibleOp p).paste (fun _ => 0) c y = _
  rcases (A.admissibleOp p).orOuter y with ho | ⟨j,t,rfl⟩
  · exact ColoredOp.pasted_out _ _ _ ho
  · rw [(A.admissibleOp p).erased _ ((A.admissibleOp p).occupy _ _)]
    exact not_not.mp (((A.admissibleOp p).pasted_supp (fun _ => 0) j c t).not.mpr
       (not_not.mpr rfl))

lemma send_inj : Injective (fun A : PartialOp (fun j => x (r j)) s => A.send inj) := by
  intro A B e
  change A.send inj = B.send inj at e
  refine ext _ _ ?_ (fun p j h k => ?_) (fun p => ?_)
  · apply (image_injective.mpr inj)
    rw [← dom_send A inj, ← dom_send B inj, e]
  · rw [← leg_send A inj, ← leg_send B inj]
    have g : ∀ a b : PartialOp x s, a = b → ∀ h k, a.leg p (i := r j) h = b.leg p (i := r j) k := by
      rintro _ _ rfl _ _; rfl
    exact g _ _ e _ _
  · rw [← w_send A inj, ← w_send B inj, e]

private lemma back_var {i j} (e : i = r j) :
    ∃ a : PartialOp (fun j => x (r j)) (x i),
      a.dom = {j} ∧ a.send inj = var x i := by
  subst i
  exact ⟨var _ j, rfl, var_sub ..⟩

lemma focus (A : PartialOp x s) (h : A.dom ⊆ range r) :
    ∃! B : PartialOp (fun j => x (r j)) s, B.send inj = A := by
  choose j hj using fun i : A.dom => h i.prop
  choose B d e using fun i => back_var (x := x) inj (hj i).symm
  have sep : DisjointSupports fun i => (B i).dom := by
    simp only [DisjointSupports, d, mem_singleton_iff]
    intro i k _ p q
    exact Subtype.ext ((hj i).symm.trans ((congrArg r (p.symm.trans q)).trans (hj k)))
  let C := A.plug B sep
  suffices eq : C.send inj = A from ⟨C, eq, fun _ t => (send_inj inj) (t.trans eq.symm)⟩
  refine (test (C.send inj) (A.plug (fun i => (B i).send inj) (by
      simp only [DisjointSupports, e, dom_var, mem_singleton_iff]
      exact fun i k _ p q => Subtype.ext (p.symm.trans q))) ?_ ?_ (fun _ _ => rfl)).trans ?_
  · rw [dom_send]; unfold C
    rw [dom_plug, dom_plug]; simp only [dom_send]
    exact Set.ext fun _ =>
      ⟨fun ⟨k, ⟨i, hk⟩, e⟩ => ⟨i, k, hk, e⟩,
       fun ⟨i, k, hk, e⟩ => ⟨k, ⟨i, hk⟩, e⟩⟩
  · intro p l _ h
    obtain ⟨i, hi⟩ := h
    obtain ⟨k, hk, rfl⟩ := (show l ∈ r '' (B i).dom from (dom_send (B i) inj) ▸ hi)
    have hk' : k ∈ C.dom := ⟨i, hk⟩
    rw [leg_plug _ _ _ _ i hi, leg_send _ _ _ hk, leg_send _ _ _ hk']
    exact leg_plug _ _ _ _ i hk
  · conv_lhs => arg 2; ext i; rw [e]
    exact sub_vars _ (by simp [DisjointSupports, dom_var])

end PartialOp

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
