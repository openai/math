import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
import Mathlib.CategoryTheory.Limits.Types.Multiequalizer
import OAI.CategoryTheory.HorizontalBar.BarPresentation

/-!
A finite diagram over the cuts of a word computes the strict cotensor of two opposite module
actions.
-/

namespace OAI.CategoryTheory.HorizontalBar.Cotensor

noncomputable section

open _root_.CategoryTheory MonoidalCategory DG
open scoped Whiskering

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open Limits OAI.Algebra.BigradedComplex BigradedDG

/-- Marks from 0 to n, presented as splits of n. -/
structure CutIndex (n : ℕ) where
  i : ℕ
  j : ℕ
  sum : i + j = n

variable {n : ℕ}

namespace CutIndex

lemma le (p : CutIndex n) : p.i ≤ n := by have := p.sum; omega

lemma inj {p q : CutIndex n} (h : p.i = q.i) : p = q := by
  have : p.j = q.j := by have := p.sum; have := q.sum; omega
  cases p; cases q; congr

def of {m : ℕ} (h : m ≤ n) : CutIndex n :=
  ⟨m, n-m, Nat.add_sub_of_le h⟩

def first (n : ℕ) : CutIndex n := ⟨0,n,Nat.zero_add n⟩

instance : Finite (CutIndex n) := Finite.of_injective
  (fun p => (⟨p.i, Nat.lt_succ_of_le p.le⟩ : Fin (n+1)))
  (fun _ _ h => inj (congrArg Fin.val h))

end CutIndex

structure MatchingDiagram (n : ℕ) where
  obj : CutIndex n → Morita.DGAlgebra
  edge {p q : CutIndex n} (h : p.i < q.i) : Morita.DGAlgebra
  lo {p q : CutIndex n} (h : p.i < q.i) : obj p ⟶ edge h
  hi {p q : CutIndex n} (h : p.i < q.i) : obj q ⟶ edge h

namespace MatchingDiagram
variable (G : MatchingDiagram n)

abbrev shape (n : ℕ) : MulticospanShape where
  L := CutIndex n
  R := {pq : CutIndex n × CutIndex n // pq.1.i < pq.2.i}
  fst s := s.val.1
  snd s := s.val.2

def diagram : MulticospanIndex (shape n) Morita.DGAlgebra where
  left := G.obj
  right s := G.edge s.prop
  fst s := G.lo s.prop
  snd s := G.hi s.prop

def fork : Multifork G.diagram := limit.cone _

def limitObj : Morita.DGAlgebra := G.fork.pt

def cut (p : CutIndex n) : G.limitObj ⟶ G.obj p := G.fork.ι p

lemma compatibility {p q : CutIndex n} (h : p.i < q.i) :
    G.cut p ≫ G.lo h = G.cut q ≫ G.hi h :=
  G.fork.condition ⟨(p, q), h⟩

universe v u
variable {C : Type u} [Category.{v} C] (F : Morita.DGAlgebra ⥤ C) [PreservesFiniteLimits F]

def preservesLimit : IsLimit (G.fork.map F) := by
  classical
  letI := Fintype.ofFinite (shape n).L
  letI := Fintype.ofFinite (shape n).R
  exact G.fork.isLimitMapOfPreserves F (limit.isLimit _)

theorem cut_ext {Z : C} {f g : Z ⟶ F.obj G.limitObj}
    (h : ∀ p, f ≫ F.map (G.cut p) = g ≫ F.map (G.cut p)) :
    f = g :=
  Multifork.IsLimit.hom_ext (G.preservesLimit F) h

theorem lift {Z : C} (c : ∀ p, Z ⟶ F.obj (G.obj p))
    (h : ∀ {p q : CutIndex n} (e : p.i < q.i),
      c p ≫ F.map (G.lo e) = c q ≫ F.map (G.hi e)) :
    ∃ u : Z ⟶ F.obj G.limitObj, ∀ p, u ≫ F.map (G.cut p) = c p :=
  ⟨_, Multifork.IsLimit.fac (G.preservesLimit F) c (fun s => h s.prop)⟩

end MatchingDiagram

abbrev under : Morita.DGAlgebra ⥤ Type :=
  Morita.DGAlgebra.asChain ⋙ Chains.vectors ⋙ forget _

/-- Underlying chain map, with categorical arrow type. -/
abbrev ch {A B : Morita.DGAlgebra} (f : A ⟶ B) : A.complex ⟶ B.complex :=
  Morita.DGAlgebra.asChain.map f

namespace MatchingDiagram
variable (G : MatchingDiagram n)

lemma cut_inj {x y : G.limitObj.complex}
    (h : ∀ p, ch (G.cut p) x = ch (G.cut p) y) :
    x = y :=
  ((Multifork.isLimit_types_iff _).mp ⟨G.preservesLimit under⟩).injective
    (MulticospanIndex.sections.ext (funext h))

lemma cut_surj (x : ∀ p, (G.obj p).complex)
    (h : ∀ {p q : CutIndex n} (e : p.i < q.i),
      ch (G.lo e) (x p) = ch (G.hi e) (x q)) :
    ∃ y : G.limitObj.complex, ∀ p, ch (G.cut p) y = x p := by
  obtain ⟨y, hy⟩ := ((Multifork.isLimit_types_iff _).mp ⟨G.preservesLimit under⟩).surjective
    ⟨x, fun s => h s.prop⟩
  exact ⟨y, fun p => congrFun (congrArg MulticospanIndex.sections.val hy) p⟩

lemma compatibility_app {p q : CutIndex n} (h : p.i < q.i) (x : G.limitObj.complex) :
    ch (G.lo h) (ch (G.cut p) x) = ch (G.hi h) (ch (G.cut q) x) :=
  Chains.app_eq x (congrArg ch (G.compatibility h))

/-- Sections for right-hand legs, allowing one to solve constraints in order. -/
structure TriangularSection where
  sec {p q : CutIndex n} (h : p.i < q.i) : (G.edge h).complex ⟶ (G.obj q).complex
  ret {p q : CutIndex n} (h : p.i < q.i) : sec h ≫ ch (G.hi h) = 𝟙 _
  weakEq {p q : CutIndex n} (h : p.i < q.i) : WeakEq (G.hi h)
  triangular {p q r : CutIndex n} (h : p.i < q.i) (k : q.i < r.i)
    {x y z}
    (hxy : ch (G.lo h) x = ch (G.hi h) y)
    (hxz : ch (G.lo (h.trans k)) x = ch (G.hi (h.trans k)) z) :
    ch (G.hi (h.trans k)) (sec k (ch (G.lo k) y - ch (G.hi k) z)) = 0

end MatchingDiagram

lemma diff {X Y : Cochain} (f : X ⟶ Y) (x) : f (X.d x) = Y.d (f x) :=
  f.comm x

private lemma weakEq_of_primitive {A B : Morita.DGAlgebra} (f : A ⟶ B)
    (lift : ∀ x, A.complex.d x = 0 → ∀ y, B.complex.d y = ch f x →
      ∃ z, A.complex.d z = x ∧ ch f z = y) :
    WeakEq f := by
  rw [weakEq_alg, quasi_iff_total]
  constructor
  · intro x y e
    apply sub_eq_zero.mp
    obtain ⟨a, ha, h⟩ := A.complex.surj (x-y)
    have g : mapH (Morita.DGAlgebra.chainMap f) (A.complex.cl a ha) = 0 := by
      rw [h, CochainMap.map_sub, e, sub_self]
    rw [mapH_cl, Cochain.cl_eq0] at g
    obtain ⟨b, hb⟩ := g
    obtain ⟨z, hz, _⟩ := lift _ ha _ hb
    rw [← h, Cochain.cl_eq0]
    exact ⟨z, hz⟩
  · intro y
    obtain ⟨b, hb, rfl⟩ := B.complex.surj y
    obtain ⟨z, hz, rfl⟩ := lift 0 (map_zero _) b (by rw [hb, map_zero])
    exact ⟨A.complex.cl z hz, rfl⟩

private lemma lift_primitive {A B : Morita.DGAlgebra} {f : A ⟶ B} (we : WeakEq f)
    {a} (ha : A.complex.d a = 0) (b) (hb : B.complex.d b = ch f a) :
    ∃ z, A.complex.d z = a := by
  rw [weakEq_alg, quasi_iff_total] at we
  change a ∈ A.complex.d.range
  rw [← A.complex.cl_eq0 ha]
  apply we.1
  rw [mapH_cl, CochainMap.map_zero, Cochain.cl_eq0]
  exact ⟨b, hb⟩

namespace MatchingDiagram.TriangularSection
variable {G : MatchingDiagram n} (R : G.TriangularSection)
include R

/-- To lift a primitive with constraints, the induction step at q. -/
private lemma step (z : G.limitObj.complex) (q : CutIndex n)
    (x : ∀ p, (G.obj p).complex)
    (hx : ∀ p, (G.obj p).complex.d (x p) = ch (G.cut p) z)
    (h : ∀ {r p : CutIndex n} (e : r.i < p.i), p.i < q.i →
      ch (G.lo e) (x r) = ch (G.hi e) (x p)) :
    ∃ y, (G.obj q).complex.d y = ch (G.cut q) z ∧
      ∀ {p : CutIndex n} (e : p.i < q.i), ch (G.lo e) (x p) = ch (G.hi e) y := by
  suffices aux : ∀ i, i ≤ q.i →
      ∃ y, (G.obj q).complex.d y = ch (G.cut q) z ∧
        ∀ {p : CutIndex n} (e : p.i < q.i),
          p.i < i → ch (G.lo e) (x p) = ch (G.hi e) y by
    obtain ⟨y, hy, g⟩ := aux _ le_rfl
    exact ⟨y, hy, fun e => g e e⟩
  intro i
  induction i with
  | zero =>
    exact fun _ => ⟨x q, hx q, fun _ hp => False.elim (Nat.not_lt_zero _ hp)⟩
  | succ i ih =>
    intro hi
    obtain ⟨y, hy, g⟩ := ih (Nat.le_of_succ_le hi)
    let p := CutIndex.of (Nat.le_trans (Nat.le_of_succ_le hi) q.le)
    have e : p.i < q.i := hi
    refine ⟨y + R.sec e (ch (G.lo e) (x p) - ch (G.hi e) y), ?_, ?_⟩
    · rw [map_add, hy, ← diff, map_sub, ← diff, ← diff, hy, hx,
        G.compatibility_app, sub_self, map_zero, add_zero]
    · intro r hr hri
      rw [map_add]
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hri) with hrp | hrp
      · have erp : r.i < p.i := hrp
        rw [R.triangular erp e (h erp e) (g hr hrp), add_zero]
        exact g hr hrp
      · have : r = p := CutIndex.inj hrp
        subst r
        rw [← Chains.comp_apply, R.ret, Chains.id_apply, add_sub_cancel]

private lemma all_steps {z} (hz : G.limitObj.complex.d z = 0)
    {v} (hv : (G.obj (.first n)).complex.d v = ch (G.cut (.first n)) z)
    (m : ℕ) (hm : m ≤ n) :
    ∃ x : ∀ p, (G.obj p).complex,
      x (.first n) = v ∧
      (∀ p, (G.obj p).complex.d (x p) = ch (G.cut p) z) ∧
      ∀ {p q : CutIndex n} (e : p.i < q.i), q.i ≤ m →
        ch (G.lo e) (x p) = ch (G.hi e) (x q) := by
  classical
  induction m with
  | zero =>
    have ex (q : CutIndex n) : ∃ x, (G.obj q).complex.d x = ch (G.cut q) z := by
      rcases q.i.eq_zero_or_pos with hi|hi
      · have : q = CutIndex.first n := CutIndex.inj hi
        subst q
        exact ⟨_, hv⟩
      · have e : (CutIndex.first n).i < q.i := hi
        exact lift_primitive (R.weakEq e) (by rw [← diff, hz, map_zero]) (ch (G.lo e) v)
          (by rw [← diff, hv, G.compatibility_app])
    choose x hx using ex
    refine ⟨Function.update x (.first n) v, Function.update_self .., ?_, ?_⟩
    · intro p
      by_cases h : p = CutIndex.first n
      · subst p
        rw [Function.update_self]; exact hv
      rw [Function.update_of_ne h]; exact hx _
    · intro p q e hq; omega
  | succ m ih =>
    obtain ⟨x, hx₀, hx, h⟩ := ih (Nat.le_of_succ_le hm)
    let q := CutIndex.of hm
    obtain ⟨y, hy, g⟩ := R.step z q x hx
      (fun e hi => h e (Nat.lt_succ_iff.mp hi))
    have eq : q.i = m+1 := rfl
    refine ⟨Function.update x q y, ?_, ?_, ?_⟩
    · have : CutIndex.first n ≠ q :=
        fun s => Nat.zero_ne_add_one _ ((congrArg CutIndex.i s).trans eq)
      rw [Function.update_of_ne this, hx₀]
    · intro p
      by_cases hp : p = q
      · subst p
        rw [Function.update_self]; exact hy
      rw [Function.update_of_ne hp]; exact hx _
    · intro r p e hi
      have : r ≠ q := by intro s; rw [s] at e; omega
      rw [Function.update_of_ne this]
      by_cases hp : p = q
      · subst p
        rw [Function.update_self]; exact g _
      rw [Function.update_of_ne hp]
      apply h
      have : p.i ≠ q.i := fun s => hp (CutIndex.inj s)
      omega

lemma weakEq_first : WeakEq (G.cut (.first n)) := by
  apply weakEq_of_primitive
  intro z hz v hv
  obtain ⟨x, hx₀, hx, h⟩ := R.all_steps hz hv n le_rfl
  obtain ⟨y, hy⟩ := G.cut_surj x (fun e => h e (CutIndex.le _))
  exact ⟨y, G.cut_inj (fun p => by rw [diff, hy, hx]), (hy _).trans hx₀⟩

end MatchingDiagram.TriangularSection

namespace MatchingDiagram

lemma triple (G : MatchingDiagram n) {p q r : CutIndex n} (h : p.i < q.i) (k : q.i < r.i)
    {s : (G.edge k).complex ⟶ (G.obj r).complex}
    {W : Morita.DGAlgebra} (u : G.edge h ⟶ W) (v : G.edge (h.trans k) ⟶ W)
    (w : G.edge k ⟶ W)
    (hp : G.lo h ≫ u = G.lo (h.trans k) ≫ v)
    (hq : G.hi h ≫ u = G.lo k ≫ w)
    (hr : G.hi (h.trans k) ≫ v = G.hi k ≫ w)
    (fac : ∃ t, s ≫ ch (G.hi (h.trans k)) = ch w ≫ t)
    {x y z}
    (hxy : ch (G.lo h) x = ch (G.hi h) y)
    (hxz : ch (G.lo (h.trans k)) x = ch (G.hi (h.trans k)) z) :
    ch (G.hi (h.trans k)) (s (ch (G.lo k) y - ch (G.hi k) z)) = 0 := by
  have e : ch w (ch (G.lo k) y) = ch w (ch (G.hi k) z) :=
    (Chains.app_eq y (congrArg ch hq.symm)).trans <|
      (congrArg (ch u) hxy.symm).trans <|
      (Chains.app_eq x (congrArg ch hp)).trans <|
      (congrArg (ch v) hxz).trans (Chains.app_eq z (congrArg ch hr))
  obtain ⟨t, ht⟩ := fac
  rw [← Chains.comp_apply, ht, Chains.comp_apply, map_sub, e, sub_self, map_zero]

end MatchingDiagram

end

end OAI.CategoryTheory.HorizontalBar.Cotensor

namespace OAI.CategoryTheory.HorizontalBar.Cotensor

noncomputable section

open _root_.CategoryTheory MonoidalCategory DG
open scoped Whiskering

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

variable {A : BarAlgebra}
variable {i j k l m n : ℕ}

structure LeftAction (A : BarAlgebra) where
  fixLast : Prop
  obj : ℕ → BigradedDG.Morita.DGAlgebra
  split {n : ℕ} (i j : ℕ) (h : i+j = n) : obj n ⟶ A.obj i ⊗ obj j
  zero_split (j : ℕ) :
    split 0 j (Nat.zero_add j) = (λ_ _).inv ≫ A.unitIso.inv ▷ₘ _
  coassoc {n : ℕ} (i j k a b : ℕ) (hi : i+j = a) (hj : j+k = b)
    (h : a+k = n) (e : i+b = n) :
    split a k h ≫ A.forward.split i j hi ▷ₘ _ ≫ (α_ _ _ _).hom =
      split i b e ≫ _ ◁ₘ split j k hj
  act {n m : ℕ} (f : SimplexMap n m) (e : f 0 = 0) (h : fixLast → f m = n) :
    obj n ⟶ obj m
  act_id (n : ℕ) :
    act (.id n) (SimplexMap.id_at (Nat.zero_le _)) (fun _ => SimplexMap.id_at le_rfl) = 𝟙 _
  act_seq {n m l : ℕ} (f : SimplexMap n m) (g : SimplexMap m l)
    (e h e₁ h₁ e₂ h₂) :
    act (f.seq g) e h = act f e₁ h₁ ≫ act g e₂ h₂
  act_split {n m i i' j j' : ℕ} {f : SimplexMap n m} (p : ActiveMap i i')
    {q : SimplexMap j j'} (s : f.Bisects p.toSimplexMap q)
    (e h e' h') :
    act f e h ≫ split i' j' s.tgt =
      split i j s.src ≫ (A.forward.act p ⊗ₘ act q e' h')

def LeftAction.Segal (Y : LeftAction A) : Prop :=
  ∀ {n : ℕ} (i j : ℕ) (h : i+j = n), WeakEq (Y.split i j h)

namespace CutIndex

abbrev gap (p q : CutIndex n) := q.i - p.i

lemma early {p q : CutIndex n} (h : p.i < q.i) : p.i + gap p q = q.i :=
  Nat.add_sub_of_le h.le

lemma late {p q : CutIndex n} (h : p.i < q.i) : gap p q + q.j = p.j := by
  have := early h
  have := p.sum
  have := q.sum
  omega

end CutIndex

open CutIndex

variable {x : ℕ → BigradedDG.Morita.DGAlgebra} (X : ModuleAction A x) (Y : LeftAction A)

/-- Constraints indexed by strict pairs. -/
def matchingDiagram (n : ℕ) : MatchingDiagram n where
  obj p := x p.i ⊗ Y.obj p.j
  edge {p q} _ := x p.i ⊗ A.obj (gap p q) ⊗ Y.obj q.j
  lo h := _ ◁ₘ Y.split _ _ (late h)
  hi h := X.split _ _ (early h) ▷ₘ _ ≫ (α_ _ _ _).hom

def limitObj (n : ℕ) : BigradedDG.Morita.DGAlgebra := (matchingDiagram X Y n).limitObj

def cut (i j : ℕ) (h : i+j = n) : limitObj X Y n ⟶ x i ⊗ Y.obj j :=
  (matchingDiagram X Y n).cut ⟨i, j, h⟩

lemma compatibility (i t j a b : ℕ) (ha : i+t = a) (hb : t+j = b)
    (h : a+j = n) (e : i+b = n) :
    cut X Y a j h ≫ X.split i t ha ▷ₘ _ ≫ (α_ _ _ _).hom =
      cut X Y i b e ≫ _ ◁ₘ Y.split t j hb := by
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · obtain rfl : i = a := ha
    obtain rfl : j = b := (Nat.zero_add j).symm.trans hb
    rw [X.split_zero, Y.zero_split]
    monoidal_diagram
  · have : t = a-i := by omega
    subst t
    exact ((matchingDiagram X Y n).compatibility (p := ⟨i, b, e⟩) (q := ⟨a, j, h⟩)
      (by change i < a; omega)).symm

variable {Z : BigradedDG.Morita.DGAlgebra}

open Limits

section
variable (F : BigradedDG.Morita.DGAlgebra ⥤ BigradedDG.Morita.DGAlgebra) [PreservesFiniteLimits F]

lemma limitObj_ext_F {f g : Z ⟶ F.obj (limitObj X Y n)}
    (h : ∀ i j p, f ≫ F.map (cut X Y i j p) = g ≫ F.map (cut X Y i j p)) :
    f = g :=
  (matchingDiagram X Y n).cut_ext _ fun p => h p.i p.j p.sum

lemma universal
    (c : ∀ i j, i+j = n → (Z ⟶ F.obj (x i ⊗ Y.obj j)))
    (w : ∀ i t j a b ha hb h e,
      c a j h ≫ F.map (X.split i t ha ▷ₘ _ ≫ (α_ _ _ _).hom) =
      c i b e ≫ F.map (_ ◁ₘ Y.split t j hb)) :
    ∃! f : Z ⟶ F.obj (limitObj X Y n), ∀ i j p, f ≫ F.map (cut X Y i j p) = c i j p := by
  obtain ⟨f, hf⟩ := (matchingDiagram X Y n).lift F (fun p => c p.i p.j p.sum)
    (fun e => (w _ _ _ _ _ (early e) (late e) _ _).symm)
  have g i j p : f ≫ F.map (cut X Y i j p) = c i j p := hf ⟨i, j, p⟩
  exact ⟨f, g, fun _ u => limitObj_ext_F X Y F (fun i j p => (u i j p).trans (g i j p).symm)⟩

end

lemma limitObj_ext {f g : Z ⟶ limitObj X Y n}
    (h : ∀ i j p, f ≫ cut X Y i j p = g ≫ cut X Y i j p) :
    f = g := limitObj_ext_F X Y (𝟭 _) h

section
variable
  (c : ∀ i j, i+j = n → (Z ⟶ x i ⊗ Y.obj j))
  (w : ∀ i t j a b ha hb h e,
    c a j h ≫ X.split i t ha ▷ₘ _ ≫ (α_ _ _ _).hom =
    c i b e ≫ _ ◁ₘ Y.split t j hb)

def lift : Z ⟶ limitObj X Y n :=
  (universal X Y (𝟭 _) c w).exists.choose

lemma lift_cut (i j : ℕ) (h : i+j = n) :
    lift X Y c w ≫ cut X Y i j h = c i j h :=
  (universal X Y (𝟭 _) c w).exists.choose_spec i j h

end

section
variable {S : BigradedDG.Morita.DGAlgebra}

lemma limitObj_ext_t {f g : Z ⟶ limitObj X Y n ⊗ S}
    (h : ∀ i j p, f ≫ cut X Y i j p ▷ₘ S = g ≫ cut X Y i j p ▷ₘ S) :
    f = g := limitObj_ext_F X Y (tensorRight _) h

variable
  (c : ∀ i j, i+j = n → (Z ⟶ (x i ⊗ Y.obj j) ⊗ S))
  (w : ∀ i t j a b ha hb h e,
    c a j h ≫ (X.split i t ha ▷ₘ _ ≫ (α_ _ _ _).hom) ▷ₘ S =
    c i b e ≫ (_ ◁ₘ Y.split t j hb) ▷ₘ S)

def liftT : Z ⟶ limitObj X Y n ⊗ S :=
  (universal X Y (tensorRight _) c w).exists.choose

lemma liftT_cut (i j : ℕ) (h : i+j = n) :
    liftT X Y c w ≫ cut X Y i j h ▷ₘ S = c i j h :=
  (universal X Y (tensorRight _) c w).exists.choose_spec i j h

end

/-! Cut a strand f at a target cut. -/

lemma bisect (f : SimplexMap n m) (e : i+j = m) :
    ∃ u v, ∃ p : LastPreserving u i, ∃ q : SimplexMap v j, f.Bisects p.toSimplexMap q := by
  obtain ⟨u, v, p, q, s⟩ := f.parts e
  exact ⟨_, _, ⟨p, s.last⟩, q, s⟩

lemma bisect_lastPreserving (f : LastPreserving n m) (e : i+j = m) :
    ∃ u v, ∃ p : LastPreserving u i, ∃ q : ActiveMap v j,
      f.Bisects p.toSimplexMap q.toSimplexMap := by
  obtain ⟨u, v, p, q, s⟩ := bisect f.toSimplexMap e
  exact ⟨u,v,p,⟨⟨q,s.finish.mp f.last⟩,s.first⟩,s⟩

private lemma mkpart (f : SimplexMap n m) (g : Y.fixLast → f m = n) (e : i+j = m) :
    ∃ w, ∀ {u v} (p : LastPreserving u i) {q : SimplexMap v j}
      (s : f.Bisects p.toSimplexMap q),
      w = cut X Y u v s.src ≫
        (X.act p ⊗ₘ Y.act q s.first (fun h => s.finish.mp (g h))) := by
  obtain ⟨u, v, p, q, s⟩ := bisect f e
  refine ⟨cut X Y u v s.src ≫ (X.act p ⊗ₘ Y.act q s.first (fun h => s.finish.mp (g h))), ?_⟩
  intro u' v' p' q' s'
  obtain rfl : u = u' := s.cut.symm.trans s'.cut
  obtain rfl : v = v' := Nat.add_left_cancel (s.src.trans s'.src.symm)
  obtain rfl : p = p' := LastPreserving.ext_simplexMap (s.unique_left s')
  obtain rfl : q = q' := s.unique_right s'
  rfl

private def part (f : SimplexMap n m) (g : Y.fixLast → f m = n)
    (i j : ℕ) (e : i+j = m) :=
  (mkpart X Y f g e).choose

private lemma part_eq {f : SimplexMap n m} (g : Y.fixLast → f m = n)
    (p : LastPreserving k i) {q : SimplexMap l j} (s : f.Bisects p.toSimplexMap q) :
    part X Y f g i j s.tgt = cut X Y k l s.src ≫
      (X.act p ⊗ₘ Y.act q s.first (fun h => s.finish.mp (g h))) :=
  (mkpart X Y f g s.tgt).choose_spec p s

def move (f : SimplexMap n m) (g : Y.fixLast → f m = n) : limitObj X Y n ⟶ limitObj X Y m :=
  lift X Y (part X Y f g) (by
    intro i t j a b ha hb h e
    subst b
    obtain ⟨a', j', u, r, s⟩ := bisect f h
    obtain ⟨i', t', p, q, d⟩ := bisect_lastPreserving u ha
    obtain ⟨v, s', d'⟩ := s.rotate d
    rw [part_eq X Y g u s, part_eq X Y g p s']
    monoidal_diagram [
      X.act_split (p := p) (q := q) (f := u) d.src d.tgt d.toSplits,
      Y.act_split q d' s'.first (fun w => s'.finish.mp (g w))
        s.first (fun w => s.finish.mp (g w)),
      compatibility X Y i' t' j' a' (t'+j') d.src rfl s.src s'.src])

lemma move_cut {f : SimplexMap n m} (g : Y.fixLast → f m = n)
    (p : LastPreserving k i) {q : SimplexMap l j} (s : f.Bisects p.toSimplexMap q) :
    move X Y f g ≫ cut X Y i j s.tgt = cut X Y k l s.src ≫
      (X.act p ⊗ₘ Y.act q s.first (fun h => s.finish.mp (g h))) := by
  rw [move, lift_cut, part_eq X Y g p s]

lemma move_id (n : ℕ) (h) : move X Y (.id n) h = 𝟙 _ := by
  refine limitObj_ext X Y fun i j e => ?_
  rw [move_cut X Y h (.id i) (SimplexMap.id_bisects e),
    X.act_id, Y.act_id, id_tensorHom_id, Category.id_comp, Category.comp_id]

lemma move_seq (f : SimplexMap n m) (g : SimplexMap m l) (h hf hg) :
    move X Y (f.seq g) h = move X Y f hf ≫ move X Y g hg := by
  refine limitObj_ext X Y fun i j e => ?_
  obtain ⟨u, v, p, q, d⟩ := bisect g e
  obtain ⟨u', v', p', q', d'⟩ := bisect f d.src
  rw [Category.assoc, move_cut X Y hg p d, ← Category.assoc (move X Y f hf),
    move_cut X Y hf p' d', Category.assoc, tensorHom_comp_tensorHom,
    move_cut X Y h (p'.seq p) (d'.seq d), X.act_seq,
    Y.act_seq q' q _ _ d'.first (fun w => d'.finish.mp (hf w))
      d.first (fun w => d.finish.mp (hg w))]

end

end OAI.CategoryTheory.HorizontalBar.Cotensor
