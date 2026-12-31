module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Aerial
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Taper
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Clerk

/-!
# Air transfer

Recover root intake with small ambiguity from the leaf
desk restricted to the edge.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

namespace Gazette

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ} [Fact p.Prime]
  (g : Gazette K E p) (T : Zoom E)
  {I : Type} [Fintype I]
  {J : Finset ℕ} {z x y : ℕ}


theorem tree_edge (h : x ≠ y) {a : Seam K} (ha : Postcard a) :
    Tree {x,y} {seam x y a} :=
  LoomTree.edge h ha.nonneg ha.compact ha.flip.compact

omit [Fintype I] in
theorem silent_empty {g : Gazette K E p} {B : g.Room I x} (hb : B.Lit) (m) :
    (B.Y.F m).Silent ∅ :=
  (hb.climate {x} (by simp)).silent (LoomTree.nil x) m

def postDesk (B : g.Room I x) (q : Paint K) (k : Set (Paint K)) :
    g.Issue T I →ₗ[T.target.R] Wire T (g.floorX B k q) :=
  (send T (fun _ => (B.Y.F _).res (empty_subset k) q)).comp (g.desk T B q)

def Injects (B : g.Room I x) (k : Set (Paint K)) (q : Paint K) : Prop :=
  ∀ m, Function.Injective (((B.Y.F m).res (empty_subset k) q).H 1)

def Crossing (v : g.Medium I) (a : Seam K) (B : g.Room I x) (C : g.Room I y)
    (q q' : Paint K) : Prop :=
  ∀ᶠ n in uf.f, ∃ f : g.floorX C {seam x y a} q' n ⟶d g.floorX B {seam x y a} q n,
    Trail C B f (g.voice v x y a n)

variable {g T} {B : g.Room I x} {C : g.Room I y}
  {v : g.Medium I} {t : g.Medium MonoT}
  {q q' : Paint K} {V : Type} [AddCommGroup V] [Module T.target.R V]

  {bill : g.Issue T I →ₗ[T.target.R] V}

theorem cross (hp : (rat p).toPlace ∈ g.S)
    (hx : x ∈ J) (hy : y ∈ J) (h : x ≠ y) {a} (ha : Postcard a)
    (hb : g.Seating T t z B {seam x y a}) (hc : g.Seating T t z C {seam x y a})
    (hq : g.Fare x q) (hq' : g.Fare y q')
    (inj : g.Injects B {seam x y a} q) (c : g.Crossing v a B C q q')
    {u} (read : Offers T.target (g.Valid T J z v t)
      (g.postDesk T C q' {seam x y a}) bill u) :
    Offers T.target (g.Valid T J z v t) (g.desk T B q) bill u := by
  intro _ _ _ s val zero
  refine (channel T.target _ _ ?_).trans (read s val zero)
  intro i e
  simp only [LinearMap.comp_apply, postDesk, send_null] at e
  apply T.ext
  have m : g.Matched T z v t (s i) x y a := val i _ hx _ hy h _ ha
  filter_upwards [m.fork hp hb hc hq hq', T.eventually c,
    e,
    T.rep_zero (X := fun n => (g.floorX B ∅ q n).H 1)] with _ fork c w l
  obtain ⟨_,f⟩ := c
  have sil := (hb.1.climate {x,y} (by simp)).silent (tree_edge h ha)
  have eq := fork.eq (Route.follow hb.1 hc.1 hb.1 (sil _) (.id ..) f)
  unfold atDesk at eq
  rw [DC.id_H,LinearMap.id_apply,w,map_zero] at eq
  rw [l]
  exact inj _ (eq.trans (map_zero _).symm)


private theorem cap (hp : (rat p).toPlace ∈ g.S)
    (hb : B.Lit) {b} (ha : B.Raise b) {c e d} (he : e ≤ c)
    {u} (meter : T.target.length (send T (page p b g.S x ∅ d he)).ker ≤ u)
    {r total} (h : Offers T.target (g.Valid T J z v t)
      (g.desk T B (g.line x d e)) bill r) (le : r + u ≤ total) :
    Offers T.target (g.Valid T J z v t) (g.intake T x d c) bill total := by
  intro _ _ _ s val zero
  let f := send T (page p b g.S x ∅ d he)
  refine (channelLoss T.target _ _ _ ?_).trans ((add_le_add (h s val zero)
    ((sideband _ f (pack_injective ..)).trans meter)).trans le)
  intro i eq
  unfold f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← intake_pack,
    ha.page_caulk T hb (silent_empty hb) hp, ← desk_line]
  exact eq


theorem supply [ForestTheorem] {test : NNReal → Type}
    [∀ D, AddCommGroup (test D)] [∀ D, Module T.target.R (test D)]
    {charge : ∀ D, g.Issue T I →ₗ[T.target.R] test D}
    (hp : (rat p).toPlace ∈ g.S) (arch : archPin ∈ g.S)
    (loaf : Loaf ((g.box I).F 1)) (cl : Climate p (g.box I) {x})
    (air : ∀ δ : ℝ, 0 < δ → ∀ u : ℝ, 0 < u →
      ∃ (B : g.Room I x) (c e : ℝ), B.Lit ∧ (∃ b, B.Raise b) ∧ 0 < c ∧ e ≤ c ∧
      c - e + B.rent 1 * Real.log p ≤ δ ∧
      ∀ᶠ d in atTop, ∀ᶠ D in atTop, Offers T.target (g.Valid T J z v t)
        (g.desk T B (g.line x d e)) (charge D) (ENNReal.ofReal u)) :
    g.Supplies T J x z v t charge := by
  intro ε hε
  have hx : x ∈ ({x} : Finset ℕ) := by simp
  obtain ⟨_,fin,slice⟩ := loaf.slice (LoomTree.nil x) hx
  have half := half_pos hε
  obtain ⟨_,pos,_,le⟩ := loss_choice (ENNReal.mul_ne_top kilo_finite fin) half
  obtain ⟨_,_,_,hb,⟨_,ha⟩,hc,he,cost,test⟩ := air _ pos _ half
  refine ⟨_,hc,?_⟩
  filter_upwards [ha.meter T hb hp arch (LoomTree.nil x) hx cl fin slice he,test] with _ meter v
  filter_upwards [v] with _ h
  refine cap hp hb ha he (u := ENNReal.ofReal (ε/2)) ?_ h ?_
  · refine meter.le.trans (le_trans ?_ le)
    rw [← mul_assoc]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal cost)
  · rw [← ENNReal.ofReal_add half.le half.le, add_halves]

end Gazette

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
