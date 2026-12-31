module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Pace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth.Linear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth.Rails

/-!
# Transactions with arms

Each fresh strip variable comes with ribbon and baseline. The arm
clause asks additionally for certain actual readings on the variable.
The rig sets the names and step; an add-on can make further requests.
For proofs we equip transactions with tax shifts τ ≤ 0, purchasing
at lower intercept on each variable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

structure Rack (J : Type) where
  ribbon : J → Ribbon
  base : J → ℝ
  arm : J → Clause

namespace Rack
variable {J : Type} (R : Rack J)
def loom : Loom J := ⟨fun j => (R.ribbon j).l,fun j => (R.ribbon j).u,R.base⟩
lemma loom_good : R.loom.Good := ⟨fun _ => (R.ribbon _).lt,fun _ => (R.ribbon _).away⟩
def ask (j : J) := (R.arm j).ask (R.base j)
lemma rate (j : J) : Rate (R.ask j) := (R.arm j).rate _
end Rack

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {τ : ℝ} {J : Type} [Fintype J]

structure Rig (w : World D) (a : Apt N) (R : Rack J) where
  c : Cloth w R.loom
  m : Ω → ℕ

namespace Rig

variable {R : Rack J} (T : Rig w a R)

structure Ready : Prop where
  fast : Tendsto T.m D.U atTop
  late (j) : (R.arm j).Late (T.c.over 0) a T.m (T.c.x j)

def arms (τ : ℝ) : D.Basket :=
  ⨆ j, (R.arm j).lot D a T.m (T.c.x j) τ

def total (H : ℝ → D.Basket) (τ : ℝ) : D.Basket :=
  T.arms τ ⊔ H τ

structure AddOn (H : ℝ → D.Basket) : Prop where
  legal {τ : ℝ} (ht : τ ≤ 0) : (T.c.over τ).Legal (H τ)
  taxes {τ : ℝ} (ht : τ ≤ 0) : T.c.Taxes τ (H 0) (H τ)

end Rig

lemma Clause.taxes {R : Rack J} {C : Cloth w R.loom} {X}
    (h : C.Mild X) (ht : τ ≤ 0) (s : Clause) (m) :
    C.Taxes τ (s.lot D a m X 0) (s.lot D a m X τ) := by
  refine Cloth.taxes_iSup fun f => ?_
  rw [add_zero]
  exact h.taxes ht _ _ _

namespace Rig
variable {R : Rack J} {T : Rig w a R} {H : ℝ → D.Basket}

lemma AddOn.taxes_total (h : T.AddOn H) (ht : τ ≤ 0) :
    T.c.Taxes τ (T.total H 0) (T.total H τ) :=
  (show T.c.Taxes τ (T.arms 0) (T.arms τ)
    from Cloth.taxes_iSup fun j => Clause.taxes (T.c.mild_x j) ht _ _).sup (h.taxes ht)

variable [Engine] [Nontrivial N]

lemma rides (T : Rig w a R) (τ j) :
    Rides (T.c.over τ) (T.c.x j) (R.ribbon j) (R.base j + τ) :=
  T.c.rails τ j

lemma rides_zero (T : Rig w a R) (j) : Rides (T.c.over 0) (T.c.x j) (R.ribbon j) (R.base j) :=
  add_zero (R.base j) ▸ T.rides 0 j

lemma ready_along (a) (C : Cloth w R.loom) : ∀ᶠ m in D.diagonal, Ready (a := a) ⟨C,m⟩ := by
  have k (j) : Rides (C.over 0) (C.x j) (R.ribbon j) (R.base j) :=
    (Rig.rides_zero (a := a) ⟨C,D.rank⟩ j)
  filter_upwards [tendsto_slow,eventually_all.mpr fun j => (R.arm j).late (k j) a]
    with m hm h
  exact ⟨hm,h⟩

lemma exists_ready (w : World D) (a : Apt N) (R : Rack J) : ∃ T : Rig w a R, T.Ready :=
  let ⟨_⟩ := Cloth.nonempty w R.loom_good
  let ⟨_,h⟩ := (ready_along a ‹Cloth w R.loom›).exists
  ⟨_,h⟩

lemma legal_arms (T : Rig w a R) (τ) : (T.c.over τ).Legal (T.arms τ) :=
  legal_iSup fun j => Clause.legal _ (T.rides τ j)

lemma AddOn.legal_total (h : T.AddOn H) (ht : τ ≤ 0) :
    (T.c.over τ).Legal (T.total H τ) :=
  (T.legal_arms τ).union (h.legal ht)

structure Active (T : Rig w a R) (τ : ℝ) (v : World D) : Prop where
  over : T.c.over τ ≤ v
  arms : v.Has (T.arms τ)

structure Done (T : Rig w a R) (H : ℝ → D.Basket) (τ : ℝ) (v : World D) : Prop
    extends Active T τ v where
  head : v.Has (H τ)

omit [Engine] [Nontrivial N] in
lemma Active.le (p : T.Active τ v) : w ≤ v := (T.c.le_over τ).trans p.over

omit [Engine] [Nontrivial N] in
lemma Done.extend {u} (p : T.Done H τ v) (k : v ≤ u) : T.Done H τ u :=
  ⟨⟨p.over.trans k,p.arms.extend k⟩,p.head.extend k⟩

lemma Active.rides (p : T.Active τ v) (j) :
    Rides v (T.c.x j) (R.ribbon j) (R.base j + τ) :=
  (T.rides τ j).extend p.over

lemma Active.yields (p : T.Active τ v) (h : T.Ready) (M : Model D.rawData) [Good M] (j) :
    Posted M a v (T.c.x j) (fun q => R.ask j q + τ) :=
  Clause.yields _ M (p.rides j) h.fast
    (p.arms.subset (le_iSup (fun j => (R.arm j).lot D a T.m (T.c.x j) τ) j))

lemma Active.post (p : T.Active 0 v) (h : T.Ready) (M : Model D.rawData) [Good M] (j) :
    Posted M a v (T.c.x j) (R.ask j) :=
  (p.yields h M j).mono (fun _ => le_of_eq (add_zero _).symm)

/-- World after transaction with tax. -/
def AddOn.run (g : T.AddOn H) (ht : τ ≤ 0) : World D :=
  (T.c.over τ).add (T.total H τ) (g.legal_total ht)

lemma AddOn.done (g : T.AddOn H) (ht : τ ≤ 0) : T.Done H τ (g.run ht) :=
  have h := World.has_add (g.legal_total ht)
  ⟨⟨World.le_add _,h.subset le_sup_left⟩,h.subset le_sup_right⟩

end Rig

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
