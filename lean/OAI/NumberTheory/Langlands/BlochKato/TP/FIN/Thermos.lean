module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Handle
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.FINBench
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Mileage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Hilt

/-!
# Thinness and temperature scheduling

Under polish of the patches and LoomTree hypotheses, the modules needed
in FIN are thin. We also manage uniform heat conditions over a bench.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP Function Filter
open scoped NNReal

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ}

namespace Node

def Shiny (N : Node K E.R) := ∀ m, (N.W.F m).Polished

namespace Handle
variable {N : Node K E.R} {T} (h : N.Handle p T) (s : N.Shiny)
include h s

lemma polished (d m) : ((N.slot d).X m).Polished :=
  (s m).slot h.finite (h.reg m) _

lemma thin (d) : (N.Γ d).Thin p where
  budget := (h.flat d).cycles_budget 0
  stone m := ((h.polished s d m).stone 0).of_bijective
    (E.equivar_linearMap _) (h.nonneg d m).bij
  finite := (E.length_equiv (LinearEquiv.ofBijective _ (h.nonneg d 1).bij)).trans_ne
    ((h.polished s d 1).finite 0)

/-- Cold H¹. -/
lemma thin_H {d} (cold : N.Focus d 1) : ((N.slot d).H 1).Thin p where
  budget := (h.flat d).H_budget 1 (cold 1 _ (by decide))
  stone m := (h.polished s d m).stone 1
  finite := (h.polished s d 1).finite 1

lemma window_polished (d m u x) {t} (ht : 0 ≤ t) :
    ((N.W.slot (N.panes u x t) (N.twist d)).X m).Polished :=

  (s m).slot (h.window_forest u x ht).finite
    ((h.green.can m).choose_spec.loom.reg (h.window_forest u x ht)) _

end Handle
end Node
end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]


namespace Bench
variable (Q : Bench A p I)

structure All (P : Node K A.E.R → Finset ℕ → Prop) : Prop where
  vm (x) : P (Q.vm x) {x.val}
  vx (x) : P (Q.vx x) {x.val}
  mx (e) : P (Q.mx e) {e.x.val,e.y.val}
  my (e) : P (Q.my e) {e.x.val,e.y.val}
  xx (e) : P (Q.xx e) {e.x.val,e.y.val}
  xy (e) : P (Q.xy e) {e.x.val,e.y.val}
  y (e) : P (Q.y e) {e.x.val,e.y.val}

abbrev Color (d : Holes) (i : ℤ) := Q.All (fun N _ => N.Focus d i)

structure Hot (w : VPlace) (h : ℝ≥0) : Prop where
  hot : Q.Color (Q.hot h) 0
  stake : Q.Color (Q.stake w h) 0
  sunStake : Q.Color (Q.sunStake w h) 0
  wide : Q.Color (Q.wide w h) 0

abbrev Held := Q.All (fun N T => N.Handle p T)
abbrev Bright := Q.All (fun N _ => N.Shiny)

variable {Q}

lemma All.imp {P R : Node K A.E.R → Finset ℕ → Prop}
    (h : Q.All P) (f : ∀ N T, P N T → R N T) : Q.All R where
  vm i := f _ _ (h.vm i)
  vx i := f _ _ (h.vx i)
  mx i := f _ _ (h.mx i)
  my i := f _ _ (h.my i)
  xx i := f _ _ (h.xx i)
  xy i := f _ _ (h.xy i)
  y i := f _ _ (h.y i)


lemma often_all {α : Type} {l : Filter α} (P : α → Node K A.E.R → Finset ℕ → Prop)
    (h : Q.All (fun N T => ∀ᶠ a in l, P a N T)) : ∀ᶠ a in l, Q.All (P a) := by
  filter_upwards [
    eventually_all.mpr h.vm,
    eventually_all.mpr h.vx,
    eventually_all.mpr h.mx,
    eventually_all.mpr h.my,
    eventually_all.mpr h.xx,
    eventually_all.mpr h.xy,
    eventually_all.mpr h.y] with _ a b c d e f g
  exact ⟨a,b,c,d,e,f,g⟩

def vary (Q : Bench A p I) (d : ℝ≥0) : Bench A p I := {Q with D := d}

lemma All.vary {P} (h : Q.All P) (d) : (Q.vary d).All P :=
  ⟨h.vm,h.vx,h.mx,h.my,h.xx,h.xy,h.y⟩

lemma freeze [Fabric.ForestTheorem] (h : Q.Held) (s : 1 < Q.S.card) :
    ∀ᶠ (d : ℝ≥0) in atTop,
      (Q.vary d).Color (Q.vary d).cold 1 ∧ (Q.vary d).Color (Q.vary d).day 1 := by
  let P := fun d (N : Node K A.E.R) (_ : Finset ℕ) =>
    N.Focus (Q.vary d).cold 1 ∧ N.Focus (Q.vary d).day 1
  have : ∀ᶠ d in atTop, Q.All (P d) := often_all P
    (h.imp (fun _ _ k => k.freeze s Q.J Q.b))
  filter_upwards [this] with d hd
  exact ⟨(hd.vary d).imp (fun _ _ g => g.1),(hd.vary d).imp (fun _ _ g => g.2)⟩


lemma heat [Fabric.ForestTheorem] (h : Q.Held) (w) :
    ∀ᶠ d in atTop, Q.Hot w d := by
  let P := fun d (N : Node K A.E.R) (_ : Finset ℕ) =>
    N.Focus (Q.hot d) 0 ∧ N.Focus (Q.stake w d) 0 ∧
    N.Focus (Q.sunStake w d) 0 ∧ N.Focus (Q.wide w d) 0
  have : ∀ᶠ d in atTop, Q.All (P d) := often_all P (h.imp (fun _ _ k => k.heat Q.toRoute w))
  filter_upwards [this] with d hd
  exact ⟨hd.imp (fun _ _ g => g.1),hd.imp (fun _ _ g => g.2.1),
    hd.imp (fun _ _ g => g.2.2.1),hd.imp (fun _ _ g => g.2.2.2)⟩

open scoped Tower
variable (Q)

/-- Eastward move gives the east-local condition, and westward image
lands there after a local modification whose range contains a pin tail. -/
structure Crossing (ok : Holes → Holes → Prop) : Prop where
  east (e d m γ) :
    ((Q.y e).load d (tuner p) e.x).f m γ ∈
      LinearMap.range (((Q.east e d).tail (tuner p) e.x).f m) →
    γ ∈ LinearMap.range ((Q.east e d).Γ.f m)
  block (e) : ∃ t : ℝ, ∃ ht : 0 ≤ t, ∀ d d', ok d d' →
    ∃ g : (Q.my e).Tail d (tuner p) e.x ⟶t (Q.my e).Tail d (tuner p) e.x,

      (∀ m x,
        ((Q.west e d d').tail (tuner p) e.x).f m (g.f m x) ∈
          LinearMap.range (((Q.east e d').tail (tuner p) e.x).f m)) ∧
      LinearMap.ker ((((Q.my e).window d (tuner p) e.x t ht).cycles 0).f 1)
        ≤ LinearMap.range (g.f 1)

structure Tour (ok : Holes → Holes → Prop) : Prop extends Q.Crossing ok where
  arch : FIN.arch ∈ Q.S
  atP : (rat p).toPlace ∈ Q.S
  handles : Q.Held
  shiny : Q.Bright
  cold : Q.Color Q.cold 1
  day : Q.Color Q.day 1
  access : Access Q.toRoute ok (4*p)
  fits (e) {d d' w w'} : ok d d' → ok w w' →
    (Q.travel e d d').Fits (Q.travel e w w')

end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
