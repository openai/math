module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Transmit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Budding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Far
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.CipherClip
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Settling

/-! Planting at an anchor abacus. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Tide Probe Lab _root_.Filter
open scoped Ac

-- Hint to unfold projection aliases promptly.
set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S}
variable {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records} {c : Seal.Mode}
variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable {π : (W.bind V).Reindex U}
variable {Z : Type} {wide : Qty → Prop}
variable {R : Recipe U (x.lamp m) Z} {R' : ∀ j, Recipe (V j) (rowLamp π x m j) Z} {z : Z}

variable {σ : Type} [Fintype σ] {d : σ → ℕ}
variable {a : Wheel x m d} {st : Stencil σ F} {b : ℕ}

theorem clipOK (x : Years K S) (π : (W.bind V).Reindex U) (F : Face) (m : S.Records) (j : J) :
    ((x.clips π F m).lift F.plainHead.eff j).ok (Arch.clip x π F m) :=
  Arch.warm ((rowYears π x j).lot (V j) F (rowRecords π m j))

abbrev stool (π : (W.bind V).Reindex U) (x : Years K S) (F : Face) (m : S.Records) (j) :=
  Arch.vertex (rowYears π x j) (V j) F (rowRecords π m j)

variable [ZenithLaw] [Bare.Hand]

theorem roots (h : x.Choir π p s F m) (q : Years.GlassTruss x π m)
    (v : a.Valid (program x U F m) st 1 (.id _))
    (rv : ∀ᶠ j in W.f, (a.retake (slice π j)).Valid (x.rowBill π F m j) st 1 (.id _))
    (cross : SampleCross π x F m (fun w ws => wide w ∧ ws = fun _ => w) R R')
    (z : Z) :
    Budding (h.panes q v) (Arch.clip x π F m)
      (far x U F m wide a (Arch.vertex x U F m))
      (cut x U F m R z a (Arch.vertex x U F m)) (clipOK x π F m)
      (fun j => far _ _ _ _ wide (a.retake (slice π j)) (stool π x F m j))
      (fun j => cut _ _ _ _ (R' j) z (a.retake (slice π j)) (stool π x F m j)) := by
  refine ⟨(fun j => cut _ _ _ _ (R' j) z (a.retake (slice π j)) (stool π x F m j)),?_,?_⟩
  · intro t l w
    have p := (ZenithLaw.polished h.full.choose_spec).toProduction
    obtain ⟨_,sw⟩ := swell (x := x) (m := m) (U := U) (F := F)
      (a := a) p v.calibrated.accepts v.toPlaced (Arch.vertex x U F m) (t := t) l
    have ok := h.full.glow v (Arch.vertex x U F m) t l
    refine (tint_settles (π := π) q ok (cross ⟨w,rfl⟩ sw ?_ z)).quotient q.scales.exact
    filter_upwards [h.rows,rv] with j g k
    obtain ⟨_,sw'⟩ := swell (x := rowYears π x j) (m := rowRecords π m j)
      (U := V j) (F := F) (a := a.retake (slice π j))
      (ZenithLaw.polished g.choose_spec).toProduction k.calibrated.accepts k.toPlaced
      (stool π x F m j) (t := t) l
    exact sw'.marked.approaches
  · intro t _ w
    refine .of_forall fun j => ⟨w, ?_⟩
    exact Mor.aid_push _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
