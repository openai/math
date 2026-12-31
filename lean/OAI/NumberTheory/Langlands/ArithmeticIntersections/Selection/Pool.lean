module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid.Consistency
public import OAI.NumberTheory.Langlands.EN.Geo.Sub
public import OAI.NumberTheory.Langlands.EN.EntropyPull
public import Mathlib.Topology.Sequences

/-!
# A selector from a stable pool of families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open EN Lab Filter Topology

variable {K L : LabelKit}

/-- A selection of consistent families closed under all operations,
and saturated w.r.t. relabeling and product factors. -/
structure Pool (R : Grid K L) (G : Geo L) where
  mem {A} : (∀ t, State G (R.part t A)) → Prop
  consistent {A x} : mem (A := A) x → R.Consistent x
  zero_mem (A) : mem (A := A) (fun _ => 0)
  limit_mem {A} {z : ℕ → ∀ t, State G (R.part t A)} {x} :
    (∀ n, mem (z n)) → (∀ t, Tendsto (fun n => z n t) atTop (𝓝 (x t))) → mem x
  interp_mem {A x y} (r) : mem (A := A) x → mem y →
    mem (fun t => interp (x t) (y t) r)
  warm_mem {A x} (r) : mem (A := A) x → mem (fun t => warm (x t) r)
  tens_iff {A B x y} :
    mem (fun t => push ((R.part t).mul A B) (x t ⊗ₑ y t)) ↔ mem x ∧ mem y
  stable {A B x} (e : ∀ t, Gate (R.part t A) (R.part t B)) :
    mem x → R.Consistent (fun t => push (e t) (x t)) →
      mem (fun t => push (e t) (x t))

namespace Pool

variable {R : Grid K L} {G : Geo L} (P : Pool R G) {A B : Lab K}

theorem push_mem {x} (e : Gate A B) (h : P.mem x) :
    P.mem (fun t => push ((R.part t).gate e) (x t)) :=
  P.stable _ h (R.consistent_push (P.consistent h) e)

/-- Subgeometry via representatives at time one. -/
def sub : (G.pull (R.part 1)).Sub where
  set A := {w | ∃ x, P.mem x ∧ x 1 = repeated w}
  closed A := by
    apply IsSeqClosed.isClosed
    intro w v hw hv
    change ∀ n, ∃ x, _ at hw
    choose z hz he using hw
    have ht : Tendsto (fun n => z n 1) atTop (𝓝 (repeated v)) :=
      Tendsto.congr (fun n => (he n).symm) hv
    obtain ⟨x,_,hl⟩ := Grid.consistent_complete (fun n => P.consistent (hz n)) ht.cauchySeq
    exact ⟨x,P.limit_mem hz hl,tendsto_nhds_unique (hl 1) ht⟩
  convex A := by
    rintro _ ⟨x,hx,xe⟩ _ ⟨y,hy,ye⟩ t _ _
    exact ⟨_,P.interp_mem t hx hy, by rw [xe,ye]; rfl⟩
  zero_mem A := ⟨_,P.zero_mem A,rfl⟩
  push_mem e := by
    rintro _ ⟨x,hx,xe⟩
    exact ⟨_,P.push_mem e hx, by rw [xe]; rfl⟩
  tens_mem := by
    rintro _ _ _ _ ⟨x,hx,xe⟩ ⟨y,hy,ye⟩
    exact ⟨_,P.tens_iff.mpr ⟨hx,hy⟩, by rw [xe,ye]; rfl⟩
  warm_mem t h := by
    obtain ⟨x,hx,xe⟩ := h
    exact ⟨_,P.warm_mem t hx, by rw [xe]; rfl⟩

def geo : Geo K := P.sub.geo

def rep (x : State P.geo A) : ∀ t, State G (R.part t A) :=
  Exists.choose x.2

theorem mem_rep (x : State P.geo A) : P.mem (P.rep x) := (Exists.choose_spec x.2).1

theorem rep_one (x : State P.geo A) : P.rep x 1 = repeated x.1 := (Exists.choose_spec x.2).2

theorem rep_eq {x : State P.geo A} {y} (hy : P.mem y) (h : repeated x.1 = y 1) :
    P.rep x = y :=
  (P.consistent (P.mem_rep x)).eq (P.consistent hy) ((P.rep_one x).trans h)

def ofFamily {x} (h : P.mem (A := A) x) : State P.geo A :=
  ⟨x 1, x, h, rfl⟩

@[simp] theorem rep_ofFamily {x} (h : P.mem (A := A) x) : P.rep (P.ofFamily h) = x :=
  P.rep_eq h rfl

def selector : Selector R G P.geo where
  rep t {_} x := P.rep x t
  rep_zero t A := congrFun (P.rep_eq (P.zero_mem A) rfl) t
  dist_sq t {_} x y := by
    rw [(P.consistent (P.mem_rep x)).dist_sq (P.consistent (P.mem_rep y)), rep_one, rep_one]
    rfl
  rep_push t {_ _} e x :=
    congrFun (P.rep_eq (P.push_mem e (P.mem_rep x)) (by rw [rep_one]; rfl)) t
  rep_tens t {_ _} x y :=
    congrFun (P.rep_eq (P.tens_iff.mpr ⟨P.mem_rep x,P.mem_rep y⟩)
      (by rw [rep_one,rep_one]; rfl)) t
  rep_warm t {_} x s :=
    congrFun (P.rep_eq (P.warm_mem s (P.mem_rep x)) (by rw [rep_one]; rfl)) t
  consistent x := P.consistent (P.mem_rep x)
  stable x e hc := by
    have h := P.stable e (P.mem_rep x) hc
    exact ⟨_, congrFun (P.rep_ofFamily h)⟩
  extract x a b _ _ e := by
    have h := P.mem_rep x
    rw [funext e, P.tens_iff] at h
    exact ⟨⟨_, congrFun (P.rep_ofFamily h.1)⟩,⟨_, congrFun (P.rep_ofFamily h.2)⟩⟩

theorem rate (A) : EN.rate P.geo A = EN.rate G (R.part 1 A) := rfl

theorem cone [IsCone G]
    (h : ∀ A x, P.mem (A := A) x → ∀ r, 0 ≤ r → P.mem (fun t => dilate r (x t))) :
    IsCone P.geo := by
  apply P.sub.cone
  rintro A _ ⟨x,hx,xe⟩ r hr
  exact ⟨_, h A x hx r hr, by rw [xe]; rfl⟩

end Pool

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
