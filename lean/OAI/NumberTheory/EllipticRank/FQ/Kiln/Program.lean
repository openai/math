module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Calls
public import OAI.NumberTheory.EllipticRank.XTR.Iter

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open HX

variable {I P : NSA.Obj.{0}} {c : z.sig.Wire}

/-- Implementable on stamp tables internally with `O(1)` depth overhead
from input budget (budget must at least cover a floor of size `O(A)`). -/
def Runs (f : P → (I → (C z).Zone c) → (C z).Zone a) : Prop :=
  ∃ (m n : ℝˢ) (k : P ⟶ᵢ ((I ⟶ᵢ stamps c) ⟶ᵢ stamps a)),
    (0 ≤ m ∧ m ≼ z.A) ∧ (0 ≤ n ∧ n ≼ 1) ∧
    ∀ p (t : I ⟶ᵢ stamps c) d (x : I → (C z).Zone c), m ≤ d → (∀ i, Stamp.Calls (t i) d (x i)) →
      Stamp.Calls (k p t) (d+n) (f p x)

namespace Runs
variable {f : P → (I → (C z).Zone c) → (C z).Zone a}

theorem output {g : P → (I → (C z).Zone c) → (C z).Zone a} (h : Runs f) (eq : ∀ p x, Legal x → f p x = g p x) : Runs g := by
  obtain ⟨m,n,k,hm,hn,h⟩ := h
  refine ⟨m,n,k,hm,hn,fun p t d x l calls => ?_⟩
  rw [← eq p x (Stamp.legal_calls (by legal) (by legal) (d := fun _ => d) calls)]
  exact h _ _ _ _ l calls

private theorem on {s : Stamp a} {d U} (t : Stamp a) (h : t.Calls d U) (e : s = t) :
    s.Calls d U := e.symm ▸ h

theorem pair (h : Runs f)
    {g : P → (I → (C z).Zone c) → (C z).Zone b} (j : Runs g) :
    Runs (fun p x => (f p x).prod (g p x)) := by
  obtain ⟨m,n,k,hm,hn,h⟩ := h
  obtain ⟨u,v,s,hu,hv,j⟩ := j
  refine ⟨max m u,max n v+1,opack fun p => opack fun t => Stamp.pair (k p t) (s p t),
    by trop,by trop,fun p t d x l calls => ?_⟩
  rw [← add_assoc]
  refine on (Stamp.pair (k p t) (s p t)) ?_ ?_
  · obtain ⟨a,b⟩ := max_le_iff.mp l
    exact ((h p t d x a calls).mono (add_le_add le_rfl (le_max_left n v))).pair
      ((j p t d x b calls).mono (add_le_add le_rfl (le_max_right n v)))
  · standardize; rfl

theorem image (h : Runs f) (r : z.sig.Arr a b) :
    Runs (fun p x => (f p x).image r) := by
  obtain ⟨m,n,k,hm,hn,h⟩ := h
  refine ⟨m,n+1,opack fun p => opack fun t => Stamp.map (k p t) r,
    hm,by trop,fun p t d x l c => ?_⟩
  rw [← add_assoc]
  refine on (Stamp.map (k p t) r) ?_ ?_
  · exact (h p t d x l c).map r
  · standardize; rfl

theorem ker (h : Runs f) (r : z.sig.Arr a b) :
    Runs (fun p x => (f p x).ker r) := by
  obtain ⟨m,n,k,hm,hn,h⟩ := h
  refine ⟨m,n+1,opack fun p => opack fun t => Stamp.ker (k p t) r,
    hm,by trop,fun p t d x l c => ?_⟩
  rw [← add_assoc]
  refine on (Stamp.ker (k p t) r) ?_ ?_
  · exact (h p t d x l c).ker r
  · standardize; rfl

theorem sup (h : Runs f) {g : P → (I → (C z).Zone c) → (C z).Zone a} (k : Runs g) :
    Runs (fun p x => f p x ⊔ g p x) :=
  (h.pair k).image (add a)

theorem inf (h : Runs f) {g : P → (I → (C z).Zone c) → (C z).Zone a} (k : Runs g) :
    Runs (fun p x => f p x ⊓ g p x) :=
  ((h.pair k).ker (sub a)).image (fst a a)

theorem many {J : NSA.Obj.{0}} [z.G.Small J]
    (g : P → J → (I → (C z).Zone c) → (C z).Zone a)
    (h : Runs (P := P ×ᵢ J) (fun p => g (ifst p) (isnd p))) :
    Runs (fun p x => Zone.pi (fun i => g p i x)) := by
  obtain ⟨m,n,k,hm,hn,h⟩ := h
  refine ⟨m,n+1,opack fun p => opack fun t => Stamp.many (fun i => k (ipair p i) t),
    hm,by trop,fun p t d x l c => ?_⟩
  rw [← add_assoc]
  refine on _ (Stamp.calls_many (s := fun i => k (ipair p i) t)
    (by trop) (fun i => ?_) (by legal) (by legal)) ?_
  · simpa using! h (ipair p i) t d x l c
  · obtain ⟨a,_⟩ := a
    obtain ⟨b,_⟩ := ‹z.sig.Wire›
    standardize; rfl

variable [Testable P]

theorem read {r : P → I} (hr : Legal r) :
    Runs (fun p (x : I → (C z).Zone c) => x (r p)) := by
  let s := opack r
  refine ⟨0,0,★(fun p t => t (s p)),by trop,by trop,fun p t d x _ h => ?_⟩
  rw [add_zero]
  refine on _ (h (r p)) ?_
  rw [← opack_apply hr p]
  generalize opack r = u
  standardize; rfl

theorem const {u : P → (C z).Zone a} (hu : Legal u) :
    Runs (fun p (_ : I → (C z).Zone c) => u p) := by
  obtain ⟨n,s,hs,h⟩ := Stamp.present (by legal) hu
  let r := opack s
  refine ⟨_,0,★(fun p _ => r p),?_,by trop,
    fun p t d x l _ => on _ ((h p).mono (by rw [add_zero]; exact l)) ?_⟩
  · trop [std_nat n]
  · rw [← opack_apply hs p]
    generalize opack s = v
    standardize; rfl
