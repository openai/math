module
public import OAI.NumberTheory.EllipticRank.Low.Film

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

namespace Film

def showFrames (Z : h.J → h.B.Zone (core a)) (l : Legal Z)
    (lo : ∀ j, h.d.get a j ≤ Z j) (hi : ∀ j, Z j ≤ h.n.get a j) :
    Film h a :=
  ⟨fun j => ⟨Z j,lo j,hi j⟩,by legal⟩

@[legal] theorem legal_showFrames : Legal (@showFrames r h) := by unfold showFrames; legal

variable {I : NSA.Obj.{0}} [r.L.Small I] {A : I → r.sig.Wire}

open Classical in
def pi (U : ∀ i, Film h (A i)) : Film h (Knobs.pi A) :=
  if k : Legal A ∧ Legal U then
    showFrames (fun j => Zone.pi (fun i => (U i).frame j))
      (by rcases k with ⟨_,_⟩; legal)
      (by
        rcases k with ⟨hA,hU⟩
        intro j; rw [h.d.pi j hA]
        exact Zone.pi_mono fun i => (U i).lo j)
      (by
        rcases k with ⟨hA,hU⟩
        intro j; rw [h.n.pi j hA]
        exact Zone.pi_mono fun i => (U i).hi j)
  else ⊥

@[legal] theorem legal_pi : Legal (@pi r h) := by
  legal_intro P I hI hsm _hsm A hA U hU
  simp only [pi,dite_eq_left <| And.intro (hA.legal _) (hU.legal _)]
  legal

variable {U : ∀ i, Film h (A i)}

theorem frame_pi (hA : Legal A) (hU : Legal U) (j) :
    (pi U).frame j = Zone.pi (fun i => (U i).frame j) := by
  rw [pi,dite_eq_left ⟨hA,hU⟩]
  rfl

theorem pi_bot (hA : Legal A) :
    pi (fun i => (⊥ : Film h (A i))) = ⊥ := by
  apply byFrame
  intro j
  rw [frame_pi hA (by legal), frame_bot]
  exact (h.d.pi j hA).symm

theorem still_pi_mem (hA : Legal A) (hU : Legal U) (j) (x : (h.room (Knobs.pi A) j).El ⊤) :
    x ∈ₕ (pi U).still j ↔ ∀ i, h.step (Knobs.eval A i) j x ∈ₕ (U i).still j := by
  induction x using El.ind with | view p hp =>
  simp only [Hall.step_view, Sub.view_mem, up_eval hA]
  change p ∈ₕ (pi U).frame j ↔
    ∀ i, h.B.act (Knobs.eval (fun k => core (A k)) i) p ∈ₕ (U i).frame j
  rw [frame_pi hA hU]
  exact Zone.mem_pi (by legal) (by legal)

theorem montage_pi (hA : Legal A) (hU : Legal U) :
    (pi U).montage =
      ⋀ₕ i, (h.shift (Knobs.eval A i)).preimage (U i).montage := by
  ext x
  simp (disch := licit) [still_pi_mem hA hU]
  exact forall_comm

end Film

namespace Hall

variable (h : Hall r) {s : Obs r.G} {I : NSA.Obj.{0}}
  [r.L.Small I] [s.q.Small I] {A : I → r.sig.Wire}

theorem mem_pi {U : ∀ i, Film h (A i)} (hA : Legal A) (hU : Legal U)
    (x : (h.box (Knobs.pi A)).El s) :
    x ∈ₕ (Film.pi U).montage ↔ ∀ i, h.shift (Knobs.eval A i) x ∈ₕ (U i).montage := by
  simp (disch := licit) [Film.montage_pi hA hU]

theorem joint (hA : Legal A) (x y : (h.box (Knobs.pi A)).El s)
    (e : ∀ i, h.shift (Knobs.eval A i) x = h.shift (Knobs.eval A i) y) :
    x = y := by
  have : x - y ∈ₕ (Film.pi (fun i => (⊥ : Film h (A i)))).montage :=
    (h.mem_pi hA (by legal) _).mpr fun i => by simp [e]
  simpa [Film.pi_bot hA, sub_eq_zero] using this

def tuple (x : ∀ i, (h.box (A i)).El s) : (h.box (Knobs.pi A)).El s :=
  ∑ₑ i, h.shift (Knobs.single A i) (x i)

@[legal] theorem legal_tuple :
    Legal (fun I [r.L.Small I] [s.q.Small I] =>
      @tuple r h s I inferInstance) := by unfold tuple; legal

theorem tuple_get (hA : Legal A) {x : ∀ i, (h.box (A i)).El s} (hx : Legal x) (i : I) :
    h.shift (Knobs.eval A i) (h.tuple x) = x i := by
  rw [tuple, Hom.apply_sum (h.shift (Knobs.eval A i)), El.sum_eq_single i]
  · rw [← Hom.comp_apply, ← shift_comp, Knobs.Coherent.eval_single_self hA]
    simp
  · intro j ne
    rw [← Hom.comp_apply, ← shift_comp,
      Knobs.Coherent.eval_single_of_ne (Ne.symm ne) hA]
    simp

end Hall
