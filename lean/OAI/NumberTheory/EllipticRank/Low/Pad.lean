module
public import OAI.NumberTheory.EllipticRank.Low.Booth
public import OAI.NumberTheory.EllipticRank.Low.Portal

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

abbrev tune := b.s.tune

abbrev lane (a : b.W) (p) := b.oven p (bay a)

@[legal] theorem legal_lane : Legal b.lane := by unfold lane; legal

/-- Arrows on a lane. -/
theorem descLane (f : b.reel.sig.Arr a c) (p) :
    Descends (b.lane a p) (b.lane c p) (up f) :=
  let j : b.J := Classical.ofNonempty
  ⟨b.Q.red_carries _ _ _ _ (b.cold.n.image f j),
   b.Q.red_carries _ _ _ _ (b.cold.d.image f j)⟩

def wireLane (f : b.reel.sig.Arr a c) (p) :=
  (b.descLane f p).hom

open Classical

/-- Zero-off-label map. -/
def flash (a : b.W) (p l) : b.lane a p ⟶ₕ b.lane a l :=
  if h : p = l then Hom.ofEq (by rw [h]) else 0

@[legal] theorem legal_flash : Legal b.flash := by unfold flash; legal

@[simp] theorem flash_self (p) : b.flash a p p = Hom.id _ := by rw [flash,dite_eq_left rfl]; rfl

theorem flash_wire (f : b.reel.sig.Arr a c) (p l) {o} (x : (b.lane a p).El o) :
    b.wireLane f l (b.flash a p l x) = b.flash c p l (b.wireLane f p x) := by
  by_cases e : p = l
  · subst l; simp
  · simp [flash,e]

def pad (a : b.W) (p) : b.tune.film (b.lane a p) ⟶ₕ b.hot.box a :=
  Hom.pi fun k => (b.flash a p (b.label k)).comp (Hom.eval _ (isnd k))

theorem get_pad {p o} (x : (b.tune.film (b.lane a p)).El o) (k) :
    (b.pad a p x).eval k = b.flash a p (b.label k) (x.eval (isnd k)) := by
  rw [pad,Hom.eval_pi,Hom.comp_apply]; simp

attribute [local instance] topSmall

theorem shift_pad (f : b.reel.sig.Arr a c) (p) :
    (b.hot.shift f).comp (b.pad a p) =
      (b.pad c p).comp (b.tune.shot (b.wireLane f p)) := by
  ext x k
  rw [Hom.comp_apply,Hom.comp_apply,Hall.eval_shift,get_pad,get_pad,Tune.eval_shot]
  exact b.flash_wire f p _ _

theorem dark {p} (hp : p ∉ b.labels) {o} (x : (b.lane a p).El o) : x = 0 := by
  induction x using El.ind with | view x hx =>
  change x ∈ₕ b.Q.red p _ at hx
  rw [b.Q.red_off hp, Zone.mem_bot] at hx
  subst x; rfl

theorem stars {p} (hp : p ∈ b.labels) (j : b.J) :
    ∃ k, b.label k = p ∧ isnd k = j :=
  ⟨ipair (isub p (HFinset.mem_pred.mpr hp)) j, by simp [label], by simp⟩

theorem mono_pad (a : b.W) (p) : (b.pad a p).Injective := by
  rw [← Hom.ker_eq_bot_iff]
  apply bot_unique
  rw [Sub.le_iff]
  intro x hx
  rw [Hom.mem_ker] at hx
  rw [Sub.mem_bot]
  ext j
  rw [El.eval_zero]
  by_cases hp : p ∈ b.labels
  · obtain ⟨k,hk,w⟩ := b.stars hp j
    have key := b.get_pad x k
    rw [hx,El.eval_zero] at key
    change (0 : (b.lane a (b.label k)).El ⊤) = _ at key
    rw [hk,w,flash_self,Hom.id_apply] at key
    exact key.symm
  · exact b.dark hp _

end Booth
