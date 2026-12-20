module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Surf

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

def splitSwap {A I : Type} (s : Finset A) :
    Equiv.Perm ((I → A → Bool) × (I → A → Bool)) := by
  classical
  let f (z : (I → A → Bool) × (I → A → Bool)) := ((fun r i => if i ∈ s then z.1 r i else z.2 r i),
    (fun r i => if i ∈ s then z.2 r i else z.1 r i))
  have g z : f (f z) = z := by ext <;> simp [f] <;> split <;> rfl
  exact ⟨f,f,g,g⟩


variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}


@[internal] def splitter (s : HFinset A) : HPerm (Sea A ×ᵢ Sea A) := ★(splitSwap s)
/-- Take pivot columns from y, rest from x. For labels off s,
can couple with pivot by splicing. -/
@[internal] def splice (s) (y x : Sea A) := ifst (splitter s (ipair y x))

theorem diagonal (s : HFinset A) (F : Sea A → Sea A → G.R)
    (h : ∀ y x, F y x = F (splice s y x) (splice s y x))
    (l : Legal F := by legal) :
    ravg (fun y => ravg fun x => F y x) = ravg fun x => F x x := by
  have d := ravg_expand (splitter s) (fun z => F (ifst z) (ifst z))
  rw [ravg_pair _] at d; simp at d; rw [d]
  focus_sum; intro; focus_sum; exact h _

def Off (s a : HFinset A) := ∀ i, i ∈ a → i ∉ s

theorem Surf.splice_on (h : Surf T f X m) (s y x) :
    X s (splice s y x) = X s y := by
  apply h.reads; intro r i u; standardize with u; simp [splitSwap,u]

theorem Surf.splice_off (h : Surf T f X m) {s a} (u : Off s a) (y x) :
    X a (splice s y x) = X a x := by
  apply h.reads; intro r i v
  have b := u i v
  standardize with b; simp [splitSwap,b]
