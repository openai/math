module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Call
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Action

/-!
# Loading the two spools

Pads by color. Two test settings for each spool.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter
open scoped RealInnerProductSpace ENNReal Topology Classical
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]
open Kaleid Film

namespace Call

abbrev Strip (c : Call L) := Quotient c.code

def shoot (c : Call L) : Subject keying c.Strip where
  s := c.s
  x i w := Quotient.lift (c.x i) (fun _ _ h => c.sub i h) w.1
  z w := Quotient.lift c.z (fun _ _ (h : c.code.rel _ _) => h.1) w.1

omit [VerticalSystem] [Finite L] [Nonempty L] in
lemma size {c : Call L} {M} (h : c.Sized M) (x) (i : c.shoot.Input x) :
    frame.Bound x M := by
  rintro ⟨s,p⟩ _
  obtain ⟨l,rfl⟩ := Quotient.exists_rep s
  rcases i with rfl|⟨_,k,rfl⟩
  · exact h.2 l
  · exact h.1 _ k l


omit [VerticalSystem] [Finite L] [Nonempty L]

abbrev spools (r : Finset Plan.Key) : Spools where
  col u := (k : {k : r // hueOf k.val = u}) → Plan.Pad keying k.val.val

def fit (r : Finset Plan.Key) : (spools r).both ≃ keying.Bank r where
  toFun p k :=
    if h : hueOf k.val = false then p.1 ⟨k,h⟩
    else p.2 ⟨k,by simpa using h⟩
  invFun f := (fun k => f k.val, fun k => f k.val)
  left_inv _ := by
    apply Prod.ext
    · funext k
      simp [k.property]
    · funext k
      simp [k.property]
  right_inv _ := by funext; simp

abbrev load (r) (q : L × (spools r).both) : L × keying.Bank r :=
  (q.1, fit r q.2)

lemma panel (r) :
    (info Prod.snd).pull (load (L := L) r) = info Prod.snd :=
  Setoid.ext fun _ _ => (fit r).injective.eq_iff

abbrev read (c : Call L) (r : Finset Plan.Key) :=
  keying.read r (Quotient.mk c.code) ∘ load r

lemma aperture (c : Call L) (r) :
    socket c.shoot (c.read r) = c.code.pull Prod.fst := by
  rw [socket_eq,code,Code.pull_sup,Code.pull_iSup]
  rfl

lemma code_read (c : Call L) (r) :
    info (c.read r) = c.code.pull Prod.fst ⊔ info Prod.snd := by
  have h : info (Quotient.mk c.code) = c.code := Setoid.ext (fun _ _ => Quotient.eq)
  change (info (keying.read r _)).pull (load r) = _
  rw [keying.code_read,h,expanded,Code.pull_sup,panel]
  rfl

lemma coupled (c : Call L) (r) : Coupled c.shoot r (c.read r) := by
  rw [Coupled,aperture,code_read]
  have k := Code.pull_mono (keying.code_bank r (Quotient.mk c.code)) (load r)
  rw [panel,Code.pull_iSup] at k
  exact sup_le_sup le_rfl k

def button (b : ℤ) (k : Plan.Key) : Plan.Pad keying k :=
  if h : 0 ≤ b ∧ b < (2*k.1+1:ℕ) then ⟨b,fun _ => h⟩ else Classical.arbitrary _

def color (r u) (b : ℤ) : (spools r).col u :=
  fun _ => button b _

def slide (r) (x : L) (a b : ℤ) : L × (spools r).both :=
  (x, color r false a, color r true b)

lemma preset {k} (p : 0 < k.1) {b} (hb : b ∈ Set.Icc (0:ℤ) 1) :
    (button b (k : Plan.Key)).val = b := by
  rw [button, dite_eq_left ⟨hb.1, by have := hb.2; omega⟩]

lemma test {c : Call L} {j : Job keying} {T : State j c.Strip} {u y}
    (h : Colored u T y) (x : L) :
    ∃ v, ∀ a ∈ Set.Icc (0:ℤ) 1, ∀ b ∈ Set.Icc (0:ℤ) 1,
      y (c.read T.keys (slide T.keys x a b)) = (if u then b else a) - v := by
  obtain ⟨k,m,d,p,rfl⟩ := h
  refine ⟨keying.box.repeatDigit k.1,
    fun a ha b hb => (keying.read_pad _ _ ⟨k,m⟩ _).trans ?_⟩
  cases u <;>
    simp [slide,color,fit,d,preset p ha,preset p hb]

lemma probes {c : Call L} {j : Job keying} {T : State j c.Strip} {y}
    (h : Duo c.stripe T y) (small : c.stripe.b ≤ 2) (x : L) :
    let g := y ∘ c.read T.keys
    g (slide T.keys x 0 0) ≠ g (slide T.keys x 1 0) ∧
      g (slide T.keys x 0 0) ≠ g (slide T.keys x 0 1) := by
  obtain ⟨_,_,red,blue,rfl⟩ := h small
  obtain ⟨v,a⟩ := test red x
  obtain ⟨w,b⟩ := test blue x
  dsimp only [read,Function.comp_apply,Pi.sub_apply] at a b ⊢
  constructor <;> rw [a, b, a, b] <;> norm_num [Set.mem_Icc] <;> omega

end Call

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
