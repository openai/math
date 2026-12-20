module
public import OAI.NumberTheory.EllipticRank.Oscillator.Kiln.Tint
public import OAI.NumberTheory.RankCircuits.Ramp.Accounts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

namespace Console

variable {B C : Obj.{0}}

/-- Active blocks and two choices of temperature with valuations for
  * comparing the first surrogate with full reveal (cost at most budget);
  * motion from first to second surrogate (Gaussian, nominal variance v). -/
def DialPair (c : Console E V) (X : Packet E ⟶ᵢ B) (k l : Keys E)
    (budget v : ℝˢ) : Prop :=
  0 ≤ v ∧ ∃ (I : Obj.{0}) (_h : HFinite I)
      (z : Packet E ⟶ᵢ I ⟶ᵢ LetterDigit E) (f g : I ⟶ᵢ ℝˢ),
    hSame z X ∧
    c.Foil z f k ∧ c.Foil z g l ∧
    screenCost (LetterDigit E) f (heated f) ≼ W ^ 2 ∧
    screenCost (LetterDigit E) f (maxHeat I) ≤ budget ∧
    screenCost (LetterDigit E) f g - v ≼ v / U ^ 65 + U ^ 520

theorem same_chain {D : Obj.{0}} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C} {Z : Packet E ⟶ᵢ D}
    (p : hSame X Y) (q : hSame Y Z) : hSame X Z := by
  standardize with p q
  exact ⟨p.1.trans q.1,q.2.trans p.2⟩

namespace DialPair
variable {c : Console E V} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}
variable {k l k' l' : Keys E} {a b v u : ℝˢ}

theorem same (h : c.DialPair X k l a v) (s : hSame X Y) : c.DialPair Y k l a v :=
  let ⟨p,_,i,z,f,g,s',r⟩ := h
  ⟨p,_,i,z,f,g,same_chain s' s,r⟩

theorem mono (h : c.DialPair X k l a v) (bnd : a ≤ b) : c.DialPair X k l b v :=
  let ⟨p,_,i,z,f,g,s,r,t,u,v,w⟩ := h
  ⟨p,_,i,z,f,g,s,r,t,u,v.trans bnd,w⟩

theorem playable_left (h : c.DialPair X k l a v) : Playable k :=
  let ⟨_,_,_,_,_,_,_,r,_⟩ := h; r.tunes.1

theorem playable_right (h : c.DialPair X k l a v) : Playable l :=
  let ⟨_,_,_,_,_,_,_,_,r,_⟩ := h; r.tunes.1

/-- Compose on independent materials. -/
theorem joint [Oven V] (h : c.DialPair X k l a v)
    (h' : c.DialPair Y k' l' b u) (i : hIndep X Y) :
    c.DialPair (joint X Y) (jointKeys k k') (jointKeys l l') (a+b) (v+u) := by
  obtain ⟨p,I,i₁,z,f,g,s,r,t,w,d,m⟩ := h
  obtain ⟨p',J,i₂,z',f',g',s',r',t',w',d',m'⟩ := h'
  have ii := i.of ((hSame_iff ..).mp s).1 ((hSame_iff ..).mp s').1
  refine ⟨add_nonneg p p',zipIndex I J,inferInstance,_,_,_,?_,r.joint r' ii,t.joint t' ii,?_,?_,?_⟩
  · refine same_chain (same_splice z z') ?_
    standardize with s s'
    exact ⟨fun _ _ h => Prod.ext (s.1 (Prod.mk.inj h).1) (s'.1 (Prod.mk.inj h).2),
      fun _ _ h => Prod.ext (s.2 (Prod.mk.inj h).1) (s'.2 (Prod.mk.inj h).2)⟩
  · rw [show heated (spliceVal f f') = spliceVal (heated f) (heated f') by
          standardize; funext; rename_i i; cases i <;> rfl,
        splice_cost]
    trop only [w,w']
  · rw [show maxHeat (zipIndex I J) = spliceVal (maxHeat I) (maxHeat J) by
          standardize; funext; rename_i i; cases i <;> rfl,
        splice_cost]
    exact add_le_add d d'
  · rw [splice_cost]
    trop only [p,p',m,m']
