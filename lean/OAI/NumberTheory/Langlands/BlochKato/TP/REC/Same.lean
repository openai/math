module

import Mathlib.Tactic.Abel

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.MatrixOp

/-!
# Equality after paying

Regard operators as meromorphic for a charge monoid C. On strong slots,
cohomological actions are independent of affordable representative.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Studio Fabric.Op

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {K L : Set D} {a b c r s t r' s' : D} {J : Type}
  {C : AddSubmonoid D}

abbrev Mat (F : Fabric R D) (J : Type) (K : Set D) (r : D) :=
  Matrix J J (F.Op F K r)

def Same (C : AddSubmonoid D) (f : Mat F J K r) (g : Mat F J K s) : Prop :=
  ∃ (t : D) (p : r ≤ t) (q : s ≤ t),
    t-r ∈ C ∧ t-s ∈ C ∧ mpay f p = mpay g q

def Strong (C : AddSubmonoid D) (F : Fabric R D) (K : Set D) : Prop :=
  ∀ a ∈ C, 0 ≤ a → F.Monic K a

namespace Same

variable {f : Mat F J K r} {g : Mat F J K s}

lemma pay (f : Mat F J K r) (p : r ≤ s) (m : s-r ∈ C) : Same C f (mpay f p) :=
  ⟨s,p,le_rfl,m,by simp,rfl⟩

lemma refl (f : Mat F J K r) : Same C f f := pay _ le_rfl (by simp)

lemma symm (h : Same C f g) : Same C g f :=
  let ⟨_,p,q,m,n,e⟩ := h; ⟨_,q,p,n,m,e.symm⟩

lemma raise {p : r ≤ t} {q : s ≤ t} (e : mpay f p = mpay g q)
    (h : t ≤ a) : mpay f (p.trans h) = mpay g (q.trans h) :=
  congrArg (fun u => mpay u h) e

lemma trans {k : Mat F J K t} (h : Same C f g) (i : Same C g k) : Same C f k := by
  obtain ⟨a,p,q,m,n,e⟩ := h
  obtain ⟨b,p',q',m',n',e'⟩ := i
  have u : a ≤ a + (b-s) := le_add_of_nonneg_right (sub_nonneg.mpr p')
  have v : b ≤ a + (b-s) := by
    rw [show a + (b-s) = b + (a-s) by abel]
    exact le_add_of_nonneg_right (sub_nonneg.mpr q)
  refine ⟨_,p.trans u,q'.trans v,?_,?_,(raise e u).trans (raise e' v)⟩
  · rw [show a + (b-s) - r = (a-r)+(b-s) by abel]
    exact C.add_mem m m'
  · rw [show a + (b-s) - t = (a-s)+(b-t) by abel]
    exact C.add_mem n n'

lemma restrict (h : Same C f g) (k : F.Covers K L) :
    Same C (mrestrict f k) (mrestrict g k) := by
  obtain ⟨_,p,q,m,n,e⟩ := h
  refine ⟨_,p,q,m,n,?_⟩
  rw [← mrestrict_mpay, ← mrestrict_mpay, e]

lemma strict (h : Same C f g) (strong : Strong C F K)
    (u : r ≤ t) (v : s ≤ t) : mpay f u = mpay g v := by
  obtain ⟨a,p,q,m,_,e⟩ := h
  have z := sub_nonneg.mpr p
  have w : a ≤ t + (a-r) := by
    simpa using add_le_add_left u (a-r)
  apply Matrix.ext; intro i j
  apply (strong _ m z).pay_inj (show t ≤ t + (a-r) from le_add_of_nonneg_right z) le_rfl
  exact congrArg (fun M => M i j) (raise e w)

variable [Fintype J]

lemma mh_eq (h : Same C f g) (strong : Strong C F K) (p : a+r ≤ b) (q : a+s ≤ b) :
    mh f 1 p = mh g 1 q := by
  have e := h.strict strong (le_sub_iff_add_le'.mpr p) (le_sub_iff_add_le'.mpr q)
  simpa only [mh_mpay] using congrArg (fun M => mh M 1 (show a + (b-a) ≤ b by simp)) e

lemma pay_comp (f : Mat F J K r) (g : Mat F J K s) (p : r ≤ a) (q : s ≤ b) :
    mcomp (mpay g q) (mpay f p) = mpay (mcomp g f) (add_le_add p q) := by
  rw [mcomp_mpay, mpay_mcomp, mpay_mpay]

lemma comp {f' : Mat F J K r'} {g' : Mat F J K s'}
    (g_eq : Same C g g') (f_eq : Same C f f') :
    Same C (mcomp g f) (mcomp g' f') := by
  obtain ⟨a,p,p',m,m',e⟩ := f_eq
  obtain ⟨b,q,q',n,n',e'⟩ := g_eq
  refine ⟨_,add_le_add p q,add_le_add p' q',?_,?_,?_⟩
  · rw [add_sub_add_comm]; exact C.add_mem m n
  · rw [add_sub_add_comm]; exact C.add_mem m' n'
  · rw [← pay_comp _ _ p q, ← pay_comp _ _ p' q', e, e']

lemma comp_id [DecidableEq J] (f : Mat F J K r) : Same C f (mcomp f (mid F K J)) := by
  rw [mcomp_mid]
  exact pay _ _ (by simp)

lemma relay_comp [DecidableEq J] (g : Mat F J K s) (f : F.Op F K r)
    (hf : f.Relay a) (m : a ∈ C) (n : a-r ∈ C) :
    Same C g (mcomp g (diagMatrix J f)) := by
  refine (comp_id g).trans ((refl g).comp ?_)
  refine ⟨a,hf.nonneg,hf.cost,by simpa,n,?_⟩
  rw [mid, mpay_diagMatrix, mpay_diagMatrix, hf.pay]

end Same

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
