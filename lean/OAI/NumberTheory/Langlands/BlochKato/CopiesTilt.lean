module

public import OAI.NumberTheory.Langlands.BlochKato.Tone.Copies
public import OAI.NumberTheory.Langlands.BlochKato.Shape

/-! # Replicating ray temperature tilts -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab

variable {A : Lab finiteKit} {ι : Type} {L : ι → Lab finiteKit}

def doubleParts (p : Parts A L) :
    Parts (A.prod A) (fun i => (L i).prod (L i)) where
  get i a := (p.get i a.1, p.get i a.2)
  isMap _ := True.intro
  bij := by
    constructor
    · intro a b h
      exact Prod.ext
        (p.eq_of_get_eq fun i => congrArg Prod.fst (congrFun h i))
        (p.eq_of_get_eq fun i => congrArg Prod.snd (congrFun h i))
    · intro x
      refine ⟨(p.equiv.symm (fun i => (x i).1), p.equiv.symm (fun i => (x i).2)), ?_⟩
      funext i
      simp

def repParts (p : Parts A L) : (n : ℕ) → Parts (rep n A) (fun i => rep n (L i))
  | 0 => p
  | n+1 => doubleParts (repParts p n)

set_option backward.isDefEq.respectTransparency.types false in
lemma repParts_get {p q : Parts A L} {i} (h : p.get i = q.get i) (n) :
    (repParts p n).get i = (repParts q n).get i := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [repParts, doubleParts, ih]

private lemma double_get (p : Parts A L) (i) (a b) :
    (doubleParts p).get i a = (doubleParts p).get i b ↔
      p.get i a.1 = p.get i b.1 ∧ p.get i a.2 = p.get i b.2 := Prod.ext_iff

private def pair (p : Parts A L) (i j : ι) (a : A) := (p.get i a, p.get j a)

private lemma double_pair (p : Parts A L) (i j) (a b) :
    pair (doubleParts p) i j a = pair (doubleParts p) i j b ↔
      pair p i j a.1 = pair p i j b.1 ∧ pair p i j a.2 = pair p i j b.2 := by
  simp only [pair, double_get, Prod.mk.injEq]
  exact and_and_and_comm

private lemma pair_iff (p q : Parts A L) (i j)
    (h : ∀ a b, pair p i j a = pair p i j b ↔ pair q i j a = pair q i j b)
    (n) : ∀ a b, pair (repParts p n) i j a = pair (repParts p n) i j b ↔
      pair (repParts q n) i j a = pair (repParts q n) i j b := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro a b
    exact (double_pair (repParts p n) i j a b).trans
      ((and_congr (ih ..) (ih ..)).trans (double_pair (repParts q n) i j a b).symm)

namespace Tone

variable [Fintype ι]

lemma product_double (p : Parts A L) (s : ι → ℝ) :
    product (ofParts p s) (ofParts p s) = ofParts (doubleParts p) s := by
  funext a b
  by_cases h : a = b
  · simp [product, h]
  refine eq_of_forall_ge_iff fun c => ?_
  rw [product_le _ _ h, ofParts_le', ofParts_le', ofParts_le _ _ h, ← forall_and]
  refine forall_congr' fun i => ?_
  simp only [ne_eq, double_get]
  tauto

lemma copies_ofParts (p : Parts A L) (s : ι → ℝ) (n) :
    copies n (ofParts p s) = ofParts (repParts p n) s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, ih]; exact product_double ..

end Tone

variable {M : Mesh}

namespace Tilt

variable {rate rate' : Lab finiteKit → ℝ} {k : ℝ} {m : Factors M}

@[instance_reducible] def Plan.copies (p : Plan A M) (n) : Plan (rep n A) M where
  I := p.I
  L i := rep n (p.L i)
  p := repParts p.p n
  origin := p.origin
  diag := p.diag

lemma Plan.copies_base (p : Plan A M) (n b) :
    Tone.copies n (p.base b) = (p.copies n).base b :=
  Tone.copies_ofParts ..

lemma Plan.copies_tone (p : Plan A M) (n j) :
    Tone.copies n (p.tone m j) = (p.copies n).tone m j :=
  Tone.copies_ofParts ..

lemma Plan.copies_cost (p : Plan A M) (n) (h : ∀ L, rate' (rep n L) = k * rate L) :
    (p.copies n).normSq rate' = k * p.normSq rate := by
  simp only [normSq, copies, h, mul_assoc, Finset.mul_sum]

namespace Relay

variable {p : Plan A M}

@[instance_reducible] def copies (t : Relay p) (n) : Relay (p.copies n) :=
  ⟨t.i₁,t.i₂,t.r,t.h,repParts t.after n⟩

lemma Valid.copies {t : Relay p} (h : t.Valid m) (n) : (t.copies n).Valid m := by
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨a, pair_iff t.after p.p _ _ b n,
    fun l x y => repParts_get (c l x y) n, d⟩

lemma copies_tone (t : Relay p) (n j) :
    Tone.copies n (t.tone m j) = (t.copies n).tone m j := by
  unfold tone
  by_cases hj : t.r.thru j
  · rw [ite_eq_left hj, ite_eq_left (show (t.copies n).r.thru j from hj)]
    exact Tone.copies_ofParts ..
  · rw [ite_eq_right hj, ite_eq_right (show ¬(t.copies n).r.thru j from hj)]
    exact Plan.copies_tone ..

lemma copies_cost (t : Relay p) (n) (h : ∀ L, rate' (rep n L) = k * rate L) :
    (t.copies n).normSq rate' = k * t.normSq rate := by
  simp only [normSq, copies, Plan.copies, h, mul_assoc]

end Relay
end Tilt

lemma CanTilt.copies {base : Beam → Tone A} {m : Tilt.Factors M} {rate final twice}
    (h : CanTilt rate base m final twice)
    (n : ℕ) {rate' : Lab finiteKit → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hr : ∀ L, rate' (rep n L) = k * rate L) :
    CanTilt rate' (fun b => Tone.copies n (base b)) m
      (fun j => Tone.copies n (final j)) (k*twice) := by
  obtain ⟨p,rfl,h⟩ := h
  refine ⟨p.copies n,(funext (p.copies_base n)).symm,?_⟩
  rw [p.copies_cost n hr]
  rcases h with ⟨rfl,h⟩|⟨t,v,rfl,h⟩
  · exact .inl ⟨funext (p.copies_tone n),mul_le_mul_of_nonneg_left h hk⟩
  · refine .inr ⟨t.copies n,v.copies n,funext (t.copies_tone n),?_⟩
    rw [t.copies_cost n hr, ← mul_add]
    exact mul_le_mul_of_nonneg_left h hk

end OAI.NumberTheory.Langlands.BlochKato
