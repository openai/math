module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Stage.Make
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Equation

/-!
# Homogenizing certified relations
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Stage

open AddMonoidAlgebra

variable {ι T Atom A : Type} [Fintype ι] [Ring A] {V : Stage ι T Atom A}
    {r : Laurent ι Atom} (hr : V.s.IsRelation V.p.C r)

include hr in
theorem rel_clear : Clear V.p.h V.p.b r := by
  intro x hx
  obtain ⟨hz,hl,_⟩ := hr.small x hx
  apply exact_of hz
  rw [Params.b,add_mul,mul_comm V.p.h]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _

include hr in
theorem relation : V.make.Relation (formal V.j V.p.h V.p.b r) where
  bound := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map hx
    rw [V.length]
    obtain ⟨_,hl,hp⟩ := hr.small y hy
    refine ⟨fun i => ((rel_clear hr y hy).max i).trans V.p.b_short, hl.trans V.p.C_le,
      ?_, V.left _ _ _⟩
    rw [V.words,List.countP_map,List.countP_eq_length_filter]
    exact hp
  vanish := by
    change plug V.g _ = 0
    apply invert_inj
    rw [V.covers.eval (rel_clear hr), hr.vanishes _ V.s.eval_plug, map_zero, map_zero,mul_zero]

/- A shifted relation is cleared by an ordinary (nonnegative) monomial. -/
include hr in
private theorem shifted {w : ℕ} (hw : 0 < w) {z : ι → ℤ}
    (hz : ∀ i, |z i| ≤ (V.p.C * V.p.N : ℕ)) :
    X (allOnes (w*V.p.n)) * tiltRatio V.j V.p.h (X z * r) ∈
      V.make.certified.map (extend up).toAddMonoidHom := by
  refine ⟨X (exp (w*V.p.n) V.p.b z) * formal V.j V.p.h V.p.b r, ?_,?_⟩
  · exact AddSubgroup.subset_closure ⟨_,_,relation hr,rfl⟩
  · change extend up _ = _
    have e := exact_of hz (V.p.b_le hw)
    have e' : up (exp (w*V.p.n) V.p.b z) + allOnes V.p.b =
        allOnes (w*V.p.n) + ratio z :=
      funext fun i => (congrArg (· + (V.p.b:ℤ)) (e i)).trans (sub_add_cancel _ _)
    rw [map_mul,extend_X, formal_eq _ (rel_clear hr), ← mul_assoc, ← X_add,e',map_mul]
    rw [show tiltRatio V.j V.p.h (X z) = _ from tilt_X .., X_add,mul_assoc]

private theorem lifted {w : ℕ} (hw : 0 < w) {p : Laurent ι Atom}
    (hp : p ∈ V.s.certifiable V.p.C V.p.N) :
    X (allOnes (w*V.p.n)) * tiltRatio V.j V.p.h p ∈
      V.make.certified.map (extend up).toAddMonoidHom := by
  let S := V.make.certified.map (extend up).toAddMonoidHom
  induction hp using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨r,z,hr,hz,rfl⟩ := h
    exact shifted hr hw hz
  | zero => rw [map_zero,mul_zero]; exact S.zero_mem
  | add _ _ _ _ ih jh => rw [map_add, mul_add]; exact S.add_mem ih jh
  | neg _ _ ih => rw [map_neg,mul_neg]; exact S.neg_mem ih

@[expose] def den (V : Stage ι T Atom A) : V.Pol := X (fun _ => V.p.n)

omit [Fintype ι] in
private theorem X_pow (a w : ℕ) :
    (X (allOnes a) : Poly (All ι) Atom)^w = X (allOnes (w*a)) := by
  induction w with
  | zero =>
    rw [zero_mul,pow_zero, show allOnes (ι := ι) 0 = 0 from rfl, X_zero]
  | succ w ih =>
    rw [pow_succ,ih,← X_add,Nat.succ_mul]
    congr 1

theorem certified {q : Word T} (h : ∀ t ∈ q.vars, t ∉ V.extra)
    (hc : q.eval V.s.formula ∈ V.s.certifiable V.p.C V.p.N) :
    q.numer V.den V.letter ∈ V.make.certified := by
  obtain ⟨p,hp,e⟩ := lifted q.weight_pos hc
  suffices p = q.numer V.den V.letter from this ▸ hp
  apply extend_injective up_inj
  have den : extend up V.den = X (allOnes V.p.n) := extend_X _ _
  change extend up p = _ at e
  rw [cleared _ _ _ (fun t => tiltRatio V.j V.p.h (V.s.formula t)),
    den, X_pow,e,eval_map]
  · rw [den]; exact X_comm _
  · intro t ht
    rw [V.direct t (h t ht),poly, formal_eq _ (V.clear t),den,V.one t (h t ht),one_mul]

theorem vanishes {q : Word T} (h : q.eval V.s.letter = 0) :
    SE.Poly.expand V.make.g (q.numer V.den V.letter) = 0 := by
  change plug V.g _ = _
  apply invert_inj
  let f := invert.comp (plug V.g)
  have den : f V.den = single (allOnes V.p.n) 1 := by
    change invert (plug V.g (X _)) = _
    rw [plug_X]; exact map_single ..
  rw [map_zero]
  change f _ = _
  rw [cleared _ _ _ (fun t => pullRatio (V.s.letter t)), ← eval_map,h,map_zero,mul_zero]
  · rw [den]; exact single_comm _
  · intro t _
    rw [den]; exact V.eval_letter t

theorem works (V : Stage ι T Atom A) (q) (hq : q ∈ V.eqs) :
    let c := V.make
    let f := q.numer (SE.denom (K ι V.p.C) V.p.N) c.letter
    f ∈ c.certified ∨ (SE.Poly.expand c.g f = 0 ∧ ∀ t ∈ q.vars, c.safe t) := by
  rcases V.valid.equations q hq with ⟨h,g⟩ | ⟨h,g⟩
  · exact .inl (certified (V := V) h g)
  · exact .inr ⟨vanishes (V := V) g, fun t ht => safe V t (h t ht)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Stage
