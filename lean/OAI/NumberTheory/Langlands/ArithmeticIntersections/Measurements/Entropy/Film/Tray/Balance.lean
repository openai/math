module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Tray.Platter

/-!
# Balanced reproduction at arity three

On x,x,3−2x for a sectorial bit x, the contribution on
a positive spot from the boxes near a vertex sums to zero.
This gives a reproduction using only boxes away from vertices.

Near a vertex: large bin coordinate on one slot. Summing
over the other two slots multiplies their inputs (marginal identity).
So the first and second vertex sums are unchanged if the tuple were
x,x,x instead, by idempotence of x.
On the last vertex, trilinearity and the vanishing for x,x,1 by
localization give −2 times that same sum. So the total is zero.

All other boxes are used; each assigned a suitable label on the simplex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Zoom Kaleid Kaleid.Air Filter
open scoped Topology RealInnerProductSpace
set_option autoImplicit false
variable {D : Tube}

namespace Tray

variable {k d : ℕ} {ε : ℝ}

structure Point (s : Box3 k) where
  a : ℝ
  b : ℝ
  c : ℝ
  anum : 0 ≤ a
  bnum : 0 ≤ b
  cnum : 0 ≤ c
  first : Nearer s.1 a
  second : Nearer s.2.1 b
  third : Nearer s.2.2 c
  sum : a+b+c = 1

def high (i : Bin k) := 0.8 < mark i

def calm (s : Box3 k) := ¬ high s.1 ∧ ¬ high s.2.1 ∧ ¬ high s.2.2

abbrev Core (k : ℕ) := {s : Box3 k // calm s}

open scoped Classical

lemma how_many (k : ℕ) : Fintype.card (Core k) ≤ (6*k+1)^3 :=
  (Fintype.card_subtype_le _).trans_eq (by simp [Box3,Bin,pow_succ,mul_assoc])

namespace Platter

variable (p : Platter k d ε) (n : ℕ) (u : Spot D) {i : Bin k} {a : ℝ}

include p


lemma bound (m : ¬ high i) (h : Nearer i a) : a ≤ 0.85 := by
  unfold high at m
  linarith [(abs_lt.mp h).2,p.step_le]

lemma large (m : high i) (h : Nearer i a) : 0.5 < a := by
  unfold high at m
  linarith [(abs_lt.mp h).1,p.step_le]

lemma label (s : Core k) :
    ∃ l : Label, ∀ D u n, Localized u (p.entry s.val D n) ε l.a l.b l.c := by
  by_cases m : Nonempty (Point s.val)
  · obtain ⟨q⟩ := m
    refine ⟨⟨_,_,_,q.anum,q.bnum,q.cnum,p.bound s.property.1 q.first,
      p.bound s.property.2.1 q.second,p.bound s.property.2.2 q.third,q.sum⟩,?_⟩
    intro D u n a b c x y z hx hy hz sum ne
    obtain ⟨ha,hb,hc⟩ := p.localize hx hy hz sum ne
    exact ⟨p.close ha q.first,p.close hb q.second,p.close hc q.third⟩
  · refine ⟨{
      a := 1/3, b := 1/3, c := 1/3, a_nonneg := by norm_num,
      b_nonneg := by norm_num, c_nonneg := by norm_num, a_le := by norm_num,
      b_le := by norm_num, c_le := by norm_num, sum := by norm_num},?_⟩
    intro D u n a b c x y z hx hy hz sum ne
    obtain ⟨ha,hb,hc⟩ := p.localize hx hy hz sum ne
    exact (m ⟨⟨_,_,_,hx.nn,hy.nn,hz.nn,ha,hb,hc,sum⟩⟩).elim


def term (x y z : Air D) (s) := u.op (p.entry s D n x y z)

variable {n u} {x y z : Air D}

lemma inspect {s : Box3 k}
    (hx : Rises D x) (hy : Rises D y) (hz : Rises D z)
    (ne : p.term n u x y z s ≠ 0) :
    ∃ q : Point s, x = 1 → q.a = 0 := by
  by_contra no
  apply ne
  unfold term
  rw [← layer_bot]
  apply u.check_tri _ hx hy hz
  intro a b c i j l ha hb hc sum ne'
  exfalso
  obtain ⟨f,g,h⟩ := p.localize (ha.pure _) (hb.pure _) (hc.pure _) sum ne'
  refine no ⟨⟨_,_,_,ha.nn,hb.nn,hc.nn,f,g,h,sum⟩,?_⟩
  rintro rfl
  have nz : pick D i 1 ≠ 0 := by
    intro e
    apply ne'
    rw [e]
    have k := ((p.entry s D n).reg1 (pick D j y) (pick D l z)).van
    rw [k,map_zero]
  have e := (ha.pure 1).mark.same (Air.Pure.one.cut _ _) nz
  exact (mul_eq_zero.mp e).resolve_right u.pos.ne'


def rot : Box3 k ≃ Box3 k where
  toFun s := (s.2.1,s.2.2,s.1)
  invFun s := (s.2.2,s.1,s.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable (n u)

def first (x y z : Air D) (s : Box3 k) :=
  if high s.1 then p.term n u x y z s else 0

lemma split (s : Box3 k) (hx : Rises D x) (hy : Rises D y) (hz : Rises D z) :
    p.term n u x y z s =
      (if calm s then p.term n u x y z s else 0) +
        p.first n u x y z s + p.first n u y z x (rot s) +
        p.first n u z x y (rot.symm s) := by
  have t (a b c) (s : Box3 k) : p.term n u a b c s = p.term n u b c a (rot s) :=
    congrArg _ (p.turn ..)
  rw [first,first,first,← t,t z,Equiv.apply_symm_apply]
  simp only [show (rot s).1 = s.2.1 from rfl,show (rot.symm s).1 = s.2.2 from rfl]
  by_cases e : p.term n u x y z s = 0
  · simp [e]
  obtain ⟨q,-⟩ := p.inspect hx hy hz e
  by_cases a : high s.1
  · have b : ¬ high s.2.1 := fun h => by
      linarith [p.large a q.first,p.large h q.second,q.cnum,q.sum]
    have c : ¬ high s.2.2 := fun h => by
      linarith [p.large a q.first,p.large h q.third,q.bnum,q.sum]
    simp [calm,a,b,c]
  by_cases b : high s.2.1
  · have c : ¬ high s.2.2 := fun h => by
      linarith [p.large b q.second,p.large h q.third,q.anum,q.sum]
    simp [calm,a,b,c]
  by_cases c : high s.2.2 <;> simp [calm,a,b,c]

def vertex (x y z : Air D) := ∑ s, p.first n u x y z s

lemma partition (hx : x ∈ sector) (hy : y ∈ sector) (hz : z ∈ sector) :
    u.op (x*y*z) =
      (∑ s : Core k, p.term n u x y z s.val) +
        p.vertex n u x y z + p.vertex n u y z x + p.vertex n u z x y := by
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun s _ => p.split n u s hx.1.1 hy.1.1 hz.1.1)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp, Equiv.sum_comp] at e
  rw [← p.whole n u (mul_mem (mul_mem hx hy) hz)]
  change ∑ s, p.term n u x y z s = _
  rw [e,← Fintype.sum_subtype_add_sum_subtype (p := calm)]
  simp [vertex,Core,Subtype.property]
  exact Finset.sum_eq_zero fun s _ => ite_eq_right s.property

lemma fee (x y z : Air D) :
    p.vertex n u x y z = ∑ i, if high i then u.op (p.frontCell n i x (y*z)) else 0 := by
  rw [vertex,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  by_cases h : high i
  · simp only [first,term,h,↓reduceIte,← map_sum,p.front_sum]
  · simp [first,h]

lemma vertex_add (x w y z : Air D) :
    p.vertex n u (x+w) y z = p.vertex n u x y z + p.vertex n u w y z := by
  unfold vertex
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  unfold first term
  split
  · rw [Tri.add1,map_add]
  · rw [add_zero]

lemma vertex_one (hy : y ∈ sector) (hz : z ∈ sector) : p.vertex n u 1 y z = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  unfold first
  split
  · next h =>
    by_contra ne
    obtain ⟨q,e⟩ := p.inspect Under.one hy.1.1 hz.1.1 ne
    linarith [e rfl,p.large h q.first]
  · rfl

theorem reproduction {x : Air D} (idp : x*x = x) (hx : x ∈ sector) :
    ∑ s : Core k, p.term n u x x (3-2*x) s.val = u.op x := by
  let y := 3-2*x
  have hy : y ∈ sector :=
    sub_mem (ofNat_mem sector _) (mul_mem (ofNat_mem sector _) hx)
  have xy : x*y = x := by
    unfold y
    linear_combination (-2)*idp
  let v := p.vertex n u x x x
  have a : p.vertex n u x x y = v := by
    unfold v; rw [p.fee,p.fee,xy,idp]
  have b : p.vertex n u x y x = v := by
    unfold v; rw [p.fee,p.fee,mul_comm y x,xy,idp]
  have c : v + v + p.vertex n u y x x = 0 := by
    unfold v
    rw [← p.vertex_add,← p.vertex_add,
      show x+x+y=1+1+1 by unfold y; ring,
      p.vertex_add,p.vertex_add,p.vertex_one _ _ hx hx]
    simp
  have h := p.partition n u hx hx hy
  rw [idp,xy,a,b,add_assoc _ v v,add_assoc,c,add_zero] at h
  exact h.symm


def balanced : Balanced ε where
  Index := Core k
  label s := (p.label s).choose
  lens s := p.entry s.val
  loc s := (p.label s).choose_spec
  bit _ d n := p.reproduction n d

end Platter

open Real (exp)

theorem Platter.offers {O : Type} [CommRing O] (P : Params O) {C g : ℝ}
    (p : Platter k d (exp (-g))) {impl : Lens → Prop}
    (size : ((6*k+1 : ℕ) : ℝ)^3 ≤ exp (C*g))
    (works : ∀ s, impl (p.entry s)) : Offers P C g impl := by
  obtain ⟨s,c⟩ := p.center P
  refine ⟨⟨_,c,works _⟩,p.balanced,?_,fun _ => works _⟩
  change (Fintype.card (Core k) : ℝ) ≤ _
  exact le_trans (by exact_mod_cast how_many k) size


end Tray

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
