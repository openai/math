module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Workshop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.System

/-!
# Postprojection

Describe sector restriction on positive frequencies using `Air.slot`.
We check this indeed means projection onto the slope interval on
every bounded positive cell.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

open Kaleid Kaleid.Air Film Plan Filter
open Real (log exp)
set_option autoImplicit false
variable {O : Type} [CommRing O] {P : Params O}

structure Stripe where
  a : ℝ
  b : ℝ
  lo : 1 ≤ a
  le : a ≤ b

/-- Projection after kernel x is implemented by y. -/
structure Glaze (m : Stripe) {D : Tube} (x y : Air D) : Prop where
  sector : Box D .ab m.a m.b y
  agree w : bright D w → pick D w y = pick D w (slot D .ab m.a m.b x)

open scoped RealInnerProductSpace

/-- A (bounded positive) band cell. -/
structure Pane (D : Tube) where
  c : Cell Plane
  u : ℝ
  v : ℝ
  pos : 0 < u
  mem : ∀ q ∈ c, ⟪D.v,q⟫ ∈ Set.Icc u v

variable {D : Tube}

lemma Pane.can (p : Pane D) (a s) : p.c.CanCut (ray D a s) 0 :=
  .inr ⟨smul_ne_zero (by cases s <;> simp [sg]) (D.apart a), fun h =>
    p.pos.not_ge (by simpa using (p.mem _ h).1)⟩

def Pane.rim (p : Pane D) (a s) := p.c.cut _ _ (p.can a s)

/-- Strictly between slopes inside the band, in cell calculus. -/
def Pane.cell (p : Pane D) (m : Stripe) := p.rim m.a true ⊓ p.rim m.b false

def slice (D : Tube) (c : Cell Plane) := cut D .ab fun _ => c


lemma slotted (m : Stripe) (x : Air D) :
    slot D .ab m.a m.b x =
      cap D .ab m.a true (cap D .ab m.b false x) := by
  have lo := (cap_palm .ab m.b true x).above m.le
  have e := congrArg (cap D .ab m.a true) (caps D .ab m.b true x)
  rw [map_add, cap_full D lo.2, front_cap, cap_front] at e
  rw [slot_eq, sub_eq_iff_eq_add,add_comm]
  exact e.symm

lemma Pane.apply (p : Pane D) (m) (x : Air D) :
    slice D p.c (slot D .ab m.a m.b x) = slice D (p.cell m) x := by
  rw [slotted]
  induction x using hence with | _ f =>
  apply same
  filter_upwards [(tiny_limit D).eventually (gt_mem_nhds p.pos)] with n hn
  have high (q) (hq : q ∈ p.c) : q ∈ Air.pos D n :=
    Zoom.mem_high.mpr (lt_of_lt_of_le hn (p.mem q hq).1)
  have eq : p.c ⊓ ear D m.a true n ⊓ ear D m.b false n = p.cell m := by
    ext q
    by_cases h : q ∈ p.c
    · simp [ear,h,cell,rim,high q h]
    · simp [cell,rim,h]
  show (D.cuts _).proj _ ((D.cuts _).proj _ ((D.cuts _).proj _ _)) = (D.cuts _).proj _ _
  rw [CellCuts.proj_proj,CellCuts.proj_proj,eq]


theorem Glaze.band {m : Stripe} {x y : Air D} (h : Glaze m x y) (p : Pane D) :
    slice D p.c y = slice D (p.cell m) x := by
  rw [← Pane.apply, ← sub_eq_zero, ← map_sub]
  unfold slice
  apply separate
  intro w
  rw [map_zero]
  by_contra ne
  have lo := stamp_ge (a := p.u) (under_cut D (.of_forall fun _ q hq => by
    rw [inner_neg_left]; exact neg_le_neg (p.mem q hq).1) _).bound ne
  have hi := stamp_le (a := p.v)
    (under_cut D (.of_forall fun _ q hq => (p.mem q hq).2) _).bound ne
  have eq := EReal.coe_toReal (hi.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le lo).ne'
  have b : bright D w := ⟨_,p.pos.trans_le (EReal.coe_le_coe_iff.mp (lo.trans_eq eq.symm)),eq.symm⟩
  exact ne (by rw [commute,map_sub,h.agree w b,sub_self,map_zero])

lemma after (m : Stripe) {x : Air D} {y z : Bool → Air D}
    (l : Cleave D .ab m.a x y) (r : Cleave D .ab m.b x z)
    {u} (h : ∀ w, bright D w → pick D w u = pick D w x) :
    Glaze m u (y true - z true) := by
  have e : y true - z true = z false - y false := by
    rw [sub_eq_sub_iff_add_eq_add,l.total,add_comm,r.total]
  refine ⟨⟨(l.palm _).sub ((r.palm _).above m.le), by
    rw [e]; exact (r.palm _).sub ((l.palm _).below m.le)⟩, ?_⟩
  intro w b
  have hv := h w b
  obtain ⟨v,p,f⟩ := b
  conv_lhs => rw [← front_pure D p (pick_pure D w f _)]
  have fm t : front D (pick D w t) = pick D w (front D t) := (commute ..).symm
  have cp a t : pick D w (cap D .ab a true t) = cap D .ab a true (pick D w t) := commute ..
  rw [fm,map_sub (front D), ← l.agree, ← r.agree, slot_eq]
  simp only [map_sub,cp,hv]


variable {j : Job P} {X : Type}

abbrev Target (j : Job P) (X : Type) := ∀ t : Theatre j X, ℕ → Air t.tube

lemma Colored.grow {S T : State j X} {x u} (h : Colored u S x) (l : S ≤ T) :
    Colored u T x := by
  obtain ⟨k,h,g⟩ := h
  exact ⟨k,l.1 h,g⟩

def Duo (m : Stripe) (T : State j X) (x) :=
  m.b ≤ 2 → ∃ y z, Colored false T y ∧ Colored true T z ∧ x = y-z

def Hit (m : Stripe) (f : Target j X) (g : ℝ) (T : State j X) :=
  ∃ x, Cable T (exp g) x ∧ Duo m T x ∧
    ∀ᶠ k in atTop, ∀ t, T.sees t → Glaze m (f t k) (t.ev x)

lemma finish {S : State j X} {f : Target j X} {g d}
    (h : GoodSize j g) (build : Paint S g d (fun t k _ => f t k)) (m : Stripe) :
    ∃ T, Run S T (exp (-g)) (fuel (d+1)*g) ∧
      ∀ U ≥ T, Hit m f (fuel (d+1)*g) U := by
  have p := h.large
  have l : g ≤ 2*g := by linarith
  obtain ⟨A,r,x,c,e⟩ := build S le_rfl _ l
  let z := fuel d*(2*g)
  have l₁ : 2*g ≤ z := le_mul_of_one_le_left (by linarith) (fuel_large _)
  have l₂ := h.up (l.trans l₁)
  have l₃ := l₂.large
  have bis (shade) (a) (low : 1 ≤ a) (U) (u : A ≤ U) :
      ∃ V, Run U V (exp (-(2*g))) (200*z) ∧
      ∃ y : Bool → Pic P X, (∀ b, Cable V (exp (200*z)) (y b)) ∧
        (a ≤ 2 → Colored shade V (y true)) ∧
        ∀ t, V.sees t → Cleave t.tube .ab a (t.ev x) (fun b => t.ev (y b)) := by
    have cost := Real.exp_le_exp.mpr (neg_le_neg l₁)
    by_cases h : a ≤ 2
    · obtain ⟨V,v,y,b,n,k⟩ := dyed l₂ (c.grow u) ⟨.ab,.plus,a⟩
        (by simpa using l₂.fine.trans (show j.μ/2 ≤ a by linarith [j.le]))
        (show |a| ≤ _ by rw [abs_of_pos (by linarith)]; linarith [Real.add_one_le_exp z])
        shade
      exact ⟨V,v.paid cost,y,b,fun _ => n,k⟩
    · obtain ⟨V,v,y,b,k⟩ := cleave l₂ (c.grow u) .ab a
        (le_trans (by linarith [j.le]) (le_abs_self _))
      exact ⟨V,v.paid cost,y,b,fun p => (h p).elim,k⟩

  obtain ⟨B,u,y,cy,red,b⟩ := bis false _ m.lo A le_rfl
  obtain ⟨T,v,w,cw,blue,t⟩ := bis true _ (m.lo.trans m.le) B u.grow
  have l₄ : 2*(200*z) ≤ fuel (d+1)*g := by
    have eq : fuel (d+1)*g = 2000*z := by unfold z fuel; rw [pow_succ]; ring
    rw [eq]; linarith
  have l₅ : fuel d*(2*g) ≤ 200*z := show z ≤ 200*z by linarith
  refine ⟨T,((((r.up l₅).seq u).seq v).up (by linarith)).paid ?_, ?_⟩
  · rw [show -g = g + -(2*g) by ring,Real.exp_add]
    have q : 3 ≤ exp g := by linarith [Real.add_one_le_exp g]
    nlinarith [Real.exp_pos (-(2*g))]
  intro U l
  refine ⟨y true - w true,
    ((((cy true).grow v.grow).sub (cw true)).more
      ((add_exp_le (by linarith)).trans (Real.exp_le_exp.mpr l₄))).grow l, fun small =>
    ⟨_,_, (red (m.le.trans small)).grow (v.grow.trans l),
      (blue small).grow l, rfl⟩,?_⟩
  filter_upwards [e] with k e i hi
  have a := l.2 i hi
  have a' := v.grow.2 i a
  rw [map_sub]
  exact after m (b i a') (t i a) (e i (u.grow.2 i a'))

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
