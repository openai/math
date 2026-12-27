module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Fare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Relay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Held

/-!
# Spectators

Transfer the buoyancy laws to an ambient block with any passive axes,
via measured-slot Traces. Also record transport (TowerRel) of the
ambient tensor action; this will also be used with coefficient reduction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

namespace Layer

variable (L : Layer n Q c X x y)

open P2.Grid
open Cyc

omit [LengthInf D] in
private lemma dark_probe {qs : List (Cut T)} {l : QSlot.Live X (pins p x y) qs}
    {d w} (h : Dark l d w) (t : T) :
    along Q (.refl X qs) (show t ≤ t+d from le_add_of_nonneg_right d.2) ≫
      (TowerEnd.probe Q _ l (t+d) w).coeHom = 0 := by
  have e : ((Sat.id (QSlot X qs)).relax d.2).append (TowerEnd.slot _ l w).coeHom = 0 := by
    apply Sat.ext
    intro a b hab
    have le : a ≤ b-d := le_sub_iff_add_le.mpr hab
    rw [← Sat.pre _ (homOfLE le) (sub_add_cancel ..).le]
    change _ ≫ (QSlot.inc _ _ b ≫ _) = 0
    rw [h,comp_zero]
  have e := congrArg (fun f => Q.map ((Sat.Γ f).app t (t+d) le_rfl)) e
  rw [Sat.Γ_append,Sat.Γ_relax,Sat.Γ_id,Sat.append_app,Sat.relax_app,Sat.id_app,Q.map_comp,
      Sat.Γ_zero, Sat.zero_app,Q.map_zero] at e
  rw [along_self]
  exact e

variable {K : Type} [Finite K] [LinearOrder K]
variable {N : Type*} [Category* N] [Preadditive N]
variable {Z : Sh K (Twist K (RefinedPole p) Seam) (Obj N)}

local notation "V" => Twist K (RefinedPole p) Seam

section Relay
variable {D' : Type*} [Category* D'] [Abelian D'] [LengthInf D']
variable {Q' : Obj N ⥤ D'} [Q'.Additive] {c' : ℝ}
variable {τ : TMap (Twist I (RefinedPole p) Seam) (Twist K (RefinedPole p) Seam)}
variable {F : Obj M ⥤ Obj N} [F.Additive] {t : Txn F τ X Z}
variable {m : ℕ} {e : I ↪ K} (L' : Layer m Q' c' Z (e x) (e y))

lemma relay_crop (h : L.A.Relay L'.A e t) (s a) :
    t.TowerRel (L.crop s a) (L'.crop s a) := by
  refine Txn.TowerRel.mul ?_ (h.pair L.ne s)
  induction a using Bi.induction with
  | h0 =>
    rw [_root_.map_zero,_root_.map_zero]
    exact .zero ..
  | hp =>
    rw [map_mul,map_mul,bi_x,bi_y,bi_x,bi_y]
    exact .mul ((h.scalar x _).widen pinsL pinsL) ((h.scalar y _).widen pinsR pinsR)
  | ha a b ha hb => rw [map_add,map_add]; exact .add ha hb

end Relay

omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K] in
lemma extCut_expPin (e : I ↪ K) (p : Nat.Primes) (x : I) (a : NNReal) :
    Twist.extCut (S := Seam) e (expPin p x a) = expPin p (e x) a := by
  apply Subtype.ext
  simp [coe_expPin]

omit [Finite I] [LinearOrder I] in
lemma mark_expPin (p : Nat.Primes) (x : I) (a : NNReal) :
    Mark (.finite (ratPlace p)) x (expPin p x a) := by
  obtain ⟨_,h,w,k⟩ := mark_window (P := RefinedPole p) p x a
  refine ⟨⟨RefinedPole.exponent p a, _root_.map_nonneg _ a.2⟩,rfl,w,le_trans ?_ k⟩
  have le := expPin_le_window (S := Seam) p x a
  rw [h] at le
  exact (Twist.unary_le_unary (P := RefinedPole p) (S := Seam) x _ _).mp le

variable {Q' : Obj N ⥤ D} [Q'.Additive] {c' : ℝ}
variable {J : Type} [Finite J] [LinearOrder J]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C : Type*} [Category* C] [Abelian C]
variable {Y : Sh J U C}
variable {μ : BiAdd (Obj M) C (Obj N)}
variable {τ : TMap₂ (Twist I (RefinedPole p) Seam) U (Twist K (RefinedPole p) Seam)}
variable {S : Stack μ τ X Y Z} {e : I ↪ K}
variable (L' : Layer n Q' c' Z (e x) (e y))

structure Connection (S : Stack μ τ X Y Z) : Prop where
  eq : (τ.right 0).cut = Twist.extCut e
  traces : S.Traces Q Q' (Held (.finite (ratPlace p)))
  relay {u} (h : Concentrated Y u) : L.A.Relay L'.A e (S.right h)

variable {L L'} (cable : Connection L L' S)

include cable

private lemma pin_map : pins p (e x) (e y) = (pins p x y).map (τ.right 0).cut := by
  simp [pins,cable.eq,extCut_expPin]

private lemma connection_dark {qs us} {l : QSlot.Live X (pins p x y) qs}
    {l' : QSlot.Live Z (pins p (e x) (e y)) us}
    (held : Held (.finite (ratPlace p)) qs)
    (map : us = qs.map (Twist.extCut e)) (reg : QSlot.Regular Z us)
    {E : Cut Seam} {s a} (h : Dark l (seamCut x y E) (L.crop s a)) :
    Dark l' (seamCut (e x) (e y) E) (L'.crop s a) := by
  apply L'.dark_high _ reg
  refine .of_forall fun v => ?_
  rw [← along_self]
  rw [← cable.eq] at map
  obtain ⟨t,_,f,g,_,leg,r,j⟩ := cable.traces held held map map (.refl _ _) (.refl _ _)
    (seamCut x y E) (seamCut (e x) (e y) E) (by rw [cable.eq,Twist.extCut_seam]) v
  apply j
  intro i
  rw [Category.assoc, leg i L.pins_regular L'.pins_regular (pin_map cable)
    (fun hc => L.relay_crop L' (cable.relay hc) s a) l,← Category.assoc,r,
    Category.assoc,dark_probe h,comp_zero]

private lemma connection_contact (xy : Twins x y)
    {E : Cut Seam} (hE : E.val.Compact) (w : NNReal) (s) :
    L.contact hE w s ≤ L'.contact hE w s := by
  intro a ha
  rw [contact, mem_relations] at ha ⊢
  rw [← _root_.map_zero (TowerEnd.slot _ (L'.live hE w))]
  apply L'.setting.slot_ext_high (L'.regular E w)
  simp only [_root_.map_zero]
  refine .of_forall (cable.traces.vanish (ps := contactCuts p x y E w)
    (held_contact p xy.ne xy.cases hE w) (by simp [cable.eq,contactCuts])
    L.pins_regular L'.pins_regular (pin_map cable)
    (fun hc => L.relay_crop L' (cable.relay hc) s a) (L.live hE w) _ ?_)
  intro t
  exact congrArg (fun g => g.coeHom.hom) ((L.hear _ (L.regular E w) _).mp ha t)

/-- Transfer from twins. -/
lemma Connection.tow (xy : Twins x y) (h : L.Buoyant) : L'.Buoyant where
  falls := by
    intro E hE w s m h₁ h₂ cov st
    exact (h.falls hE w m cov st).mono (connection_contact cable xy hE w s)
  floor := by
    intro E hE a b s ms k w lo fw
    refine connection_dark cable ?_ (by simp [expo,extCut_expPin]) (L'.expo_regular a b)
      (h.floor hE a b ms lo fw)
    exact Held.pair xy.ne xy.cases (mark_expPin ..) (mark_expPin ..)
  pay := by
    intro a b v
    have held : Held (.finite (ratPlace p)) (box p x y a b) :=
      Held.pair xy.ne xy.cases (mark_window ..) (mark_window ..)
    obtain ⟨t, m, f, leg, joint⟩ := cable.traces.single held
      (us := box p (e x) (e y) a b) (by simp [box,cable.eq]) v
    let g (j : Fin m) : L'.room a b v ⟶ L.room a b t := ⟨f j⟩
    refine Fare.mono (fun _ => h.pay a b t) g ?_ ?_
    · intro B k hk
      ext
      exact joint k.hom (fun i => congrArg (·.hom) (hk i))
    · intro j z
      ext
      have rel := leg j L.pins_regular L'.pins_regular (pin_map cable)
        (fun hc => L.relay_crop L' (cable.relay hc) Set.univ z) (box_live a b) (box_live a b)
      rw [crop_eq, crop_eq, Events.univ, Events.univ, mul_one, mul_one] at rel
      exact rel

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
