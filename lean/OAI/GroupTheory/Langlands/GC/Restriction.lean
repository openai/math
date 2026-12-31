module

public import OAI.GroupTheory.Langlands.GC.Induced

/-!
# Restriction to characters

For a module split by the cover, restriction lands in the equivariant
characters. It is bijective if the module is a retract of coinduction.
Also construct the deck action on characters.
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

variable {G J Δ : Type} [Group G] [Group J] [Group Δ]
  [TopologicalSpace G] [TopologicalSpace J]

namespace GMod

variable {A : GMod G}

theorem evalH1_conj (g s t : G) (hs : ∀ x, A.ρ s x = x)
    (ht : ∀ x, A.ρ t x = x) (h : g * s = t * g) (x) :
    A.evalH1 t ht x = A.ρ g (A.evalH1 s hs x) := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  rw [evalH1_cls _ _ hx, evalH1_cls _ _ hx]
  have z := (A.d1_zero x).mp hx
  have e := z t g
  rw [← h, z, ht] at e
  rw [add_comm (A.eval1 x t)] at e
  exact add_left_cancel e.symm

namespace Triv

variable (h : A.Triv)

abbrev ev (g : G) : A.H 1 →+ A := A.evalH1 g (h g)

theorem ext {x y} (e : ∀ g, h.ev g x = h.ev g y) : x = y := by
  rw [← sub_eq_zero,A.eq_zero_iff_evalH1 h]
  intro g
  change h.ev g _ = _
  rw [map_sub,e,sub_self]

theorem continuous_ev (x) : Continuous (fun g ↦ h.ev g x) := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  exact (A.continuous_eval1 x).congr (fun g ↦ (evalH1_cls _ _ hx).symm)

theorem ev_mul (a b x) : h.ev (a*b) x = h.ev a x + h.ev b x := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  unfold ev
  rw [evalH1_cls _ _ hx,evalH1_cls _ _ hx,evalH1_cls _ _ hx,
    (A.d1_zero x).mp hx, h]

theorem ev_map {B : GMod G} (k : B.Triv) (f : Hom A B) (g x) :
    k.ev g (f.H 1 x) = f.f (h.ev g x) := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  rw [Hom.H, f.map.h_cls hx, ev, evalH1_cls _ _ (f.map.cycle hx),
    ev, evalH1_cls _ _ hx]
  rfl

theorem exists_ev [IsTopologicalGroup G] (f : G → A) (hf : Continuous f)
    (mul : ∀ a b, f (a*b) = f a + f b) :
    ∃ x, ∀ g, h.ev g x = f g := by
  have hx := (A.d_mk1 f hf).mpr (fun a b ↦ by rw [h,mul])
  exact ⟨_, fun g ↦ (evalH1_cls _ _ hx).trans (congrFun (A.eval1_mk1 f hf) g)⟩

end Triv
end GMod

namespace Incl.Over

variable {c : Cover G Δ} {j : Incl J G} (o : Over c ⊥ j)
  {A : GMod G} (s : c.Split A)

include o

theorem one (x) : c.q (j.r x) = 1 := o.mem x

include s in
theorem triv : (A.res j.r).Triv :=
  fun x ↦ s _ (o.one x)

theorem ex (g : G) (t) : ∃ u, j.r u = g⁻¹ * j.r t * g :=
  (o _).mpr (show c.q _ = 1 by rw [map_mul,map_mul,map_inv,o.one,mul_one,inv_mul_cancel])

/-- Conjugate backward along g. -/
def back (g t) := (o.ex g t).choose

theorem r_back (g t) : j.r (o.back g t) = g⁻¹ * j.r t * g :=
  (o.ex g t).choose_spec

theorem back_comm (g t) : g * j.r (o.back g t) = j.r t * g := by
  rw [r_back,← mul_assoc,mul_inv_cancel_left]

theorem eq_back (g t u) (e : g * j.r u = j.r t * g) : u = o.back g t :=
  j.inj (mul_left_cancel (e.trans (o.back_comm g t).symm))

/-- Conjugation-equivariance of a character. -/
def Compatible (x : (A.res j.r).H 1) : Prop :=
  ∀ g t u, g * j.r u = j.r t * g →
    (o.triv s).ev t x = A.ρ g ((o.triv s).ev u x)

theorem compatible_res (x) : o.Compatible s (A.resH j.r 1 x) := by
  intro g t u e
  unfold GMod.Triv.ev
  rw [GMod.evalH1_res,GMod.evalH1_res]
  exact GMod.evalH1_conj g _ _ _ _ e x

theorem forward (g : G) (u) : ∃ t, g * j.r u = j.r t * g :=
  ⟨o.back g⁻¹ u,by rw [r_back,inv_inv,inv_mul_cancel_right]⟩

variable [IsTopologicalGroup G]

/-- Triviality over J propagates to coinduction, by normality. -/
theorem triv_co {M : GMod J} (t : M.Triv) :
    ((j.co M).res j.r).Triv := by
  intro u x
  funext i
  obtain ⟨v,h⟩ := o.forward (j.rep i) u
  rw [GMod.res_act,co_act,h,val_left,val_rep,t]

theorem continuous_back (g) : Continuous (o.back g) :=
  j.isOpenEmbedding.isInducing.continuous_iff.mpr
    (((continuous_const.mul j.r.continuous).mul continuous_const).congr
      (fun t ↦ (o.r_back g t).symm))

/-- Descent of compatible characters on retracts. -/
theorem exists_res (r : j.Retract A) (x) (h : o.Compatible s x) :
    ∃ y, A.resH j.r 1 y = x := by
  let M := A.res j.r
  obtain ⟨z,hz⟩ := (j.shapiro M 1).surjective x
  have t := o.triv s
  have tc := o.triv_co t
  let w := (j.co M).resH j.r 1 z
  have ev (u) : t.ev u x = j.val M 1 (tc.ev u w) := by
    rw [← hz]
    exact tc.ev_map t (j.eval M) _ _
  have conjug (g u v) (e : g * j.r u = j.r v * g) :
      tc.ev v w = (j.co M).ρ g (tc.ev u w) := by
    unfold w GMod.Triv.ev
    rw [GMod.evalH1_res,GMod.evalH1_res]
    exact GMod.evalH1_conj g _ _ _ _ e z
  have diagonal (u) : tc.ev u w = (j.diag A).f (t.ev u x) := by
    funext i
    obtain ⟨v,e⟩ := o.forward (j.rep i) u
    change tc.ev u w i = A.ρ _ _
    rw [← h _ v u e,ev,conjug _ _ _ e,val_act,one_mul,val_rep]
  obtain ⟨f,hf⟩ := r
  refine ⟨f.H 1 z, ?_⟩
  rw [GMod.resH_map]
  exact t.ext (fun u ↦ by rw [tc.ev_map t, diagonal]; exact hf _)

/-! ### Deck action on characters -/

variable [IsTopologicalGroup J]

theorem exists_shift (g) (x) :
    ∃ y, ∀ t, (o.triv s).ev t y = A.ρ g ((o.triv s).ev (o.back g t) x) := by
  apply (o.triv s).exists_ev
  · exact (A.continuous_act_const g).comp
      (((o.triv s).continuous_ev x).comp (o.continuous_back g))
  · intro a b
    have e : o.back g (a*b) = o.back g a * o.back g b := by
      symm
      apply o.eq_back
      rw [map_mul,map_mul,← mul_assoc,back_comm,mul_assoc,back_comm,mul_assoc]
    rw [e,GMod.Triv.ev_mul,map_add]

def shift (g : G) : (A.res j.r).H 1 →+ (A.res j.r).H 1 :=
  AddMonoidHom.mk' (fun x ↦ (o.exists_shift s g x).choose) fun x y ↦
    (o.triv s).ext fun t ↦ by
      rw [(o.exists_shift s g _).choose_spec,map_add,map_add,map_add,
        (o.exists_shift s g _).choose_spec,(o.exists_shift s g _).choose_spec]

theorem shift_ev (g x t u) (h : g * j.r u = j.r t * g) :
    (o.triv s).ev t (o.shift s g x) = A.ρ g ((o.triv s).ev u x) := by
  rw [o.eq_back g t u h]
  exact (o.exists_shift s g x).choose_spec t

theorem shift_mul (g h x) :
    o.shift s (g*h) x = o.shift s g (o.shift s h x) := by
  refine (o.triv s).ext (fun t ↦ ?_)
  rw [o.shift_ev s g _ _ _ (o.back_comm g t),
    o.shift_ev s h _ _ _ (o.back_comm _ _),← A.act_mul]
  exact o.shift_ev s _ _ _ _ (by rw [mul_assoc,back_comm,← mul_assoc,back_comm,mul_assoc])

theorem shift_one (g) (h : c.q g = 1) (x) : o.shift s g x = x := by
  obtain ⟨a,rfl⟩ := (o _).mpr h
  refine (o.triv s).ext (fun t ↦ ?_)
  rw [o.shift_ev s _ _ _ _ (o.back_comm _ _)]
  exact (GMod.evalH1_conj a _ _ ((o.triv s) _) ((o.triv s) _)
    (j.inj (by rw [map_mul,map_mul,back_comm])) x).symm

theorem shift_eq (g h) (e : c.q g = c.q h) (x) : o.shift s g x = o.shift s h x := by
  rw [← inv_mul_cancel_right g h, shift_mul, shift_one]
  rw [map_mul,e,map_inv,mul_inv_cancel]

/-- Deck action on H¹ over J. -/
def deck (d : Δ) := o.shift s (c.lift d)

theorem deck_q (g x) : o.deck s (c.q g) x = o.shift s g x :=
  o.shift_eq s _ _ (c.lift_q _) x

theorem deck_one (x) : o.deck s 1 x = x :=
  o.shift_one s _ (c.lift_q _) x

theorem deck_mul (d e x) : o.deck s (d*e) x = o.deck s d (o.deck s e x) := by
  obtain ⟨g,rfl⟩ := c.surj d
  obtain ⟨h,rfl⟩ := c.surj e
  rw [← map_mul,deck_q,deck_q,deck_q,shift_mul]

end Incl.Over

end OAI.GroupTheory.Langlands.GC
