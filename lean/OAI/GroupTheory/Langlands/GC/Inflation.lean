module

public import OAI.GroupTheory.Langlands.GC.GMod.LowMap
public import OAI.GroupTheory.Langlands.GC.Kill

/-!
# Inflation through degree one
-/

public section

open Topology

namespace OAI.GroupTheory.Langlands.GC

variable {G J : Type} [Group G] [TopologicalSpace G] [Group J] [TopologicalSpace J]
  (q : G →ₜ* J) (S : Set G)

/-- Quotient, kernel generated as closed normal subgroup. -/
structure Presents : Prop where
  quotient : IsQuotientMap q
  kill : ∀ g ∈ S, q g = 1
  mem : ∀ (N : Subgroup G) [N.Normal], IsClosed (N : Set G) →
    S ⊆ N → ∀ g, q g = 1 → g ∈ N

theorem Kill.presents [IsTopologicalGroup G] : Presents (pi S) S where
  quotient := (openQuotient S).isQuotientMap
  kill _ := kill S
  mem N _ h k _ := mem S N h k

namespace GMod

variable (A : GMod J)

theorem restrict_injective (hq : Function.Surjective q) (i) :
    Function.Injective ((A.restrict q).f i) := by
  have hs (k) : Function.Surjective (Row.map q (n := k)) := by
    induction k with
    | zero => exact fun _ ↦ ⟨(),rfl⟩
    | succ k ih =>
      rintro ⟨g,t⟩
      obtain ⟨g,rfl⟩ := hq g
      obtain ⟨t,rfl⟩ := ih t
      exact ⟨(g,t),rfl⟩
  intro x y h
  apply Subtype.ext
  funext t
  obtain ⟨t,rfl⟩ := hs _ t
  exact congrArg (fun z : (A.res q).C i ↦ z.1 t) h

/-- Injectivity in degree 0 does not require surjectivity of q. -/
theorem resH_injective_zero : Function.Injective (A.resH q 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  rw [resH, (A.restrict q).h_cls hx,
    Cx.cls_eq_zero _ ((A.restrict q).cycle hx), A.cx.cls_eq_zero hx,
    Cx.mem_boundaries_zero, Cx.mem_boundaries_zero]
  intro h
  apply A.eval0_inj
  rw [← eval0_restrict q x, h, map_zero, map_zero]

theorem resH_injective_one [IsTopologicalGroup J] (hq : Function.Surjective q) :
    Function.Injective (A.resH q 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  rw [resH, (A.restrict q).h_cls hx,
    Cx.cls_eq_zero _ ((A.restrict q).cycle hx), A.cx.cls_eq_zero hx,
    Cx.mem_boundaries_succ, Cx.mem_boundaries_succ]
  rintro ⟨y,hy⟩
  refine ⟨A.mk0 ((A.res q).eval0 y), A.restrict_injective q hq _ ?_⟩
  rw [← hy, ← (A.restrict q).comm]
  exact congrArg _ ((A.res q).eval0_inj (by rw [eval0_restrict, eval0_mk0]))

theorem resH_bijective_zero [IsTopologicalGroup J] (hq : Function.Surjective q) :
    Function.Bijective (A.resH q 0) := by
  refine ⟨A.resH_injective_zero q, fun y ↦ ?_⟩
  obtain ⟨y,hy,rfl⟩ := (A.res q).cx.exists_cls y
  let x := A.mk0 ((A.res q).eval0 y)
  have e : (A.restrict q).f 0 x = y :=
    (A.res q).eval0_inj (by rw [eval0_restrict]; exact A.eval0_mk0 _)
  have hx : A.cx.d 0 x = 0 := A.restrict_injective q hq _ (by rw [← Cx.Hom.comm,e,hy,map_zero])
  exact ⟨A.cx.cls x, by rw [resH,(A.restrict q).h_cls hx,e]⟩

variable {q S} [T1Space J] [T1Space A]

private theorem factors (hq : Presents q S)
    (f : G → A) (hf : Continuous f) (x : J → J → A)
    (hd : ∀ g h, A.ρ (q g) (f h) - (f (g*h) - f g) = x (q g) (q h))
    (hk : ∀ g ∈ S, f g = f 1) :
    Function.FactorsThrough f q := by
  have e (g h : G) (hh : q h = 1) (kh : f h = f 1) : f (g*h) = f g := by
    have u := hd g h
    rw [hh, ← map_one q, ← hd, kh, sub_right_inj, sub_left_inj, mul_one] at u
    exact u

  let N : Subgroup G := {
    carrier := {g | q g = 1 ∧ f g = f 1}
    one_mem' := ⟨map_one _,rfl⟩
    mul_mem' := by
      rintro g h ⟨hg,kg⟩ ⟨hh,kh⟩
      exact ⟨by rw [map_mul,hg,hh,mul_one], (e _ _ hh kh).trans kg⟩
    inv_mem' := by
      rintro g ⟨hg,kg⟩
      exact ⟨by rw [map_inv,hg,inv_one], by rw [← e g⁻¹ g hg kg,inv_mul_cancel]⟩ }
  have : N.Normal := ⟨by
    rintro h ⟨hh,kh⟩ g
    refine ⟨by rw [map_mul,map_mul,hh,mul_one,map_inv,mul_inv_cancel], ?_⟩
    have u := hd (g*h) g⁻¹
    rwa [map_mul, hh, mul_one, ← hd, sub_right_inj, e g h hh kh, sub_left_inj, mul_inv_cancel] at u⟩
  have hc : IsClosed (N : Set G) :=
    (isClosed_singleton.preimage q.continuous).inter (isClosed_singleton.preimage hf)
  have hm := hq.mem N hc (fun g hg ↦ ⟨hq.kill g hg,hk g hg⟩)
  intro g h he
  obtain ⟨hh,kh⟩ := hm (h⁻¹*g) (by rw [map_mul,he,map_inv,inv_mul_cancel])
  exact (congrArg f (mul_inv_cancel_left h g)).symm.trans (e h _ hh kh)

variable [IsTopologicalGroup J]

/-- A 1-cochain whose coboundary is inflated, and which is constant on the generators
of the kernel (including 1), is itself inflated. -/
theorem descent_one (hq : Presents q S)
    (y : (A.res q).C 1) (x : A.C 2) (h : (A.res q).cx.d 1 y = (A.restrict q).f 2 x)
    (hk : ∀ g ∈ S, (A.res q).eval1 y g = (A.res q).eval1 y 1) :
    ∃ z, A.cx.d 1 z = x ∧ (A.restrict q).f 1 z = y := by
  have he := factors A hq _ ((A.res q).continuous_eval1 y) (A.eval2 x)
    (by intro g h'; rw [← eval2_restrict q x, ← h, eval2_d, res_act]) hk
  obtain ⟨r,hr⟩ := hq.quotient.surjective.hasRightInverse
  let f (j) : A := (A.res q).eval1 y (r j)
  have e (g) : f (q g) = (A.res q).eval1 y g := he (hr (q g))
  have hf : Continuous f :=
    hq.quotient.continuous_iff.mpr (((A.res q).continuous_eval1 y).congr fun g ↦ (e g).symm)
  have hz : (A.restrict q).f 1 (A.mk1 f hf) = y :=
    (A.res q).eval1_inj (funext fun g ↦ by rw [eval1_restrict,eval1_mk1,e])
  refine ⟨_, A.restrict_injective q hq.quotient.surjective _ ?_, hz⟩
  rw [← Cx.Hom.comm,hz,h]

end GMod

namespace GMod

variable {A : GMod G}

theorem Z1.one {f} (h : A.Z1 f) : f 1 = 0 := by
  have e := h 1 1
  rw [mul_one,act_one] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

theorem eval1_one {x} (hx : A.cx.d 1 x = 0) : A.eval1 x 1 = 0 :=
  ((A.d1_zero _).mp hx).one

/-- Evaluate H¹ at a trivially acting element. -/
noncomputable def evalH1 (A : GMod G) (g : G) (hg : ∀ a, A.ρ g a = a) :
    A.H 1 →+ A :=
  Cx.mkLift (fun x ↦ A.eval1 x g)
    (fun _ _ _ _ ↦ by rw [map_add,Pi.add_apply])
    (by
      intro x hx
      obtain ⟨y,rfl⟩ := hx
      rw [eval1_d,hg,sub_self])

theorem evalH1_cls (g hg) {x} (hx : A.cx.d 1 x = 0) :
    A.evalH1 g hg (A.cx.cls x) = A.eval1 x g :=
  Cx.mkLift_cls _ _ _ hx

variable (A : GMod J)

theorem evalH1_res (g) (hg : ∀ a, A.ρ (q g) a = a) (x) :
    (A.res q).evalH1 g hg (A.resH q 1 x) = A.evalH1 (q g) hg x := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  rw [resH,(A.restrict q).h_cls hx,evalH1_cls _ _ ((A.restrict q).cycle hx),
    eval1_restrict,evalH1_cls _ _ hx]

theorem evalH1_one (x) : A.evalH1 1 (A.act_one) x = 0 := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  rw [evalH1_cls _ _ hx,eval1_one hx]

theorem eq_zero_iff_evalH1 (h : ∀ g a, A.ρ g a = a) (x : A.H 1) :
    x = 0 ↔ ∀ g, A.evalH1 g (h g) x = 0 := by
  refine ⟨by rintro rfl g; exact map_zero _, ?_⟩
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  intro h0
  have : x = 0 := by
    apply A.eval1_inj
    rw [map_zero]
    exact funext fun g ↦ (evalH1_cls g (h g) hx).symm.trans (h0 g)
  rw [this,Cx.cls_zero]

variable {q S} [T1Space J] [T1Space A] [IsTopologicalGroup J]

theorem mem_range_resH_one (hq : Presents q S) (y) :
    y ∈ (A.resH q 1).range ↔ ∀ g (hg : g ∈ S),
      (A.res q).evalH1 g (fun _ ↦ by rw [res_act,hq.kill _ hg,act_one]) y = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ g hg
    rw [evalH1_res]
    obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
    rw [evalH1_cls _ _ hx,hq.kill _ hg,eval1_one hx]
  · obtain ⟨y,hy,rfl⟩ := (A.res q).cx.exists_cls y
    intro h
    obtain ⟨z,hz,he⟩ := A.descent_one hq y 0 (by rw [hy,map_zero]) (by
      intro g hg
      specialize h g hg
      rw [evalH1_cls _ _ hy] at h
      rw [h,eval1_one hy])
    exact ⟨A.cx.cls z, by rw [resH,(A.restrict q).h_cls hz,he]⟩

end GMod

end OAI.GroupTheory.Langlands.GC
