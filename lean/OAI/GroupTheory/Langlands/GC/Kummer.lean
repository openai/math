module

public import OAI.GroupTheory.Langlands.GC.Brauer
public import OAI.GroupTheory.Langlands.GC.Roots
public import OAI.GroupTheory.Langlands.GC.Stable
import OAI.GroupTheory.Langlands.GC.GMod.SES
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Kummer sequence
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable {K L : Type} [Field K] [Field L] {n : ℕ} {M : GMod (AbsGal K)}

namespace GM

variable (p : ℕ)

def mu : GMod.Hom (roots K p) (gm K) where
  f := AddMonoidHom.mk' (fun x ↦ mk (Mu.val x) (Mu.val_ne_zero x)) fun x y ↦
    ext (by rw [val_add,val_mk,val_mk,val_mk,Mu.val_add])
  cont := continuous_of_discreteTopology
  comm g x := ext (by
    change val (mk ..) = val ((gm K).ρ g (mk ..))
    rw [val_act,val_mk,val_mk,Mu.val_act])

@[simp] theorem val_mu (x : roots K p) : val ((mu p).f x) = Mu.val x := val_mk _ _

theorem mu_inj : Function.Injective (mu (K := K) p).f :=
  fun _ _ e ↦ Mu.ext (by rw [← val_mu,← val_mu,e])

theorem push_inj (r : ClosureHom K L) : Function.Injective (push r).f :=
  fun _ _ e ↦ ext (r.bar.injective (by rw [← val_push,← val_push,e]))

theorem pow_surj [NeZero n] : Function.Surjective ((gm K).times n).f := by
  intro x
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (val x) (NeZero.pos n)
  have hy0 : y ≠ 0 := fun h ↦ ne_zero x (by rw [← hy,h,zero_pow (NeZero.ne _)])
  exact ⟨mk y hy0,ext (by rw [GMod.times_apply,val_nsmul,val_mk,hy])⟩

private theorem cycle (x : Additive Kˣ) :
    (gm K).cx.d 0 ((gm K).mk0 (base x)) = 0 :=
  ((gm K).d_mk0 _).mpr (base_inv x)

private def baseH : Additive Kˣ →+ (gm K).H 0 :=
  AddMonoidHom.mk' (fun x ↦ (gm K).cx.cls ((gm K).mk0 (base x))) fun x y ↦ by
    rw [← (gm K).cx.cls_add (cycle x) (cycle y)]
    exact congrArg _ ((gm K).eval0_inj (by
      rw [map_add,map_add,GMod.eval0_mk0,GMod.eval0_mk0,GMod.eval0_mk0]))

private theorem baseH_bij [CharZero K] :
    Function.Bijective (baseH (K := K)) := by
  have b (x : Additive Kˣ) : (gm K).h0To (baseH x) = base x :=
    ((gm K).h0To_cls (cycle x)).trans ((gm K).eval0_mk0 _)
  refine ⟨fun _ _ e ↦ base_inj (by rw [← b,← b,e]), fun y ↦ ?_⟩
  obtain ⟨y,hy,rfl⟩ := (gm K).cx.exists_cls y
  obtain ⟨x,hx⟩ := of_inv (((gm K).d0_zero _).mp hy)
  exact ⟨x,congrArg (gm K).cx.cls ((gm K).eval0_inj (((gm K).eval0_mk0 _).trans hx))⟩

end GM

structure KSeq (n : ℕ) (M : GMod (AbsGal K)) where
  i : GMod.Hom M (gm K)
  inj : Function.Injective i.f
  exact : Function.Exact i.f ((gm K).times n).f

namespace KSeq

variable (c : KSeq n M)

include c in
theorem kills : Kills n M :=
  fun x ↦ c.inj ((map_nsmul ..).trans
    ((c.exact.apply_apply_eq_zero x).trans (map_zero _).symm))

@[expose] def ofTor (p : ℕ) {r : ℕ} (h : n ∣ p^r) : KSeq n ((roots K p).tor n) where
  i := (GM.mu p).comp ((roots K p).torIncl n)
  inj _ _ e := Subtype.ext (GM.mu_inj p e)
  exact y := by
    rw [GMod.times_apply]
    constructor
    · intro hy
      have : GM.val y ^ p^r = 1 := by
        obtain ⟨a,ha⟩ := h
        rw [ha,pow_mul,← GM.val_nsmul,hy,GM.val_zero,one_pow]
      obtain ⟨x,hx⟩ := Mu.exists_val' _ (GM.ne_zero y) ⟨_,this⟩
      have he : (GM.mu p).f x = y := GM.ext ((GM.val_mu ..).trans hx)
      exact ⟨⟨x,show n • x = 0 from GM.mu_inj p (by rw [map_nsmul,he,hy,map_zero])⟩,he⟩
    · rintro ⟨⟨x,hx⟩,rfl⟩
      change n • (GM.mu p).f x = _
      rw [← map_nsmul,show n • x = 0 from hx,map_zero]

abbrev tor (p : ℕ) : KSeq p ((roots K p).tor p) :=
  ofTor p (show p ∣ p^1 by rw [pow_one])

variable [NeZero n]

private theorem ex : Cx.Exact c.i.map ((gm K).times n).map :=
  GMod.exact_map_discrete _ _ c.inj c.exact GM.pow_surj

theorem br_inj [CharZero K] : Function.Injective (c.i.H 2) :=
  (injective_iff_map_eq_zero _).mpr fun _ h ↦
    let ⟨x,hx⟩ := (c.ex.exact_left 1 _).mp h
    hx.symm.trans (by rw [GM.hilbert x,map_zero])

theorem br_range (x : Br K) : n • x = 0 ↔ ∃ y, c.i.H 2 y = x := by
  rw [← GMod.times_H]
  exact c.ex.exact_mid 2 x

def κ : Additive Kˣ →+ M.H 1 :=
  (c.ex.δ 0).comp GM.baseH

theorem κ_surj [CharZero K] : Function.Surjective c.κ :=
  Function.Surjective.comp (g := c.ex.δ 0) (f := GM.baseH)
    (fun y ↦ (c.ex.exact_left 0 y).mp (GM.hilbert _)) GM.baseH_bij.surjective

theorem κ_zero [CharZero K] (a : Additive Kˣ) :
    c.κ a = 0 ↔ ∃ b, n • b = a := by
  rw [κ,AddMonoidHom.comp_apply,c.ex.exact_right]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨b,rfl⟩ := GM.baseH_bij.surjective x
    exact ⟨b,GM.baseH_bij.injective (by rw [map_nsmul,← GMod.times_H]; exact hx)⟩
  · rintro ⟨b,rfl⟩
    exact ⟨GM.baseH b,((gm K).times_H ..).trans (map_nsmul ..).symm⟩

theorem κ_eq {a b} (hb : n • b = GM.base a) (x : M.C 1)
    (h : ∀ g, c.i.f (M.eval1 x g) = (gm K).ρ g b - b) :
    M.cx.cls x = c.κ a :=
  (c.ex.δ_cls (GM.cycle a) ((gm K).mk0 b) x ((gm K).eval0_inj
    (by rw [GMod.eval0_map,GMod.eval0_mk0,GMod.eval0_mk0,GMod.times_apply,hb]))
    ((gm K).eval1_inj (funext fun g ↦ by
      rw [GMod.eval1_d,GMod.eval0_mk0,GMod.eval1_map,h]))).symm

theorem exists_rep_of {a b} (hb : n • b = GM.base a) :
    ∃ x, M.cx.d 1 x = 0 ∧ M.cx.cls x = c.κ a ∧
      ∀ g, c.i.f (M.eval1 x g) = (gm K).ρ g b - b := by
  let A := gm K
  have : ((A.times n).map.f 0 (A.mk0 b)) = A.mk0 (GM.base a) :=
    A.eval0_inj (by rw [GMod.eval0_map,GMod.eval0_mk0,GMod.eval0_mk0,GMod.times_apply,hb])
  obtain ⟨x,hx⟩ := (c.ex.exact 1 (A.cx.d 0 (A.mk0 b))).mp (by
    rw [← Cx.Hom.comm,this]; exact GM.cycle a)
  have h (g) : c.i.f (M.eval1 x g) = A.ρ g b - b := by
    rw [← GMod.eval1_map,hx,GMod.eval1_d,GMod.eval0_mk0]
  exact ⟨x,c.ex.cycle_left hx.symm,c.κ_eq hb x h,h⟩

theorem exists_rep (a) :
    ∃ b x, n • b = GM.base a ∧ M.cx.d 1 x = 0 ∧ M.cx.cls x = c.κ a ∧
      ∀ g, c.i.f (M.eval1 x g) = (gm K).ρ g b - b := by
  obtain ⟨b,hb⟩ := GM.pow_surj (n := n) (GM.base a)
  obtain ⟨x,hx⟩ := c.exists_rep_of hb
  exact ⟨b,x,hb,hx⟩

variable [CharZero K] (r : ClosureHom K L)

theorem ex_res :
    Function.Exact ((GM.push r).comp (c.i.res r.galMap)).f ((gm L).times n).f := by
  intro y
  rw [GMod.times_apply]
  constructor
  · intro hy
    have : GM.val y ^ n = 1 := by rw [← GM.val_nsmul,hy,GM.val_zero]
    obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure K) n
    obtain ⟨i,_,hi⟩ := (hζ.map_of_injective r.bar.injective).eq_pow_of_pow_eq_one this
    let x := GM.mk (ζ^i) ((map_ne_zero r.bar).mp (by rw [map_pow,hi]; exact GM.ne_zero y))
    have he : (GM.push r).f x = y :=
      GM.ext (by rw [GM.val_push,GM.val_mk,map_pow,hi])
    obtain ⟨z,hz⟩ := (c.exact x).mp (GM.push_inj r
      (by rw [GMod.times_apply,map_nsmul,he,hy,map_zero]))
    exact ⟨z,by rw [GMod.Hom.comp_f,GMod.Hom.res_f,hz,he]⟩
  · rintro ⟨x,rfl⟩
    rw [← map_nsmul,c.kills,map_zero]

@[expose] def res : KSeq n (M.res r.galMap) where
  i := (GM.push r).comp (c.i.res r.galMap)
  inj _ _ h := c.inj (GM.push_inj r h)
  exact := c.ex_res r

theorem res_br (x) :
    (c.res r).i.H 2 (M.resH r.galMap 2 x) = Br.map r (c.i.H 2 x) := by
  rw [Br.map,AddMonoidHom.comp_apply,GMod.resH_map,← GMod.Hom.comp_H]
  rfl

theorem res_κ (a) :
    M.resH r.galMap 1 (c.κ a) =
      (c.res r).κ ((Units.map r.base.toMonoidHom).toAdditive a) := by
  obtain ⟨b,x,hb,hx,he,h⟩ := c.exists_rep a
  rw [← he,GMod.resH,Cx.Hom.h_cls _ hx]
  refine (c.res r).κ_eq (b := (GM.push r).f b) ?_ _ (fun g ↦ ?_)
  · rw [← map_nsmul,hb]
    exact GM.ext (by rw [GM.val_push,GM.val_base,r.commutes,GM.val_base]; rfl)
  · rw [GMod.eval1_restrict]
    change (GM.push r).f (c.i.f _) = _
    rw [h,map_sub,← GMod.res_act,(GM.push r).comm]

end KSeq

end OAI.GroupTheory.Langlands.GC
