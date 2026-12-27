module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Spin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Strand.Detach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.LoomSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties

/-! Putting it together for lifting a root in Pic. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom

open Ctx Sch Strand

variable {R k : Type} [CommRing R] [Field k] {X : Sch R}

def Claim (f : R →+* k) (m : ℕ) (L : X.Pics) (N : (X.bc f).Pics) : Prop :=
  ∃ (T : Type) (_ : CommRing T) (a : R →+* T) (b : T →+* k) (h : b.comp a = f),
    Etale (spMap a) ∧
    ∃ M : (X.bc a).Pics, m • M = X.bcCls a L ∧ X.specializePic b h M = N

variable {C : Ctx X} {f : R →+* k} {D : Ctx (X.bc f)}
variable {n : ℕ}

lemma claimed (i : D ⟶ C.bc f) {w t : C.Code} {z : D.Code} (e : z^(n+1) = sun i w)
    (h : Landed i n (packet z (sun i t)) (barrel n w t)) :
    Claim f (n+1) w.cl z.cl := by
  obtain ⟨T,_,a,b,rfl,et,y,hy,eq,c,x,hx,u⟩ := h
  let V := barrel n w t
  have paid : Paid n (tri (Code.bc a) V) y :=
    ⟨hy, by simpa [tri] using congrArg (Code.bc a) (barrel_eq n w t), sub_eq_zero.mp eq, c⟩

  obtain ⟨M,left,right⟩ := detach (X := X.bc a) (C := C.bc a) (f := b) (D := D) i paid hx u (barrel_tri t (sun i) e)
  change (n+1) • M = (Code.bc a (w*t^(n+1))).cl at left
  change (X.bc a).bcCls b M = (z * sun i t).cl at right
  exact ⟨T,_,a,b,rfl,et,M - X.bcCls a t.cl,
    by rw [smul_sub,left,Code.cl_bc,Code.cl_mul,pow_cl,map_add,map_nsmul,add_sub_cancel_right],
    by erw [specializePic_rfl,map_sub,right,Code.cl_mul,sun_cl,bcCls_bcCls,add_sub_cancel_right]⟩

variable [IsNoetherianRing R] [IsAlgClosed k]

lemma framed (u : X ⟶ PS R Bool) (hu : IsFinite u.scheme.left)
    (pos : n ≠ 0) (hm : IsUnit (↑(n+1:ℕ):k))
    (r : C.Recipe (Twist.hyper u)) (i : D ⟶ C.bc f)
    {w : C.Code} {z : D.Code} (e : z^(n+1) = sun i w) :
    Claim f (n+1) w.cl z.cl := by
  have : IsProper X.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  let := f.toAlgebra
  obtain ⟨t,h⟩ := spin (X := X) (D := D) (C := C) pos hm i
    (Twist.lamp u hu r) (Twist.lamp (u.bc f) (prop_bc (@IsFinite) u hu f) ((r.bc f).restrict i)) w z e
  exact claimed i e h

lemma root (hf : FiniteP X) (f : R →+* k) (m : ℕ) (hm : IsUnit (m : k))
    (L : X.Pics) (N : (X.bc f).Pics) (he : m • N = X.bcCls f L) :
    Claim f m L N := by
  obtain _|n := m
  · simp at hm
  by_cases pos : n = 0
  · subst n
    exact ⟨R,_,.id R,f,rfl,by rw [spMap_id]; infer_instance, X.bcCls (.id R) L, one_smul _ _,
      by erw [specializePic_rfl,bcCls_bcCls]; exact (he.symm.trans (one_smul _ _))⟩

  obtain ⟨u,hu⟩ := hf
  induction L using Pics.induction with | _ L =>
  induction N using Pics.induction with | _ N =>
  let H := (Twist.hyper u).frameCtx
  let C := H.prod L.frameCtx
  let D := (H.bc f).prod N.frameCtx
  let r : C.Recipe _ := (Recipe.taut _).restrict (Ctx.fst ..)
  let a : C.Recipe L := (Recipe.taut _).restrict (Ctx.snd ..)
  let b : D.Recipe N := (Recipe.taut _).restrict (Ctx.snd ..)
  obtain ⟨c,hc⟩ := (b.weight^(n+1)).exists_recipe
    (L := L.bc f) (by rw [pow_cl,Code.cl_weight,he]; rfl)
  let i : D ⟶ C.bc f := ⟨fun d => (d.1,c.app d),fun j d => Prod.ext rfl (c.naturality j d).symm⟩
  rw [← Code.cl_weight a, ← Code.cl_weight b]
  exact framed u hu pos hm r i hc.symm

end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
