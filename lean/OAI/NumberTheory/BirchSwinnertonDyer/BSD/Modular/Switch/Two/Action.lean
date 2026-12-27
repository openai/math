module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Two.Small
public import Mathlib.Tactic.Module

/-!
# Adequacy by fixed points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Matrix

namespace BSD.Modular.Switch

namespace Two

variable {K Γ A : Type*} [Field K] [Group Γ] [CommMonoid A]

/-- A pair witnessing adequacy, lifted within a prescribed lane (kernel of a character).
The extra condition says they either give a normal projective four-group,
or the representation contains a scalar square root of −1. -/
structure Adequate (r : Γ →* M K) (w : Γ →* A) (i j : Γ) : Prop where
  ne : (2 : K) ≠ 0
  pair : Twins (r i) (r j)
  wi : w i = 1
  wj : w j = 1
  extra : NormalPair (r i) (r j) ∨ ∃ (g : Γ) (a : K), a^2 = -1 ∧ r g = a • (1 : M K)

variable {r : Γ →* M K} {w : Γ →* A} {i j : Γ}

structure Blank (r : Γ →* M K) (w : Γ →* A) (z : Γ → M K) : Prop where
  trace : ∀ g, (z g).trace = 0
  cocycle : ∀ g h, z (g*h) = z g + (r g).det • (r g * z h * r (g⁻¹))
  invisible : ∀ g, w g = 1 → (r g).det = 1 → (r g).trace ^ 2 ≠ 4 →
    (r g * z g).trace = 0

lemma Half.reg {x : M K} (h : Half x) (ne : (2 : K) ≠ 0) : x.trace ^ 2 ≠ 4 := by
  rw [h.tr,zero_pow (by decide : 2 ≠ 0),show (4:K) = 2^2 by ring]
  exact (pow_ne_zero _ ne).symm

def Ad (r : Γ →* M K) (g : Γ) : M K →ₗ[K] M K where
  toFun x := (r g).det • (r g*x*r (g⁻¹))
  map_add' := by intros; simp [mul_add,add_mul]
  map_smul' := by intros; rw [mul_smul_comm,smul_mul_assoc,smul_comm]; rfl

def act (r : Γ →* M K) (z : Γ → M K) (g : Γ) (x : M K) : M K := Ad r g x - z g

lemma ad_apply (g : Γ) (x : M K) : Ad r g x = (r g).det • (r g*x*r (g⁻¹)) := rfl

lemma scalar_det {g : Γ} {a : K} (h : r g = a • (1 : M K)) : (r g).det = a^2 := by
  rw [h,det_smul,det_one,mul_one,Fintype.card_fin]

lemma ad_scalar {g : Γ} {a : K} (h : r g = a • (1 : M K)) (x : M K) :
    Ad r g x = a^2 • x := by
  have e : r g*x = x*r g := by rw [h,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  rw [ad_apply,scalar_det h,e,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

lemma ad_mul (g h : Γ) (x : M K) : Ad r (g*h) x = Ad r g (Ad r h x) := by
  simp only [ad_apply,map_mul,mul_inv_rev,det_mul,mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul]

namespace Blank

variable {z : Γ → M K}
variable (hz : Blank r w z)

include hz

lemma law (g h : Γ) (x : M K) : act r z (g*h) x = act r z g (act r z h x) := by
  rw [act, hz.cocycle, ad_mul, ← ad_apply, act,act,map_sub]
  abel

lemma tr (g : Γ) (x : M K) : (act r z g x).trace = (r g).det * x.trace := by
  rw [act,ad_apply,trace_sub,hz.trace,sub_zero,trace_smul,smul_eq_mul,
    trace_mul_comm,← mul_assoc, ← map_mul,inv_mul_cancel,map_one,one_mul]

lemma kernel (p : Adequate r w i j) {k : Γ} {a : K} (ha : a^2 = 1)
    (wk : w k = 1) (rk : r k = a • (1 : M K)) (x : M K) :
    act r z k x = x := by
  have t (g : Γ) (wg : w g = 1) (dg : (r g).det = 1) (hg : (r g).trace ^ 2 ≠ 4) :
      (r g * z k).trace = 0 := by
    have e : r (k*g) = a • r g := by rw [map_mul,rk,smul_mul_assoc,one_mul]
    have h := hz.invisible (k*g) (by rw [map_mul,wk,wg,one_mul])
      (by rw [map_mul,det_mul,scalar_det rk,dg,mul_one,ha])
      (by rwa [e,trace_smul,smul_eq_mul,mul_pow,ha,one_mul])
    rw [e,hz.cocycle,← ad_apply, ad_scalar rk,ha,one_smul,smul_mul_assoc,mul_add,
      trace_smul,smul_eq_mul,trace_add,hz.invisible g wg dg hg,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by rintro rfl; simp at ha)
  have := p.pair.detect (hz.trace k) (t i p.wi p.pair.left.det (p.pair.left.reg p.ne))
    (t j p.wj p.pair.right.det (p.pair.right.reg p.ne))
  have h := t (i*j) (by rw [map_mul,p.wi,p.wj,mul_one])
    (by rw [map_mul,det_mul,p.pair.left.det,p.pair.right.det,mul_one])
    (by rw [map_mul]; exact p.pair.regular)
  rw [map_mul] at h
  rw [act, ad_scalar rk,ha,one_smul,this h,sub_zero]

lemma same (p : Adequate r w i j) {g h : Γ} (e : w g = w h)
    (s : r g = r h ∨ r g = -(r h)) (x : M K) :
    act r z g x = act r z h x := by
  obtain ⟨a,ha,t⟩ : ∃ a : K, a^2 = 1 ∧ r g = a • r h :=
    s.elim (fun t => ⟨1,by simp,by simp [t]⟩) (fun t => ⟨-1,by simp,by simp [t]⟩)
  have k : w (g*h⁻¹) = 1 := by rw [map_mul,e,← map_mul,mul_inv_cancel,map_one]
  have d : r (g*h⁻¹) = a • (1 : M K) := by
    rw [map_mul,t,smul_mul_assoc,← map_mul,mul_inv_cancel,map_one]
  rw [← hz.kernel p ha k d (act r z h x), ← hz.law, inv_mul_cancel_right]

omit hz in
def mid (x y : M K) := (2 : K)⁻¹ • (x+y)

omit hz in
lemma act_mid (ne : (2 : K) ≠ 0) (g : Γ) (x y : M K) :
    act r z g (mid x y) = mid (act r z g x) (act r z g y) := by
  simp only [act,mid,map_add,map_smul]
  rw [sub_add_sub_comm, smul_sub, ← two_smul K (z g), inv_smul_smul₀ ne]

omit hz in
lemma ad_sub {g : Γ} {x y : M K} (hx : act r z g x = x) (hy : act r z g y = y) :
    Ad r g (x-y) = x-y := by
  rw [map_sub]
  exact (sub_sub_sub_cancel_right _ _ (z g)).symm.trans (congrArg₂ (· - ·) hx hy)

lemma scalar_fixed (p : Adequate r w i j) {g : Γ} {a : K} (ha : a^2 = -1)
    (hg : r g = a • (1 : M K)) :
    ∃ x : M K, x.trace = 0 ∧ ∀ h, act r z h x = x := by
  let x := mid 0 (act r z g 0)
  have s (y) : act r z g y = -y - z g := by
    rw [act,ad_scalar hg,ha,neg_one_smul]
  have hx : act r z g x = x := by
    rw [act_mid p.ne g]
    have : act r z g (act r z g 0) = 0 := by rw [s,s]; abel
    simp [x,mid,this]
  refine ⟨x,by simp [x,mid,hz.tr],fun h => ?_⟩
  have hy : act r z g (act r z h x) = act r z h x := by
    have cw : w (g*h) = w (h*g) := by rw [map_mul,map_mul,mul_comm]
    have cr : r (g*h) = r (h*g) := by
      rw [map_mul,map_mul,hg,smul_mul_assoc, mul_smul_comm,one_mul,mul_one]
    rw [← hz.law, hz.same p cw (.inl cr), hz.law,hx]
  have := ad_sub hy hx
  rw [ad_scalar hg,ha,neg_one_smul,neg_eq_iff_add_eq_zero,
    ← two_smul K (act r z h x - x)] at this
  rw [← sub_eq_zero, ← inv_smul_smul₀ p.ne (act r z h x - x), this,smul_zero]

lemma fixed_two (p : Adequate r w i j) (hn : NormalPair (r i) (r j)) :
    ∃ x : M K, x.trace = 0 ∧ act r z i x = x ∧ act r z j x = x := by
  have m {g} (wg : w g = 1) (rg : Half (r g)) (x : M K) :
      act r z g (mid x (act r z g x)) = mid x (act r z g x) := by
    have e : r (g*g) = (-1:K) • (1 : M K) := by rw [map_mul,rg.sq,neg_one_smul]
    rw [act_mid p.ne, ← hz.law,hz.kernel p (by simp)
      (by rw [map_mul,wg,one_mul]) e]
    simp only [mid,add_comm]
  let x := mid 0 (act r z i 0)
  have hx : act r z i x = x := m p.wi p.pair.left 0
  refine ⟨mid x (act r z j x),by simp [x,mid,hz.tr],?_,m p.wj p.pair.right x⟩
  have e : w (i*j) = w (j*i) := by rw [map_mul,map_mul,mul_comm]
  rw [act_mid p.ne,hx,← hz.law,
    hz.same p e (.inr (by rw [map_mul,map_mul]; exact hn.1)), hz.law,hx]

omit hz in
lemma commute {g} (h : Half (r g)) {x y : M K}
    (hx : act r z g x = x) (hy : act r z g y = y) :
    r g * (x-y) = (x-y) * r g := by
  have := congrArg (· * r g) (ad_sub hx hy)
  rwa [ad_apply,h.det,one_smul,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] at this

lemma normal_fixed (p : Adequate r w i j) (hn : NormalPair (r i) (r j)) :
    ∃ x : M K, x.trace = 0 ∧ ∀ h, act r z h x = x := by
  obtain ⟨x,t,u,v⟩ := hz.fixed_two p hn
  refine ⟨x,t,fun g => ?_⟩
  have hx {s} (ws : w s = 1) (h : Half (r s)) : act r z s x = x := by
    have by_k {k} (wk : w k = 1) (hk : act r z k x = x)
        (e : r s = r k ∨ r s = -(r k)) : act r z s x = x :=
      (hz.same p (ws.trans wk.symm) e x).trans hk
    rcases hn.2 _ h with e|e|e|e|e
    · exact by_k p.wi u (.inl e)
    · exact by_k p.wi u (.inr e)
    · exact by_k p.wj v (.inl e)
    · exact by_k p.wj v (.inr e)
    · rw [← map_mul] at e
      exact by_k (by rw [map_mul,p.wi,p.wj,mul_one]) (by rw [hz.law,v,u]) e
  have hy {s} (ws : w s = 1) (h : Half (r s)) :
      act r z s (act r z g x) = act r z g x := by
    rw [← hz.law, ← mul_inv_cancel_left g (s*g), hz.law]
    congr 1
    apply hx
    · rw [map_mul,map_mul,ws,one_mul,← map_mul,inv_mul_cancel,map_one]
    · rw [map_mul,map_mul]
      constructor
      · rw [trace_mul_comm,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one,h.tr]
      · rw [det_mul,det_mul,h.det,one_mul,← det_mul,← map_mul,inv_mul_cancel,map_one,det_one]
  rw [← sub_eq_zero]
  exact p.pair.fixed p.ne (by simp [hz.tr,t])
    (commute p.pair.left (hy p.wi p.pair.left) u)
    (commute p.pair.right (hy p.wj p.pair.right) v)

lemma coboundary (p : Adequate r w i j) :
    ∃ x : M K, x.trace = 0 ∧ ∀ g, z g = (r g).det • (r g*x*r (g⁻¹)) - x := by
  obtain ⟨x,t,hx⟩ : ∃ x : M K, x.trace = 0 ∧ ∀ h, act r z h x = x := by
    rcases p.extra with e|⟨_,_,ha,hg⟩
    · exact hz.normal_fixed p e
    · exact hz.scalar_fixed p ha hg
  exact ⟨x,t,fun g => (sub_eq_iff_eq_add'.mpr ((sub_eq_iff_eq_add.mp (hx g)))).symm⟩

end Blank

end Two

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
