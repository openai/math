module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Open
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Data

/-!
# Implementing the ring system
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Common.Hodge

variable {p : Nat.Primes}

/-- Supplement the public data with its limit structure. -/
public structure Presents (S : EdgeProfile.RingData p) where
  lim (h) : (basis h).Limit (S.R h)
  incl_x (h a) : (lim h).incl ((amb p).x a) = S.x h a
  incl_y (h a) : (lim h).incl ((amb p).y a) = S.y h a
  res_incl (h k e a) : S.res h k e ((lim h).incl a) = (lim k).incl a
  cont (h k e) : (lim h).Cont (lim k) (S.res h k e)

namespace Make
variable {h k l : EdgeProfile p}

private abbrev R (h : EdgeProfile p) := (basis h).Completion
private abbrev L (h : EdgeProfile p) := (basis h).canonical

private def x (h : EdgeProfile p) := (L h).incl.comp (amb p).x
private def y (h : EdgeProfile p) := (L h).incl.comp (amb p).y

local instance zp (h : EdgeProfile p) : Algebra ℤ_[p] (R h) :=
  ((x h).comp (algebraMap _ _)).toAlgebra

private lemma auto {T : Type*} [CommRing T] [Algebra ℤ_[p] T]
    (f : T →+* R h) (a : ℤ_[p]) :
    f (algebraMap _ _ a) = algebraMap _ _ a := by
  refine (L h).ext (fun i => ?_)
  obtain ⟨n,_,c⟩ := i.openIdeal.cuts
  have e (g : ℤ_[p] →+* i.Q) : g a = a.appr n := by
    have d := map_dvd g (Ideal.mem_span_singleton.mp (a.appr_spec n))
    rwa [map_pow,map_natCast,c.zeroP,zero_dvd_iff,map_sub,map_natCast,sub_eq_zero] at d
  exact (e (((L h).π i).comp (f.comp (algebraMap _ _)))).trans
    (e (((L h).π i).comp (algebraMap _ _))).symm

private def alg {T : Type*} [CommRing T] [Algebra ℤ_[p] T]
    (f : T →+* R h) : T →ₐ[ℤ_[p]] R h :=
  { f with commutes' := auto f }

private def res (e : k ≤ h) : R h →ₐ[ℤ_[p]] R k :=
  alg ((L h).map (L k) (res_cont e))

private lemma res_incl (e : k ≤ h) (a) :
    res e ((L h).incl a) = (L k).incl a :=
  (L h).map_incl (L k) (res_cont e) a

private lemma cont (e : k ≤ h) : (L h).Cont (L k) (res e) :=
  (L h).cont_map (L k) (res_cont e)

variable {g : WeilGroup p}

private lemma rotate_cont (e : h.align g = k) :
    Basis.Continuous (basis h) (basis k) (turn g) := by
  rw [← e]
  exact turn_cont h g

private def rot (e : h.align g = k) : R h →ₐ[ℤ_[p]] R k :=
  alg ((L h).map (L k) (rotate_cont e))

private lemma rot_incl (e : h.align g = k) (a) :
    rot e ((L h).incl a) = (L k).incl (turn g a) :=
  (L h).map_incl (L k) (rotate_cont e) a

private lemma rot_cont (e : h.align g = k) : (L h).Cont (L k) (rot e) :=
  (L h).cont_map (L k) (rotate_cont e)

private lemma rot_inv {g' : WeilGroup p} (hg : g' = g⁻¹) (e : h.align g = k) (e' : k.align g' = h) :
    (rot e').comp (rot e) = AlgHom.id _ _ := by
  subst g'
  have H : (turn g⁻¹).comp (turn g) = RingHom.id _ := by
    apply Bi.ext <;> intro <;> simp [turn_x,turn_y,show g.hat⁻¹.symm = g.hat from rfl]
  ext z
  exact (L h).unique (L h) ((rot_cont e').comp (rot_cont e)) (L h).cont_id (fun a => by
    rw [rot_incl,rot_incl,← RingHom.comp_apply (turn g⁻¹),H,RingHom.id_apply]) z

private lemma inv (h : EdgeProfile p) (g : WeilGroup p) : (h.align g).align g⁻¹ = h := by
  rw [← EdgeProfile.align_mul,mul_inv_cancel,h.align_one]

private def equiv (h : EdgeProfile p) (g : WeilGroup p) : R h ≃ₐ[ℤ_[p]] R (h.align g) :=
  AlgEquiv.ofAlgHom (rot rfl) (rot (inv h g))
    (rot_inv (inv_inv _).symm _ _) (rot_inv rfl _ _)

private def system (p) : EdgeProfile.RingData p where
  R := R
  x h := alg (x h)
  y h := alg (y h)
  res _ _ := res
  res_x _ _ e _ := res_incl e _
  res_y _ _ e _ := res_incl e _
  res_self h := (L h).unique (L h) (cont _) (L h).cont_id (res_incl _)
  res_res h k l e f :=
    (L h).unique (L l) ((cont f).comp (cont e)) (cont _) (fun a => by rw [res_incl,res_incl,res_incl])
  alignEquiv := equiv
  alignEquiv_x h g a := by
    change rot rfl ((L h).incl ((amb p).x a)) = (L (h.align g)).incl _
    rw [rot_incl,turn_x]
  alignEquiv_y h g a := by
    change rot rfl ((L h).incl ((amb p).y a)) = (L (h.align g)).incl _
    rw [rot_incl,turn_y]
  res_alignEquiv h k e g :=
    (L h).unique (L _) ((cont (EdgeProfile.align_mono e g)).comp (rot_cont rfl))
      ((rot_cont rfl).comp (cont e)) (fun a => by simp [res_incl,equiv,rot_incl])

private def presented (p) : Presents (system p) where
  lim := L
  incl_x _ _ := rfl
  incl_y _ _ := rfl
  res_incl _ _ := res_incl
  cont _ _ := cont

end Make

public opaque package (p : Nat.Primes) : Σ S : EdgeProfile.RingData p, Presents S :=
  ⟨Make.system p,Make.presented p⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
