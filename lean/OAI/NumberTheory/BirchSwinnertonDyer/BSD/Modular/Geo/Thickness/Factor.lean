module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Wind

/-!
# Annulus point factors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common AnnPos IsLocalRing

variable {q : Nat.Primes}

namespace Thickness

variable (t : Thickness q)

structure Dot where
  x : maximalIdeal (ballCp q)
  y : maximalIdeal (ballCp q)
  prod : x.val * y.val = t.val

variable {t}

namespace Dot

variable (P : t.Dot)

def a : Cp q := P.x.val.val

lemma x_ne : P.x.val ≠ 0 := left_ne_zero_of_mul (P.prod.trans_ne t.val_ne)

lemma a_ne : P.a ≠ 0 := fun e => P.x_ne (Subtype.ext e)

lemma ext (Q : t.Dot) (h : P.a = Q.a) : P = Q := by
  have hx : P.x = Q.x := Subtype.ext (Subtype.ext h)
  have hy : P.y = Q.y := Subtype.ext (mul_left_cancel₀ P.x_ne (by rw [P.prod,hx,Q.prod]))
  cases P; cases Q; congr

def base := P.x + P.y

def ev : AnnPos t →ₐ[ballCp q] ballCp q :=
  eval t P.x P.y (P.prod.trans (Algebra.algebraMap_self_apply ..).symm)

lemma disk (x : DiskPos q) :
    P.ev (algebraMap _ _ x) = DiskPos.eval P.base x := eval_disk ..

lemma coord : P.ev (X t) = P.x.val := eval_X ..

def swap : t.Dot := ⟨P.y,P.x,(mul_comm ..).trans P.prod⟩

lemma flip_eval (g) : P.ev (flip t g) = P.swap.ev g := by
  have e : P.ev (Y t) = P.swap.x.val := eval_Y ..
  have eq : P.base = P.swap.base := add_comm ..
  obtain ⟨a,b,rfl⟩ := exists_pair g
  simp only [pair,map_mul,map_add,flip_disk,flip_X,disk,e,coord,eq]

lemma eval_quad (g) :
    DiskPos.eval P.base (quad t g) = P.ev g * P.swap.ev g := by
  rw [← P.disk,disk_quad,map_mul,flip_eval]

lemma over (t : Thickness q) (z : maximalIdeal (ballCp q)) :
    ∃ P : t.Dot, P.base = z := by
  obtain ⟨x,y,s,p,hy⟩ := two_roots z.val.val t.c t.small
  have hx : ‖x‖ < 1 := by
    rw [show x = z.val.val-y by rw [← s,add_sub_cancel_right]]
    exact NA.sub_lt (normArg z) hy
  exact ⟨⟨smallArg _ hx,smallArg _ hy,Subtype.ext p⟩,Subtype.ext (Subtype.ext s)⟩

def const : AnnPos t := algebraMap _ _ P.x.val

def lin : AnnPos t := X t - P.const

lemma lin_eval : P.ev P.lin = 0 := by simp [lin,const,coord]

def root := t.j P.lin

lemma j_const : t.j P.const = algebraMap _ _ P.a := (Shape.ann t).j_const _

lemma linear_dvd :
    P.lin ∣ P.const * algebraMap (DiskPos q) _ (DiskPos.linear P.base.val) := by
  refine ⟨P.const - Y t,?_⟩
  rw [DiskPos.linear,map_sub,← AnnPos.const,lin,base,← X_add_Y]
  rw [Submodule.coe_add,map_add,const]
  have h := X_mul_Y t
  rw [← P.prod,map_mul] at h
  linear_combination h

lemma divide {g} (e : P.ev g = 0) : P.lin ∣ P.const * g := by
  obtain ⟨a,b,ab⟩ := exists_pair g
  let d := a + b * algebraMap _ _ P.x.val
  have eq : g = algebraMap _ _ d + algebraMap _ _ b * P.lin := by
    rw [ab,pair,lin,mul_sub,map_add,map_mul,← AnnPos.const,const]
    ring
  rw [eq,map_add,map_mul,lin_eval,mul_zero,add_zero,P.disk] at e
  have dv := DiskPos.linear_division P.base d
  rw [e,map_zero,sub_zero] at dv
  rw [eq,mul_add,← mul_assoc]
  exact dvd_add (P.linear_dvd.trans (mul_dvd_mul_left _ (map_dvd _ dv))) (dvd_mul_left ..)

end Dot

variable (t)

/-- Quadratic norm into the disk. -/
def det : AnnPos t →*₀ Disk q :=
  (algebraMap _ _).toMonoidWithZeroHom.comp (quad t)

lemma det_ne {g} (h : g ≠ 0) : t.det g ≠ 0 :=
  (map_ne_zero_iff _ DiskPos.injective).mpr (quad_ne t h)

lemma zero_exists {g} (h : ¬IsUnit (t.det g)) :
    ∃ P : t.Dot, P.ev g = 0 := by
  obtain ⟨c,hc,e⟩ := Disk.zero_exists h
  rw [det] at e
  obtain ⟨P,hP⟩ := Dot.over t (smallArg _ hc)
  have ed : DiskPos.eval P.base (quad t g) = 0 := by
    rw [hP]
    exact Subtype.ext ((Disk.eval_pos ..).symm.trans e)
  rw [P.eval_quad,mul_eq_zero] at ed
  exact ed.elim (fun a => ⟨P,a⟩) (fun a => ⟨_,a⟩)

variable {t}

namespace Dot

variable (P : t.Dot)

lemma det_const : IsUnit (t.det P.const) := by
  change IsUnit (algebraMap _ (Disk q) (quad t P.const))
  rw [const,AnnPos.const,quad_disk,map_pow,DiskPos.toDisk_algebraMap]
  exact (P.a_ne.isUnit.map _).pow _

lemma det_lin : ¬IsUnit (t.det P.lin) := by
  let j := Disk.eval (q := q) P.base.val.val (normArg P.base)
  have e : j (t.det P.lin) = 0 := by
    change Disk.eval _ _ (algebraMap _ _ (quad t _)) = _
    rw [Disk.eval_pos]
    have h : smallArg P.base.val.val (normArg P.base) = P.base := rfl
    rw [h,P.eval_quad,lin_eval,zero_mul]; rfl
  exact fun u => (u.map j).ne_zero e

lemma decrease {g} (ng : g ≠ 0) (e : P.ev g = 0) :
    ∃ h, h ≠ 0 ∧ DvdNotUnit (t.det h) (t.det g) ∧
      t.j g = algebraMap _ _ P.a⁻¹ * (P.root * t.j h) := by
  obtain ⟨h,eq⟩ := P.divide e
  have ed : t.det P.const * t.det g = t.det P.lin * t.det h := by
    rw [← map_mul,← map_mul,eq]
  have nh := right_ne_zero_of_mul
    (ed.symm.trans_ne (mul_ne_zero P.det_const.ne_zero (t.det_ne ng)))
  refine ⟨h,fun z => nh (by rw [z,map_zero]),
    ⟨nh,P.det_const.unit⁻¹.val * t.det P.lin,
      fun u => P.det_lin (isUnit_of_mul_isUnit_right u),?_⟩,?_⟩
  · rw [mul_comm (t.det h),mul_assoc,← ed,← mul_assoc,P.det_const.val_inv_mul,one_mul]
  · rw [root,← map_mul,← eq,map_mul,P.j_const,map_inv₀,
      inv_mul_cancel_left₀ ((map_ne_zero _).mpr P.a_ne)]

open PowerSeries

lemma germ : ∃ f : t.W →ₐ[Cp q] LaurentSeries (Cp q),
    f t.u = toLaurent _ (C P.a + PowerSeries.X) := by
  let x := C P.a + PowerSeries.X
  have xc : constantCoeff x = P.a := by simp [x]
  have xu : IsUnit x := isUnit_iff_constantCoeff.mpr (xc.symm ▸ P.a_ne.isUnit)
  obtain ⟨y,xy⟩ : x ∣ C t.c := xu.dvd
  let b := P.y.val.val
  have ab : P.a * b = t.c := congrArg Subtype.val P.prod
  have yc : constantCoeff y = b := mul_left_cancel₀ P.a_ne (by
    rw [ab,← xc,← map_mul,← xy,constantCoeff_C])
  let z := x+y
  have zc : constantCoeff z = P.a+b := by rw [map_add,xc,yc]
  obtain ⟨g,gx⟩ := Disk.to_ps z (by rw [zc]; exact normArg P.base)
  have xn (d : Cp q) : x ≠ C d := by
    intro e
    simpa [x] using congrArg (coeff 1) e
  have gi : Function.Injective g := by
    refine Disk.injective g.toRingHom (fun d _ e => ?_)
    have s : z = C d := gx.symm.trans (e.trans ((g.commutes d).trans (LS.ps_base d)))
    have d0 : d = P.a+b := by rw [← zc,s,constantCoeff_C]
    rw [d0,map_add] at s
    rw [← ab,map_mul] at xy
    apply mul_ne_zero (sub_ne_zero.mpr (xn P.a)) (sub_ne_zero.mpr (xn b))
    unfold z at s
    linear_combination x*s + xy
  let k := g.toRingHom.comp (algebraMap (DiskPos q) _)
  have kc (d : ballCp q) : k (algebraMap _ _ d) = C d.val := by
    change g _ = _
    rw [DiskPos.toDisk_algebraMap,g.commutes,LS.ps_base]
  have sq : x*x = k DiskPos.X * x - k t.scalar := by
    have e : k DiskPos.X = x+y := by
      change g _ = _
      rw [DiskPos.toDisk_X,gx]
    rw [e,scalar,kc,t.val_val,xy]; ring
  let l := AnnPos.lift k x sq
  have li : Function.Injective l := AnnPos.injective_of_disk t l (by
    rw [show l.comp _ = k from RingHom.ext (fun _ => AnnPos.lift_disk ..)]
    exact gi.comp DiskPos.injective)
  obtain ⟨f,ef⟩ := (Shape.ann t).extend ((toLaurent _).toRingHom.comp l)
    ((toLaurent_injective _).comp li)
    (fun d => by
      change toLaurent _ (AnnPos.lift _ _ _ (algebraMap _ (AnnPos t) d)) = _
      rw [AnnPos.const,lift_disk,kc,LS.map_C])
  exact ⟨f,(ef _).trans (congrArg (toLaurent _) (AnnPos.lift_X ..))⟩

def test := P.germ.choose

lemma test_root (Q : t.Dot) :
    P.test Q.root = toLaurent _ (C (P.a - Q.a) + PowerSeries.X) := by
  have e : Q.root = t.u - algebraMap _ _ Q.a := by rw [root,lin,map_sub,j_const,u]
  rw [e,map_sub,P.test.commutes, map_sub,sub_add_eq_add_sub,map_sub,LS.map_C]
  exact congrArg (· - _) P.germ.choose_spec

lemma self_order : (P.test P.root).order = 1 := by
  rw [test_root,sub_self,map_zero,zero_add,ps_order_X]

lemma other_order (Q : t.Dot) (h : P ≠ Q) : (P.test Q.root).order = 0 := by
  rw [test_root]; apply ps_order_zero
  rw [isUnit_iff_constantCoeff,map_add,constantCoeff_C,constantCoeff_X,add_zero]
  exact (sub_ne_zero.mpr (mt (P.ext Q) h)).isUnit

lemma root_ne : P.root ≠ 0 := by intro e; simpa [e] using P.self_order

end Dot

variable (t)

def factors : PointFactors (Cp q) t.W t.Dot where
  map := Dot.test
  factor := Dot.root
  ne := Dot.root_ne
  self := Dot.self_order
  other := Dot.other_order _ _

lemma factor (x) (nx : x ≠ 0) :
    ∃ r, t.factors.Prod r ∧ ∃ s, t.Pure s ∧ x = r * s := by
  have aux (g : AnnPos t) (ng : g ≠ 0) :
      ∃ r, t.factors.Prod r ∧ ∃ s, t.Pure s ∧ t.j g = r * s := by
    induction g using (Disk.wf_dvd.onFun (f := t.det)).induction with
    | h g ih =>
      by_cases u : IsUnit (t.det g)
      · exact ⟨1,.one,_,pure_unit u,(one_mul _).symm⟩
      obtain ⟨P,e⟩ := t.zero_exists u
      obtain ⟨h,nh,d,q⟩ := P.decrease ng e
      obtain ⟨r,pr,s,ps,hs⟩ := ih h d nh
      rw [hs,← mul_assoc P.root,mul_left_comm] at q
      exact ⟨_,.mul (.basic P) pr,_,(Pure.cp _).mul ps,q⟩
  obtain ⟨a,b,hb,rfl⟩ := (Shape.ann t).div_surj x
  obtain ⟨r,pr,s,ps,e⟩ := aux a (by rintro rfl; simp at nx)
  obtain ⟨w,pw,y,py,d⟩ := aux b hb
  change ∃ _, _ ∧ ∃ _, _ ∧ t.j a / t.j b = _
  rw [e,d,mul_div_mul_comm,div_eq_mul_inv s y]
  exact ⟨_,pr.div pw,_,ps.mul py.inv,rfl⟩

end Thickness
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
