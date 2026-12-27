module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Wind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Thickness.Factor

/-!
# Kummer unobstructedness on charts with a side test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common ProbeField LaurentSeries

variable {q : Nat.Primes} {m : ℕ}

lemma cop_pos (hm : ¬q.val ∣ m) : 0 < m :=
  Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero _))

lemma cop_ne (hm : ¬q.val ∣ m) : (m : kq q) ≠ 0 :=
  mt (CharP.cast_eq_zero_iff _ q.val _).mp hm

namespace Shape

variable (s : Shape q)

lemma root_unit (hm : ¬q.val ∣ m) {x : s.R} (ux : IsUnit x) :
    ∃ y, y ^ m = x := by
  obtain ⟨a,h⟩ := IsAlgClosed.exists_pow_nat_eq (s.center x) (cop_pos hm)
  have ne : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (cop_pos hm).ne'] at h
    exact s.center_ne.mpr ux h.symm
  obtain ⟨y,_,e⟩ := root_lift s.center s.center_surjective x ne (cop_ne hm) h
  exact ⟨y,e⟩

lemma root_scaled (hm : ¬q.val ∣ m) (c : Cp q) {x : s.R} (ux : IsUnit x) :
    ∃ y, y^m = algebraMap _ _ c * s.j x :=
  let ⟨a,ea⟩ := IsAlgClosed.exists_pow_nat_eq c (cop_pos hm)
  let ⟨w,ew⟩ := s.root_unit hm ux
  ⟨algebraMap _ _ a * s.j w,by rw [mul_pow,← map_pow,← map_pow,ea,ew]⟩

variable (φ : s.W →+* (Cp q)⸨X⸩)

lemma order_scaled (c : Cp q) {x : s.R} (ux : IsUnit x) :
    (φ (algebraMap _ _ c * s.j x)).order = 0 := by
  set d := (φ _).order
  let m := q.val * d.natAbs + 1
  have hm : ¬q.val ∣ m :=
    mt (Nat.dvd_add_right (dvd_mul_right ..)).mp q.property.not_dvd_one
  obtain ⟨y,e⟩ := s.root_scaled hm c ux
  have g : (m : ℤ) ∣ d := by
    unfold d
    rw [← e,map_pow,HahnSeries.order_pow,nsmul_eq_mul]
    exact dvd_mul_right ..
  have g' : m ∣ d.natAbs := Int.natAbs_dvd_natAbs.mpr g
  have h : d.natAbs < m := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ q.property.pos)
  by_contra ne
  exact h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) g')

lemma order_unit {x : s.R} (ux : IsUnit x) :
    (φ (s.j x)).order = 0 := by
  simpa using s.order_scaled φ 1 ux

lemma order_cp (c : Cp q) : (φ (algebraMap _ _ c)).order = 0 := by
  simpa using s.order_scaled φ c isUnit_one

lemma order_nonneg (x : s.R) : 0 ≤ (φ (s.j x)).order := by
  by_cases hx : IsUnit x
  · exact (s.order_unit φ hx).ge
  have h : IsUnit (1-x) := s.center_ne.mp (by
    rw [map_sub,map_one,s.center_zero.mpr hx,sub_zero]; exact one_ne_zero)
  obtain ⟨a,e⟩ := LS.of_nonneg (s.order_unit φ h).ge
  have g := ps_order_nonneg (1-a)
  rwa [map_sub,map_one,e,map_sub,map_one,map_sub,map_one,sub_sub_cancel] at g

lemma face_red_one (x : s.R) (b : s.Side) :
    Red (s.face b (s.j x)) 1 ↔ s.side b x = 1 := by
  have h := s.face_red b x
  refine ⟨fun r => ?_,fun e => by simpa only [e,map_one] using h⟩
  exact toLaurent_injective _ (wash.injective (by rw [map_one,map_one]; exact h.same r))

open PowerSeries in
lemma root_face (hm : ¬q.val ∣ m) {x : s.R}
    (hx : ∀ b, Red (s.face b (s.j x)) 1) :
    ∃ d, d^m = s.j x ∧ ∀ b, Red (s.face b d) 1 := by
  simp only [face_red_one] at hx
  let b : s.Side := Classical.ofNonempty
  have e : 1 ^ m = s.center x := by rw [← s.center_side b,hx,map_one,one_pow]
  obtain ⟨y,r,ey⟩ := root_lift s.center s.center_surjective x one_ne_zero (cop_ne hm) e
  refine ⟨s.j y,by rw [← map_pow,ey], fun a => (s.face_red_one _ _).mpr ?_⟩
  apply root_unique constantCoeff (fun c => ⟨_,constantCoeff_C c⟩) (cop_ne hm)
  · rw [center_side,r]; exact one_ne_zero
  · rw [center_side,r,map_one]
  · rw [← map_pow,ey,hx,one_pow]

end Shape

namespace Thickness

variable (t : Thickness q) (φ : t.W →+* (Cp q)⸨X⸩)

lemma order_u : (φ t.u).order = 0 := by
  have e : (φ t.u).order + (φ t.v).order = 0 := by
    rw [← HahnSeries.order_mul ((map_ne_zero _).mpr t.u_ne) ((map_ne_zero _).mpr t.v_ne),
      ← map_mul,t.uv]
    exact (Shape.ann t).order_cp ..
  exact (add_eq_zero_iff_of_nonneg ((Shape.ann t).order_nonneg φ _)
    ((Shape.ann t).order_nonneg φ _)).mp e |>.1

lemma order_pow (n : ℤ) : (φ (t.u^n)).order = 0 := by
  rw [map_zpow₀]
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast,HahnSeries.order_pow,t.order_u,smul_zero]
  | negSucc n => rw [zpow_negSucc,laur_order_inv,HahnSeries.order_pow,t.order_u,smul_zero,neg_zero]

variable {t}

lemma Pure.order {x} (h : t.Pure x) (nx : x ≠ 0) : (φ x).order = 0 := by
  obtain ⟨i,a,w,rfl⟩ := h
  rw [map_mul,HahnSeries.order_mul ((map_ne_zero _).mpr (left_ne_zero_of_mul nx))
    ((map_ne_zero _).mpr (right_ne_zero_of_mul nx)),t.order_pow,add_zero]
  exact (Shape.ann t).order_scaled φ a w.isUnit

lemma pure_order {x : t.W} (nx : x ≠ 0)
    (h : ∀ φ : t.W →+* (Cp q)⸨X⸩, (φ x).order = 0) : t.Pure x := by
  obtain ⟨r,pr,s,ps,rfl⟩ := t.factor _ nx
  suffices r = 1 by rwa [this,one_mul]
  refine pr.one_of (fun i => ?_)
  let g := (t.factors.map i).toRingHom
  have e := h g
  have ns := right_ne_zero_of_mul nx
  rw [map_mul,HahnSeries.order_mul ((map_ne_zero _).mpr pr.ne) ((map_ne_zero _).mpr ns),
    ps.order g ns,add_zero] at e
  exact e

variable (t)

lemma root_ratio (hm : ¬q.val ∣ m) (T : t.W →+* t.W)
    (h : ∀ b, Red (t.face b (T t.u / t.u)) 1) :
    ∃ d, T t.u = d^m * t.u ∧ ∀ b, Red (t.face b d) 1 := by
  have p : t.Pure (T t.u / t.u) := by
    refine pure_order (div_ne_zero ((map_ne_zero _).mpr t.u_ne) t.u_ne) (fun g => ?_)
    have n := (map_ne_zero T).mpr t.u_ne
    rw [map_div₀, LS.div_order ((map_ne_zero _).mpr n) ((map_ne_zero _).mpr t.u_ne),
      t.order_u,sub_zero]
    exact t.order_u (g.comp T)
  obtain ⟨x,_,e⟩ := p.unit (h false)
  rw [e] at h
  obtain ⟨d,v,hd⟩ := (Shape.ann t).root_face hm h
  exact ⟨d,(div_eq_iff t.u_ne).mp (e.trans v.symm),hd⟩

variable {χ : Kum m t.W}

lemma clean_power (hm : ¬q.val ∣ m) (hc : χ.Clean ℂ) :
    ∃ i : ℤ, χ.Rep (t.u^i) := by
  obtain ⟨x,hx⟩ := χ.rep_exists
  obtain ⟨r,pr,s,ps,rfl⟩ := t.factor x hx.ne
  have hs := PointFactors.drop pr (fun j =>
    ps.order (t.factors.map j).toRingHom (right_ne_zero_of_mul hx.ne))
    ((Kum.clean_equiv (atPlace q) (from_arch q _) χ).mp hc) hx
  obtain ⟨i,a,w,rfl⟩ := ps
  exact ⟨i,hs.of_mul_left ((Shape.ann t).root_scaled hm a w.isUnit)⟩

lemma trivial_power {i : ℤ} (hr : χ.Rep (t.u^i)) (hd : (m : ℤ) ∣ i) : χ = 0 := by
  obtain ⟨j,rfl⟩ := hd
  exact hr.zero_iff.mpr ⟨t.u^j,by rw [mul_comm,zpow_mul,zpow_natCast]⟩

lemma face_zero (hm : ¬q.val ∣ m) (hc : χ.Clean ℂ)
    {x} (hx : χ.Rep x) (b) {r} (hr : r ∈ B q)
    (e : r^m = t.face b x) : χ = 0 := by
  obtain ⟨i,hi⟩ := t.clean_power hm hc
  obtain ⟨a,ea⟩ := (hi.eq_iff hx).mp rfl
  have d : (t.face b a * r)^m = t.face b t.u ^ i := by
    rw [mul_pow,e,← map_pow,← map_mul,ea,map_zpow₀]
  have w := (t.u_wind b).zpow i
  have n : t.face b a * r ≠ 0 := fun h => w.ne (by
    rw [← d,h,zero_pow (cop_pos hm).ne'])
  obtain ⟨j,g⟩ := Wind.exists_of (mul_mem ((Shape.ann t).face_mem b a) hr) n
  have e' := w.unique (d ▸ g.pow m)
  apply t.trivial_power hi
  have h : (m : ℤ) ∣ i * (if b then -1 else 1) := ⟨j,e'⟩
  cases b <;> simpa using h

end Thickness

namespace Shape

variable {s : Shape q} {χ : Kum m s.W}

lemma disk_zero (hm : ¬q.val ∣ m) (hc : χ.Clean ℂ) (e : s = .disk) :
    χ = 0 := by
  subst s
  let s : Shape q := .disk
  obtain ⟨j,g⟩ := s.extend (algebraMap (DiskPos q) (DiskFrac q))
    (IsFractionRing.injective ..) (fun a =>
      (IsScalarTower.algebraMap_apply _ _ _ _).symm)
  have bij : Function.Bijective j := by
    refine ⟨j.injective, fun x => ?_⟩
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (DiskPos q) x
    exact ⟨s.j a / s.j b,by rw [map_div₀,g,g]⟩
  apply (Kum.map_bijective bij).1
  rw [map_zero]
  exact DiskFrac.clean_zero hm (hc.map (j.restrictScalars ℂ))

lemma face_zero (hm : ¬q.val ∣ m) (hc : χ.Clean ℂ)
    {x} (hx : χ.Rep x) (b) {r} (hr : r ∈ B q)
    (e : r^m = s.face b x) : χ = 0 := by
  cases s with
  | disk => exact disk_zero hm hc rfl
  | ann t => exact t.face_zero hm hc hx b hr e

end Shape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
