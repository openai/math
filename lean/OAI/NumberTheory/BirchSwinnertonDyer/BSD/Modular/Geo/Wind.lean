module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.AnnPos.Span

/-!
# Boundary winding numbers; units without zeros
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common ProbeField

variable {q : Nat.Primes}

/-- Has winding n on the Laurent residue boundary. -/
def Wind (x : ProbeField q) (n : ℤ) : Prop :=
  ∃ (c : Cp q) (r : Surf q),
    Red (algebraMap (Cp q) _ c * x) (wash r) ∧ r ≠ 0 ∧ r.order = n

namespace Wind

variable {x y : ProbeField q} {i j : ℤ}

lemma ne (h : Wind x i) : x ≠ 0 :=
  let ⟨_,_,e,n,_⟩ := h; right_ne_zero_of_mul (e.ne ((map_ne_zero _).mpr n))

lemma of {r : Surf q} (e : Red x (wash r)) (n : r ≠ 0) :
    Wind x r.order :=
  ⟨1,r,by simpa,n,rfl⟩

lemma cp {c : Cp q} (hc : c ≠ 0) : Wind (algebraMap (Cp q) (ProbeField q) c) 0 :=
  ⟨c⁻¹,1,by rw [← map_mul,inv_mul_cancel₀ hc,map_one,map_one]; exact Red.one,
    one_ne_zero,by simp⟩

lemma one : Wind (1 : ProbeField q) 0 :=
  map_one (algebraMap (Cp q) (ProbeField q)) ▸ cp one_ne_zero

lemma mul (h : Wind x i) (g : Wind y j) : Wind (x*y) (i+j) := by
  obtain ⟨a,r,e,n,rfl⟩ := h
  obtain ⟨b,s,d,m,rfl⟩ := g
  exact ⟨a*b,r*s,by rw [map_mul,mul_mul_mul_comm,map_mul]; exact e.mul d,
    mul_ne_zero n m,HahnSeries.order_mul n m⟩

lemma inv (h : Wind x i) : Wind x⁻¹ (-i) := by
  obtain ⟨a,r,e,n,rfl⟩ := h
  refine ⟨a⁻¹,r⁻¹,?_,inv_ne_zero n,laur_order_inv r⟩
  rw [map_inv₀,← mul_inv,map_inv₀]
  exact e.inv ((map_ne_zero _).mpr n)

lemma pow (h : Wind x i) (n : ℕ) : Wind (x^n) (n*i) := by
  induction n with
  | zero => simpa using (one (q := q))
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul h

lemma zpow (h : Wind x i) (n : ℤ) : Wind (x^n) (n*i) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    rw [zpow_negSucc,Int.negSucc_eq,neg_mul,← Nat.cast_succ]
    exact (h.pow _).inv

lemma eq_one (h : Wind (1 : ProbeField q) i) : i = 0 := by
  obtain ⟨a,r,e,_,rfl⟩ := h
  rw [mul_one] at e
  have he := e.eq.symm.trans (red_algebraMap _ a)
  rw [← wash.commutes] at he
  rw [wash.injective he,LS.const_order]

lemma unique (h : Wind x i) (g : Wind x j) : i = j :=
  sub_eq_zero.mp ((sub_eq_add_neg i j).trans
    ((mul_inv_cancel₀ h.ne) ▸ h.mul g.inv : Wind (1 : ProbeField q) _).eq_one)

lemma exists_of (hx : x ∈ B q) (nx : x ≠ 0) : ∃ n, Wind x n := by
  obtain ⟨a,ha⟩ := levelB hx
  let y := algebraMap _ (ProbeField q) a⁻¹ * x
  have ny : ‖y‖ = 1 := by
    rw [norm_mul,norm_algebraMap', norm_inv,ha, inv_mul_cancel₀ (norm_ne_zero_iff.mpr nx)]
  obtain ⟨r,e⟩ := wash_exists (x := y) (mul_mem (FB (cpF _)) hx)
  exact ⟨_,a⁻¹,r,⟨ny.le,e.symm⟩,(map_ne_zero wash).mp (e.trans_ne (red_ne.mpr ny)),rfl⟩

lemma tide_unit (a : DiskPos q) (ha : IsUnit (algebraMap _ (Disk q) a)) :
    Wind (tide a) 0 := by
  obtain ⟨n,y,e,g,_⟩ := DiskPos.normalize a
  rw [← e,map_mul,DiskPos.toDisk_algebraMap] at ha
  have u := (DiskPos.isUnit_of_toDisk (isUnit_of_mul_isUnit_right ha) g).map DiskPos.side
  rw [← e,map_mul,tide.commutes]
  have c := Wind.cp ((map_ne_zero _).mp (left_ne_zero_of_mul ha.ne_zero))
  have w := Wind.of (red_tide y) (u.map _).ne_zero
  rw [ps_order_zero u] at w
  exact c.mul w

lemma cancel (h : Wind x i) (g : Wind (x*y) j) : Wind y (j-i) := by
  rw [sub_eq_neg_add,← inv_mul_cancel_left₀ h.ne y]
  exact h.inv.mul g

end Wind

namespace Shape

variable (s : Shape q) (b : s.Side)

lemma wind_side {x : s.R} (hx : s.side b x ≠ 0) :
    Wind (s.face b (s.j x)) (s.ord x b) := by
  rw [ord,← LS.ps_order]
  exact Wind.of (s.face_red b x) ((map_ne_zero_iff _ (toLaurent_injective _)).mpr hx)

lemma wind_unit {x : s.R} (hx : IsUnit x) :
    Wind (s.face b (s.j x)) 0 :=
  let u := hx.map (s.side b)
  ps_order_zero u ▸ Wind.of (s.face_red b x) ((u.map _).ne_zero)

lemma wind_cp {a : Cp q} (ha : a ≠ 0) :
    Wind (s.face b (algebraMap _ _ a)) 0 := by
  rw [AlgHom.commutes]; exact Wind.cp ha

end Shape

namespace Thickness

open AnnPos

variable (t : Thickness q)

abbrev W := (Shape.ann t).W
abbrev j : AnnPos t →+* t.W := (Shape.ann t).j
abbrev face (b : Bool) := (Shape.ann t).face b

def u := t.j (X t)
def v := t.j (Y t)

lemma uv : t.u * t.v = algebraMap _ _ t.c := by
  rw [u,v,← map_mul,X_mul_Y]; exact (Shape.ann t).j_const _

lemma uv_ne : t.u * t.v ≠ 0 := by rw [t.uv]; exact (map_ne_zero _).mpr t.ne
lemma u_ne : t.u ≠ 0 := left_ne_zero_of_mul t.uv_ne
lemma v_ne : t.v ≠ 0 := right_ne_zero_of_mul t.uv_ne

lemma u_norm : ‖t.face false t.u‖ = 1 :=
  ((Shape.ann t).face_one ..).mpr (by simp [Shape.side])

lemma v_norm : ‖t.face true t.v‖ = 1 :=
  ((Shape.ann t).face_one ..).mpr (by simp [Shape.side])

lemma u_norm' : ‖t.face true t.u‖ = ‖t.c‖ := by
  rw [← mul_one (‖_‖),← t.v_norm,← norm_mul,← map_mul,t.uv,
    AlgHom.commutes,norm_algebraMap']

lemma u_wind (b : Bool) :
    Wind (t.face b t.u) (if b then -1 else 1) := by
  cases b
  · simpa [Shape.ord,Shape.side] using! (Shape.ann t).wind_side false (x := X t)
      (by simp [Shape.side])
  · have h : Wind (t.face true t.v) 1 := by
      simpa [Shape.ord,Shape.side] using! (Shape.ann t).wind_side true (x := Y t)
        (by simp [Shape.side])
    exact h.cancel (j := 0) (by
      rw [mul_comm,← map_mul,t.uv,AlgHom.commutes]
      exact Wind.cp t.ne)

lemma clear_power (n : ℤ) :
    ∃ (a : Cp q) (x : AnnPos t), t.u^n = algebraMap _ _ a * t.j x := by
  cases n with
  | ofNat n => exact ⟨1,X t ^ n,by simp [u]⟩
  | negSucc n =>
    refine ⟨t.c⁻¹ ^ (n+1),Y t ^ (n+1),?_⟩
    have e : t.u⁻¹ = algebraMap _ _ t.c⁻¹ * t.v := by
      rw [map_inv₀,← t.uv,mul_inv,mul_assoc,inv_mul_cancel₀ t.v_ne,mul_one]
    rw [zpow_negSucc,← inv_pow,e,map_pow,map_pow,mul_pow]
    rfl

/-- A scalar times a unit times an integral power of the coordinate. -/
def Pure (x : t.W) : Prop :=
  ∃ (n : ℤ) (a : Cp q) (w : (AnnPos t)ˣ),
    x = (algebraMap _ _ a * t.j w) * t.u^n

variable {t} {x y : t.W}

lemma Pure.cp (a : Cp q) : t.Pure (algebraMap _ _ a) := ⟨0,a,1,by simp⟩

lemma Pure.mul (h : t.Pure x) (g : t.Pure y) : t.Pure (x*y) := by
  obtain ⟨i,a,u,rfl⟩ := h
  obtain ⟨j,b,v,rfl⟩ := g
  refine ⟨i+j,a*b,u*v,?_⟩
  rw [zpow_add₀ t.u_ne,map_mul,Units.val_mul,map_mul]
  ring

lemma Pure.inv (h : t.Pure x) : t.Pure x⁻¹ := by
  obtain ⟨i,a,w,rfl⟩ := h
  refine ⟨-i,a⁻¹,w⁻¹,?_⟩
  have e : t.j w⁻¹.val = (t.j w)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul,Units.inv_mul,map_one])
  rw [mul_inv,mul_inv,e,zpow_neg,map_inv₀]

private lemma normalize_wind {x : AnnPos t}
    (h : ∀ b, Wind (t.face b (t.j x)) 0) :
    ∃ (a : Cp q) (w : (AnnPos t)ˣ), t.j x = algebraMap _ _ a * t.j w := by
  have ne : x ≠ 0 := by rintro rfl; simpa using (h false).ne
  obtain ⟨d,y,rfl,b,e⟩ := AnnPos.normalize x ne
  have eq : t.j (algebraMap _ _ d * y) = algebraMap (Cp q) _ d.val * t.j y :=
    (map_mul t.j _ _).trans (congrArg (· * _) ((Shape.ann t).j_const d))
  specialize h b
  rw [eq,map_mul,AlgHom.commutes] at h
  have dc := Wind.cp ((map_ne_zero _).mp (left_ne_zero_of_mul h.ne))
  have eo := ((Shape.ann t).wind_side b e).unique (dc.cancel h)
  have u : IsUnit y := (Shape.ann t).center_ne.mp fun hy =>
    ((Shape.ann t).ord_pos.mpr ⟨hy,e⟩).ne'
      (Int.ofNat_inj.mp eo)
  exact ⟨_,u.unit,eq⟩

lemma pure_unit {x : AnnPos t}
    (h : IsUnit (algebraMap _ (Disk q) (quad t x))) :
    t.Pure (t.j x) := by
  have wt : Wind (t.face false (t.j x) * t.face true (t.j x)) 0 :=
    (Shape.face_quad t x).symm ▸ Wind.tide_unit _ h
  obtain ⟨i,l⟩ := Wind.exists_of ((Shape.ann t).face_mem false _) (left_ne_zero_of_mul wt.ne)
  have wh (b) : Wind (t.face b (t.u ^ (-i) * t.j x)) 0 := by
    rw [map_mul,map_zpow₀]
    cases b
    · simpa using! ((t.u_wind false).zpow (-i)).mul l
    · simpa using! ((t.u_wind true).zpow (-i)).mul (l.cancel wt)
  obtain ⟨a,y,e⟩ := t.clear_power (-i)
  have eq : t.u ^ (-i) * t.j x = algebraMap _ _ a * t.j (y*x) := by
    rw [e,mul_assoc,map_mul]
  have w (b) : Wind (t.face b (t.j (y*x))) 0 := by
    specialize wh b
    rw [eq,map_mul,AlgHom.commutes] at wh
    exact (Wind.cp ((map_ne_zero _).mp (left_ne_zero_of_mul wh.ne))).cancel wh
  obtain ⟨c,u,g⟩ := normalize_wind w
  refine ⟨i,a*c,u,?_⟩
  rw [map_mul,mul_assoc (algebraMap _ _ a),← g,← eq,zpow_neg,
    mul_comm _ (t.u ^ i),mul_inv_cancel_left₀ (zpow_ne_zero _ t.u_ne)]

lemma Pure.unit (p : t.Pure x) (h : Red (t.face false x) 1) :
    ∃ y : AnnPos t, IsUnit y ∧ x = t.j y := by
  let s := Shape.ann t
  obtain ⟨i,a,w,rfl⟩ := p
  rw [map_mul,map_mul,AlgHom.commutes,map_zpow₀] at h
  have ne := (map_ne_zero _).mp (left_ne_zero_of_mul (left_ne_zero_of_mul (h.ne one_ne_zero)))
  have e := (((Wind.cp ne).mul (s.wind_unit false w.isUnit)).mul ((t.u_wind false).zpow i)).unique
    (Wind.of (r := 1) (by rw [map_one]; exact h) one_ne_zero)
  have ei : i = 0 := by simpa using e
  subst i
  rw [zpow_zero,mul_one] at h ⊢
  have g := h.norm one_ne_zero
  have nw : ‖t.face false (t.j w)‖ = 1 :=
    (s.face_one ..).mpr ((w.isUnit.map _).ne_zero)
  rw [norm_mul,norm_algebraMap',nw,mul_one] at g
  let d : ballCp q := ⟨a,g.le⟩
  have u : IsUnit d := LocalInt.isUnit_iff.mpr g
  exact ⟨algebraMap _ _ d * w.val, (u.map _).mul w.isUnit,
    ((map_mul t.j ..).trans (congrArg (· * _) (s.j_const d))).symm⟩

end Thickness
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
