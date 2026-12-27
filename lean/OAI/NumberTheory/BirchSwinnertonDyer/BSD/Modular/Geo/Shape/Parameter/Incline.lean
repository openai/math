module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Shape.Parameter.Sheet

/-!
# Side embedding over the parameter
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common ProbeField

variable {q : Nat.Primes}

namespace Shape.Parameter

variable {s : Shape q} {f : s.R} (p : s.Parameter f) (b : s.Side)

lemma base_zero {a : DiskPos q} (ha : DiskPos.side a = 0) :
    s.side b (p.base a) = 0 := by
  obtain ⟨i,u,e,_,h⟩ := DiskPos.normalize a
  rw [← e,map_mul,p.base.commutes,map_mul,side_const,
    redHom_zero.mpr (h.trans_lt (DiskPos.side_zero.mp ha)),map_zero,zero_mul]

lemma base_order {a : DiskPos q} (ha : DiskPos.side a ≠ 0) :
    s.side b (p.base a) ≠ 0 ∧ (s.ord f b : ℤ) ∣
      (toLaurent _ (s.side b (p.base a))).order := by
  obtain ⟨y,ey⟩ := DiskPos.side_surjective (DiskPos.side a).divXPowOrder
  have uy : IsUnit y := IsLocalHom.map_nonunit _ (ey.symm ▸ LS.div_unit ha : IsUnit (DiskPos.side y))
  let n := (DiskPos.side a).order.toNat
  have e := p.base_zero b (a := DiskPos.X ^ n * y - a) (by
    rw [map_sub,map_mul,map_pow,DiskPos.side_X,ey,PowerSeries.X_pow_order_mul_divXPowOrder,sub_self])
  rw [map_sub,map_sub,sub_eq_zero,map_mul,map_mul,map_pow,p.base_X,map_pow] at e
  have u := (uy.map p.base).map (s.side b)
  rw [← e]
  refine ⟨mul_ne_zero (pow_ne_zero _ (p.side b)) u.ne_zero,?_⟩
  have hf := (map_ne_zero_iff _ (toLaurent_injective _)).mpr (p.side b)
  rw [map_mul,map_pow,HahnSeries.order_mul (pow_ne_zero _ hf) (u.map _).ne_zero,
    ps_order_zero u,add_zero,HahnSeries.order_pow,LS.ps_order,nsmul_eq_mul]
  exact dvd_mul_left ..

lemma base_norm (a : DiskPos q) :
    ‖s.face b (s.j (p.base a))‖ = ‖algebraMap _ (DiskFrac q) a‖ := by
  obtain ⟨i,u,e,h,g⟩ := DiskPos.normalize a
  rw [DiskFrac.norm_posDisk,← g]
  conv => lhs; rw [← e]
  rw [map_mul,map_mul,map_mul,p.base.commutes,j_const,AlgHom.commutes,norm_mul,norm_algebraMap',
    (s.face_one ..).mpr (p.base_order b (DiskPos.side_ne.mpr h)).1,mul_one]
  rfl

lemma incline_exists :
    ∃ h, Steady (B q) h ∧ ∀ a, h (tide a) = s.face b (s.j (p.base a)) := by
  let g := ((s.face b).toRingHom.comp s.j).comp p.base.toRingHom
  have i : Function.Injective g := by
    refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
    have : ‖g x‖ = _ := p.base_norm b x
    rw [hx,norm_zero,eq_comm,norm_eq_zero,map_eq_zero_iff _ (IsFractionRing.injective ..)] at this
    exact this
  let j : DiskFrac q →+* ProbeField q := IsFractionRing.lift i
  have e (x : DiskPos q) : j (algebraMap _ _ x) = s.face b (s.j (p.base x)) :=
    IsFractionRing.lift_algebraMap i x
  have en (x : DiskFrac q) : ‖j x‖ = ‖boundary x‖ := by
    obtain ⟨a,d,_,rfl⟩ := IsFractionRing.div_surjective (DiskPos q) x
    rw [norm_boundary,map_div₀,e,e,norm_div,p.base_norm,p.base_norm,norm_div]
  obtain ⟨h,hs,he⟩ := (rigidB q).move boundary.toRingHom j en rfl
  exact ⟨h,hs,fun a => (he _).trans (e a)⟩

def incline := (p.incline_exists b).choose

lemma incline_steady : Steady (B q) (p.incline b) := (p.incline_exists b).choose_spec.1

lemma incline_tide : ∀ a, p.incline b (tide a) = s.face b (s.j (p.base a)) :=
  (p.incline_exists b).choose_spec.2

lemma incline_cp (a : Cp q) :
    p.incline b (algebraMap _ _ a) = algebraMap _ _ a :=
  commutes_ball (p.incline b).toRingHom (fun x => by
    have e : tide (algebraMap _ _ x) = algebraMap (Cp q) _ x.val := tide.commutes x
    change p.incline b _ = _
    rw [← e,p.incline_tide,p.base.commutes,j_const,AlgHom.commutes,e]) a

lemma incline_B {x} (hx : x ∈ B q) : p.incline b x ∈ B q := by
  let h := p.incline b
  have mem {z} (hz : z ∈ E q) : h z ∈ B q := by
    obtain ⟨z,rfl⟩ := hz
    obtain ⟨a,d,_,rfl⟩ := IsFractionRing.div_surjective (DiskPos q) z
    rw [map_div₀,map_div₀]
    change p.incline b (tide a) / p.incline b (tide d) ∈ B q
    rw [p.incline_tide,p.incline_tide]
    exact div_mem (s.face_mem _ _) (s.face_mem _ _)
  rw [← SetLike.mem_coe, ← (rigidB q).closed.closure_eq,Metric.mem_closure_iff]
  intro ε he
  obtain ⟨z,hz,e⟩ := closure_approx (E q) hx he
  exact ⟨h z,mem hz, ((p.incline_steady b).distance hx (EB hz)).trans_lt (by rwa [dist_eq_norm])⟩

lemma incline_res {x} (hx : x ∈ B q) (hx1 : ‖x‖ ≤ 1) :
    ∃ r, Red (p.incline b x) (wash r) ∧ (s.ord f b : ℤ) ∣ r.order := by
  have hn := p.incline_steady b x hx
  rcases hx1.lt_or_eq with g|g
  · exact ⟨0,by rw [map_zero,Red.lt_iff,hn]; exact g,by simp⟩
  obtain ⟨_,⟨z,rfl⟩,e⟩ := closure_approx (E q) hx one_pos
  change ‖x - boundary z‖ < 1 at e
  have e' : ‖p.incline b (boundary z) - p.incline b x‖ < 1 := by
    rw [norm_sub_rev,← dist_eq_norm,(p.incline_steady b).distance hx (EB (memE z)),dist_eq_norm]
    exact e
  have nz : ‖z‖ = 1 := by
    rw [← norm_boundary, NA.eq (y := x) (by rwa [g,norm_sub_rev]),g]
  obtain ⟨a,d,rfl,nd⟩ := DiskFrac.divide_pos nz.le
  rw [norm_div,nd,div_one] at nz
  rw [map_div₀,map_div₀] at e'
  have aux (v : DiskPos q) (nv : ‖algebraMap _ (DiskFrac q) v‖ = 1) :
      ∃ r, Red (p.incline b (tide v)) (wash r) ∧ r ≠ 0 ∧ (s.ord f b : ℤ) ∣ r.order := by
    rw [p.incline_tide]
    rw [DiskFrac.norm_posDisk,← DiskPos.side_ne] at nv
    exact ⟨_,s.face_red _ _,
      (map_ne_zero_iff _ (toLaurent_injective _)).mpr (p.base_order b nv).1,(p.base_order b nv).2⟩
  obtain ⟨u,ru,nu,du⟩ := aux a nz
  obtain ⟨v,rv,nv,dv⟩ := aux d nd
  refine ⟨u/v,?_,by rw [LS.div_order nu nv]; exact dvd_sub du dv⟩
  rw [map_div₀]
  exact (ru.div rv ((map_ne_zero _).mpr nv)).congr e'

/-- Canonical sheet for each side, using chosen ambient transmigration. -/
def here : p.Sheet where
  map := AlgHom.comp
    { (p.incline b).symm.toRingHom with
      commutes' := fun a =>
        (p.incline b).symm_apply_eq.mpr (p.incline_cp b a).symm }
    (s.face b)
  base_eq a := (p.incline b).symm_apply_eq.mpr (p.incline_tide b a).symm

lemma here_face (x) : p.incline b ((p.here b).map x) = s.face b x :=
  (p.incline b).apply_symm_apply _

lemma here_norm (x) : ‖(p.here b).map x‖ = ‖s.face b x‖ := by
  rw [← p.here_face,(p.here b).steady (p.incline_steady b)]

def bay : Set p.Sheet := (p.here b).orbit

lemma unique_side {b d : s.Side} (e : Sheet.Related (p.here b) (p.here d)) : b = d :=
  s.separate ((p.here_norm b _).symm.trans ((e.norm _).trans (p.here_norm d _)))

private lemma slope {x} (ex : p.incline b x = z q) (hx : IsIntegral (B q) x) :
    s.ord f b ≤ (minpoly (B q) x).natDegree := by
  let d := s.ord f b
  let m := minpoly (B q) x
  by_contra! h
  change m.natDegree < d at h
  let a i := (m.coeff i).val
  have one : a m.natDegree = 1 := congrArg Subtype.val (minpoly.monic hx).coeff_natDegree
  obtain ⟨j,hj,max⟩ := (Finset.range d).exists_max_image (fun i => ‖a i‖)
    ⟨_,Finset.mem_range.mpr h⟩
  have pos : 0 < ‖a j‖ := lt_of_lt_of_le
    (by rw [one,norm_one]; exact one_pos)
    (max _ (Finset.mem_range.mpr h))
  have le (i) : ‖a i / a j‖ ≤ 1 := by
    rw [norm_div,div_le_one pos]
    rcases lt_or_ge i d with g|g
    · exact max _ (Finset.mem_range.mpr g)
    · unfold a
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_le g),Subfield.coe_zero,norm_zero]
      exact pos.le
  let c i := p.incline b (a i / a j)
  have e : ∑ i ∈ Finset.range d, (z q)^i * c i = 0 := by
    have r : ∑ i ∈ Finset.range d, a i * x^i = 0 :=
      (Polynomial.aeval_eq_sum_range' h x).symm.trans (minpoly.aeval ..)
    simp only [← ex,c,← map_pow,← map_mul,← map_sum,← mul_div_assoc,← Finset.sum_div,
      mul_comm (_^_) (a _),r,zero_div,map_zero]
  choose r hr hd using fun i => p.incline_res b
    (div_mem (m.coeff i).property (m.coeff j).property) (le i)
  have slot : Red (z q) (wash (LS.slot (kq q))) := by
    rw [wash_slot]; exact red_self (fresh_z q).norm.le
  have s0 : Red 0 (wash (∑ i ∈ Finset.range d, LS.slot (kq q) ^ i * r i)) := by
    rw [← e,map_sum]
    refine Red.sum (fun i _ => ?_)
    rw [map_mul,map_pow]; exact (slot.pow i).mul (hr i)
  have zero := LS.independent_slot d r hd ((map_eq_zero wash).mp (by simpa using s0.eq.symm)) j hj
  have last : Red 1 (wash (r j)) := by
    have : c j = 1 := by unfold c; rw [div_self (norm_pos_iff.mp pos),map_one]
    rw [← this]; exact hr j
  simpa [zero] using last.eq

lemma bay_le : s.ord f b ≤ (p.bay b).ncard := by
  let u := p.here b
  let y := s.j (s.core DiskPos.X)
  have e : p.incline b (u.map y) = z q :=
    (p.here_face b y).trans ((s.face_core ..).trans tide_X)
  have md := (rigidB q).modest
  have fin := u.conj_finite y
  exact (p.slope b e (Ambient.integral md fin)).trans
    ((Ambient.degree_le md fin).trans
      ((Set.ncard_le_ncard (u.conjugates_orbit y)
        ((Set.toFinite u.orbit).image _)).trans (Set.ncard_image_le (Set.toFinite _))))

private lemma count :
    Nat.card p.Sheet = s.total f ∧
    (∀ b, (p.bay b).ncard = s.ord f b) ∧
    (∀ u, ∃ b, u ∈ p.bay b) := by
  let D := (b : s.Side) × p.bay b
  let g (x : D) := x.2.val
  have i : Function.Injective g := by
    rintro ⟨b,u,hu⟩ ⟨d,v,hv⟩ (e : u = v)
    subst v
    cases p.unique_side (Sheet.Related.trans hu (Sheet.Related.symm hv))
    rfl
  have eq : Nat.card D = ∑ b, (p.bay b).ncard := by
    simp only [D,Nat.card_sigma,Nat.card_coe_set_eq]
  have l : s.total f ≤ Nat.card D := eq.symm ▸ Finset.sum_le_sum (fun b _ => p.bay_le b)
  have m := Nat.card_le_card_of_injective g i
  have n := (Sheet.bounds p).2
  refine ⟨le_antisymm n (l.trans m),?_,?_⟩
  · intro b
    exact ((Finset.sum_eq_sum_iff_of_le (fun b _ => p.bay_le b)).mp
      ((le_antisymm l (m.trans n)).trans eq) b (Finset.mem_univ _)).symm
  · intro u
    let := Fintype.ofFinite p.Sheet
    let := Fintype.ofFinite D
    have : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr
        ⟨i, by simpa [Nat.card_eq_fintype_card] using le_antisymm m (n.trans l)⟩
    obtain ⟨⟨b,v,hv⟩,rfl⟩ := this.2 u
    exact ⟨b,hv⟩

lemma card_sheet : Nat.card p.Sheet = s.total f := p.count.1

lemma card_bay : (p.bay b).ncard = s.ord f b := p.count.2.1 b

lemma bay_exists (u) : ∃ b, (p.here b).Related u := p.count.2.2 u

end Shape.Parameter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
