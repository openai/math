module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Arcs
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Linear
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division

/-!
# Contacts over the test ring
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand
open PowerSeries AG AG.Space Curve

/-- The test object. -/
abbrev RA : LR KB := LR.of KB AR

variable {E : Curve}

abbrev Path (E : Curve) := E.Proj AR
abbrev Site (E : Curve) := E.Point KB

def rise : Site E →+ Path E :=
  (Proj.mapAddHom (algebraMap KB AR)).comp (E.project KB).toAddMonoidHom

def shade : Path E →+ E.Proj KB⟦X⟧ :=
  Proj.mapAddHom constantCoeff

abbrev last : AR →+* KB := constantCoeff.comp constantCoeff

lemma last_algebraMap (x : KB) : last (algebraMap KB AR x) = x := by
  change constantCoeff (constantCoeff (PowerSeries.C (PowerSeries.C x))) = x
  simp

def red : Path E →+ Site E :=
  (E.project KB).symm.toAddMonoidHom.comp (Proj.mapAddHom last)

lemma red_toProj (x : Path E) : (red x).toProj = x.map last :=
  (E.project KB).apply_symm_apply _

@[simp] lemma red_rise (p : Site E) : red (rise p) = p := by
  apply (E.project KB).injective
  rw [show E.project KB (red _) = _ from red_toProj _]
  have h : last.comp (algebraMap KB AR) = RingHom.id _ := by
    ext x
    exact last_algebraMap x
  change Proj.map _ (Proj.map _ _) = _
  rw [Proj.map_map, h, Proj.map_id]
  rfl

variable {x : Path E} {p : Site E}

lemma shade_eq_zero : shade x = 0 ↔ 1 ≤ x.z.order := by
  rw [one_le_order_iff_constCoeff_eq_zero, Proj.map_z,
    Proj.factor_eq_one_of_local, Units.val_one, mul_one, Proj.z_eq_zero]
  rfl

lemma red_ne_zero : red x ≠ 0 ↔ IsUnit x.z := by
  rw [←isUnit_map_iff last, Proj.map_z, Proj.factor_eq_one_of_local,
    Units.val_one, mul_one, ← red_toProj, isUnit_iff_ne_zero, Ne, Ne, Proj.z_eq_zero]
  change _ ↔ ¬ E.project KB (red x) = 0
  exact not_congr EmbeddingLike.map_eq_zero_iff.symm

abbrev readPath (x : Path E) : (E.X KB).Fn →ₐ[KB] AR :=
  Fn.eval (R := RA) x

lemma readPath_unit {L : Line (E.X KB)} {s} (hs : s ∈ L.sects)
    (hne : @s (LR.self KB) (red x).toProj ≠ 0) :
    IsUnit (readPath x s) := by
  let f : AR →ₐ[KB] KB := { last with commutes' := last_algebraMap }
  let t : (E.X KB).Test (LR.self KB) := ⟨Grid.one (R := RA) f, fun _ => x⟩
  have hx : @s (LR.self KB) (red x).toProj = (L.act t : KB) * last (readPath x s) := by
    rw [red_toProj]
    exact Line.mem_sects.mp hs t
  rw [← isUnit_map_iff last, isUnit_iff_ne_zero]
  intro h
  exact hne (by rw [hx, h, mul_zero])

lemma readPath_zAt : readPath x (E.zAt p.toProj) = (x - rise p).z :=
  E.zAt_apply _ (R := RA) _

/-- Exact perturbation. -/
structure Speed (x : Path E) (p : Site E) (b d : ℕ) : Prop where
  center : red x = p
  order : (x - rise p).z.order = b
  sec : secOrd (x - rise p).z = d

private lemma speed_zero {x : Path E} {b d : ℕ}
    (hd : d ≠ 0) (ho : x.z.order = b) (hs : secOrd x.z = d) :
    Speed x 0 b d := by
  refine ⟨?_, by simpa, by simpa⟩
  by_contra h
  have hu := secOrd_unit (red_ne_zero.mp h)
  exact hd (by exact_mod_cast hs.symm.trans hu)

private lemma exists_speed_zero (E : Curve) (b d : ℕ) (hd : d ≠ 0) :
    ∃ x : Path E, Speed x 0 b d := by
  by_cases h : b = 0
  · subst b
    obtain ⟨x,hx⟩ := (E.existsUnique_of_constantCoeff (PowerSeries.X^d : KB⟦X⟧) (by simp [hd])).exists
    let y := x.map PowerSeries.C
    have : IsLocalHom (PowerSeries.C (R := KB⟦X⟧)) :=
      ⟨fun _ h => by simpa using h.map constantCoeff⟩
    have hy := x.map_z PowerSeries.C
    rw [Proj.factor_eq_one_of_local, Units.val_one, mul_one, hx] at hy
    have ho : y.z.order = 0 := by
      rw [← not_ne_iff, order_ne_zero_iff_constCoeff_eq_zero, ←hy]
      simp
    exact ⟨y, speed_zero hd (by simpa) (by rw [secOrd_def, ho, ←hy]; simp)⟩
  · obtain ⟨x,hx⟩ := (E.existsUnique_of_constantCoeff
      (monomial b (PowerSeries.X^d : KB⟦X⟧)) (by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, ite_eq_right (Ne.symm h)])).exists
    have ho : x.z.order = b := hx.symm ▸ order_monomial_of_ne_zero _ _ (by simp)
    exact ⟨x, speed_zero hd ho (by rw [secOrd_def, ho, hx]; simp)⟩

lemma exists_speed (p : Site E) (b d : ℕ) (hd : d ≠ 0) :
    ∃ x, Speed x p b d := by
  obtain ⟨x,hx⟩ := exists_speed_zero E b d hd
  exact ⟨x + rise p, by simp [hx.center], by simpa using hx.order, by simpa using hx.sec⟩

variable {b d : ℕ}

lemma Speed.near (h : Speed x p b d) (hb : b = 1) : shade x = shade (rise p) := by
  rw [←sub_eq_zero, ←map_sub, shade_eq_zero, h.order, hb, Nat.cast_one]

lemma Speed.scale (h : Speed x p b d) {n : ℤ} (hn : n ≠ 0) :
    Speed (n • x) (n • p) b d := by
  have hu : IsUnit (n : AR) := by
    rw [← map_intCast (algebraMap KB AR)]
    exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)).map _
  have hz : ¬ IsUnit (x - rise p).z := by
    rw [←red_ne_zero]; simp [h.center]
  have ha := associated_z_zsmul _ hz hu
  rw [smul_sub, ←map_zsmul] at ha
  exact ⟨by rw [map_zsmul, h.center], (ord_assoc ha).trans h.order,
    (sec_assoc ha).trans h.sec⟩

lemma total_order_le {ι : Type*} {s : Finset ι} {x : ι → Path E}
    (h : ∀ i ∈ s, red (x i) = 0)
    (inj : Set.InjOn (fun i => secOrd (x i).z) s)
    {i} (hi : i ∈ s) :
    (∑ i ∈ s, x i).z.order ≤ (x i).z.order := by
  refine (ord_total (fun x : Path E => x.z) (p := fun a => red a = 0)
    ?_ ⟨_,hi⟩ h inj).2.1 i hi
  intro a b ha hb ne
  have ha' : a.map last = 0 := by rw [←red_toProj, ha]; simp
  have hb' : b.map last = 0 := by rw [←red_toProj, hb]; simp
  obtain ⟨u,v,hu,hv,e⟩ := z_add_linear last ha' hb'
  have hu' := isUnit_of_map_unit last u (hu.symm ▸ isUnit_one)
  have hv' := isUnit_of_map_unit last v (hv.symm ▸ isUnit_one)
  refine ⟨by rw [map_add, ha, hb, add_zero], ?_⟩
  rw [e]
  have e' : secOrd (a.z*u) ≠ secOrd (b.z*v) := by
    rwa [secOrd_mul, secOrd_mul, secOrd_unit hu', secOrd_unit hv', add_zero, add_zero]
  simpa [order_mul, order_zero_of_isUnit hu', order_zero_of_isUnit hv',
    secOrd_mul, secOrd_unit hu', secOrd_unit hv'] using ord_add e'

variable [JetDivision] {L : Line (E.X KB)} {s : (E.X KB).Fn} {m : ℕ}

lemma high_readPath (hs : s ∈ L.sects) (hv : E.Van p.toProj m s)
    (hx : shade x = shade (rise p)) : High (readPath x s) m := by
  obtain ⟨t,_,rfl⟩ := hv.divide hs
  rw [map_mul, map_pow, readPath_zAt]
  rw [←sub_eq_zero, ←map_sub, shade_eq_zero] at hx
  have hz := (High.nat (n := 1) (by simpa using hx)).pow m
  rw [Nat.cast_one, mul_one] at hz
  exact hz.mul_right _

lemma Speed.read (h : Speed x p b d) (hs : s ∈ L.sects)
    (hv : E.Van p.toProj m s) (hn : ¬ E.Van p.toProj (m+1) s) :
    (readPath x s).order = ↑(m*b) ∧ secOrd (readPath x s) = ↑(m*d) := by
  obtain ⟨t,ht,rfl⟩ := hv.divide hs
  rw [van_zAt_pow_mul_iff, van_one_iff_eval _ ht, ←h.center] at hn
  have hu := readPath_unit ht hn
  rw [map_mul, map_pow, readPath_zAt, order_mul, order_zero_of_isUnit hu,
    secOrd_mul, secOrd_unit hu, order_pow, secOrd_pow, h.order, h.sec]
  simp [nsmul_eq_mul]

end OAI.NumberTheory.BSD.RADCOM.Sand
