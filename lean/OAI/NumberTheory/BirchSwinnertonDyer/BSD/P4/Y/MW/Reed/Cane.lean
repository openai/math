module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed.Tongue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Cane: the fixed disk

Specialize Vibrato and Tongue. We get one analytic disk, normalized in
σ frames on both the input and its double, with explicit coefficient
budgets and leading terms measured in this coordinate. At almost
every finite prime we can take budget one and radius one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed
open Common LineBundle PowerSeries P2

set_option autoImplicit false
set_option maxHeartbeats 50000

def stretch (K : Type) [Field K] [Algebra ℚ K] : V K (2^2) := zoom 2 ((σ K).pow 1)

/-- The fixed disk. -/
structure Cane (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] (a : ℝ) where
  one_le : 1 ≤ a
  four : a⁻¹ ≤ ‖(4 : K)‖
  s : (L K).Total (algebraMap K (DiskSeries K a⁻¹))
  t : (L K).Total (algebraMap K (DiskSeries K a⁻¹))
  twice : t.point = 2 • s.point
  s_sigma : s.coord (σ K) = 1
  t_sigma : t.coord (σ K) = 1
  square : s.read (θ K) = DiskSeries.X ^ 2
  cap : Cap (s.read (τ K)).val a
  null : constantCoeff (s.read (τ K)).val = 0
  lead : a⁻¹ ≤ ‖coeff 1 (s.read (τ K)).val‖
  theta : Cap (t.read (θ K)).val a
  low : ∀ i < 2, coeff i (t.read (θ K)).val = 0
  jet : coeff 2 (t.read (θ K)).val = 4
  tau : Cap (t.read (τ K)).val a
  lead_twice : a⁻¹ ≤ ‖coeff 1 (t.read (τ K)).val‖
  isom : Cap (s.read (stretch K)).val a


lemma ext_sigma {F A : Type} [Field F] [CommRing A] {Y : Sch F} {M : LineBundle Y}
    {f : F →+* A} (S : M.Section)
    {u v : M.Total f} (hu : u.coord S = 1) (hv : v.coord S = 1)
    (e : u.point = v.point) : u = v := by
  rcases u with ⟨x,d⟩; rcases v with ⟨y,d'⟩
  change x = y at e; subst y
  have a : d.val = S.app x := d.coord.injective (d.coord_val.trans hu.symm)
  have b : d'.val = S.app x := d'.coord.injective (d'.coord_val.trans hv.symm)
  rw [LineMod.Frame.ext (a.trans b.symm)]

variable {A : Type} [CommRing A] {f : Ω →+* A}

private def U : (E Ω).space.OpenSub :=
  (σ Ω).basicOpen ⊓ (σ Ω).basicOpen.pull (mult Ω 2)

private def base (x : (E Ω).space.pt f) (h : U.contains x) : (L Ω).Total f :=
  ⟨x,⟨_,((Sch.OpenSub.contains_inf ..).mp h).1⟩⟩
private def up (x : (E Ω).space.pt f) (h : U.contains x) : (L Ω).Total f :=
  ⟨2 • x,⟨(σ Ω).app (2 • x),by
    change (σ Ω).basicOpen.contains (2 • x)
    rw [← show (mult Ω 2).app _ x = 2 • x from rfl]
    exact ((Sch.OpenSub.contains_inf ..).mp h).2⟩⟩

private lemma base_sigma {x : (E Ω).space.pt f} (h : U.contains x) :
    (base x h).coord (σ Ω) = 1 := (base x h).frame.coord_val

private lemma up_sigma {x : (E Ω).space.pt f} (h : U.contains x) :
    (up x h).coord (σ Ω) = 1 := (up x h).frame.coord_val


private def here {n : ℕ} (s : V Ω n) : Pitch U where
  val x h := (base x h).read s
  transfer hx hy i hi e := by
    rw [← Total.map_read _ i hi]
    congr 2
    exact ext_sigma (σ Ω) (by rw [mapTotal_coord, base_sigma, map_one]) (base_sigma hy) e

private def there {n : ℕ} (s : V Ω n) : Pitch U where
  val x h := (up x h).read s
  transfer {A B} _ _ _ _ {x y} hx hy i hi e := by
    have ee : (E Ω).map i hi (2 • x) = 2 • y := by rw [← e, map_nsmul]; rfl
    rw [← Total.map_read _ i hi]
    congr 2
    exact ext_sigma (σ Ω) (by rw [mapTotal_coord, up_sigma, map_one]) (up_sigma hy) ee

private lemma inside (x : (E Ω).space.Arc)
    (hx : (E Ω).space.center x = (0 : T Ω)) : U.contains x := by
  have h0 : (σ Ω).basicOpen.contains (0 : T Ω) :=
    (LineMod.isFrame_field ..).mpr ((tuned.rig Ω).safe _ (by simp))
  have : IsLocalHom (constantCoeff (R := Ω)) := ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
  apply (U.contains_map_local_iff x constantCoeff
    (show _ = algebraMap Ω Ω from RingHom.ext fun _ => constantCoeff_C _)).mp
  change U.contains ((E Ω).space.center x)
  rw [hx,U, Sch.OpenSub.contains_inf]
  refine ⟨h0,?_⟩
  change (σ Ω).basicOpen.contains ((mult Ω 2).onPts Ω 0)
  rwa [mult_pts, smul_zero]

private lemma parameter :
    ∃ (p : (E Ω).space.Param (0 : T Ω)) (h : U.contains p.arc),
      (here (θ Ω)).val p.arc h = X^2 := by
  have ord : (θ Ω).order (0 : T Ω) = 2 := order_theta_zero
  have gen (x : T Ω) : (θ Ω).app x ≠ 0 ∨ ((σ Ω).pow 1).app x ≠ 0 := by
    rw [← Section.order_eq_zero, ← Section.order_eq_zero, Section.order_pow]
    rcases eq_or_ne x 0 with rfl|hx
    · right
      rw [Nat.cast_one, one_mul, Section.order_eq_zero]
      exact (tuned.rig Ω).safe _ (by simp)
    · exact .inl (order_theta hx)
  obtain ⟨p,d,h,h'⟩ := radical (by rw [degree_V]; decide) gen _ ord
  let v : (L Ω ^ 1).Total C := ⟨p.arc,d⟩
  refine ⟨p, inside _ p.center, ?_⟩
  let u := base _ (inside _ p.center)
  have hu : (u.pow 1).coord ((σ Ω).pow 1) = 1 := by
    change u.read _ = _
    rw [Total.read_pow, show u.coord (σ Ω) = 1 from base_sigma _,one_pow]
  have eq : u.pow 1 = v := ext_sigma _ hu h' rfl
  change (u.pow 1).coord _ = _
  rw [eq]
  exact h

private lemma jets (p : (E Ω).space.Param (0 : T Ω)) (h : U.contains p.arc)
    (hsq : (here (θ Ω)).val p.arc h = X^2) :
    constantCoeff ((here (τ Ω)).val p.arc h) = 0 ∧
    coeff 1 ((here (τ Ω)).val p.arc h) ≠ 0 ∧
    coeff 1 ((there (τ Ω)).val p.arc h) ≠ 0 ∧
    (∀ i < 2, coeff i ((there (θ Ω)).val p.arc h) = 0) ∧
    coeff 2 ((there (θ Ω)).val p.arc h) = 4 := by
  let u := base _ h
  have ord : ((here (τ Ω)).val p.arc h).order = 1 :=
    ((τ Ω).order_param p (u.pow 2).frame).symm.trans (tuned.rig Ω).tau
  rw [order_eq] at ord
  have c : constantCoeff ((here (τ Ω)).val p.arc h) = 0 := by
    simpa using ord.2 0 (by decide)
  have d := ord.1 1 rfl
  have hc := inside _ (center_double (G := (E Ω).toGS) p.center)
  have dbl {n} (s : V Ω n) : (there s).val p.arc h = (here s).val _ hc := by
    have : up _ h = base _ hc := ext_sigma _ (up_sigma h) (base_sigma hc) rfl
    change (up _ h).read s = _
    rw [this]
    rfl
  rw [dbl, dbl (θ Ω)]
  exact ⟨c, d,
    ne_of_eq_of_ne (Pitch.coeff_one_double (here (τ Ω)) p.center h hc) <| mul_ne_zero (by norm_num) d,
    Pitch.coeff_double p rfl _ _ h hc hsq c d⟩

private def static (c : Ω) : Pitch U where
  val {_} _ {g} _ _ := g c
  transfer _ _ _ hi _ := DFunLike.congr_fun hi c

open Filter

/-- The underlying global radical parameter. -/
structure Root where
  u : (L Ω).Total C
  param : (E Ω).space.Param (0 : T Ω)
  eq_point : u.point = param.arc
  sigma : u.coord (σ Ω) = 1
  theta : u.read (θ Ω) = X^2
  field {n : ℕ} (s : V Ω n) : ∀ᶠ F in atTop, SeriesAtLevel (u.read s) F

lemma cane_pole : Nonempty Root ∧ ∃ q : Pole, 0 ≤ q ∧
    ∀ (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] (i : Ω →+* K) (v : AbsPlace),
      (∀ x, ‖i x‖ = v.abs x) → Nonempty (Cane K (chip q v)) := by
  classical
  obtain ⟨p,h,sq⟩ := parameter
  let c := coeff 1 ((here (τ Ω)).val p.arc h)
  let d := coeff 1 ((there (τ Ω)).val p.arc h)
  obtain ⟨nul, hc, hd, lo, hi⟩ := jets p h sq
  let list : Finset (Pitch U) :=
    {here (τ Ω), there (τ Ω), there (θ Ω), here (stretch Ω),
     static c⁻¹, static d⁻¹, static (4 : Ω)⁻¹}
  have := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton
    (E Ω).space.scheme.hom
  obtain ⟨field,q,hq,vib⟩ := vibrato (E Ω).dim_eq_one h (by decide : 0 < 2) _ sq list
  refine ⟨⟨base _ h,p,rfl,base_sigma h,sq,fun s => field (here s)⟩,q,hq,?_⟩
  intro K _ alg i v hiv
  obtain ⟨cap, disk⟩ := vib i v hiv
  let a := chip q v
  have ha := one_le_chip hq v
  have low (x : Ω) (hx : x ≠ 0) (hm : static x⁻¹ ∈ list) : a⁻¹ ≤ ‖i x‖ := by
    rw [← inv_inv ‖i x‖]
    apply inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr ((map_ne_zero i).mpr hx)))
    simpa [static] using cap _ hm 0

  let : Algebra ℚ K := (i.comp (algebraMap ℚ Ω)).toAlgebra
  rw [Subsingleton.elim alg (inferInstanceAs (Algebra ℚ K))]
  obtain ⟨z⟩ := disk _ le_rfl
  let r := base z.pt z.inside
  let r' := up z.pt z.inside
  let s : (L K).Total (algebraMap K (DiskSeries K a⁻¹)) := ⟨r.point,r.frame⟩
  let t : (L K).Total (algebraMap K (DiskSeries K a⁻¹)) := ⟨r'.point,r'.frame⟩
  have u : (s.read (τ K)).val = _ := z.val h (here (τ Ω))
  have v' : (t.read (θ K)).val = _ := z.val h (there (θ Ω))
  have w : (t.read (τ K)).val = _ := z.val h (there (τ Ω))
  refine ⟨⟨ha, ?_, s, t, rfl, base_sigma z.inside, up_sigma z.inside,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [map_ofNat] using low 4 (by norm_num) (by simp [list])
  · apply DiskSeries.val_injective
    have e : (s.read (θ K)).val = _ := z.val h (here (θ Ω))
    erw [e,sq]
    simp
  · rw [u]
    exact cap _ (by simp [list])
  · erw [u, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, nul, map_zero]
  · rw [u, coeff_map]
    exact low c hc (by simp [list])
  · rw [v']
    exact cap _ (by simp [list])
  · intro j hj
    erw [v', coeff_map, lo j hj, map_zero]
  · erw [v', coeff_map, hi, map_ofNat]
  · rw [w]
    exact cap _ (by simp [list])
  · rw [w, coeff_map]
    exact low d hd (by simp [list])
  · have e : (s.read (stretch K)).val = _ := z.val h (here (stretch Ω))
    rw [e]
    exact cap _ (by simp [list])

theorem canes : (∃ a, Nonempty (Cane ℂ a)) ∧
    (∀ p, ∃ a, Nonempty (Cane (Cp p) a)) ∧
    (∀ᶠ p in cofinite, Nonempty (Cane (Cp p) 1)) := by
  obtain ⟨q,-,h⟩ := cane_pole.2
  constructor
  · let o := PlaceOver.origin (.infinite ratInf)
    obtain ⟨i,hi⟩ := AbsPlace.IsArch.exists_complex o.property
    exact ⟨_,h ℂ i.toRingHom _ hi⟩
  let v (p) := Place.finite (ratPlace p)
  let o (p) := PlaceOver.origin (v p)
  have hp (p) : Nonempty (Cane (Cp p) (chip q (o p).val)) := by
    obtain ⟨i,hi⟩ := AbsPlace.exists_padic (o p).property (Cp p)
    exact h _ i.toRingHom _ hi
  refine ⟨fun p => ⟨_,hp p⟩, ?_⟩
  have inj : Function.Injective v := fun _ _ e => Place.finite.inj e
  filter_upwards [inj.tendsto_cofinite q.finite_baseSupport.compl_mem_cofinite] with p hx
  have n : q (.inl (o p).val) = 0 := by
    by_contra hne
    exact hx ((o p).property ▸ Pole.mem_baseSupport hne)
  simpa only [chip,n,Real.exp_zero] using hp p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed
