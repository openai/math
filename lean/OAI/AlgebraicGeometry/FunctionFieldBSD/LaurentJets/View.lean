module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Principal
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MarkDivisor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.AtMark
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafTwist

/-!
# Looking at numerators in the jet chart

Coordinate expansion is exact modulo powers of the denominator.
We express this by looking at the expanded Laurent fraction and asking
whether it's vertical.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}



open Scheme Jet Matrix Filter

private lemma approx_pi {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] {I : Type*}
    {f : R →+* S} {g : M →ₛₗ[f] (I → S)} (h : IsBC f g) {t : S}
    (approx : ∀ b : S, ∃ a, t ∣ b - f a)
    (v : I → S) : ∃ x, ∀ i, t ∣ g x i - v i := by
  induction v using h.induction with
  | smul b x =>
    obtain ⟨a,ha⟩ := approx b
    exact ⟨a • x, fun i ↦ by
      rw [LinearMap.map_smulₛₗ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        dvd_sub_comm, ← sub_mul]
      exact dvd_mul_of_dvd_left ha _⟩
  | add v w hv hw =>
    obtain ⟨x,hx⟩ := hv
    obtain ⟨y,hy⟩ := hw
    refine ⟨x+y, fun i ↦ ?_⟩
    rw [map_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact dvd_add (hx i) (hy i)

variable {I : Type} [Fintype I] [DecidableEq I] {E : (P.D n).TB I}

omit [IsAlgClosed k] in
private lemma at_strict (he : E.Neutral) (p : (P.D n).GeomPt)
    (a : (P.D n).𝒪 p.center) (v : E.sheaf.Raw)
    (hv : ∀ i, p.ofOs a ∣ p.r0 (E.coord v i)) :
    ∃ w, a • w = v p.center := by
  have h := ((he.bc p).ff_range_iff (he.bc p) p.faithfullyFlat_ofOs
    (LinearMap.lsmul _ _ a) (LinearMap.lsmul _ _ (p.ofOs a))
    (fun x ↦ by
      simpa only [LinearMap.lsmul_apply] using ((E.coords.stalk p).map_smulₛₗ a x).symm)
    (v p.center)).mp (by
      choose u hu using hv
      exact ⟨u, by rw [LinearMap.lsmul_apply, ← E.coords.eval_raw]; exact (funext hu).symm⟩)
  simpa only [LinearMap.lsmul_apply] using h

variable [ExpansionLaw]

variable (E) in
/-- View of a raw numerator: its Laurent expansion after dividing by the
denominator. -/
@[no_expose] def view (j : ℕ) : E.sheaf.Raw →+ (I → Jet k (Mark d) n) where
  toFun v i := ((prodAxis_isUnit.pow j).unit⁻¹).val * P.expn n (E.coord v i)
  map_zero' := by simp; rfl
  map_add' _ _ := by funext; simp [mul_add]

variable (E) in
lemma mul_view (j) (v : E.sheaf.Raw) (i) :
    prodAxis ^ j * P.view E j v i = P.expn n (E.coord v i) := by
  exact (prodAxis_isUnit.pow j).unit.mul_inv_cancel_left _

variable (E) in
lemma view_eq (j) (v : E.sheaf.Raw) (z) :
    P.view E j v = z ↔ ∀ i, P.expn n (E.coord v i) = prodAxis ^ j * z i := by
  simp_rw [← mul_view _ _ j, (prodAxis_isUnit.pow j).mul_right_inj, funext_iff]

variable (E) in
lemma view_raise (j i) (v : E.sheaf.Raw) :
    P.view E (i+j) (P.denom n i • v) = P.view E j v := by
  rw [view_eq]
  intro r
  rw [LinearMap.map_smulₛₗ, Pi.smul_apply, smul_eq_mul, map_mul, denom, map_pow,
    map_pow, expn_pole, pow_add, mul_assoc, mul_view]

lemma divisible_of_vertical (he : E.Neutral) {j} {v : E.sheaf.Raw}
    (hv : P.view E j v ∈ vertical) : ∃ w, P.denom n j • w = v := by
  have l (x : P.D n) : ∃ w, P.denom n j x • w = v x := by
    have hn := P.pos_of_D x
    by_cases hx : ∀ s, x ≠ P.pointD hn s
    · exact (P.unit_denom hn j x hx).smul_bijective.2 _
    obtain ⟨s,e⟩ := not_forall.mp hx
    rw [not_not.mp e, ← P.ptD_center]
    apply at_strict P he
    intro i
    have vert : (P.expn n (E.coord v i)).Vert j := by
      rw [← P.mul_view _ j, vert_prodAxis_pow_mul, sub_self]
      exact mem_vertical.mp hv i
    refine dvd_trans ?_ ((P.vert_spot_expn_iff hn s _ j).mp (vert.spot s))
    rw [← eval_rawR0, denom, map_pow, pole_rawR0, map_pow, map_mul]
    apply pow_dvd_pow_of_dvd
    rcases s with ⟨_ | _,p⟩
    · exact (mul_dvd_mul (dvd_refl _) ((P.unit_ptD_axisR0 hn _ (by simp)).dvd
        (a := 1))).trans (by rw [mul_one])
    · exact (mul_dvd_mul ((P.unit_ptD_axisR0 hn _ (by simp)).dvd (a := 1)) (dvd_refl _)).trans
        (by rw [one_mul])
  choose w hw using l
  exact ⟨w,funext hw⟩

variable (E) in
lemma view_vertical (j) (w : E.sheaf.Raw) :
    P.view E j (P.denom n j • w) ∈ vertical := by
  rw [show P.view E j (P.denom n j • w) = P.view E 0 w from P.view_raise E 0 j w]
  refine mem_vertical.mpr fun i ↦ ?_
  simpa [← P.mul_view _ 0] using P.vert_expn (E.coord w i)

private lemma approx_mark (he : E.Neutral) (hn : 0 < n)
    {t : I → Jet k (Mark d) n} (ht : ∀ i, (t i).Vert 0) (s : Mark d) (j : ℕ) :
    let p := P.ptD hn s
    ∃ w, ∀ v : E.sheaf.Raw, v p.center = w →
      ∀ i, (spot s (P.expn n (E.coord v i) - t i)).Vert j := by
  intro p
  choose b hb using fun i ↦ P.exists_lift_mark hn s j ((ht i).spot s)
  obtain ⟨w,hw⟩ := approx_pi (he.bc p) (P.strict_dense hn s j) b
  refine ⟨w, fun v hv i ↦ ?_⟩
  rw [map_sub, hb]
  have eq : p.r0 (E.coord v i) = E.coords.stalk p (v p.center) i :=
    congrFun (E.coords.eval_raw p v) i
  rw [eq, hv]
  exact hw i

lemma exists_view (he : E.Neutral) (z : I → Jet k (Mark d) n) :
    ∃ j v, P.view E j v - z ∈ vertical := by
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨0,0, mem_vertical.mpr fun i ↦ ?_⟩
    rw [Jet.eq_of_zero_width ((P.view E 0 0 - z) i) 0]; exact Bound.zero
  have ev : ∀ᶠ j : ℕ in atTop, ∀ i, (prodAxis ^ j * z i).Vert 0 := by
    rw [eventually_all]
    intro i
    obtain ⟨m,hm⟩ := exists_vert (z i)
    filter_upwards [eventually_ge_atTop (-m).toNat] with j hj
    rw [vert_prodAxis_pow_mul]; exact hm.mono (by omega)
  obtain ⟨j,hj⟩ := ev.exists
  choose w hw using fun s ↦ approx_mark P he hn hj s j
  have hi : Function.Injective (fun s ↦ (P.ptD hn s).center) := by
    simp_rw [P.ptD_center]
    exact P.pointD_injective hn
  obtain ⟨v,hv⟩ := lift_pi (A := E.sheaf.stalk) hi w
  refine ⟨j,v, mem_vertical.mpr fun i ↦ ?_⟩
  rw [← sub_self (j:ℤ), ← vert_prodAxis_pow_mul, Pi.sub_apply, mul_sub, mul_view]
  exact bound_iff_spot.mpr fun s ↦ hw s v (hv s) i

lemma view_hom {J : Type} [Fintype J] [DecidableEq J] {F : (P.D n).TB J}
    (he : E.Neutral) (hf : F.Neutral) {A} (g : E.Hom F A) (j v) :
    P.view F j (g.sheaf.rawMap v) = A.map (P.expn n) *ᵥ P.view E j v := by
  rw [view_eq, g.coord_sheaf he hf]
  intro i
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_mul, mul_left_comm (prodAxis ^ j), mul_view, Matrix.map_apply]

lemma view_tilt (he : E.Neutral) {q m : ℕ} [NeZero q] (T : P.Tilt q)
    (o : T.Over) (h : m ≤ q*n) (j v) :
    P.view (E.pull (T.onD h)) (q*j) ((E.pullSheafMap (T.onD h)).rawMap v) =
      inflate q h ∘ P.view E j v := by
  rw [view_eq, he.coord_pull]
  intro i
  rw [Function.comp_apply, Function.comp_apply, P.expn_tilt T o, ← P.mul_view _ j,
    map_mul, map_pow, T.inflate_prodAxis o, ← pow_mul]

variable (E) in
lemma view_scalar (j) (a : k) (v) :
    P.view E j ((fun x ↦ (P.baseD n).spSections a x () : (P.D n).𝒪.Raw) • v)
      = a • P.view E j v := by
  rw [view_eq, LinearMap.map_smulₛₗ]
  intro i
  change P.expn n ((P.baseD n).spR0 a * _) = _ * (a • _)
  rw [map_mul, expn_spR0, Algebra.smul_def, mul_left_comm (prodAxis ^ j), mul_view]

lemma mer_of_global (he : E.Neutral) {j} {v}
    (hv : (E.sheaf.twist (P.poleLine n j)).sheets.Global v) :
    P.view E j v ∈ P.mer E :=
  P.mem_mer_iff.mpr ⟨j,E.coord v,(he.rep.twist _).reg_iff.mpr hv,
    fun i ↦ (P.mul_view E j v i).symm⟩

lemma eventually_global_of_mer (he : E.Neutral) {z} (hz : z ∈ P.mer E) :
    ∀ᶠ j in atTop, ∃ v, (E.sheaf.twist (P.poleLine n j)).sheets.Global v ∧ P.view E j v = z := by
  filter_upwards [P.eventually_of_mer hz] with j hj
  obtain ⟨r,hr,h⟩ := hj
  obtain ⟨s,rfl⟩ := (he.rep.twist _).lift_section hr
  exact ⟨_,s.isGlobal,(P.view_eq ..).mpr h⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
