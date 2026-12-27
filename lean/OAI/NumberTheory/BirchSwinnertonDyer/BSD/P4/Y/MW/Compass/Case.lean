module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Scroll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.BG.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed.Cane
import Mathlib.LinearAlgebra.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Order
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo

/-!
# Pencil coordinates and global jet readings

Write a section as a sum of fixed splitting generators times binary
forms in the two pencil sections. `scores` gives coordinates with sup
norm bounds in which each jet reading is a scaled linear form.
-/
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Y.MW.Compass
open Common LineBundle P2 Filter

section
variable (M : Dyad) (K : Type)

section
variable [Field K] [Algebra ℚ K]

variable {K} in
abbrev up (S : ℕ) :
    (((L K)^(M.m^2))^S).Section ≃ₗ[K] Work M K S :=
  (Iso.powMul (L K) (M.m^2) S).sections

abbrev X : Curve Ω where
  toSch := (E Ω).space
  isCurve := inferInstance

abbrev x : V K (M.m^2) := zoom M.m (θ K)

abbrev y : V K (M.m^2) := zoom M.m ((σ K).pow 1)

lemma safe [IsAlgClosed K] (p : T K) (h : IsOfFinAddOrder (M.m • p)) :
    (y M K).app p ≠ 0 := by
  rw [y, ← Section.order_eq_zero, order_zoom M.m_pos, Section.order_pow]
  rw [Section.order_eq_zero.mpr ((tuned.rig K).safe _ h), mul_zero]

lemma gen [IsAlgClosed K] (p : T K) :
    (x M K).app p ≠ 0 ∨ (y M K).app p ≠ 0 := by
  by_cases h : M.m • p = 0
  · exact .inr (safe M K p (by simp [h]))
  left
  rw [x, ← Section.order_eq_zero, order_zoom M.m_pos, order_theta h]

abbrev Chest := GPencilData X _ (x M Ω) (y M Ω)

lemma chest : Nonempty (Chest M) := by
  apply GPencilData.exists _ _ _ _ _ (gen M Ω)
  rw [degree_V]
  have := M.m_pos
  positivity

variable {M}

def pipe (G : Chest M) : Pipe M where
  P := G.P
  fit := by exact G.isGeom.fit
  coded := G.coded
  pts := G.points
  degree := by exact_mod_cast G.deg_eq.trans (degree_V ..)

end

variable {K} [NontriviallyNormedField K] [Venue K]

section
variable [Algebra ℚ K]

private abbrev At (M : Dyad) (K : Type) [Field K] [Algebra ℚ K] :=
  ((L K) ^ (M.m^2)).Total (algebraMap K K)

private lemma cost (u : At M K) :
    ∃ r : ℝ, 0 < r ∧
      (∀ s, sz s u.point = ‖u.coord s‖ * r) ∧
      (∀ {S} s, sz (up M S s) u.point = ‖u.read s‖ * r ^ S) := by
  let v : (L K).Total (algebraMap K K) := ⟨u.point,Classical.ofNonempty⟩
  obtain ⟨a,ha,h⟩ := (tuned.tight K).receipt v
  let b := (v.pow (M.m^2)).frame.ratio u.frame
  have e : b • u = v.pow (M.m^2) :=
    congrArg (TotalRaw.mk _) (LineMod.Frame.ratio_smul ..)
  have hb : 0 < ‖(↑(b⁻¹) : K)‖ := norm_pos_iff.mpr (b⁻¹).ne_zero
  refine ⟨_, mul_pos hb (pow_pos ha (M.m^2)), fun s => ?_, fun s => ?_⟩
  · refine (h s).trans ?_
    rw [Total.read_eq, ← e, Total.smul_coord, norm_mul]
    ring
  · refine (h _).trans ?_
    rw [up, Total.read_powMul, ← e, Total.smul_read, norm_mul, norm_pow]
    ring

private def price (p : T K) := max (sz (x M K) p) (sz (y M K) p)

private lemma price_ok {b} (h : Cap K b) (p : T K) :
    price M p ∈ Set.Icc b⁻¹ b := by
  rw [price, x, y, (tuned.tight K).zoom, (tuned.tight K).zoom]
  exact ⟨h.low _, max_le (h.high _) (h.stamp_le _)⟩

private def Normal (u : At M K) :=
  max ‖u.coord (x M K)‖ ‖u.coord (y M K)‖ = 1

private lemma receipt {u : At M K} (hu : Normal M u) {S} (s) :
    sz (up M S s) u.point = ‖u.read s‖ * price M u.point ^ S := by
  obtain ⟨r,hr,c,h⟩ := cost M u
  rw [price,c,c, ← max_mul_of_nonneg _ _ hr.le, hu, one_mul, h]

private lemma pick {b} (h : Cap K b) (p : T K) :
    ∃ u : At M K, u.point = p ∧ Normal M u := by
  have hp := (inv_pos.mpr (one_pos.trans_le h.one_le)).trans_le (price_ok M h p).1
  obtain ⟨s,e⟩ : ∃ s : V K (M.m^2), price M p = sz s p :=
    (max_choice ..).elim (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)
  have sp : s.SpansAt p := (s.spansAt_field p).mpr ((sz_eq_zero s p).not.mp (hp.trans_eq e).ne')
  refine ⟨sp.total,rfl,?_⟩
  obtain ⟨r,hr,c,-⟩ := cost M sp.total
  apply mul_right_cancel₀ hr.ne'
  rw [max_mul_of_nonneg _ _ hr.le, ← c, ← c]
  refine e.trans ((c s).trans ?_)
  rw [sp.coord, norm_one]

end

variable {M} (G : Chest M) (e : Ω →+* K)

/-- Budget for both comparisons: canonical with pencil sup,
and pencil sup with monomial coefficients. -/
def Tariff [Algebra ℚ K] (b : ℝ) (S : ℕ) : Prop :=
  Cap K b ∧ BG.Compare G e S (b^S)

lemma lens {b S} :
    letI := (e.comp (algebraMap ℚ Ω)).toAlgebra
    Tariff G e b S → ∃ l : (pipe G).Lens e b S, l.view =
      (G.sectionsBC e S).trans (up M S) := by
  let := (e.comp (algebraMap ℚ Ω)).toAlgebra
  rintro ⟨h,f⟩
  let v := G.sectionsBC e S
  have hb := h.one_le
  have hb' := one_pos.trans_le hb
  have pb (A : ℝ) (hA : 0 ≤ A) : b^S * (b^S * A) ≤ (b^4)^S * A := by
    rw [← mul_assoc, ← mul_pow, ← sq]
    gcongr
    norm_num
  refine ⟨⟨v.trans (up M S), fun a p => ?_, fun {a C} ha => ?_, fun p n a => ?_⟩,rfl⟩
  · obtain ⟨u,rfl,hu⟩ := pick M h p
    have hr := (f a).1 u hu
    change sz (up M S (v a)) _ ≤ _
    rw [receipt M hu, mul_comm]
    apply le_trans _ (pb _ (norm_nonneg _))
    have hu' := price_ok M h u.point
    exact mul_le_mul (pow_le_pow_left₀ ((inv_pos.mpr hb').le.trans hu'.1) hu'.2 _)
      hr (norm_nonneg _) (by positivity)
  · have hC := (sz_nonneg _ _).trans (ha 0)
    apply le_trans _ (pb _ hC)
    refine (f a).2 _ (by positivity) (fun (u : At M K) hu => ?_)
    rw [← inv_mul_le_iff₀ (by positivity), mul_comm, ← inv_pow]
    have hv : sz (up M S (v a)) u.point ≤ C := ha _
    rw [receipt M (show Normal M u from hu)] at hv
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (price_ok M h _).1 _) (norm_nonneg _)).trans hv
  · change _ ≤ (up M S (v a)).order _ ↔ _
    rw [up, Iso.order_sections]
    exact G.le_order_sectionsBC_iff e p S a n

private lemma fibers (p : (X.bc e).pts K) :
    ((x M Ω).bc e).app p ≠ 0 ∨ ((y M Ω).bc e).app p ≠ 0 := by
  let k := (e.comp (algebraMap ℚ Ω)).toAlgebra
  exact gen M K p

lemma tariff [Algebra ℚ K] {b} (hb : 1 < b) (h : Cap K b) :
    ∀ᶠ S in atTop, Tariff G e b S := by
  cases ‹Venue K›
  · filter_upwards [BG.at_infinity G e (fibers e) (by simp) hb] with S hg
    exact ⟨h,hg⟩
  · obtain ⟨A,hA⟩ := BG.at_finite G e (fibers e)
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb).eventually
      (eventually_ge_atTop A)] with S hg
    exact ⟨h,hA _ hg S⟩

private lemma integral {F : Type} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F]
    {S : Set F} (h : S.Finite) :
    ∀ᶠ p in cofinite, ∀ (e : F →+* Cp p), ∀ x ∈ S, ‖e x‖ ≤ 1 := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have := Algebra.IsAlgebraic.trans ℤ ℚ F
  obtain ⟨d,hd,hx⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ h.toFinset
  have : ∀ᶠ p : Nat.Primes in cofinite, ‖algebraMap ℚ ℚ_[p] d‖ = 1 :=
    FPlace.eventually_norm_eq_one (show (d : ℚ) ≠ 0 by exact_mod_cast hd)
  filter_upwards [this] with p hp e x hm
  let := Ring.toIntAlgebra (Cp p)
  have hi := norm_le_one_of_integral_int ((hx x (by simpa)).map e.toIntAlgHom)
  rw [map_intCast] at hp
  have hp' : ‖(d : Cp p)‖ = 1 := by
    rw [← map_intCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap',hp]
  change ‖e (d • x)‖ ≤ 1 at hi
  rwa [zsmul_eq_mul,map_mul,map_intCast,norm_mul,hp',one_mul] at hi

lemma cheap : ∀ᶠ p in cofinite, ∀ (e : Ω →+* Cp p) b, 1 ≤ b → ∀ S, Tariff G e b S := by
  obtain ⟨A,hA,h⟩ := BG.integral G
  have hi : ∀ᶠ p in cofinite, ∀ (e : Ω →+* Cp p), ∀ x ∈ A, ‖e x‖ ≤ 1 := by
    let : Algebra ℚ Ω := AlgebraicClosure.instAlgebra ℚ
    exact integral hA
  filter_upwards [hi,tuned.good] with p hp hc e b hb S
  refine ⟨hc.mono hb, fun a => ?_⟩
  obtain ⟨f,g⟩ := h e (hp e) (fibers e) S a
  have := one_le_pow₀ (n := S) hb
  exact ⟨fun u hu => (f u hu).trans (by gcongr),
    fun C hC ha => (g C hC ha).trans (by gcongr)⟩

end

/-!
## Global jet columns

In the radical parameter and normalized shift, the column readings
are defined over a fixed number field. Local lenses and local
disks recover them up to units and a uniform rescaling.
-/

open PowerSeries
set_option maxHeartbeats 40000

variable (r : Reed.Root) {K : Type} [NontriviallyNormedField K] [Venue K]

private lemma reparam [Algebra ℚ K] (D : Bud K)
    (p : (E K).space.Param (0 : T K)) (v : (L K).Total C) (eq : p.arc = v.point)
    (hv : v.coord (σ K) = 1) (hq : v.read (θ K) = PowerSeries.X ^ 2) :
    ∃ t : K, ‖t‖ = ‖D.δ‖ ∧ ∀ {n} (s : V K n),
      (D.frame.read s).val = rescale t (v.read s) := by
  -- Arc of the disk, as in Tape
  let f : DiskSeries K D.r →ₐ[K] K⟦X⟧ := DiskSeries.val
  have e : f.toRingHom.comp (algebraMap K _) = C := RingHom.ext f.commutes
  let u := (L K).mapTotal f.toRingHom e D.frame
  have cent : (E K).space.center u.point = (0 : T K) := by
    rw [← D.put_zero, ← D.eval 0 (by simp), Sch.center]
    change (E K).space.map _ _ ((E K).space.map f.toRingHom e _) = _
    rw [Sch.map_map]
    have h0 : ‖(0:K)‖ < D.r := lt_of_le_of_lt (by simp) D.wide
    exact (E K).space.map_congr (RingHom.ext fun a => (DiskSeries.eval_at_zero a h0).symm) _
  have hu : u.coord (σ K) = 1 := (mapTotal_coord ..).trans (by rw [D.sigma,map_one])
  have := Sch.smooth_dim_curve (E K).space
  obtain ⟨a,ha,h⟩ := (p.solve _ cent).exists
  rw [eq] at h
  let g := Sch.changeVar ha
  have eg : g.toRingHom.comp C = C := RingHom.ext g.commutes
  have vu : (L K).mapTotal g.toRingHom eg v = u :=
    Reed.ext_sigma _ (by rw [mapTotal_coord,hv,map_one]) hu h
  have cv {n} (s : V K n) : (D.frame.read s).val = g (v.read s) := by
    change f.toRingHom _ = _
    rw [← D.frame.map_read _ e]
    change u.read _ = _
    rw [← vu, Total.map_read]
    rfl
  have q := cv (θ K)
  rw [D.theta,hq,map_pow,map_pow,map_smul,DiskSeries.val_X,show g PowerSeries.X = a from substAlgHom_X ha] at q
  obtain ⟨t,ht,he⟩ : ∃ t : K, ‖t‖ = ‖D.δ‖ ∧ a = t • PowerSeries.X := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp q.symm with q|q
    · exact ⟨_,rfl,q⟩
    · exact ⟨-D.δ,norm_neg _, by rwa [neg_smul]⟩
  refine ⟨t,ht,fun s => ?_⟩
  rw [cv,rescale_eq_subst,← he]
  unfold g Sch.changeVar
  rw [coe_substAlgHom]

private lemma rescaled (e : Ω →+* K) :
    letI := (e.comp (algebraMap ℚ Ω)).toAlgebra
    ∀ D : Bud K, ∃ t : K, ‖t‖ = ‖D.δ‖ ∧ ∀ {n} (s : V Ω n) j,
      coeff j (D.frame.read (s.bc e)).val = t^j * e (coeff j (r.u.read s)) := by
  let := (e.comp (algebraMap ℚ Ω)).toAlgebra
  intro D
  have eg : (PowerSeries.map e).comp C = C.comp e := RingHom.ext (map_C e)
  let v0 := (L Ω).mapTotal _ eg r.u
  let v : (L K).Total C := ⟨v0.point,v0.frame⟩
  have cv {n} (s : V Ω n) : v.read (s.bc e) = PowerSeries.map e (r.u.read s) := r.u.map_read _ eg s
  have hv : v.coord (σ K) = 1 :=
    (mapTotal_coord r.u _ eg (σ Ω)).trans (by rw [r.sigma,map_one])
  have hq : v.read (θ K) = PowerSeries.X ^ 2 := (cv (θ Ω)).trans (by rw [r.theta,map_pow,map_X])
  have hp : ∃ p : (E K).space.Param (liftT e 0), p.arc = v.point := by
    refine ⟨r.param.bc e, ?_⟩
    rw [Sch.Param.arc_bc, ← r.eq_point]
    rfl
  rw [map_zero] at hp
  obtain ⟨p,eq⟩ := hp
  obtain ⟨t,ht,h⟩ := reparam D p v eq hv hq
  exact ⟨t,ht,fun s j => by rw [h,cv,coeff_rescale, coeff_map]⟩

variable {M : Dyad} {I : Type} (G : Chest M) (R : Grid M Ω I)
    {S : ℕ}

section
variable {z : T Ω} (v : Shift (M.m ^ 2) z)

private lemma step (s : (((L Ω)^(M.m^2))^S).Section) :
    shift (v.raise S) (up M S s) =
      up M S ((v.pow S).sections (s.pull ((E Ω).translate z))) := by
  let a := Iso.powMul (L Ω) (M.m^2) S
  let f := (E Ω).translate z
  change up M S ((v.pow S).sections ((a.symm.sections (a.sections s)).pull f)) = _
  rw [show a.symm.sections = a.sections.symm from rfl,LinearEquiv.symm_apply_apply]

private def col (m : G.P.HMon S) :=
  r.u.read (shift (v.raise S) (up M S (G.basis S m)))

private lemma finite :
    ∀ᶠ F in atTop, ∀ S (m : G.P.HMon S), SeriesAtLevel (col r G v m) F := by
  obtain ⟨w,hw⟩ := v.total.surjective (r.u.pow (M.m^2))
  let a := (E Ω).translate z
  let u := Total.ofPull a w
  have f {S} (s : (((L Ω)^(M.m^2))^S).Section) :
      r.u.read (shift (v.raise S) (up M S s)) = u.read s := by
    rw [step,up,Total.read_powMul, ← hw,Total.iso_read]
    exact Total.read_pull ..
  have h {S} (s : (((L Ω)^(M.m^2))^S).Section) :
      ∀ᶠ F in atTop, SeriesAtLevel (u.read s) F := by
    rw [← f]
    exact r.field _
  have h' (s : V Ω (M.m^2)) :
      ∀ᶠ F in atTop, SeriesAtLevel (u.coord s) F := by
    simpa using h (s.pow 1)
  filter_upwards [h' (x M Ω), h' (y M Ω),
      eventually_all.mpr (fun g => h (G.split g))] with F hx hy hg S m
  rw [col,f,G.read_basis]
  exact ((hg _).mul (hx.pow _)).mul (hy.pow _)

end

private lemma unit_ratio [Algebra ℚ K] {n} {z : T K} {u v : Shift n z}
    (hu : Same u) (hv : Same v) :
    ∃ c : K, ‖c‖ = 1 ∧ ∀ s, shift u s = c • shift v s := by
  let f := ((shiftEquiv v).symm.trans (shiftEquiv u)).toLinearMap
  have hf (s) : f (shift v s) = shift u s :=
    congrArg (shiftEquiv u) ((shiftEquiv v).symm_apply_apply s)
  have dep (s) : ¬ LinearIndependent K ![s, f s] := by
    intro h
    have hs : s ≠ 0 := h.ne_zero 0
    obtain ⟨t,rfl⟩ : ∃ t, shift v t = s := (shiftEquiv v).surjective s
    rw [hf] at h
    obtain ⟨c,hc⟩ := proportional hs (t := shift u t) (fun y => by rw [order_shift,order_shift])
    exact (LinearIndependent.pair_iff' hs).mp h c hc
  obtain ⟨c,hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent dep
  have h (s) : shift u s = c • shift v s := by rw [← hf,hc]; rfl
  refine ⟨c,?_,h⟩
  have hr := hu ((σ K).pow n) (-z)
  rwa [h,sz_smul,hv _ _,neg_add_cancel,sz_sigma_pow,stamp_zero,one_pow,mul_one] at hr

variable [Fintype I] (v : ∀ i, Shift (M.m^2) (R.p i))

private def scroll : Scroll (pipe G) R where
  row S i j m := coeff j (col r G (v i) m) / (M.m : Ω)^j
  field := by
    filter_upwards [eventually_all.mpr (fun i => finite r G (v i))] with F h S i j m
    exact div_mem (h i S m j) (pow_mem (natCast_mem ..) _)

private lemma visible [k : Algebra ℚ K] (e : Ω →+* K) {b : ℝ} (h : Tariff G e b S)
    (beam : letI := (e.comp (algebraMap ℚ Ω)).toAlgebra
            ∀ i, ∃ w : Shift (M.m^2*S) (liftT e (R.p i)), Same w ∧
              ∀ s, (shift ((v i).raise S) s).bc e = shift w (s.bc e)) :
    (scroll r G R v).Visible e b S := by
  let k' := (e.comp (algebraMap ℚ Ω)).toAlgebra
  obtain rfl : k = k' := Subsingleton.elim ..
  obtain ⟨l,hl⟩ := lens G e h
  refine ⟨l, fun D i => ?_⟩
  obtain ⟨t,ht,cv⟩ := rescaled r e D
  obtain ⟨w,hw,bc⟩ := beam i
  obtain ⟨c,hc,hcw⟩ := unit_ratio ((R.map e).same i (dvd_mul_right _ S)).choose_spec hw
  refine ⟨c,M.m * t,hc,by rw [norm_mul,ht,norm_mul],fun j f => ?_⟩
  rw [hl]
  change G.P.HMon S → K at f
  change Pad.note D _ i j (up M S (G.sectionsBC e S f)) = _
  rw [GPencilData.sectionsBC_apply,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [GPencilData.basisBC_apply,map_smul,map_smul,smul_eq_mul]
  let s : Work M Ω S := up M S (G.basis S m)
  have arm : Pad.arm (R.map e) S i (s.bc e) = c • (shift ((v i).raise S) s).bc e := by
    rw [bc]; exact hcw _
  have voice :
      D.frame.read (Pad.arm (R.map e) S i (s.bc e)) =
        c • D.frame.read ((shift ((v i).raise S) s).bc e) := by
    rw [arm,Total.read_smul,Algebra.smul_def]
  change f m * coeff j (D.frame.read (Pad.arm (R.map e) S i (s.bc e))).val =
    _ * (e (coeff j (r.u.read (shift ((v i).raise S) s)) / (M.m : Ω)^j) * f m)
  rw [voice,map_smul,map_smul,cv,map_div₀,map_pow,map_natCast,mul_pow,smul_eq_mul]
  have hm : (M.m : K)^j ≠ 0 := pow_ne_zero _ (by exact_mod_cast M.m_pos.ne')
  field_simp

end BSD.P4.Y.MW.Compass

namespace BSD.P4.Y.MW.Compass

open Common LineBundle P2 Filter

private lemma keyed {M : Dyad} (G : Chest M) : (pipe G).Keyed where
  lens := by
    intro K _ k _ e b hb hc
    let k' := (e.comp (algebraMap ℚ Ω)).toAlgebra
    obtain rfl : k = k' := Subsingleton.elim ..
    filter_upwards [tariff G e hb hc] with S h
    exact ⟨(lens G e h).choose⟩

public theorem scores : Scores := by
  intro M
  obtain ⟨G⟩ := chest M
  refine ⟨pipe G,keyed G,?_⟩
  intro I _ R
  obtain ⟨r⟩ := Reed.cane_pole.1
  have kill i : (2*M.m^2) • R.p i = 0 := by rw [mul_smul,R.kill,smul_zero]
  choose v hv using fun i => tuned.beamed (kill i)
  refine ⟨scroll r G R v,?_,?_⟩
  · intro K _ _ _ e b hb hc
    filter_upwards [tariff G e hb hc] with S h
    exact visible r G R v e h (fun i => hv i K e S)
  · filter_upwards [cheap G] with p hp e b hb S
    exact visible r G R v e (hp e b hb S) (fun i => hv i _ e S)

end BSD.P4.Y.MW.Compass

end OAI.NumberTheory.BirchSwinnertonDyer
