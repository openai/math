module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer.Radials
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Family
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipEar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Purse

/-!
# Radial primitives for the normal gauge

On the fixed single end with overlap to infinity. In the resonance
case at leading order we need log terms even for the rough bounds.
At deeper orders we need primitives in the log Tate algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

open Filter Neck

variable [Zoom] {w q : ℝ} {x : KV 4} {r : K}
section

/-- The radial domain of the exterior annuli. -/
def seat (w : ℝ) : Set K := {r | 3 ≤ r ∨ High w (r-3)}

theorem seat_pos (hw : 0 ≤ w) (hr : r ∈ seat w) : 0 < r := by
  rcases hr with h|h
  · exact lt_of_lt_of_le (by norm_num) h
  have e := (Shadows.ofNat 3).add (h.mono hw).shadows
  rw [add_sub_cancel, add_zero] at e
  exact e.pos (by norm_num)

theorem seat_up (hr : r ∈ seat w) {s : K} (h : r ≤ s) : s ∈ seat w := by
  rcases hr with g|g
  · exact Or.inl (g.trans h)
  rcases le_total 3 s with g'|g'
  · exact Or.inl g'
  right
  apply g.of_abs_le
  rw [abs_of_nonpos (sub_nonpos.mpr g'), abs_of_nonpos (sub_nonpos.mpr (h.trans g'))]
  exact neg_le_neg (sub_le_sub_right h _)

theorem seat_interval (hr : r ∈ seat w) : Set.uIcc 3 r ⊆ seat w :=
  fun _ h => (min_le_iff.mp h.1).elim (fun g => Or.inl g) (seat_up hr)

theorem seat_near (hr : r ∈ seat w) : NearZ r (seat w) := by
  refine ⟨w, fun y hy => ?_⟩
  rcases hr with g|g
  · exact seat_up (r := 3+(y-r)) (Or.inr (by rw [add_sub_cancel_left]; exact hy)) (by linarith)
  · right
    rw [← sub_add_sub_cancel y r]
    exact (mem_disc.mp hy).add g

theorem srad_seat (hx : x ∈ extAF w) : srad x ∈ seat w := hx

def needle (n : KS2) : KV 4 := ktx 0 n.val

def place (t : K) (n : KS2) (r : K) : KV 4 :=
  t • dt + r • needle n

theorem place_zero (n : KS2) (r : K) : place 0 n r = r • needle n := by
  rw [place, zero_smul, zero_add]

theorem hol_place (t : K) (n : KS2) : Hol (place t n) Set.univ :=
  (Hol.const _).add (Hol.id.smul (.const _))

theorem lifts_place (t : K) (n : KS2) (s : Set K) : LiftsOn (place t n) s :=
  (LiftsOn.const _).add (LiftsOn.id.smul (.const _))

theorem dif_place [ArcTheory] (t : K) (n : KS2) (r : K) :
    difZ (place t n) r 1 = needle n := by
  unfold place
  rw [(HolAt.const _).difZ_add (HolAt.id.smul (.const _)), HolAt.id.difZ_smul (.const _)]
  simp

section
variable [AxK.Theory]

theorem place_eq (t : K) (n : KS2) (r : K) : place t n r = ktx t (r • n.val) := by
  rw [place, dt_eq, needle]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem place_srad (t : K) (n : KS2) (hr : 0 < r) : srad (place t n r) = r := by
  rw [place_eq, srad_ray _ _ _ hr.le]

theorem place_dr (t : K) (n : KS2) (hr : 0 < r) : dr (place t n r) = needle n := by
  rw [dr, place_srad t n hr, place_eq, ksp_ktx, inv_smul_smul₀ hr.ne']
  rfl

theorem place_ext (t : K) (n : KS2) (hw : 0 ≤ w) (hr : r ∈ seat w) : place t n r ∈ extAF w := by
  change srad _ ∈ seat w
  rw [place_srad t n (seat_pos hw hr)]
  exact hr

variable [AFTheory]

theorem as_place (hw : 0 ≤ w) (hx : x ∈ extAF w) :
    ∃ n, needle n = dr x ∧ place (x 0) n (srad x) = x := by
  have hb := beyond hw hx
  have hu := hb.unit
  rw [dr, ktx_dotProduct, zero_mul, zero_add] at hu
  let n : KS2 := ⟨_, hu⟩
  have en : needle n = dr x := rfl
  refine ⟨n, en, ?_⟩
  rw [place, en, ← hb.spatial_x, spatial_vec, add_sub_cancel]

theorem along_srad (hw : 0 ≤ w) (hx : x ∈ extAF w) (hr : r ∈ seat w) :
    srad (r • dr x) = r := by
  obtain ⟨n, e, _⟩ := as_place hw hx
  rw [← e, ← place_zero, place_srad _ _ (seat_pos hw hr)]

theorem along_ext (hw : 0 ≤ w) (hx : x ∈ extAF w) (hr : r ∈ seat w) :
    r • dr x ∈ extAF w := by
  change srad _ ∈ seat w
  rw [along_srad hw hx hr]
  exact hr

end

theorem boxMap_k (a b t : K) : Cart.boxMap a b t = a + (b-a)*t :=
  Cart.coord_boxMap a b t ()

def viaRay (u : K) (x : KV 4) := Cart.boxMap 3 (srad x) u • dr x

section
variable [AxK.Theory] [AFTheory] {y : KV 4} {u : K}

theorem polar_hol (hw : 0 ≤ w) (hx : x ∈ extAF w) :
    Hol srad (discAF w x) ∧ Hol dr (discAF w x) := by
  obtain ⟨s, _, p⟩ := exists_cost hw hx
  rw [discAF_eq p]
  have h := p.low.mono (show -s ≤ w - s by linarith)
  exact ⟨hol_srad h, hol_dr h⟩

theorem high_radius (hw : 0 ≤ w) (hx : x ∈ extAF w) (hy : y ∈ discAF w x) :
    High w ((srad x)⁻¹ * (srad y - srad x)) := by
  obtain ⟨s, _, p⟩ := exists_cost hw hx
  rw [discAF_eq p, mem_disc] at hy
  obtain ⟨t, ht, h⟩ := hy
  exact (p.inv.price.mul (price_srad_sub h)).high (by linarith)

theorem high_angle [ArcTheory] (hw : 0 ≤ w) (hx : x ∈ extAF w) (hy : y ∈ discAF w x) :
    High w (dr y - dr x) := by
  obtain ⟨s, _, p⟩ := exists_cost hw hx
  rw [discAF_eq p] at hy
  have h := disc_anti (show -s ≤ w - s by linarith) hy
  exact ((hol_dr p.low).high_sub_disc (fun z _ => price_dr z) h mem_disc_self
    (mem_disc.mp hy)).mono (by linarith)

theorem viaRay_hol (hw : 0 ≤ w) (hx : x ∈ extAF w) (u : K) : Hol (viaRay u) (discAF w x) := by
  obtain ⟨h, g⟩ := polar_hol hw hx
  unfold viaRay
  simp only [boxMap_k]
  exact ((Hol.const 3).add ((h.sub (.const _)).mul (.const u))).smul g

theorem viaRay_disc [ArcTheory] (hw : 0 ≤ w) (hx : x ∈ extAF w) (hu : u ∈ unitZ.set) :
    viaRay u x ∈ extAF w ∧ Set.MapsTo (viaRay u) (discAF w x) (discAF w (viaRay u x)) := by
  let f y := Cart.boxMap 3 (srad y) u
  have hu' := Cart.mapsTo_boxMap 3 (srad x) hu
  rw [boxZ_set_k] at hu'
  have hr : f x ∈ seat w := seat_interval (srad_seat hx) hu'
  refine ⟨along_ext hw hx hr, fun y hy => ?_⟩
  have hp := seat_pos hw hr
  have hs := srad_pos hw hx
  have p : Price 0 ((f x)⁻¹ * (srad x * u)) := by
    rw [unitZ_set_k] at hu
    refine Price.one.of_le (mul_nonneg (inv_nonneg.mpr hp.le) (mul_nonneg hs.le hu.1)) ?_
    rw [inv_mul_le_iff₀ hp, mul_one]
    dsimp [f]
    rw [boxMap_k]
    linarith [hu.2]
  have h : High w ((f x)⁻¹ * (f y - f x)) := by
    have e : (f x)⁻¹ * (f y - f x) = ((f x)⁻¹ * (srad x * u)) *
        ((srad x)⁻¹ * (srad y - srad x)) := by
      field_simp
      simp only [f, boxMap_k]
      ring
    rw [e]
    exact (p.mul_high (high_radius hw hx hy)).mono (zero_add w).ge
  change High w ((srad (f x • dr x))⁻¹ • (f y • dr y - f x • dr x))
  rw [along_srad hw hx hr, ← sub_add_sub_cancel (f y • dr y) (f x • dr y), ← sub_smul,
    ← smul_sub, smul_add, inv_smul_smul₀ hp.ne', smul_smul]
  exact ((h.smul_price (price_dr y)).mono (add_zero w).ge).add (high_angle hw hx hy)

end

variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  {f : KV 4 → E}

def primitive (f : KV 4 → E) (x : KV 4) : E :=
  ∫ᶻ r in 3..(srad x), f (r • dr x)

section
variable [AxK.Theory]

theorem primitive_sta (f : KV 4 → E) (x) : StationaryAt (primitive f) x := by
  intro t; rw [primitive, primitive, dr_shiftT, srad_shiftT]

variable [AFTheory]

theorem along_box (hw : 0 ≤ w) (hx : x ∈ extAF w) (hr : r ∈ (boxZ 3 (srad x)).set) :
    r • dr x ∈ extAF w := by
  rw [boxZ_set_k] at hr
  exact along_ext hw hx (seat_interval (srad_seat hx) hr)

theorem primitive_parity (hw : 0 ≤ w) (L : E →ₗ[K] E)
    (h : ∀ y ∈ extAF w, f (parity y) = L (f y)) (hx : x ∈ extAF w) :
    primitive f (parity x) = L (primitive f x) := by
  rw [primitive, primitive, map_integralZ, srad_parity, dr_parity]
  exact integralZ_congr fun r hr => by
    rw [← parity_smul, h _ (along_box hw hx hr)]

end

variable [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]

section
variable [AxK.Theory] [AFTheory] [IntegrationTheory]

omit [AFTheory] [IntegrationTheory] in
theorem primitive_face (f : KV 4 → E) (t n) : primitive f (Kin.face t n) = 0 := by
  rw [primitive, face_srad]
  refine (integralZ_congr (g := fun _ => f ((3:K) • dr (Kin.face t n))) ?_).trans ?_
  · rw [boxZ_set_k, Set.uIcc_self]
    rintro _ rfl; rfl
  · rw [integralZ_const_boxZ]
    simp

variable [ArcTheory]

theorem primitive_reg (hw : 0 ≤ w) (hf : RegAF w f) : RegAF w (primitive f) where
  lifts := by
    apply liftsOn_boxZ (.const _) (model_srad.lifts.mono (Set.subset_univ _))
    apply hf.lifts.comp (LiftsOn.id.snd.smul (model_dr.lifts.comp LiftsOn.id.fst ?_)) ?_
    · exact fun _ hz => srad_pos hw hz.1
    · exact fun _ hz => along_box hw hz.1 hz.2
  hol x hx := by
    intro F hF m
    apply arc_boxZ (.const _) ((polar_hol hw hx).1.arc hF m)
    · exact fun _ ht => hf.lifts.comp (LiftsOn.id.smul (.const _))
        (fun _ hr => along_box hw (discAF_subset hw hx (m ht)) hr)
    intro u hu
    obtain ⟨h, h'⟩ := viaRay_disc hw hx hu
    exact (hf.hol _ h).arc ((viaRay_hol hw hx u).arc hF m) (h'.comp m)

theorem primitive_dif (hw : 0 ≤ w) (hf : RegAF w f) (hx : x ∈ extAF w)
    (hs : StationaryAt f x) : difZ (primitive f) x (dr x) = f x := by
  obtain ⟨n, en, ex⟩ := as_place hw hx
  have h := (primitive_reg hw hf).holAt hx
  have near := seat_near (srad_seat hx)
  have e : (fun r => primitive f (place (x 0) n r)) =ᶠ[nhdsZ (srad x)]
      (fun r => ∫ᶻ s in 3..r, f (s • dr x)) := by
    filter_upwards [show seat w ∈ nhdsZ (srad x) from near] with r hr
    rw [primitive, place_srad _ _ (seat_pos hw hr), place_dr _ _ (seat_pos hw hr), en]
  have t := difZ_congr e 1
  have lf : LiftsOn (fun s => f (s • dr x)) (seat w) :=
    hf.lifts.comp (LiftsOn.id.smul (.const _)) (fun _ hr => along_ext hw hx hr)
  have h' : HolAt (primitive f) (place (x 0) n (srad x)) := by rwa [ex]
  rw [h'.difZ_comp (hol_place _ _).atZ_of_univ, dif_place, en, ex,
    (hasDifZ_primitive lf (seat_interval (srad_seat hx)) near).difZ] at t
  rw [t, ← (beyond hw hx).spatial_x, spatial_vec, ← hs (-(x 0)), shiftT_eq_add_smul, neg_smul,
    sub_eq_add_neg]

end

section
variable [IntegrationTheory] [ElemTheory]

private theorem price_from_dlog {f g : K → K} {a b : K} (hab : a < b)
    (hne : ∀ t ∈ Set.Icc a b, t ≠ 0) (hl : LiftsOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Icc a b, HasDifZ f t 1 (g t) ∧ Price q (t*g t)) :
    Price q (f b - f a) := by
  let c := b.log - a.log
  let d := f b - f a
  let F t := c*f t - d*K.log t
  have hF : LiftsOn F (Set.Icc a b) :=
    ((LiftsOn.const _).mul hl).sub ((LiftsOn.const _).mul (LiftsOn.id.log hne))
  obtain ⟨t, ht, h⟩ := mean_valueZ (f' := fun t => c*g t - d*(1/t)) hab hF <| by
    intro x hx
    have hx' := Set.Ioo_subset_Icc_self hx
    exact ((hd x hx').1.const_smul c).sub ((hasDifZ_log (hne _ hx') 1).const_smul d)
  rw [show F b - F a = 0 by dsimp [F, c, d]; ring] at h
  have e := (mul_eq_zero.mp h.symm).resolve_right (sub_ne_zero.mpr hab.ne')
  have ht' := Set.Ioo_subset_Icc_self ht
  have := hne _ ht'
  field_simp at e
  change Price q d
  rw [show d = c*(t*g t) by linear_combination -e]
  exact (((Price.log b).sub (.log a)).mul (hd t ht').2).mono (zero_add q).ge

theorem price_of_dlog {f g : K → E} {a b : K} (hne : ∀ t ∈ Set.uIcc a b, t ≠ 0)
    (hl : LiftsOn f (Set.uIcc a b))
    (hd : ∀ t ∈ Set.uIcc a b, HasDifZ f t 1 (g t) ∧ Price q (t • g t)) :
    Price q (f b - f a) := by
  refine Cart.price_iff.mpr fun i => ?_
  let L := (LinearMap.proj i).comp (Cart.coord (A := E)).toLinearMap
  have l : LiftsOn (fun t => L (f t)) (Set.uIcc a b) := hl.coord.apply i
  have h (t) (ht : t ∈ Set.uIcc a b) :
      HasDifZ (fun t => L (f t)) t 1 (L (g t)) ∧ Price q (t * L (g t)) := by
    obtain ⟨e, p⟩ := hd t ht
    refine ⟨e.linear L, ?_⟩
    rw [← smul_eq_mul, ← L.map_smul]
    exact Cart.price_iff.mp p i
  change Price q (L (f b - f a))
  rw [map_sub]
  rcases lt_trichotomy a b with o|rfl|o
  · rw [Set.uIcc_of_le o.le] at hne l h
    exact price_from_dlog o hne l h
  · rw [sub_self]; exact .zero
  · rw [Set.uIcc_of_ge o.le] at hne l h
    rw [← neg_sub]
    exact (price_from_dlog o hne l h).neg

variable [AxK.Theory] [AFTheory] [ArcTheory] {k : ℤ}

theorem primitive_bound (hw : 0 ≤ w) (hk : -1 ≤ k)
    (hf : Ear w w 1 k f) (hb : BoundAF w 0 (-(k:ℝ)) q f) :
    BoundAF w 0 (-((k+1:ℤ):ℝ)) q (primitive f) := by
  have hr := primitive_reg hw hf.reg
  refine .of_val fun x hx s hp => ?_
  obtain ⟨n, _, ex⟩ := as_place hw hx
  let P := place (x 0) n
  have hl (t) (ht : t ∈ Set.uIcc 3 (srad x)) := seat_interval (srad_seat hx) ht
  have h3 : primitive f (P 3) = 0 := by unfold P; rw [place_eq]; exact primitive_face f _ n
  change P (srad x) = x at ex
  suffices Price (q + (-((k+1:ℤ):ℝ)) * s)
      (primitive f (P (srad x)) - primitive f (P 3)) by rwa [h3, sub_zero, ex] at this
  apply price_of_dlog (f := primitive f ∘ P) (g := f ∘ P)
    (fun _ ht => (seat_pos hw (hl _ ht)).ne')
    (hr.lifts.comp (lifts_place ..) (fun _ ht => place_ext _ _ hw (hl _ ht)))
  intro t ht
  have hpt := seat_pos hw (hl _ ht)
  have hm : P t ∈ extAF w := place_ext _ _ hw (hl _ ht)
  constructor
  · have hd := (hr.holAt hm).difZ_comp (hol_place _ _).atZ_of_univ 1
    have g := ((hr.holAt hm).comp (hol_place _ _).atZ_of_univ).hasDifZ 1
    rwa [hd, dif_place, ← place_dr (x 0) n hpt,
      primitive_dif hw hf.reg hm (hf.sta _ hm)] at g
  · obtain ⟨v, _, pv⟩ := exists_cost hw hm
    have hf' := hb.val hm pv
    rw [place_srad _ _ hpt] at pv
    have pt : Price (-s) t := by
      rcases le_max_iff.mp ht.2 with h|h
      · exact (((Shadows.ofNat 3).price.mono (hp.price.le (srad_low hw hx)))).of_le hpt.le h
      exact hp.price.of_le hpt.le h
    have hv : v ≤ s := neg_le_neg_iff.mp (pt.le pv.low)
    apply (pv.price.smul hf').mono
    push_cast
    have hk' : -(1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

end

variable [TateTheory] [Neck.ExpansionTheory]

/-- Solve `(Euler - k)h = g` at the single end term by term. -/
theorem lift_euler {g : K → E} (hg : Neck.End g) (k : ℤ) :
    ∃ h, Neck.End h ∧ Set.EqOn (fun x => euler h x - (k:K) • h x) g (belt 0) := by
  let c j := unslope ((j:ℤ) - (k:K)) (coeff 0 g j)
  have ok (j : ℤ) : RootOK (j - (k:K)) := by rw [← Int.cast_sub]; exact .intCast _
  have tg := hg.table
  have tc : Table c := by
    obtain ⟨p, hp⟩ := tg.bound
    exact ⟨fun j => (tg.tate j).tate_unslope (ok j), p,
      fun j => (tg.tate j).price_unslope (ok j) (hp j)⟩
  have h := tc.both Gap.zero
  refine ⟨_, h, (h.both_euler.sub (h.const_smul _)).ext hg fun j z hz => ?_⟩
  rcases lt_or_ge j 0 with hj|hj
  · rw [coeff_neg_zero hj, coeff_neg_zero hj]
  have e : coeff 0 (synth 0 c) j = c j := by
    funext t
    by_cases ht : Price 0 t
    · exact tc.coeff_synth Gap.zero (Or.inl hj) ht
    rw [coeff_off ht]; exact (unslope_off ht).symm
  rw [h.both_euler.coeff_sub (h.const_smul _), h.coeff_const_smul, h.coeff_euler j hz, e]
  refine Eq.trans ?_ ((tg.tate j).indicial_unslope (ok j) hz)
  change _ = indicial _ (c j) z
  unfold indicial
  module

variable [ArcTheory]

omit [TateTheory] [Neck.ExpansionTheory] in
theorem dif_pow_inv (n : ℕ) {x : K} (hx : x ≠ 0) :
    HasDifZ (fun y => (y ^ n)⁻¹) x x (-n * (x ^ n)⁻¹) := by
  have h : HolAt (fun y => y ^ n) x := HolAt.id.pow n
  have e : difZ (fun y => y ^ n) x x = n * x ^ n := by
    rw [HolAt.id.difZ_pow, difZ_id]
    cases n with
    | zero => simp
    | succ n => rw [pow_succ, Nat.succ_sub_one, mul_assoc]
  have d := (h.inv (pow_ne_zero n hx)).hasDifZ x
  rw [h.difZ_inv (pow_ne_zero n hx), e] at d
  rw [show -(n:K) * (x ^ n)⁻¹ = -(n * x ^ n) / (x ^ n)^2 by field_simp]
  exact d

variable [NeckTheory] [FamilyTheory]

/-- Single-end closure for primitives when a nonnegative power
renormalization is needed. -/
theorem end_of_euler {f g : K → E} {k : ℤ} (hk : 0 ≤ k)
    (lf : LiftsOn f (belt 0)) (hg : Neck.End g)
    (hd : ∀ x ∈ belt 0, HasDifZ f x x ((x ^ k)⁻¹ • g x)) :
    Neck.End (fun x => x ^ k • f x) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  simp only [zpow_natCast] at hd ⊢
  obtain ⟨h, hh, e⟩ := lift_euler hg n
  let F x := f x - (x^n)⁻¹ • h x
  have lt := (LiftsOn.id.pow n).inv (fun x (hx : x ∈ belt 0) => pow_ne_zero n hx.1.ne')
  have hF : Neck.End F := by
    refine both_of_euler (lf.sub (lt.smul hh.lifts)) ?_ (Both.const Gap.zero 0)
    intro x hx
    have dh : HasDifZ h x x (euler h x) := (hh.holAt hx).hasDifZ x
    have d := (hd x hx).sub ((dif_pow_inv n hx.1.ne').smul dh)
    convert! d using 1
    rw [← e hx]
    push_cast
    module
  refine ((((Both.id Gap.zero).pow n).smul hF).add hh).congr fun x hx => ?_
  dsimp only [F]
  rw [smul_sub, smul_inv_smul₀ (pow_ne_zero n hx.1.ne'), sub_add_cancel]

section
omit [TateTheory] [Neck.ExpansionTheory] [ArcTheory] [NeckTheory] [FamilyTheory]

theorem belt_seat (w : ℝ) {y : K} (hy : y ∈ belt 0) : y⁻¹ ∈ seat w := by
  left
  have h := (Shadows.ofNat 3).mul hy.2.1.shadows
  rw [mul_zero] at h
  rw [← one_div, le_div_iff₀ hy.1]
  exact (h.lt Shadows.one zero_lt_one).le

omit [Prices E] [Arcs E] [Cart E] [Reps E R] [RepsCart E R] in
theorem ray_place [AxK.Theory] (k : ℤ) (f : KV 4 → E) (n : KS2) :
    Ear.ray 1 k f n = fun y => y ^ k • f (place 0 n y⁻¹) := by
  funext y
  rw [Ear.ray, place_eq, one_div, zpow_neg, inv_zpow, inv_inv]

end

variable [AxK.Theory] [AFTheory] [ElemTheory] [IntegrationTheory]

theorem primitive_ear {k : ℤ} (hw : 0 ≤ w) (hk : -1 ≤ k) (hf : Ear w w 1 k f) :
    Ear w w 1 (k+1) (primitive f) := by
  obtain ⟨_, hb⟩ := hf.bounded
  have hr := primitive_reg hw hf.reg
  refine ⟨hr, fun x _ => primitive_sta f x, ⟨_, primitive_bound hw hk hf hb⟩,
    fun n => ?_, fun x hx _ => hr.hol x hx⟩
  have hn := (hf.neck n).neg
  rw [ray_place] at hn ⊢
  have he {y} (hy : y ∈ belt 0) := place_ext 0 n hw (belt_seat w hy)
  have l := (lifts_place 0 n Set.univ).comp
    (LiftsOn.id.inv (fun _ (hy : _ ∈ belt 0) => hy.1.ne')) (fun _ _ => Set.mem_univ _)
  refine end_of_euler (by omega) (hr.lifts.comp l (fun _ => he)) hn fun y hy => ?_
  have hy' := he hy
  have hp := (hol_place 0 n).atZ_of_univ (x := y⁻¹)
  have ht := hr.holAt hy'
  have h := ht.comp hp
  have g := HolAt.id.inv hy.1.ne'
  have e : difZ (fun a : K => a⁻¹) y y = -y⁻¹ := by
    rw [HolAt.id.difZ_inv hy.1.ne', difZ_id]
    field_simp
  have d := (h.comp g).hasDifZ y
  rw [h.difZ_comp g, e, h.difZ_eq_smul, ht.difZ_comp hp, dif_place,
    ← place_dr 0 n (seat_pos hw (belt_seat w hy)), primitive_dif hw hf.reg hy' (hf.sta _ hy')] at d
  rw [smul_neg, smul_smul, zpow_add₀ hy.1.ne', mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (zpow_ne_zero _ hy.1.ne'), mul_one, zpow_one, ← neg_smul]
  exact d

end

/-! ### Priced profile algebra -/

variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Reps E R]

structure Mark (w : ℝ) (k : ℤ) (q : ℝ) (f : KV 4 → E) : Prop where
  width : 0 ≤ w
  ear : Ear w w 1 k f
  bound : BoundAF w 0 (-(k:ℝ)) q f

variable [Cart E] [AddCommGroup R] [Module ℝ R] [RepsCart E R] {j k : ℤ} {p : ℝ}

theorem tuned (hw : 0 ≤ w) : Tuned w w (1:K) := ⟨hw, le_rfl, le_rfl⟩

namespace Mark

variable {f g : KV 4 → E} [AFTheory]

theorem mono (h : Mark w k q f) (hp : p ≤ q) : Mark w k p f :=
  ⟨h.width, h.ear, h.bound.mono hp⟩

theorem more (h : Mark w k q f) (n : ℕ) : BoundAF w n (-(k:ℝ)) (q-n*w) f := by
  simpa only [zero_add] using h.bound.more h.ear.reg h.width n

variable [Tip.EarTheory]

theorem zero (hw : 0 ≤ w) : Mark w k q (fun _ => (0:E)) :=
  ⟨hw, .zero, BoundAF.zero⟩

theorem const (hw : 0 ≤ w) {c : E} (hc : Price q c) : Mark w 0 q (fun _ => c) :=
  ⟨hw, .const _, .of_val (fun _ _ s _ => by simpa using hc)⟩

theorem congr (h : Mark w k q f) (e : Set.EqOn f g (extAF w)) : Mark w k q g :=
  ⟨h.width, h.ear.congr (tuned h.width) e, h.bound.congr h.ear.reg h.width e⟩

theorem up (h : Mark w k q f) (hj : k ≤ j) : Mark w j q f :=
  ⟨h.width, h.ear.up (tuned h.width) hj, h.bound.decay h.width (by gcongr)⟩

theorem add (h : Mark w k q f) (h' : Mark w k q g) : Mark w k q (fun x => f x + g x) :=
  ⟨h.width, h.ear.add h'.ear, h.bound.add h'.bound h.ear.reg h'.ear.reg⟩

theorem sub (h : Mark w k q f) (h' : Mark w k q g) : Mark w k q (fun x => f x - g x) :=
  ⟨h.width, h.ear.sub h'.ear, h.bound.sub h'.bound h.ear.reg h'.ear.reg⟩

theorem smul {c : KV 4 → K} (hc : Mark w j p c) (h : Mark w k q f) :
    Mark w (j+k) (p+q) (fun x => c x • f x) :=
  ⟨h.width, hc.ear.smul h.ear, by
    simpa only [Int.cast_add, neg_add] using hc.bound.smul h.bound hc.ear.reg h.ear.reg⟩

theorem mul {a b : KV 4 → K} (ha : Mark w j p a) (hb : Mark w k q b) :
    Mark w (j+k) (p+q) (fun x => a x * b x) :=
  ha.smul hb

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem apply {f : KV 4 → ι → E} (h : Mark w k q f) (i : ι) :
    Mark w k q (fun x => f x i) :=
  ⟨h.width, h.ear.apply i, .of_val fun _ hx _ e => (h.bound.val hx e).apply i⟩

theorem entry {f : KV 4 → Matrix ι κ E} (h : Mark w k q f) (i : ι) (l : κ) :
    Mark w k q (fun x => f x i l) :=
  ⟨h.width, h.ear.entry i l, .of_val fun _ hx _ e => h.bound.val hx e i l⟩

theorem pi (hw : 0 ≤ w) {f : KV 4 → ι → E} (h : ∀ i, Mark w k q (fun x => f x i)) :
    Mark w k q f :=
  ⟨hw, .pi (fun i => (h i).ear), .of_val fun _ hx _ e i => (h i).bound.val hx e⟩

theorem matrix (hw : 0 ≤ w) {f : KV 4 → Matrix ι κ E}
    (h : ∀ i l, Mark w k q (fun x => f x i l)) : Mark w k q f :=
  ⟨hw, .matrix (fun i l => (h i l).ear), .of_val fun _ hx _ e i l => (h i l).bound.val hx e⟩

theorem sum (hw : 0 ≤ w) {f : ι → KV 4 → E} (h : ∀ i, Mark w k q (f i)) :
    Mark w k q (fun x => ∑ i, f i x) :=
  ⟨hw, .sum (fun i _ => (h i).ear),
    .of_val fun _ hx _ e => .sum fun i _ => (h i).bound.val hx e⟩

theorem dot {f g : KV 4 → ι → K} (hf : Mark w j p f) (hg : Mark w k q g) :
    Mark w (j+k) (p+q) (fun x => f x ⬝ᵥ g x) :=
  .sum hf.width fun i => (hf.apply i).mul (hg.apply i)

theorem mulVec {f : KV 4 → Matrix ι κ K} {g : KV 4 → κ → K}
    (hf : Mark w j p f) (hg : Mark w k q g) :
    Mark w (j+k) (p+q) (fun x => f x *ᵥ g x) :=
  .pi hf.width fun i => .sum hf.width fun l => (hf.entry i l).mul (hg.apply l)

theorem rad (hw : 0 ≤ w) : Mark w 1 0 srad := by
  have n := Note.rad hw 1
  simp only [zpow_one] at n
  refine ⟨hw, n.ear (tuned hw), .of_val fun _ _ s e => ?_⟩
  simpa using e.price

theorem inv_rad (hw : 0 ≤ w) : Mark w (-1) 0 (fun x => (srad x)⁻¹) := by
  have n := Note.rad hw (-1)
  simp only [zpow_neg, zpow_one] at n
  refine ⟨hw, n.ear (tuned hw), .of_val fun _ _ s e => ?_⟩
  simpa using e.inv.price

theorem angle [AxK.Theory] (hw : 0 ≤ w) : Mark w 0 0 dr := by
  refine ⟨hw, .pi fun i => ?_, .of_val fun x _ s _ => by simpa using price_dr x⟩
  exact ((rad hw).ear.D (tuned hw) i).congr (tuned hw)
    (fun _ hx => D_srad (srad_pos hw hx) i)

theorem angular_plane [AxK.Theory] (hw : 0 ≤ w) : Mark w 0 0 (fun x => plane (dr x)) := by
  apply (const hw limited_spatial.price).sub
  apply matrix hw
  intro i j
  simpa only [add_zero] using! ((angle hw).apply i).mul ((angle hw).apply j)

theorem mark_lapse (hw : 0 ≤ w) : Mark w 0 0 lapse := by
  apply (const hw Price.one).sub
  simpa only [add_zero] using (const hw (Shadows.ofNat 2).price).mul
    ((inv_rad hw).up (show -1 ≤ (0:ℤ) by decide))

omit [Tip.EarTheory] in
theorem price_zero {f : KV 4 → E} (h : Mark w 0 q f) (hx : x ∈ extAF w) : Price q (f x) := by
  obtain ⟨_, _, e⟩ := exists_cost h.width hx
  simpa using h.bound.val hx e

end Mark

theorem Beyond.lapse_low (hx : Beyond x) : Low 0 (lapse x) := by
  apply ((Shadows.ofNat 5).inv (by norm_num)).low (by norm_num) |>.of_abs_le
  rw [abs_of_pos hx.lapse_pos, abs_of_pos (by norm_num : (0:K) < 5⁻¹)]
  exact hx.lapse_lower.le

namespace Mark

variable [AFTheory] [ArcTheory] [ElemTheory] [AxK.Theory]

theorem mark_speed [Tip.EarTheory] [Neck.ExpansionTheory] [FamilyTheory] (hw : 0 ≤ w) :
    Mark w 0 0 speed := by
  have h := mark_lapse hw
  have hb : BoundAF w 0 (-((0:ℤ):ℝ)) 0 speed :=
    .of_val fun x hx s _ => by simpa using (beyond hw hx).limited_speed.price
  have hr : RegAF w speed := by
    refine ⟨h.ear.reg.lifts.sqrt, fun x hx => ?_⟩
    apply (hol_sqrt (beyond hw hx).lapse_low).comp (h.ear.reg.hol x hx)
    obtain ⟨_, _, e⟩ := exists_cost hw hx
    have g := h.ear.reg.hol x hx
    have sub := discAF_subset hw hx
    rw [discAF_eq e] at g sub ⊢
    exact g.mapsTo_disc fun _ hy => h.price_zero (sub hy)
  refine ⟨hw, ⟨hr, ?_, ⟨_, hb⟩, fun n => ?_, fun x hx _ => hr.hol x hx⟩, hb⟩
  · intro x hx t; exact congrArg K.sqrt (h.ear.sta x hx t)
  have g := h.ear.neck n
  simp only [ray_place, zpow_zero, one_smul] at g ⊢
  apply g.hol_comp (hol_sqrt ExactPrice.one.low)
  · intro y hy
    change lapse (place 0 n y⁻¹) ∈ disc 0 1
    rw [mem_disc, lapse, place_srad _ _ (inv_pos.mpr hy.1), inv_inv, sub_right_comm,
      sub_self, zero_sub]
    simpa only [add_zero] using ((Shadows.ofNat 2).price.mul_high hy.2.1).neg
  · exact ⟨0/2, fun _ hx => by
      simpa only [add_sub_cancel] using (ExactPrice.one.add (mem_disc.mp hx)).price.sqrt⟩

variable [Neck.ExpansionTheory] [FamilyTheory]

theorem mark_outward [Tip.EarTheory] (hw : 0 ≤ w) : Mark w 0 0 outward := by
  simpa only [add_zero] using! (mark_speed hw).smul (angle hw)

theorem prim [IntegrationTheory] [TateTheory] [NeckTheory] {f : KV 4 → E}
    (h : Mark w k q f) (hk : -1 ≤ k) : Mark w (k+1) q (primitive f) :=
  ⟨h.width, primitive_ear h.width hk h.ear, primitive_bound h.width hk h.ear h.bound⟩

end Mark

/-! ### Fixing the radial gauge -/

structure Spar (w : ℝ) (k : ℤ) (q : ℝ) (X : Vec) : Prop extends Mark w k q X where
  even : ∀ x ∈ extAF w, X (parity x) = parity (X x)
  screen : ∀ t n, X (Kin.face t n) = 0

structure Form (w : ℝ) (k : ℤ) (q : ℝ) (h : Ten) : Prop extends Mark w k q h where
  symm : ∀ x ∈ extAF w, (h x).IsSymm
  even : ∀ x ∈ extAF w, EvenAt h x

def Normal (w : ℝ) (h : Ten) : Prop :=
  ∀ x ∈ extAF w, h x *ᵥ dr x = 0

variable {X Y : Vec} {h g : Ten}

theorem Form.ok (H : Form w k q h) : TenOK w h :=
  ⟨H.ear.reg, H.ear.sta, H.symm, H.even⟩

theorem Spar.ok (H : Spar w k q X) : VecOK w X :=
  ⟨H.ear.reg, H.ear.sta, H.even⟩

theorem Spar.rod (H : Spar w k q X) : Rod w k q X :=
  ⟨H.ear, H.even, H.screen, H.bound⟩

variable [AFTheory]

theorem Form.mono (H : Form w k q h) (hp : p ≤ q) : Form w k p h :=
  { H with toMark := H.toMark.mono hp }

theorem Spar.mono (H : Spar w k q X) (hp : p ≤ q) : Spar w k p X :=
  { H with toMark := H.toMark.mono hp }

variable [Tip.EarTheory]

theorem Form.up (H : Form w k q h) (hj : k ≤ j) : Form w j q h :=
  { H with toMark := H.toMark.up hj }

theorem Form.sub (H : Form w k q h) (G : Form w k q g) : Form w k q (h - g) where
  toMark := H.toMark.sub G.toMark
  symm x hx := (H.symm x hx).sub (G.symm x hx)
  even x hx := by rw [EvenAt, Pi.sub_apply, H.even x hx, G.even x hx, Pi.sub_apply,
    mul_sub, sub_mul]

theorem Form.add (H : Form w k q h) (G : Form w k q g) : Form w k q (h + g) where
  toMark := H.toMark.add G.toMark
  symm x hx := (H.symm x hx).add (G.symm x hx)
  even x hx := by rw [EvenAt, Pi.add_apply, H.even x hx, G.even x hx, Pi.add_apply,
    mul_add, add_mul]

theorem Spar.up (H : Spar w k q X) (hj : k ≤ j) : Spar w j q X :=
  { H with toMark := H.toMark.up hj }

theorem Spar.add [AxK.Theory] (H : Spar w k q X) (G : Spar w k q Y) : Spar w k q (X + Y) where
  toMark := H.toMark.add G.toMark
  even x hx := by rw [Pi.add_apply, H.even x hx, G.even x hx, Pi.add_apply, parity_add]
  screen t n := by rw [Pi.add_apply, H.screen, G.screen, add_zero]

section
variable [ToolsTheory] [EarOpsTheory] {P : Pilot}

omit [AFTheory] [Tip.EarTheory] in
theorem earOps (hp : Okay P w) : EarOps P w w 1 :=
  EarOpsTheory.ops hp hp.facts.width le_rfl le_rfl

omit [Tip.EarTheory] in
theorem Spar.form (H : Spar w (k+1) q X) (hp : Okay P w) :
    Form w k (q-w) (L P X) := by
  have e := ((earOps hp).L_ear H.ear).1
  rw [add_sub_cancel_right] at e
  have b := hp.facts.L_bound (k := 0) H.ear.reg (H.more 1) (by decide)
  rw [Int.cast_add, Int.cast_one, neg_add, neg_add_cancel_right, Nat.cast_one, one_mul] at b
  have o := hp.facts.L_ok H.ok
  exact ⟨⟨H.width, e, b⟩, o.symm, o.even⟩

theorem mark_inv (hp : Okay P w) : Mark w 0 0 (fun x => (P.g x)⁻¹) := by
  have F := hp.facts
  refine ⟨F.width, ?_, by simpa using F.inv.order (Nat.zero_le _)⟩
  simpa only [sub_add_cancel] using
    (((earOps hp).inv_metric.up (tuned F.width) (show (-1:ℤ) ≤ 0 by decide)).add
      (Ear.const (keta 4)))

end

variable [AxK.Theory] [Neck.ExpansionTheory] [FamilyTheory] [TateTheory] [NeckTheory]
  [ArcTheory] [ElemTheory] [IntegrationTheory] [Cal.ZoomTheory]

theorem normal_first (H : Form w k q h) (hk : 0 ≤ k) :
    ∃ X : Vec, Spar w (k+1) q X ∧
      ∀ x ∈ extAF w, dr x ⬝ᵥ ((h x - L schwarzPilot X x) *ᵥ dr x) = 0 := by
  have hw := H.width
  let f x := 2⁻¹ * speed x * (dr x ⬝ᵥ (h x *ᵥ dr x))
  have D := Mark.angle hw
  have hf : Mark w k q f := by
    have c := Mark.const hw ((Shadows.ofNat (A := K) 2).inv (by norm_num)).price
    simpa only [add_zero, zero_add] using (c.mul (.mark_speed hw)).mul (D.dot (H.toMark.mulVec D))
  have ha := hf.prim (by omega)
  refine ⟨fun x => primitive f x • outward x, ⟨?_, ?_, ?_⟩, fun x hx =>
    (beyond hw hx).normal_step (ha.ear.reg.holAt hx)
      (primitive_dif hw hf.ear.reg hx (hf.ear.sta _ hx))⟩
  · simpa only [add_zero] using ha.smul (.mark_outward hw)
  · intro x hx
    rw [outward_parity, parity_smul]
    congr 1
    exact primitive_parity hw LinearMap.id (fun y hy => by
      dsimp [f]
      rw [speed_parity, dr_parity, parity_vec (H.even y hy), parity_dot]) hx
  · intro t n; rw [primitive_face, zero_smul]

variable [ToolsTheory] [EarOpsTheory]

theorem shear_next (H : Form w k q h) (hk : 0 ≤ k)
    (hz : ∀ x ∈ extAF w, dr x ⬝ᵥ (h x *ᵥ dr x) = 0) :
    ∃ Y : Vec, Spar w (k+1) q Y ∧ Normal w (h - L schwarzPilot Y) := by
  have hw := H.width
  let v x := (schwarzPilot.g x)⁻¹ *ᵥ h x *ᵥ dr x
  have m : Mark w k q v := by
    simpa only [add_zero, zero_add] using
      (mark_inv (schwarz_okay hw)).mulVec (H.toMark.mulVec (Mark.angle hw))
  have ve y (hy : y ∈ extAF w) : v (parity y) = parity (v y) := by
    unfold v; rw [dr_parity, parity_vec (H.even y hy), (beyond hw hy).inv_parity]
  let f x := v x 0
  let F x := (srad x)⁻¹ • v x
  have a := (m.apply 0).prim (by omega)
  have n := (Mark.inv_rad hw).smul m
  have b : Mark w k q (primitive F) := by
    simpa only [show -1+k+1=k by omega, zero_add] using n.prim (by omega)
  refine ⟨shear (primitive f) (primitive F), ⟨?_, ?_, ?_⟩, fun x hx =>
    (beyond hw hx).shear_step (a.ear.reg.holAt hx) (b.ear.reg.holAt hx) _ (hz x hx)
      _ rfl (primitive_dif hw (m.apply 0).ear.reg hx ((m.apply 0).ear.sta _ hx))
      (primitive_dif hw n.ear.reg hx (n.ear.sta _ hx))⟩
  · apply Mark.add
    · simpa only [add_zero] using a.smul (Mark.const hw price_dt)
    · simpa only [zero_add, add_comm 1 k] using
        (Mark.rad hw).smul ((Mark.angular_plane hw).mulVec b)
  · intro x hx
    apply shear_parity
    · exact primitive_parity hw LinearMap.id (fun y hy => by
        dsimp [f]; rw [ve y hy, parity_time]) hx
    rw [← parityM_mulVec (primitive F x)]
    exact primitive_parity (f := F) hw parityM.mulVecLin (fun y hy => by
      dsimp [F]; rw [srad_parity, ve y hy, parityM_mulVec, parity_smul]) hx
  · intro t n
    rw [shear, primitive_face, primitive_face, zero_smul, Matrix.mulVec_zero, smul_zero, add_zero]

/-- Every controlled profile admits the radial gauge about Schwarzschild.
(The auxiliary hypothesis is additivity of the Lie derivative; this will
be available for all pilots.) -/
theorem normal_form (add : ∀ {X Y}, VecOK w X → VecOK w Y →
      Set.EqOn (L schwarzPilot (X+Y)) (L schwarzPilot X + L schwarzPilot Y) (extAF w))
    (H : Form w k q h) (hk : 0 ≤ k) :
    ∃ X : Vec, Spar w (k+1) (q-w) X ∧ Normal w (h - L schwarzPilot X) := by
  obtain ⟨X, hX, z⟩ := normal_first H hk
  have le := sub_le_self q H.width
  obtain ⟨Y, hY, h⟩ := shear_next ((H.mono le).sub (hX.form (schwarz_okay H.width))) hk z
  refine ⟨X+Y, (hX.mono le).add hY, fun x hx => ?_⟩
  rw [Pi.sub_apply, add hX.ok hY.ok hx, Pi.add_apply, ← sub_sub]
  exact h x hx

end

/-!
# Varying Gaussian measurements

Linearization, width comparison, and interpretation of measurements
as Cauchy data in the radial gauge.
-/

open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

variable [Zoom] {p s : Pilot} {w v q r : ℝ} {k : ℤ} {g h : Ten} {X : Vec}
  {n : KS2} {i : Fin 2} {x : KV 4}

/-- Two derivatives with the same price, locally. -/
structure Mild (w q : ℝ) (g : Ten) : Prop where
  reg : RegularZ w g (tray 0)
  symm : ∀ x ∈ tray 0, (g x).IsSymm
  price : ∀ x ∈ tray 0, ∀ j ≤ 2, ∀ v, Price 0 v → Price q (iterZ j g x v)

namespace Mild

theorem hol (G : Mild w q g) (hx : x ∈ tray 0) : HolAt g x :=
  ⟨_, G.reg.hol x hx⟩

theorem val (G : Mild w q g) (hx : x ∈ tray 0) : Price q (g x) :=
  G.price _ hx 0 (by decide) 0 .zero

theorem dif (G : Mild w q g) (hx : x ∈ tray 0) {v} (hv : Price 0 v) :
    Price q (difZ g x v) := by
  simpa [iterZ_one] using G.price _ hx 1 (by decide) (fun _ => v) (fun _ => hv)

theorem mono (G : Mild w q g) (hr : r ≤ q) : Mild w r g :=
  ⟨G.reg, G.symm, fun x hx j hj v hv => (G.price x hx j hj v hv).mono hr⟩

theorem add [ArcTheory] (G : Mild w q g) (H : Mild w q h) : Mild w q (g+h) where
  reg := G.reg.add H.reg
  symm _ hx := (G.symm _ hx).add (H.symm _ hx)
  price x hx j hj v hv := by
    rw [show g+h = fun x => g x + h x from rfl, (G.hol hx).iterZ_add (H.hol hx)]
    exact (G.price x hx j hj v hv).add (H.price x hx j hj v hv)

theorem smul [ArcTheory] (G : Mild w q g) {a : K} (ha : Price r a) :
    Mild w (r+q) (a • g) where
  reg := .smul (.const a) G.reg
  symm _ hx := (G.symm _ hx).smul a
  price x hx j hj v hv := by
    change Price _ (iterZ _ (fun x => a • g x) _ _)
    rw [(G.hol hx).iterZ_const_smul]
    exact ha.smul (G.price x hx j hj v hv)

theorem of_af [AxK.Theory] [AFTheory] (hw : 0 < w) (hg : RegAF w g)
    (hs : ∀ x ∈ extAF w, (g x).IsSymm) (hp : BoundAF w 2 r q g) : Mild w q g where
  reg := (regularAF hw.le hg).mono (tray_sub hw .zero)
  symm x hx := hs x (.inl hx.1.1)
  price x hx j hj v hv := by
    obtain ⟨a, b⟩ := hx.1
    have hr : ExactPrice (-0) (srad x) :=
      ⟨Price.of_abs_le (b := 4) (by zprice []) (by rw [abs_of_pos (by linarith), abs_of_pos (by norm_num)]; exact b),
        Low.of_abs_le (a := 3) (by zprice []) (by rw [abs_of_pos (by norm_num), abs_of_pos (by linarith)]; exact a)⟩
    simpa using hp x (.inl a) 0 hr j hj v hv

end Mild

/-- Metric close to Schwarzschild, through two derivatives controlled. -/
structure Pale (w : ℝ) (g : Ten) : Prop extends Mild w 0 g where
  close : ∃ q > 0, ∀ x ∈ tray 0, Price q (g x - schwarz 1 x)

namespace Pale

theorem booth (G : Pale w g) (hv : w ≤ v) : Booth v g 0 :=
  ⟨G.reg.weaken hv, G.symm, G.close⟩

theorem add [ArcTheory] (G : Pale w g) (H : Mild w q h) (hq : 0 < q) :
    Pale w (g+h) := by
  obtain ⟨r, hr, hs⟩ := G.close
  refine ⟨G.toMild.add (H.mono hq.le), min q r, lt_min hq hr, fun x hx => ?_⟩
  rw [Pi.add_apply, add_sub_right_comm]
  exact ((hs x hx).mono (min_le_right ..)).add ((H.val hx).mono (min_le_left ..))

theorem arc [ArcTheory] (G : Pale w g) (H : Mild w q h) {t : K}
    (ht : t ∈ disc (-q) 0) : Pale w (g + t • h) := by
  rw [mem_disc, sub_zero] at ht
  obtain ⟨r, hr, ht⟩ := ht
  exact G.add (H.smul ht) (by linarith)

theorem pilot [AxK.Theory] [AFTheory] [ToolsTheory] (hw : 0 < w) (hp : Okay p w) :
    Pale w p.g :=
  ⟨.of_af hw hp.facts.reg (fun _ hx => hp.good.symm _ (extAF_mono hp.width hx)) hp.facts.g,
    ((Sound.pilot hw hp).booth .zero).close⟩

end Pale

open Matrix

theorem tang_price (n : KS2) [AxK.Theory] : Price 0 (Kin.tang n) :=
  Price.one.sub fun i j =>
    (((price_spoke n).apply i).mul ((price_spoke n).apply j)).mono (by simp)

section
variable [AxK.Theory]

theorem center (n : KS2) : Kin.face 0 n ∈ tray 0 :=
  ⟨⟨(face_srad ..).ge, (face_srad ..).le.trans (by norm_num)⟩, by
    rw [Kin.face, ktx_zero, sub_zero]; exact .zero⟩

variable [AFTheory] [ToolsTheory] [ArcTheory]

theorem Pale.tender (G : Pale w g) (n : KS2) :
    Tender n.val (g (Kin.face 0 n)) :=
  let ⟨_, he, hc⟩ := G.close
  (Tender.schwarz 0 n).near (by rw [sub_self]; exact .zero) ⟨_, he, hc _ (center n)⟩

namespace Pale

private def tipSq (z : KV 4 × KMat 4 4) := dr z.1 ⬝ᵥ z.2⁻¹ *ᵥ dr z.1
private def tip (z : KV 4 × KMat 4 4) :=
  (K.sqrt 3 / K.sqrt (tipSq z)) • (z.2⁻¹ *ᵥ dr z.1)

variable [ElemTheory]

private theorem tip_ok (G : Pale w g) (n : KS2) :
    let x := Kin.face 0 n
    Hol tip (disc 0 (x, g x)) ∧ ∀ z ∈ disc 0 (x, g x), Price 0 (tip z) := by
  intro x
  have hd : Hol dr (disc 0 x) := hol_dr (by unfold x; rw [face_srad]; zprice [])
  have ht (z) (hz : z ∈ disc 0 (x, g x)) :
      Crisp z.2 ∧ ExactPrice 0 (tipSq z) ∧ ExactPrice 0 (K.sqrt (tipSq z)) := by
    rw [mem_disc] at hz
    have h : High 0 (sdir z.1 - n.val) := by
      obtain ⟨_, hr, hp⟩ := hz.fst
      have hd' := hd.price_sub_disc (fun _ _ => price_dr _) hz.fst mem_disc_self hp
      have he := (hd'.high (by simpa)).ksp
      change High 0 (ksp (dr z.1) - ksp (dr (Kin.face 0 n))) at he
      rwa [face_dr, spoke, ksp_ktx, dr, ksp_ktx] at he
    let a := (G.tender n).near h hz.snd
    rw [show tipSq z = normSq (sdir z.1) z.2 from by
      simp only [normSq, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]; rfl]
    exact ⟨a.crisp, a.unit, by simpa using a.unit.sqrt a.pos.le⟩
  constructor
  · intro z ha hm
    have hd := hd ha.fst (fun _ hs => (mem_disc.mp (hm hs)).fst)
    have hi := arc_minv ha.snd (fun _ hs => (ht _ (hm hs)).1)
    have hv : Arc (fun t => (z t).2⁻¹ *ᵥ dr (z t).1) :=
      fun i => .sum (s := Finset.univ) fun j _ => (hi.entry i j).mul (hd.apply j)
    have hq : Arc (fun t => tipSq (z t)) :=
      .sum (s := Finset.univ) fun i _ => (hd.apply i).mul (hv.apply i)
    let ⟨_, h1, h2⟩ := ht _ (hm zero_mem_delta)
    have hs := hq.sqrt h1.low (fun _ ht' => ((ht _ (hm ht')).2.1.price.sub h1.price))
    exact ((Arc.const _).div hs (fun _ ht' => (ht _ (hm ht')).2.2.price) h2.low).smul hv
  · intro z hz
    unfold tip
    zprice [(ht z hz).1.price_inv, price_dr z.1, (ht z hz).2.2]

theorem wall_price [Cal.ZoomTheory] (G : Pale w g) (i n) :
    Price 0 (wallObs g 0 i n) := by
  let x := Kin.face 0 n
  have hx : x ∈ tray 0 := center n
  suffices Price 0 ((if i = 0 then g else EE.Spot.lieCov (bore g) g) x) by
    exact (((tang_price n).mul this).mul (tang_price n)).mono (by simp)
  split
  · exact G.val hx
  obtain ⟨ht, hp⟩ := G.tip_ok n
  have ht' : HolAt tip ((fun x => (x, g x)) x) := ⟨_, ht⟩
  let ha := HolAt.id.pair (G.hol hx)
  have hb : HolAt (bore g) x := ht'.comp (f := fun x => (x, g x)) (x := x) ha
  have hj : Price 0 (Cal.Jac (bore g) x) := by
    intro i j
    rw [jac_col (Cal.niceV_zoom.mpr hb)]
    change Price 0 (difZ (fun x => tip (x, g x)) x _ i)
    rw [ht'.difZ_comp (f := fun x => (x, g x)) (x := x) ha, HolAt.id.difZ_pair (G.hol hx), difZ_id]
    simpa using (ht.price_difZ_disc hp mem_disc_self
      (Price.pair (price_basis j) (G.dif hx (price_basis j)))).apply i
  rw [lie_eval (Cal.niceM_zoom.mpr (G.hol hx))]
  have pb : Price 0 (bore g x) := hp (x, g x) mem_disc_self
  refine ((G.dif hx pb).add ?_).add ?_
  · exact ((show Price 0 (Cal.Jac (bore g) x)ᵀ from fun i j => hj.entry j i).mul (G.val hx)).mono (by simp)
  exact ((G.val hx).mul hj).mono (by simp)

end Pale

end

section

variable [ArcTheory] [GaussTheory]

theorem pale_hol (G : Pale w g) (H : Mild w q h) (hw : 0 < w) (hv : w ≤ v) (i n) :
    Hol (fun t : K => os v (g + t • h) 0 i n) (disc (-q) 0) :=
  fun _ ha hm => (gaussLocal (hw.trans_le hv)).arc_os
    (fun _ ht => (G.arc H (hm ht)).booth hv)
    (fun x _ => .add (.const (g x)) (ha.smul (.const (h x)))) i n

omit [ArcTheory] in
theorem Pale.boundary (G : Pale w g) (hw : 0 < w) (hv : w ≤ v) (i n) :
    Price v (os v g 0 i n - wallObs g 0 i n) :=
  (gaussLocal (hw.trans_le hv)).boundary_os (G.booth hv) G.price i n

omit [GaussTheory] in
/-- A Cauchy estimate comparing variations. -/
theorem cost_slope {f g : K → KMat 4 4}
    (hf : Hol f (disc (-q) 0)) (hg : Hol g (disc (-q) 0))
    (he : ∀ t ∈ disc (-q) 0, Price r (f t - g t)) :
    Price (q+r) (difZ f 0 1 - difZ g 0 1) := by
  rw [← HolAt.difZ_sub ⟨_, hf⟩ ⟨_, hg⟩]
  exact ((hf.sub hg).price_difZ_disc he mem_disc_self Price.one).mono (by linarith)

variable [AxK.Theory] [AFTheory] [ToolsTheory] [Cal.ZoomTheory] [ElemTheory]

theorem Pale.obs_price (G : Pale w g) (hw : 0 < w) (hv : w ≤ v) (i n) :
    Price 0 (os v g 0 i n) := by
  rw [← sub_add_cancel (os v g 0 i n) (wallObs g 0 i n)]
  exact ((G.boundary hw hv i n).mono (hw.le.trans hv)).add (G.wall_price i n)

theorem change_price (hw : 0 < w) (hp : Okay p w) (H : Mild w q h) (hv : w ≤ v) (i n) :
    Price q (changeOs v p h 0 i n) := by
  have G := Pale.pilot hw hp
  simpa [changeOs] using (pale_hol G H hw hv i n).price_difZ_disc
    (fun _ ht => (G.arc H ht).obs_price hw hv i n) mem_disc_self Price.one

theorem obs_shift (G : Pale w g) (H : Mild w q h)
    (hq : 0 < q) (hw : 0 < w) (hv : w ≤ v) (i n) :
    Price q (os v (g + h) 0 i n - os v g 0 i n) := by
  have he : Price 0 ((1:K) - 0) := by simpa using (Price.one (A := K))
  simpa using (pale_hol G H hw hv i n).price_sub_disc
    (fun _ ht => (G.arc H ht).obs_price hw hv i n)
    (he.high (by linarith)) mem_disc_self he

theorem transfer (hw : 0 < w) (hp : Okay p w) (hs : Okay s w)
    (H : Mild w q h) (he : Mild w r (p.g - s.g))
    (hr : 0 < r) (hrw : r ≤ w) (hv : w ≤ v) (i n) :
    Price (q+r) (changeOs w p h 0 i n - changeOs v s h 0 i n) := by
  refine cost_slope (pale_hol (Pale.pilot hw hp) H hw le_rfl i n)
    (pale_hol (Pale.pilot hw hs) H hw hv i n) (fun t ht => ?_)
  let G := (Pale.pilot hw hs).arc H ht
  rw [show p.g + t • h = s.g + t • h + (p.g - s.g) from by abel]
  exact (obs_shift G he hr hw le_rfl i n).sub_trans <|
    ((G.boundary hw le_rfl i n).mono hrw).sub_trans
      ((G.boundary hw hv i n).mono (hrw.trans hv)).sub_symm

end

/-! ### The radial Cauchy data -/

def scaleJ : KMat 4 4 := (3:K)⁻¹ • spatial

def cauchy (h : Ten) (i : Fin 2) (n : KS2) :=
  let x := Kin.face 0 n
  if i = 0 then h x else difZ h x (needle n) + scaleJ * h x + h x * scaleJ

theorem scaleJ_symm : scaleJ.IsSymm := spatial_symm.smul _

section

theorem uncut {M : KMat 4 4} (hm : M.IsSymm) (hn : M *ᵥ needle n = 0) :
    Kin.cut n M = M := by
  have h : M * Kin.tang n = M := by
    unfold needle at hn
    rw [Kin.tang, mul_sub, mul_one, mul_vecMulVec, hn, zero_vecMulVec, sub_zero]
  have ht : (Kin.tang n)ᵀ = Kin.tang n := by simp [Kin.tang]
  rw [Kin.cut, Matrix.mul_assoc, h]
  simpa only [transpose_mul, hm.eq, ht] using congrArg transpose h

theorem spatial_commute [AxK.Theory] : parityM * spatial = spatial * parityM := by
  refine ext_of_mulVec_single fun i => ?_
  simp only [← mulVec_mulVec, parityM_mulVec, spatial_vec, parity_sub, parity_smul, parity_dt,
    parity_time]

variable [AxK.Theory]

theorem face_needle (n : KS2) : dr (Kin.face 0 n) = needle n := face_dr ..

theorem face_ext (w : ℝ) (n : KS2) : Kin.face 0 n ∈ extAF w :=
  .inl (face_srad ..).ge

omit [AxK.Theory] in
theorem flip_face (n : KS2) : Kin.face 0 (-n) = parity (Kin.face 0 n) := by
  simp [Kin.face, parity, show (-n).val = -n.val from rfl]

variable [AFTheory] [ArcTheory]

omit [AxK.Theory] in
theorem dif_symm (hw : 0 ≤ w) (H : TenOK w h) (hx : x ∈ extAF w) (v : KV 4) :
    (difZ h x v).IsSymm := by
  let l := (transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap
  change l (difZ h x v) = _
  rw [← (H.holAt hx).difZ_linear]
  exact difZ_congr (Filter.eventually_of_mem (extAF_mem hw hx) (fun _ => H.symm _)) _

theorem dif_parity (hw : 0 ≤ w) (H : TenOK w h) (hx : x ∈ extAF w) (v : KV 4) :
    difZ h (parity x) (parity v) = parityM * difZ h x v * parityM := by
  let l := LinearMap.mulLeftRight K (parityM, parityM)
  calc
    _ = difZ (fun x => h (parity x)) x v :=
      difZ_congr_line (Filter.Eventually.of_forall fun _ => by rw [parity_add, parity_smul])
    _ = l (difZ h x v) := by
      rw [← (H.holAt hx).difZ_linear]
      exact difZ_congr (Filter.eventually_of_mem (extAF_mem hw hx) (fun _ => H.even _)) _
    _ = _ := rfl

theorem cauchy_symm (hw : 0 ≤ w) (H : TenOK w h) (i n) :
    (cauchy h i n).IsSymm := by
  let hx := face_ext w n
  simp only [cauchy]
  split
  · exact H.symm _ hx
  rw [_root_.add_assoc]
  refine (dif_symm hw H hx _).add ?_
  simp only [Matrix.IsSymm, transpose_add, transpose_mul, (H.symm _ hx).eq, scaleJ_symm.eq]
  exact add_comm ..

theorem cauchy_even (hw : 0 ≤ w) (H : TenOK w h) (i n) :
    cauchy h i (-n) = parityM * cauchy h i n * parityM := by
  have hc : scaleJ * parityM = parityM * scaleJ := by
    rw [scaleJ, smul_mul_assoc, mul_smul_comm, spatial_commute]
  let hx := face_ext w n
  simp only [cauchy, ← face_needle, flip_face, dr_parity, dif_parity hw H hx]
  rw [H.even _ hx]
  split
  · rfl
  simp only [mul_add, add_mul, ← Matrix.mul_assoc, hc]
  simp only [Matrix.mul_assoc, hc]

theorem normal_dif (hw : 0 ≤ w) (H : RegAF w h) (N : Normal w h) (hx : x ∈ extAF w) :
    difZ h x (dr x) *ᵥ dr x = 0 := by
  have hb := beyond hw hx
  have e : (fun x => h x *ᵥ dr x) =ᶠ[nhdsZ x] (fun _ => 0) :=
    Filter.eventually_of_mem (extAF_mem hw hx) fun _ => N _
  have hd := difZ_congr e (dr x)
  rwa [dif_mulVec (H.holAt hx) hb.hol_dr, hb.dif_dr, hb.plane_dr, smul_zero, mulVec_zero,
    add_zero, difZ_const] at hd

theorem cauchy_cut (hw : 0 ≤ w) (H : TenOK w h) (N : Normal w h) (i n) :
    Kin.cut n (cauchy h i n) = cauchy h i n := by
  refine uncut (cauchy_symm hw H i n) ?_
  have hx := face_ext w n
  simp only [cauchy, ← face_needle]
  split
  · exact N _ hx
  rw [add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    normal_dif hw H.toRegAF N hx, N _ hx, mulVec_zero, scaleJ, smul_mulVec, spatial_vec, dr_zero,
    zero_smul, sub_zero, mulVec_smul, N _ hx, smul_zero, add_zero, add_zero]

omit [ArcTheory] in
theorem cauchy_lifts [KCartDiff] (hw : 0 < w) (H : TenOK w h) (i) : Lifts (cauchy h i) := by
  have hv : Lifts (fun n : KS2 => n.val) := ⟨fun q => q.val, fun _ _ _ hx => hx.ksph_val⟩
  have hf : Lifts (Kin.face 0) := by
    refine .pi (fun j => ?_)
    cases j using Fin.cases
    · exact .const 0
    · exact .smul (.const (3:K)) (hv.apply _)
  have hm : Set.MapsTo (Kin.face 0) Set.univ (nook w) :=
    fun _ _ => tray_sub hw .zero (center _)
  have hr := regularAF hw.le H.toRegAF
  have hc := hr.liftsOn.comp hf hm
  have hd := (hr.difZ_self (.smul (.const (3:K)⁻¹) .id')).liftsOn.comp hf hm
  have he (n) : needle n = (3:K)⁻¹ • Kin.face 0 n := by
    change _ = _ • ktx 0 _
    rw [← place_eq, place_zero, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  unfold cauchy
  by_cases hi : i = 0
  · simpa only [ite_eq_left hi] using hc
  simp only [ite_eq_right hi, he]
  exact (hd.add (.mul (.const _) hc)).add (hc.mul (.const _))

variable [ElemTheory]

theorem face_out (n : KS2) :
    let x := Kin.face 0 n
    K.sqrt 3 • outward x = needle n ∧
      ∀ v, K.sqrt 3 • difZ outward x v = scaleJ *ᵥ v := by
  intro x
  have hr : srad x = 3 := face_srad ..
  have hx : Beyond x := face_ext ..
  have hs2 : speed x ^ 2 = 1/3 := by rw [hx.speed_sq, lapse, hr]; norm_num
  have hs : K.sqrt 3 * speed x = 1 := by
    unfold speed; rw [← K.sqrt_mul (by norm_num), lapse, hr]; norm_num
  refine ⟨by rw [outward, smul_smul, hs, one_smul, face_needle], fun v => ?_⟩
  have e : (fun y => speed y * speed y * srad y) =ᶠ[nhdsZ x] (fun y => srad y - 2) := by
    filter_upwards [hx.eventually] with y hy
    rw [← pow_two, hy.speed_sq, lapse, sub_mul, mul_assoc, inv_mul_cancel₀ hy.pos.ne',
      mul_one, one_mul]
  have hd := difZ_congr e (dr x)
  rw [(hx.hol_speed.mul hx.hol_speed).difZ_mul hx.hol_r,
    hx.hol_speed.difZ_mul hx.hol_speed, hx.hol_r.difZ_sub (.const _), difZ_const,
    difZ_srad hx.pos, hr, hx.unit] at hd
  have he : difZ speed x (dr x) = speed x * (3:K)⁻¹ := by
    apply mul_left_cancel₀ hx.speed_pos.ne'
    linear_combination hd / 6 - hs2 / 2
  rw [hx.dif_outward, hr, he, plane, sub_mulVec, vmv, scaleJ, smul_mulVec]
  calc
    _ = (K.sqrt 3 * speed x) • ((3:K)⁻¹ • (spatial *ᵥ v)) := by module
    _ = _ := by rw [hs, one_smul]

variable [ToolsTheory] [Cal.ZoomTheory]

theorem wall_eq (hw : 0 ≤ w) (G : Pale w g)
    (N : Normal w (g - schwarzPilot.g)) (i n) :
    wallObs g 0 i n = Kin.cut n (cauchy g i n) := by
  let x := Kin.face 0 n
  have hx : x ∈ extAF w := face_ext ..
  have hg : HolAt g x := G.hol (center n)
  have e : bore g =ᶠ[nhdsZ x] fun y => K.sqrt 3 • outward y := by
    have hc : ∀ᶠ y in nhdsZ x, g y ∈ disc 0 (g x) :=
      hg.contAtZ.tendsto (by exact ⟨_, Set.Subset.rfl⟩)
    filter_upwards [extAF_mem hw hx, hc] with y hy he
    let hb := beyond hw hy
    have t := ((G.tender n).crisp.of_high he).det
    have h1 := N y hy
    rw [Pi.sub_apply, sub_mulVec, hb.schwarz_dr, sub_eq_zero] at h1
    have h2 : (g y)⁻¹ *ᵥ dr y = lapse y • dr y := calc
      _ = (g y)⁻¹ *ᵥ (g y *ᵥ (lapse y • dr y)) := by
        rw [mulVec_smul, h1, smul_smul, mul_inv_cancel₀ hb.lapse_pos.ne', one_smul]
      _ = _ := by rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr t.ne_zero),
        one_mulVec]
    simp only [bore, h2, dotProduct_smul, hb.unit, smul_eq_mul, mul_one, outward, smul_smul]
    congr 1
    change _ / speed y * _ = _
    rw [← hb.speed_sq]
    have := hb.speed_pos
    field_simp
  let hb := (beyond hw hx).hol_outward
  have hJ : Cal.Jac (bore g) x = scaleJ := by
    have : HolAt (bore g) x := ((HolAt.const _).smul hb).congr e.symm
    refine ext_of_mulVec_single (fun j => ?_)
    rw [jac_vec this, difZ_congr e, hb.difZ_const_smul]
    exact (face_out n).2 _
  have e' := mem_of_mem_nhdsZ e
  have h0 : bore g x = needle n := Eq.trans e' (face_out n).1
  simp only [wallObs, cauchy]
  split
  · rfl
  rw [lie_eval (Cal.niceM_zoom.mpr hg), h0, hJ, scaleJ_symm.eq]

/-- The wall data are detected to arbitrary precision by sufficiently
thin Gaussian measurements. -/
theorem cauchy_transfer [GaussTheory] (hw : 0 < w) (H : TenOK w h)
    (hm : Mild w q h) (N : Normal w h) (hv : w ≤ v) (i n) :
    Price (q+v) (changeOs v schwarzPilot h 0 i n - cauchy h i n) := by
  let g := schwarzPilot.g
  let G : Pale w g := Pale.pilot hw (schwarz_okay hw.le)
  let a := Kin.cut n (cauchy g i n)
  have ha : Hol (fun t : K => a + t • cauchy h i n) (disc (-q) 0) :=
    fun _ ht _ => .add (.const a) (ht.smul (.const _))
  have hd : difZ (fun t : K => a + t • cauchy h i n) 0 1 = cauchy h i n := by
    rw [(HolAt.const a).difZ_add (HolAt.id.smul (.const _)),
      HolAt.id.difZ_smul (.const _), difZ_const, difZ_id, one_smul, zero_smul, add_zero, zero_add]
  rw [← hd]
  refine cost_slope (pale_hol G hm hw hv i n) ha (fun t ht => ?_)
  have P := G.arc hm ht
  have hn : Normal w (g + t • h - schwarzPilot.g) := by
    rw [show schwarzPilot.g = g from rfl, add_sub_cancel_left]
    intro x hx
    rw [Pi.smul_apply, smul_mulVec, N x hx, smul_zero]
  have e : cauchy (g + t • h) i n = cauchy g i n + t • cauchy h i n := by
    simp only [cauchy, Pi.add_apply, Pi.smul_apply]
    split
    · rfl
    let hg := G.hol (center n)
    let hh := hm.hol (center n)
    rw [show g + t • h = (fun x => g x + t • h x) from rfl,
      hg.difZ_add ((HolAt.const t).smul hh), hh.difZ_const_smul,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_add]
    abel
  have hb := P.boundary hw hv i n
  rw [wall_eq hw.le P hn, e, Kin.cut, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at hb
  rw [← cauchy_cut hw.le H N i n]
  exact hb

end

/-! ### Passing the estimates through angular tests -/

structure Weak (J : Tests) (q : ℝ) (F : Fin 2 → KS2 → KMat 4 4) : Prop where
  lifts : ∀ i, Lifts (F i)
  price : ∀ i j, Price q (∫ᶻ n, EE.pair (J.test j n) (F i n) ∂kArea2)

/-- Small linear measurements at working width `w`. -/
def Hush (J : Tests) (w : ℝ) (p : Pilot) (h : Ten) (q : ℝ) :=
  Weak J q (changeOs w p h 0)

variable {J : Tests} {F G : Fin 2 → KS2 → KMat 4 4}

namespace Weak

theorem mono (hf : Weak J q F) (hr : r ≤ q) : Weak J r F :=
  ⟨hf.lifts, fun i j => (hf.price i j).mono hr⟩

variable [KAreaRender]

theorem small [GenericTheory] (hl : ∀ i, Lifts (F i)) (hp : ∀ i n, Price q (F i n)) :
    Weak J q F :=
  ⟨hl, fun i j => price_area (pair_lifts (J.ok j).reg.liftsOn (hl _))
    (fun n => (pair_price ((J.ok j).price n) (hp i n)).mono (by simp))⟩

omit [KAreaRender] in
theorem sub (hf : Weak J q F) (hg : Weak J q G) : Weak J q (F - G) where
  lifts i := (hf.lifts i).sub (hg.lifts i)
  price i j := by
    change Price q (∫ᶻ n, pairMap (J.test j n) (F i n - G i n) ∂kArea2)
    simp only [map_sub, integralZ_sub]
    exact (hf.price i j).sub (hg.price i j)

theorem shift [GenericTheory] (hf : Weak J q F) (hl : ∀ i, Lifts (G i))
    (hp : ∀ i n, Price q (F i n - G i n)) :
    Weak J q G := by
  simpa using hf.sub (small (F := F-G) (fun i => (hf.lifts i).sub (hl i)) hp)

end Weak

theorem Hush.mono (hh : Hush J w p h q) (hr : r ≤ q) : Hush J w p h r := Weak.mono hh hr

variable [AFTheory]

theorem nook_cost (hw : 0 ≤ w) (hx : x ∈ nook w) :
    ∃ s, 0 ≤ s ∧ s ≤ w ∧ ExactPrice (-s) (srad x) := by
  have hr : Price (-w) (srad x) := by unfold srad; zprice [hx.2.ksp]
  obtain ⟨s, hs, he⟩ := exists_cost hw hx.1
  exact ⟨s, hs, by zprice [he, hr], he⟩

theorem Mark.nook_price {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
    [Reps E R] [Cart E] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    {f : KV 4 → E} (H : Mark w k q f) (hv : w ≤ v) (hx : x ∈ nook v) :
    Price (q - |(k:ℝ)| * v) (f x) := by
  obtain ⟨s, hs, hsv, hr⟩ := nook_cost (H.width.trans hv) hx
  have : (k:ℝ)*s ≤ |(k:ℝ)| * v := mul_le_mul (le_abs_self _) hsv hs (abs_nonneg _)
  exact (H.bound.val (extAF_mono hv hx.1) hr).mono (by linarith)

theorem Form.paid (H : Form w k q h) (hv : w ≤ v) :
    Paid v (q - |(k:ℝ)| * v) (h, 0) :=
  paid_metric (regularAF (H.width.trans hv) (H.ear.reg.mono hv))
    (fun _ hx => H.symm _ (extAF_mono hv hx.1)) (fun _ => H.nook_price hv)

theorem Spar.staff (H : Spar w k q X) (hv : w ≤ v) :
    Staff v (q - |(k:ℝ)| * v) X :=
  ⟨regularAF (H.width.trans hv) (H.ear.reg.mono hv), fun _ => H.nook_price hv, H.screen⟩

omit [AFTheory] in
theorem okay_up (hp : Okay p w) (hv : w ≤ v) : Okay p v :=
  ⟨hp.good, hp.width.trans hv⟩

variable [AxK.Theory]

theorem Form.mild (H : Form w k q h) (hw : 0 < w) : Mild w (q - 2*w) h :=
  .of_af hw H.ear.reg H.symm (by simpa using H.more 2)

variable [GaussTheory] {l : ℤ} {t : ℝ}

theorem Form.lifts [IntegrationTheory] [KAreaRender] (H : Form w k q h)
    (hw : 0 < w) (hp : Okay p w) (hv : w ≤ v) (i) :
    Lifts (changeOs v p h 0 i) :=
  lifts_changeOs (hw.trans_le hv) (okay_up hp hv) .zero (H.paid hv) _

namespace Hush

variable [ArcTheory]

theorem sub (hw : 0 < w) (hp : Okay p w) (hv : w ≤ v)
    (H : Form w k q h) (G : Form w l r g)
    (hh : Hush J v p h t) (hg : Hush J v p g t) :
    Hush J v p (h-g) t := by
  have e : changeOs v p (h-g) 0 = changeOs v p h 0 - changeOs v p g 0 := by
    funext i n
    have hs := (sensor_stroke (hw.trans_le hv) (okay_up hp hv) .zero i n).win.sub
      (H.paid hv) (G.paid hv)
    rw [difZ_page, difZ_page _ (h, 0), difZ_page _ (g, 0)] at hs
    exact hs
  unfold Hush; rw [e]
  exact Weak.sub hh hg

variable [ToolsTheory] [Cal.ZoomTheory]

/-- Exact gauge kernel through every width. -/
theorem lie [KCartDiff] (hw : 0 < w) (hp : Okay p w) (hv : w ≤ v) (H : Spar w k q X) :
    Hush J v p (L p X) t := by
  have e : changeOs v p (L p X) 0 = 0 := by
    funext i n
    exact (H.staff hv).change_zero (hw.trans_le hv) (okay_up hp hv) .zero _ _
  unfold Hush; rw [e]
  refine ⟨fun _ => .const _, fun i j => ?_⟩
  change Price t (∫ᶻ n, pairMap (J.test j n) 0 ∂kArea2)
  simp only [map_zero, integralZ_zero]
  exact .zero

variable [KAreaRender] [GenericTheory] [IntegrationTheory] [ElemTheory]

theorem small (hw : 0 < w) (hp : Okay p w) (hv : w ≤ v)
    (H : Form w k q h) (hm : Mild w t h) :
    Hush J v p h t :=
  Weak.small (H.lifts hw hp hv) (change_price hw hp hm hv)

/-- Pass the measurements to Schwarzschild, narrowing the Gaussian
collar as desired. -/
theorem switch {e : ℝ} (hw : 0 < w) (hp : Okay p w) (H : Form w k q h) (hm : Mild w e h)
    (hr : 0 < r) (hrw : r ≤ w) (he : Mild w r (p.g - schwarzPilot.g))
    (ht : t ≤ e+r) (hv : w ≤ v) (hh : Hush J w p h t) :
    Hush J v schwarzPilot h t :=
  let hs := schwarz_okay hw.le
  Weak.shift hh (H.lifts hw hs hv)
    (fun i n => (transfer hw hp hs hm he hr hrw hv i n).mono ht)

omit [IntegrationTheory] in
/-- The Gaussian measurements determine the true Cauchy data in the
radial gauge, to price after weak testing. -/
theorem to_cauchy [KCartDiff] (hw : 0 < w) (H : Form w k q h) (N : Normal w h)
    (hh : ∀ v, w ≤ v → Hush J v schwarzPilot h t) :
    Weak J t (cauchy h) := by
  obtain ⟨v, hv, he⟩ : ∃ v, w ≤ v ∧ t ≤ q-2*w+v :=
    ⟨max w (t-(q-2*w)), le_max_left .., by linarith [le_max_right w (t-(q-2*w))]⟩
  exact Weak.shift (hh v hv) (cauchy_lifts hw H.ok)
    (fun i n => (cauchy_transfer hw H.ok (H.mild hw) N hv i n).mono he)

end Hush

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer
