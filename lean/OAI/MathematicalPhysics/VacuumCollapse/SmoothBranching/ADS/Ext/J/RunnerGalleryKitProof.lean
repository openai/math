module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerGalleryKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# From a well-cut room to the Cartesian annulus

Local regularity, deck lattice, dilation, and deployment of fields.
Also, tensor transformations, including preservation and deployment of the
weak-form quantities at a junction. We build the glider station kit (`RoomTheory`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped DPrice XPay KArith

section
namespace Room.Gallery

open ZoomCalc T.Glide
open scoped Matrix

variable [Zoom]

local notation "Jac" => T.Glide.jac

section Jacobians

open Filter

variable [ArcTheory] {f g : K4 → K4}

/-- `g` is a branch above `x`. -/
theorem jac_right {x y : K4} (eq : g x = y)
    (hf : HolAt f y) (hg : HolAt g x)
    (right : (f ∘ g) =ᶠ[nhdsZ x] (fun z => z)) :
    Jac f y * Jac g x = 1 := by
  subst y
  rw [← jac_comp hf hg, jac_congr right, jac_id]

end Jacobians

variable [Request] [Design] [Forecast]

section Widths

variable (s : Stage)

theorem αpos : 0 < s.α := mon_pos _
theorem αne : s.α ≠ 0 := (αpos s).ne'
theorem αexact : ExactPrice (s.fy ((1 - s.β) / 2)) s.α := .mon _
theorem αcheap : Price 0 s.α := by
  dprice s.weight_pos [αexact s]

theorem seam_shirt : s.seam ≤ s.shirt := by xpay s.weight_pos []
theorem seam_pos : 0 < s.seam := by xpay s.weight_pos []
theorem shirt_pos : 0 < s.shirt := (seam_pos s).trans_le (seam_shirt s)
theorem two_shirt_fee : 2*s.shirt ≤ s.fee := by xpay s.weight_pos []
theorem shirt_fee : s.shirt ≤ s.fee := by xpay s.weight_pos []
theorem fee_pos : 0 < s.fee := (shirt_pos s).trans_le (shirt_fee s)

variable {s} {r : Room}

theorem disc_Q {q} (hq : q ∈ r.Q s) : disc s.shirt q ⊆ r.Q s :=
  Spine.disc_strip hq

theorem disc_Y {y} (hy : y ∈ s.Y) : disc s.shirt y ⊆ s.Y := by
  intro z hd
  have hz : High _ (z 2 - y 2) := High.apply hd _
  change High _ (z 2)
  simpa only [sub_add_cancel] using hz.add hy

theorem wide_Q : WideZ (r.Q s) := ⟨_, fun _ => disc_Q⟩
theorem wide_Y : WideZ s.Y := ⟨_, fun _ => disc_Y⟩

end Widths

variable {s : Stage} {r : Room} {G : Rest}

section Collar

theorem collar_from_depth {b : Ann K} {p : K}
    (h : b.Regular s.seam)
    (lo : mon (s.fy s.w) / 2 ≤ b.x p)
    (hi : b.x p ≤ 2 * mon (s.fy s.w)) :
    b.Collar p s.shirt s.seam := by
  refine ⟨h.toRegular, seam_shirt _, ?_⟩
  have px : Price (s.fy s.w) (b.x p) := by
    apply Price.of_abs_le (b := 2 * mon (s.fy s.w)) (by dprice s.weight_pos [])
    rw [abs_of_pos ((half_pos <| mon_pos _).trans_le lo)]
    exact hi.trans (le_abs_self _)
  have hp : High s.seam ((4 : K) * (p - b.pdag)) := by
    rw [show p - b.pdag = b.x p / b.a from
      (mul_div_cancel_left₀ _ h.a.pos.ne').symm, div_eq_mul_inv]
    dprice s.weight_pos [px, h.a.inv]
  have hh := hp.abs_lt h.quiet.priceLow
  rw [abs_mul, abs_of_pos h.quiet.pos, abs_of_pos (by karith : (0 : K) < 4)] at hh
  karith [hh, h.quiet.pos, h.pdag, abs_sub_le p b.pdag b.p₀]

variable (h : r.WellCut s G)
include h

theorem collar : r.ann.Collar r.pJ s.shirt s.seam :=
  collar_from_depth h.regular h.x_lo h.x_hi

theorem φ_maps {y} (hy : y ∈ s.Y) : r.φ y ∈ r.X s :=
  (collar h).chart_mem (h.deploy_maps hy)

theorem pitch_φ {y} (hy : y ∈ s.Y) : r.ann.pitch (r.φ y) = r.deploy y 2 :=
  h.regular.pitch_chart ((collar h).band (h.deploy_maps hy))

theorem φ_onto {x} (hx : x ∈ r.X s) : ∃ y ∈ s.Y, r.φ y = x := by
  obtain ⟨q, hq, eq⟩ := (collar h).onto hx
  exact ⟨r.fold q, h.fold_maps hq, by rw [φ, h.deploy_fold hq, eq]⟩

theorem disc_X {x} (hx : x ∈ r.X s) : disc s.fee x ⊆ r.X s :=
  (disc_anti (show s.shirt + s.seam ≤ s.fee by xpay s.weight_pos [])).trans
    ((collar h).disc_cinch hx)

variable [ArcTheory]

theorem φ_rate : ShiftRate (2 * s.shirt) s.Y r.φ :=
  (h.regular.chart_reg.comp h.deploy_rate
    (fun _ hy => (collar h).band (h.deploy_maps hy)) h.regular.width).mono (by
      xpay s.weight_pos [])

/-- A sleeve branch, centered in angular coordinates at guess from the base point. -/
theorem φ_branch {y} (hy : y ∈ s.Y) :
    ∃ g : K4 → K4, g (r.φ y) = y ∧
      ShiftRate (2 * s.shirt) (disc (2 * s.shirt) (r.φ y)) g ∧
      ∀ x ∈ disc (2 * s.shirt) (r.φ y), g x ∈ s.Y ∧ r.φ (g x) = x := by
  let q := r.deploy y
  have hq : q ∈ r.Q s := h.deploy_maps hy
  let f := r.ann.unchart (guess q)
  have er : s.shirt + s.seam ≤ 2 * s.shirt := by xpay s.weight_pos []
  have hf : ShiftRate s.seam (disc (2 * s.shirt) (r.φ y)) f :=
    h.regular.unchart_reg.slice _ (fun _ hx => (collar h).branch hq (disc_anti er hx))
  have hfq : f (r.φ y) = q := h.regular.unchart_chart ((collar h).band hq)
    (by simp [guess, q]) (by simp [guess, q])
  have mf : Set.MapsTo f (disc (2 * s.shirt) (r.φ y)) (r.Q s) :=
    fun _ hx => (collar h).unchart_mem hq (disc_anti er hx)
  refine ⟨fun x => r.fold (f x), (congrArg r.fold hfq).trans (h.fold_deploy hy),
    (h.fold_rate.comp hf mf (shirt_pos s).le).mono ((add_comm _ _).trans_le er), ?_⟩
  intro x hx
  refine ⟨h.fold_maps (mf hx), ?_⟩
  rw [φ, h.deploy_fold (mf hx)]
  exact (collar h).chart_unchart hq (disc_anti er hx)

end Collar

section Cheap

open Filter
variable [ArcTheory] (h : r.WellCut s G)
include h

theorem jac_deploy_fold {q} (hq : q ∈ r.Q s) :
    Jac r.deploy (r.fold q) * Jac r.fold q = 1 :=
  jac_right rfl (h.deploy_rate.atZ (h.fold_maps hq)) (h.fold_rate.atZ hq)
    (mem_of_superset (disc_mem_nhdsZ _) (fun _ hz => h.deploy_fold (disc_Q hq hz)))

theorem jac_fold_deploy {y} (hy : y ∈ s.Y) :
    Jac r.fold (r.deploy y) * Jac r.deploy y = 1 :=
  jac_right rfl (h.fold_rate.atZ (h.deploy_maps hy)) (h.deploy_rate.atZ hy)
    (mem_of_superset (disc_mem_nhdsZ _) (fun _ hz => h.fold_deploy (disc_Y hy hz)))

theorem φ_jac_inv {y} (hy : y ∈ s.Y) :
    ∃ M, Jac r.φ y * M = 1 ∧ Price (-(2 * s.shirt)) M := by
  obtain ⟨g, eq, hg, right⟩ := φ_branch h hy
  exact ⟨_, jac_right eq ((φ_rate h).atZ hy) (hg.atZ (mem_disc_self ..))
    (mem_of_superset (disc_mem_nhdsZ _) (fun x hx => (right x hx).2)),
    hg.price_jac (mem_disc_self ..)⟩

variable [TransferTheory] [FilterTheory]

omit h in
theorem cheap {f : K4 → K4} {U : Set K4} {w : ℝ}
    (hf : ShiftRate w U f) (wide : WideZ U) (le : w ≤ s.fee)
    (right : ∀ x ∈ U, ∃ M, Jac f x * M = 1 ∧ Price (-w) M) :
    Cheap s U f where
  rate := hf.mono le
  lip hx ht hd := (hf.mono le).mapsTo_disc hx ht (by rw [add_comm]; exact hd)
  jac_adapted := (hf.mono le).toAdapted.jac wide
  det_ne hx := Matrix.det_ne_zero_of_right_inverse (right _ hx).choose_spec.1
  jac_price hx := (hf.mono le).price_jac hx
  inv_price hx := by
    obtain ⟨M, e, p⟩ := right _ hx
    rw [Matrix.inv_eq_right_inv e]
    exact p.mono (neg_le_neg le)

theorem deploy_cheap : Cheap s s.Y r.deploy :=
  cheap h.deploy_rate wide_Y (shirt_fee s) fun _ hy =>
    ⟨_, mul_eq_one_comm.mp (jac_fold_deploy h hy), h.fold_rate.price_jac (h.deploy_maps hy)⟩

theorem fold_cheap : Cheap s (r.Q s) r.fold :=
  cheap h.fold_rate wide_Q (shirt_fee s) fun _ hq =>
    ⟨_, mul_eq_one_comm.mp (jac_deploy_fold h hq), h.deploy_rate.price_jac (h.fold_maps hq)⟩

theorem φ_cheap : Cheap s s.Y r.φ :=
  cheap (φ_rate h) wide_Y (two_shirt_fee s) fun _ => φ_jac_inv h

end Cheap

section Dilation

omit [Request] [Design] [Forecast] in
theorem dil_sub (a : K) (u v : K4) : dil a (u-v) = dil a u - dil a v :=
  map_sub (dilLin a) u v

variable (s)

theorem dil_out (y : K4) : dil s.α (dil s.α⁻¹ y) = y := by
  rw [← dil_mul, mul_inv_cancel₀ (αne s), dil_one]

theorem dil_in (u : K4) : dil s.α⁻¹ (dil s.α u) = u := by
  rw [← dil_mul, inv_mul_cancel₀ (αne s), dil_one]

theorem weight_price (i : Fin 4) : Price 0 (dilWeight s.α i) := by
  fin_cases i
  · exact αcheap s
  · change Price 0 (s.α ^ 2)
    dprice [αcheap s]
  · exact αcheap s
  · exact Price.one

theorem weight_inv_price (i : Fin 4) :
    Price (s.fy (s.β - 1)) (dilWeight s.α⁻¹ i) := by
  have h : Price (s.fy (s.β - 1)) s.α⁻¹ := by dprice s.weight_pos [αexact s]
  fin_cases i
  · exact h
  · change Price _ (s.α⁻¹ ^ 2)
    dprice s.weight_pos [αexact s]
  · exact h
  · exact Price.one.mono (by xpay s.weight_pos [])

theorem dil_high {p} {v : K4} (hv : High p v) : High p (dil s.α v) := by
  refine high_pi_iff.mpr fun i => ?_
  exact ((weight_price s i).mul_high (hv.apply i)).mono (zero_add p).ge

theorem dil_high_inv {p} {v : K4} (hv : High p (dil s.α v)) :
    High (s.fy (s.β - 1) + p) v := by
  rw [← dil_in s v]
  exact high_pi_iff.mpr fun i => (weight_inv_price s i).mul_high (hv.apply i)

theorem dil_disc {p} {u : K4} :
    Set.MapsTo (dil s.α) (disc p u) (disc p (dil s.α u)) := by
  intro v hd
  change High _ (_ - _)
  rw [← dil_sub]
  exact dil_high s hd

theorem dil_rate : ShiftRate 0 s.U (dil s.α) :=
  ⟨⟨LiftsOn.id.linear (dilLin _), fun _ _ => Hol.id.linear (dilLin _)⟩,
    fun _ _ _ hd => dil_disc s hd⟩

variable {s}

theorem inverse_mem {y} (hy : y ∈ s.Y) : dil s.α⁻¹ y ∈ s.U := by
  change dil s.α (dil s.α⁻¹ y) ∈ s.Y
  rwa [dil_out]

theorem disc_U {u} (hu : u ∈ s.U) : disc s.shirt u ⊆ s.U :=
  fun _ hd => disc_Y hu (dil_disc s hd)

end Dilation

theorem localKit [ArcTheory] [TransferTheory] [FilterTheory] (h : r.WellCut s G) :
    r.LocalKit s where
  disc_U hu := (disc_anti (shirt_fee s)).trans (disc_U hu)
  disc_Y hy := (disc_anti (shirt_fee s)).trans (disc_Y hy)
  disc_Q hq := (disc_anti (shirt_fee s)).trans (disc_Q hq)
  disc_X := disc_X h
  Q_quiet hq := (collar h).quiet hq
  Q_band := (collar h).band
  X_tube := (collar h).tube
  φ_rate := φ_rate h
  φ_maps := φ_maps h
  φ_onto := φ_onto h
  pitch_φ := pitch_φ h
  deploy_cheap := deploy_cheap h
  fold_cheap := fold_cheap h
  φ_cheap := φ_cheap h

section Coordinates

omit [Request] [Design] [Forecast] in
theorem move_back {f : Frame} {w : ℝ} (hf : f.Valid w) (q) :
    f.move (f.back q) = q := by
  ext i
  fin_cases i
  · have hn := mul_ne_zero hf.α_pos.ne' hf.drift.ct_ne
    change f.α * f.ct * ((q 0 - f.τ * q 3) / _) + f.τ * q 3 = q 0
    rw [mul_div_cancel₀ _ hn, sub_add_cancel]
  · have hn := mul_ne_zero (pow_ne_zero 2 hf.α_pos.ne') hf.drift.cu_ne
    let a := f.α * f.cz * f.back q 0
    change a + _ * ((q 1 - f.dz * q 3 - a) / _) + f.dz * q 3 = q 1
    rw [mul_div_cancel₀ _ hn, add_sub_cancel, sub_add_cancel]
  · exact mul_div_cancel₀ _ hf.α_pos.ne'
  · rfl

theorem lateral {v} (hv : s.PenDeck v) : v 2 = 0 ∧ Turn (v 3) :=
  ⟨(mul_eq_zero.mp hv.2.2.1).resolve_left (αne s), hv.2.2.2⟩

theorem penDeck_iff (s : Stage) (v) : s.PenDeck v ↔
    (∃ a b k, IntK k ∧ v = shift4 a b k) ∧ s.frame.t v = 0 ∧ Turn (s.frame.z v) := by
  have hn : 2 * K.pi ≠ 0 := (mul_pos zero_lt_two K.pi_pos).ne'
  constructor
  · intro hv
    refine ⟨⟨v 0, v 1, _, (lateral hv).2, ?_⟩, hv.1, hv.2.1⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact (lateral hv).1
    · exact (mul_div_cancel₀ _ hn).symm
  · rintro ⟨⟨a,b,k,hk,rfl⟩,ht,hz⟩
    refine ⟨ht,hz,mul_zero _,?_⟩
    change IntK ((2 * K.pi * k) / _)
    rwa [mul_div_cancel_left₀ _ hn]

variable {u v : K4}

theorem shift_mem (hu : u ∈ s.U) (h₂ : v 2 = 0) : u + v ∈ s.U := by
  change High _ (_ * (u 2 + v 2))
  rw [h₂, add_zero]
  exact hu

variable (h : r.WellCut s G)
include h

theorem deploy_dil_shift (hu : u ∈ s.U) (h₂ : v 2 = 0) (h₃ : Turn (v 3)) :
    r.deploy (dil s.α (u + v)) = r.deploy (dil s.α u) + s.frame.move v := by
  have g₂ : dil s.α v 2 = 0 := mul_eq_zero_of_right _ h₂
  have g₃ : Turn (dil s.α v 3) := by
    change Turn (1 * v 3)
    rwa [one_mul]
  rw [dil_add, h.deploy_shift hu g₂ g₃, dil_in]

theorem pen_shift (hu : u ∈ s.U) (h₂ : v 2 = 0) (h₃ : Turn (v 3)) :
    r.pen s (u + v) = AxK.shiftT (s.frame.t v) (AxK.rot (s.frame.z v) (r.pen s u)) := by
  rw [pen, φ, deploy_dil_shift h hu h₂ h₃]
  exact h.regular.chart_shift_turn ((collar h).band (h.deploy_maps hu))
    (mul_eq_zero_of_right _ h₂) h₃

theorem pen_rev (hu : u ∈ s.U) : r.pen s (rev u) = AxK.rev (r.pen s u) := by
  rw [pen, φ, ← rev_dil, h.deploy_rev hu]
  exact h.regular.chart_flip ((collar h).band (h.deploy_maps hu))

theorem injective (hu : u ∈ s.U) (hv : v ∈ s.U)
    (eq : r.deploy (dil s.α u) = r.deploy (dil s.α v)) : u = v := by
  rw [← dil_in s u, ← dil_in s v, ← h.fold_deploy (y := dil s.α u) hu, eq, h.fold_deploy hv]

/-- Fibers on the Penrose sleeve. For the forward implication we move by a *known*
PenDeck vector (by inverting the frame), then use injectivity to identify this
with `u - v`. -/
theorem pen_eq (hu : u ∈ s.U) (hv : v ∈ s.U) :
    r.pen s u = r.pen s v ↔ s.PenDeck (u - v) := by
  unfold pen φ
  rw [h.regular.chart_eq ((collar h).band (h.deploy_maps hu))
    ((collar h).band (h.deploy_maps hv))]
  constructor
  · intro hd
    let w := s.frame.back (r.deploy (dil s.α u) - r.deploy (dil s.α v))
    have hw : s.PenDeck w := by
      unfold Stage.PenDeck w
      rwa [move_back h.valid.frame]
    have e : v + w = u := by
      apply injective h (shift_mem hv (lateral hw).1) hu
      rw [deploy_dil_shift h hv (lateral hw).1 (lateral hw).2,
        move_back h.valid.frame, add_sub_cancel]
    rw [← e, add_sub_cancel_left]
    exact hw
  · intro hd
    rw [show u = v + (u - v) from (add_sub_cancel ..).symm,
      deploy_dil_shift h hv (lateral hd).1 (lateral hd).2, add_sub_cancel_left]
    exact hd

theorem pen_desc : s.Desc (r.pen s) := by
  intro _ hu _ hv
  rwa [pen_eq h (shift_mem hu (lateral hv).1) hu, add_sub_cancel_left]

theorem pen_maps (hu : u ∈ s.U) : r.pen s u ∈ r.X s :=
  φ_maps h hu

theorem pen_onto {x} (hx : x ∈ r.X s) : ∃ u ∈ s.U, r.pen s u = x := by
  obtain ⟨y,hy,rfl⟩ := φ_onto h hx
  exact ⟨_, inverse_mem hy, by rw [pen, dil_out]⟩

theorem back_spec {x} (hx : x ∈ r.X s) :
    r.back s x ∈ s.U ∧ r.pen s (r.back s x) = x :=
  Classical.epsilon_spec (pen_onto h hx)

variable [ArcTheory]

theorem pen_rate : ShiftRate s.fee s.U (r.pen s) := by
  have hφ := (φ_rate h).mono (two_shirt_fee s)
  exact (hφ.comp (dil_rate s) (fun _ hu => hu) (fee_pos s).le).mono (zero_add _).le

theorem pen_branch (hu : u ∈ s.U) : ∃ k, r.PenBranch s u k := by
  obtain ⟨g, eq, hg, right⟩ := φ_branch h (y := dil s.α u) hu
  change g (r.pen s u) = _ at eq
  have h' : ShiftRate s.fee (disc s.fee (r.pen s u)) g :=
    (hg.mono (two_shirt_fee s)).restrict (disc_anti (two_shirt_fee s))
  refine ⟨fun x => dil s.α⁻¹ (g x), ?_, h'.lifts.linear (dilLin _),
    (h'.hol _ (mem_disc_self ..)).linear (dilLin _), ?_, ?_, ?_⟩
  · show dil _ _ = _
    rw [eq, dil_in]
  · exact fun hx => inverse_mem (right _ (disc_anti (two_shirt_fee s) hx)).1
  · intro x hx
    change r.φ (dil _ (dil _ _)) = _
    rw [dil_out]
    exact (right _ (disc_anti (two_shirt_fee s) hx)).2
  · intro t x ht hx
    rw [dil_sub, dil_out, ← eq]
    exact h'.mapsTo_disc (mem_disc_self ..) ht (by rwa [add_comm])

theorem coordKit : r.CoordKit s where
  pen_maps := pen_maps h
  pen_onto := pen_onto h
  pen_eq := pen_eq h
  pen_shift := pen_shift h
  pen_rev := pen_rev h
  pen_desc := pen_desc h
  penDeck_iff := penDeck_iff s
  pen_rate := pen_rate h
  back_spec := back_spec h
  pen_branch := pen_branch h

end Coordinates

/-! ## Deploying fields -/

section Mount

open Ultra

theorem pen_selector (h : r.WellCut s G) :
    ∃ F : Hy ((Fin 4 → ℝ) → Fin 4 → ℝ), ∀ x ∈ r.X s,
    ∀ a : Hy (Fin 4 → ℝ), Reads x a →
    ∃ u ∈ s.U, r.pen s u = x ∧ Reads u (F a) := by
  obtain ⟨F,hF⟩ := h.selector
  obtain ⟨D,hD⟩ : LiftsOn (dil s.α⁻¹) s.Y := LiftsOn.id.linear (dilLin _)
  refine ⟨D ∘ F, ?_⟩
  intro x hx a ha
  obtain ⟨y,hy,rfl,hr⟩ := hF x hx a ha
  exact ⟨_, inverse_mem hy, by rw [pen, dil_out], hD hy hr⟩

variable {A B R S : Type}

theorem liftsOn_of_pen [Reps A R] [Reps B S] (h : r.WellCut s G)
    {Z : Set A} {g : A × K4 → B}
    (hg : LiftsOn (fun z => g (z.1, r.pen s z.2)) (Z ×ˢ s.U)) :
    LiftsOn g (Z ×ˢ r.X s) := by
  obtain ⟨F,hF⟩ := pen_selector h
  obtain ⟨H,hH⟩ := hg
  refine ⟨fun z => H (z.1, F z.2), ?_⟩
  rintro ⟨a,x⟩ ⟨ha,hx⟩ z hz
  obtain ⟨u,hu,rfl,hr⟩ := hF x hx z.2 hz.snd
  exact hH (a := (a,u)) ⟨ha,hu⟩ (hz.fst.pair hr)

omit [Request] [Design] [Forecast] in
/-- Extension by zero across an open valuation gap. -/
theorem extend [Reps A R] [Reps B S] [Zero B] {U V : Set A}
    {p q : ℝ} {c : A → K} {f : A → B}
    (hc : LiftsOn c U)
    (hV : ∀ x ∈ U, High p (c x) → x ∈ V)
    (hf : LiftsOn f V) (hp : p < q)
    (hs : ∀ x ∈ U, f x ≠ 0 → Price q (c x)) :
    LiftsOn f U :=
  .glue₂ (.highK hc p) (.not_priceK hc q)
    (fun _ _ => or_iff_not_imp_right.mpr fun h => (not_not.mp h).high hp)
    (hf.mono fun _ hx => hV _ hx.1 hx.2)
    ((LiftsOn.const 0).congr fun _ hx =>
      (not_ne_iff.mp fun ha => hx.2 (hs _ hx.1 ha)).symm)

section Glue

variable [Reps A R] [Reps B S] [Zero B] {Z : Set A} {g : A × K4 → B} {p : ℝ}

theorem glue_cart (h : r.WellCut s G)
    (hg : LiftsOn g (Z ×ˢ r.X s)) (hp : s.shirt < p)
    (hs : ∀ a ∈ Z, ∀ x, g (a, x) ≠ 0 → Price p (r.ann.pitch x - r.pJ)) :
    LiftsOn g (Z ×ˢ Set.univ) :=
  extend (V := Z ×ˢ r.X s)
    ((h.regular.pitch_lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).sub (.const r.pJ))
    (fun _ hx hd => ⟨hx.1,hd⟩) hg hp (fun _ hx => hs _ hx.1 _)

theorem glue_pen
    (hg : LiftsOn g (Z ×ˢ s.U)) (hp : s.shirt < p)
    (hs : ∀ a ∈ Z, ∀ u, g (a, u) ≠ 0 → Price p (s.α * u 2)) :
    LiftsOn g (Z ×ˢ Set.univ) :=
  extend (V := Z ×ˢ s.U) ((LiftsOn.const s.α).mul (LiftsOn.id.snd.apply 2))
    (fun _ hx hd => ⟨hx.1,hd⟩) hg hp (fun _ hx => hs _ hx.1 _)

end Glue

variable [Zero A] {f : K4 → A}

theorem mount_pen (h : r.WellCut s G) (hf : s.Desc f) {u} (hu : u ∈ s.U) :
    r.mount s f (r.pen s u) = f u := by
  have hx := pen_maps h hu
  rw [mount, ite_eq_left hx]
  obtain ⟨hv,he⟩ := back_spec h hx
  have eq := hf u hu _ ((pen_eq h hv hu).mp he)
  rwa [add_sub_cancel] at eq

variable [Reps A R]

theorem mount_lifts (h : r.WellCut s G) (hf : s.Desc f) (hl : LiftsOn f s.U) :
    LiftsOn (r.mount s f) (r.X s) := by
  obtain ⟨F,hF⟩ := pen_selector h
  obtain ⟨H,hH⟩ := hl
  refine ⟨H ∘ F, ?_⟩
  intro x hx z hz
  obtain ⟨u,hu,rfl,hr⟩ := hF x hx z hz
  rw [mount_pen h hf hu]
  exact hH hu hr

variable {p : ℝ}

/-- The normal displacement preserves smallness up to a high-order floor. -/
theorem n_price_iff (h : r.Placement s) {y} (hy : y ∈ s.Y)
    (hp : p ≤ s.fy (s.cost / 2)) :
    Price p (r.deploy y 2 - r.pJ) ↔ Price p (y 2) := by
  let ε := mon (s.fy (s.cost / 2))
  have he : 0 < ε := mon_pos _
  have hbd := h.deploy_n hy
  change |_ - _| ≤ _ + ε at hbd
  have move {a b : K} (ha : Price p a) (hb : |b| ≤ 2 * (|a| + ε)) : Price p b := by
    have pe : Price p ε := (ExactPrice.mon _).price.mono hp
    have hc := (Price.ofNat 2).mul (ha.abs.add pe)
    rw [zero_add] at hc
    exact hc.of_abs_le (hb.trans (le_abs_self _))
  have d : |r.pJ - (r.pJ - y 2)| = |y 2| := by rw [sub_sub_cancel]
  constructor
  · intro hd
    apply move hd
    have t := abs_sub_le r.pJ (r.deploy y 2) (r.pJ - y 2)
    rw [d, abs_sub_comm r.pJ] at t
    karith [t, hbd, he, abs_nonneg (r.deploy y 2 - r.pJ)]
  · intro hd
    apply move hd
    have t := abs_sub_le (r.deploy y 2) (r.pJ - y 2) r.pJ
    rw [abs_sub_comm (r.pJ - y 2) r.pJ, d] at t
    karith [d, t, hbd, he, abs_nonneg (y 2)]

variable (h : r.Proper s G)
include h

theorem mount_global (hf : s.Desc f) (hl : LiftsOn f s.U)
    (hp : s.shirt < p) (hs : ∀ u ∈ s.U, f u ≠ 0 → Price p (s.α * u 2)) :
    Lifts (r.mount s f) := by
  have q := lt_min hp (show s.shirt < s.fy (s.cost / 2) by xpay s.weight_pos [])
  refine extend (h.regular.pitch_lifts.sub (.const r.pJ)) (fun _ _ hx => hx)
    (mount_lifts h.toWellCut hf hl) q ?_
  intro x _ hx
  have hx' : x ∈ r.X s := by
    by_contra hn
    exact hx (mount_zero f hn)
  obtain ⟨u,hu,rfl⟩ := pen_onto h.toWellCut hx'
  rw [mount_pen h.toWellCut hf hu] at hx
  rw [pen, pitch_φ h.toWellCut hu, n_price_iff h.toPlacement hu (min_le_right ..)]
  exact (hs u hu hx).mono (min_le_left ..)

variable [ArcTheory]

theorem mount_uniform [Arcs A] {w : ℝ} (hf : s.Desc f) (hw : 0 ≤ w)
    (ha : Adapted w s.U f) (hp : s.shirt < p)
    (hs : ∀ u ∈ s.U, f u ≠ 0 → Price p (s.α * u 2)) :
    UniformZ (w + s.fy 2) (r.mount s f) := by
  have fee : s.fee ≤ w + s.fy 2 :=
    (show s.fee ≤ s.fy 2 by xpay s.weight_pos []).trans (le_add_of_nonneg_left hw)
  refine ⟨mount_global h hf ha.lifts hp hs, fun x => ?_⟩
  by_cases hx : x ∈ r.X s
  · obtain ⟨u,hu,rfl⟩ := pen_onto h.toWellCut hx
    obtain ⟨k,hk⟩ := pen_branch h.toWellCut hu
    refine ((ha.hol u hu).comp (hk.hol.mono (disc_anti fee)) ?_).congr ?_
    · intro x hd
      have hd' := hk.diff (sub_nonneg.mpr fee)
        (x := x) (by rw [sub_add_cancel]; exact hd)
      exact (dil_high_inv s hd').mono (by
        karith [show 0 ≤ s.fy (s.β - 1) + s.fy 2 - s.fee by xpay s.weight_pos []])
    · intro x hd
      have hd' := disc_anti fee hd
      exact (mount_pen h.toWellCut hf (hk.mem hd')).symm.trans
        (congrArg (r.mount s f) (hk.right hd'))
  · refine (Hol.const 0).congr fun x' hd => (mount_zero f ?_).symm
    exact fun hx' => hx (disc_X h.toWellCut hx' (disc_anti fee (mem_disc.mp hd).sub_symm))

theorem mountKit : r.MountKit s where
  liftsOn_of_pen := liftsOn_of_pen h.toWellCut
  glue_cart := glue_cart h.toWellCut
  glue_pen := glue_pen
  mount_pen hf := mount_pen h.toWellCut hf
  mount_lifts := mount_lifts h.toWellCut
  mount_global := mount_global h
  mount_uniform := mount_uniform h

end Mount

end Room.Gallery
end

/-! ## Tensor transformations -/

section
namespace Room.Gallery

open ZoomCalc T.Glide
open scoped Matrix

variable [Zoom]

local notation "Jac" => T.Glide.jac

abbrev dilM (a : K) := Matrix.diagonal (dilWeight a)
abbrev revM := Matrix.diagonal revWeight

theorem jac_dil (a : K) (u : K4) : Jac (dil a) u = dilM a := by
  rw [show dil a = (dilM a *ᵥ ·) from
    funext fun _ => funext fun _ => (Matrix.mulVec_diagonal ..).symm]
  exact jac_mulVec_const ..

theorem det_dilM (a : K) : (dilM a).det = a ^ 4 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  change a * a ^ 2 * a * 1 = _
  karith

theorem inv_dilM {a : K} (ha : a ≠ 0) : (dilM a)⁻¹ = dilM a⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun i => by
    rw [← dilWeight_mul, mul_inv_cancel₀ ha, dilWeight_one])

theorem revM_mulVec (u : K4) : revM *ᵥ u = rev u := by
  funext i
  rw [Matrix.mulVec_diagonal, rev_apply]

theorem revM_mul : revM * revM = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg _ (funext revWeight_self)

theorem revM_det : revM.det = -1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  change (-1 : K) * -1 * 1 * -1 = _
  karith

theorem diagonal_price {w : ℝ} {v : K4} (h : ∀ i, Price w (v i)) :
    Price w (Matrix.diagonal v) := by
  intro i j
  by_cases he : i = j
  · subst j; rw [Matrix.diagonal_apply_eq]; exact h _
  · rw [Matrix.diagonal_apply_ne _ he]; exact .zero

theorem rate_abs [ArcTheory] {U : Set K4} {f : K4 → K} {w : ℝ}
    (h : Rate w U f) (lo : ∀ x ∈ U, Low w (f x)) (hw : 0 ≤ w) :
    Rate (3*w) U (fun x => |f x|) := by
  have le : w ≤ 3*w := by karith [hw]
  refine ⟨⟨h.lifts.abs, fun x hx => ?_⟩, fun _ hx _ hd => ((h.mono le).val _ hx _ hd).abs⟩
  have d {y} (hd : y ∈ disc (3*w) x) : |f y - f x| < |f x| := by
    have high := h.high_diff hx hd le
    rw [show 3*w - 2*w = w by karith] at high
    exact high.abs_lt (lo x hx)
  have hol := (h.mono le).hol x hx
  rcases le_total 0 (f x) with hx|hx
  · refine hol.congr (fun _ hd => (abs_of_pos ?_).symm)
    have k := d hd
    rw [abs_of_nonneg hx] at k
    karith [(abs_lt.mp k).1]
  · refine hol.neg.congr (fun _ hd => (abs_of_neg ?_).symm)
    have k := d hd
    rw [abs_of_nonpos hx] at k
    karith [(abs_lt.mp k).2]

theorem det_low {A B : KMat 4 4} {w : ℝ} (he : A * B = 1)
    (hb : Price (-w) B) (hw : 0 ≤ w) : Low (4*w) A.det := by
  have f : Rate w (Set.univ : Set K4) (fun _ => B) := Rate.const hb
  have p := (f.det hw).price (Set.mem_univ 0)
  change Price _ B.det at p
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at p
  have h1 : A.det * B.det = 1 := by rw [← Matrix.det_mul, he, Matrix.det_one]
  intro ha
  have h2 := ha.mul_price p
  rw [h1, add_neg_cancel] at h2
  exact (show Low 0 (1 : K) by dprice []) h2

variable [Request] [Design] [Forecast] [ArcTheory] {s : Stage} {r : Room} {G : Rest} {u : K4}

section Blocks

variable (h : r.WellCut s G)
include h

theorem boost_eq (hu : u ∈ s.U) :
    r.boost s u = Jac r.φ (dil s.α u) * dilM s.α := by
  rw [← jac_dil _ u]
  exact jac_comp ((φ_rate h).atZ hu) ((dil_rate s).atZ hu)

theorem lower_eq (hu : u ∈ s.U) :
    r.lower s u = dilM s.α⁻¹ * (Jac r.φ (dil s.α u))⁻¹ := by
  rw [lower, boost_eq h hu, Matrix.mul_inv_rev, inv_dilM (αne s)]

theorem tick_eq (hu : u ∈ s.U) :
    r.tick s u = |(Jac r.φ (dil s.α u)).det| * s.α ^ 4 := by
  rw [tick, boost_eq h hu, Matrix.det_mul, det_dilM, abs_mul, abs_of_pos (pow_pos (αpos s) _)]

theorem φ_det_low {y} (hy : y ∈ s.Y) : Low (4 * (2*s.shirt)) (Jac r.φ y).det := by
  obtain ⟨_,e,p⟩ := φ_jac_inv h hy
  exact det_low e p (by xpay s.weight_pos [])

theorem boost_det (hu : u ∈ s.U) : (r.boost s u).det ≠ 0 := by
  rw [boost_eq h hu, Matrix.det_mul, det_dilM]
  exact mul_ne_zero (φ_det_low h hu).ne_zero (pow_ne_zero _ (αne s))

theorem lower_price (hu : u ∈ s.U) : Price (s.fy (-1)) (r.lower s u) := by
  obtain ⟨_,e,p⟩ := φ_jac_inv h (y := dil s.α u) hu
  rw [lower_eq h hu, Matrix.inv_eq_right_inv e]
  exact ((diagonal_price (weight_inv_price s)).mul p).mono (by xpay s.weight_pos [])

omit h [ArcTheory] in
theorem αfour (s : Stage) : ExactPrice (s.fy (2 * (1 - s.β))) (s.α ^ 4) := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  dprice s.weight_pos [αexact s]

theorem tick_inv_price (hu : u ∈ s.U) : Price (s.fy (-2)) (r.tick s u)⁻¹ := by
  rw [tick_eq h hu]
  dprice s.weight_pos [φ_det_low h (y := dil s.α u) hu, αfour s]

variable [TransferTheory] [FilterTheory]

theorem φ_jrate : Rate (2*s.shirt) s.Y (Jac r.φ) := (φ_rate h).jac wide_Y

theorem φ_det_rate : Rate (4 * (2*s.shirt)) s.Y (fun y => (Jac r.φ y).det) := by
  have hd := (φ_jrate h).det (by xpay s.weight_pos [])
  rwa [Fintype.card_fin, Nat.cast_ofNat] at hd

theorem tick_price (hu : u ∈ s.U) :
    Price (s.fy (2 * (1 - s.β)) - s.fee) (r.tick s u) := by
  rw [tick_eq h hu]
  exact (((φ_det_rate h).price hu).abs.mul (αfour s).price).mono (by xpay s.weight_pos [])

omit h [TransferTheory] [FilterTheory] in
theorem in_both {A R : Type} [Arcs A] [Reps A R] {f g : K4 → A}
    (hg : Adapted s.fee s.Y g)
    (eq : ∀ u ∈ s.U, f u = g (dil s.α u)) :
    Adapted s.fee s.U f ∧ Adapted s.fee s.Y (fun y => f (dil s.α⁻¹ y)) := by
  have hd := hg.comp_shift (dil_rate s) (fun _ hu => hu) (fee_pos s).le
  rw [zero_add] at hd
  refine ⟨hd.congr (fun _ hu _ hv => (eq _ (disc_U hu (disc_anti (shirt_fee s) hv))).symm),
    hg.congr ?_⟩
  intro y hy z hz
  have hz' := inverse_mem (disc_Y hy (disc_anti (shirt_fee s) hz))
  show g z = f _
  rw [eq _ hz', dil_out]

theorem boost_reg :
    Adapted s.fee s.U (r.boost s) ∧ Adapted s.fee s.Y (fun y => r.boost s (dil s.α⁻¹ y)) :=
  in_both (((φ_jrate h).mono (two_shirt_fee s)).toAdapted.mul (.const (dilM s.α)))
    (fun _ => boost_eq h)

theorem lower_reg :
    Adapted s.fee s.U (r.lower s) ∧ Adapted s.fee s.Y (fun y => r.lower s (dil s.α⁻¹ y)) := by
  have hi := ((φ_jrate h).matrix_inv (fun _ => φ_det_low h)
    (by xpay s.weight_pos []) (by xpay s.weight_pos [])).mono (v := s.fee)
    (by rw [Fintype.card_fin, Nat.cast_ofNat]; xpay s.weight_pos [])
  exact in_both ((Adapted.const (dilM s.α⁻¹)).mul hi.toAdapted) (fun _ => lower_eq h)

theorem φ_abs_det_rate :
    Rate (3 * (4 * (2*s.shirt))) s.Y (fun y => |(Jac r.φ y).det|) :=
  rate_abs (φ_det_rate h) (fun _ => φ_det_low h) (by xpay s.weight_pos [])

theorem tick_reg :
    Adapted s.fee s.U (r.tick s) ∧ Adapted s.fee s.Y (fun y => r.tick s (dil s.α⁻¹ y)) :=
  in_both (((φ_abs_det_rate h).mono (v := s.fee) (by xpay s.weight_pos [])).toAdapted.mul
    (.const (s.α ^ 4))) (fun _ => tick_eq h)

theorem tick_inv_reg :
    Adapted s.fee s.U (fun u => (r.tick s u)⁻¹) ∧
    Adapted s.fee s.Y (fun y => (r.tick s (dil s.α⁻¹ y))⁻¹) := by
  have hi := ((φ_abs_det_rate h).inv (fun _ hy => (φ_det_low h hy).abs)
    (by xpay s.weight_pos []) (by xpay s.weight_pos [])).mono (v := s.fee)
    (by xpay s.weight_pos [])
  refine in_both (hi.toAdapted.mul (.const (s.α ^ 4)⁻¹)) ?_
  intro u hu
  rw [tick_eq h hu, mul_inv]

end Blocks

section Symmetries

open Filter

omit [Request] [Design] [Forecast] in
theorem jac_translation {f : K4 → K4} {x v : K4} {A} {b : K4}
    (h₀ : HolAt f x) (h₁ : HolAt f (x + v))
    (e : ∀ᶠ y in nhdsZ x, f (y + v) = b + A *ᵥ f y) :
    Jac f (x + v) = A * Jac f x := by
  have eq : f ∘ (· + v) =ᶠ[nhdsZ x] (fun y => b + A *ᵥ y) ∘ f := e
  have h := jac_congr eq
  rw [jac_comp (x := x) (G := (· + v)) h₁ (HolAt.id.add (.const v)), jac_comp _ h₀, jac_affine] at h
  · have add : Jac (· + v) x = 1 := by
      rw [show (· + v) = (fun y => v + (1 : KMat 4 4) *ᵥ y) by
        funext y; rw [Matrix.one_mulVec, add_comm], jac_affine]
    rwa [add, mul_one] at h
  · exact (HolAt.const b).add (HolAt.id.linear (Matrix.toLin' A))

omit [Request] [Design] [Forecast] in
theorem jac_rev {f : K4 → K4} {x : K4} {A}
    (h₀ : HolAt f x) (h₁ : HolAt f (rev x))
    (e : ∀ᶠ y in nhdsZ x, f (rev y) = A *ᵥ f y) :
    Jac f (rev x) = A * Jac f x * revM := by
  have eq : f ∘ rev =ᶠ[nhdsZ x] (A *ᵥ ·) ∘ f := e
  have h := jac_congr eq
  have j : Jac rev x = revM := by
    rw [← funext revM_mulVec, jac_mulVec_const]
  have hr : HolAt rev x := HolAt.id.linear revLin
  rw [jac_comp h₁ hr, jac_comp _ h₀, jac_mulVec_const, j] at h
  · rw [← h, mul_assoc, revM_mul, mul_one]
  · exact HolAt.id.linear (Matrix.toLin' A)

variable (h : r.WellCut s G)
include h

theorem boost_desc : s.Desc (r.boost s) := by
  intro u hu v hv
  have eq := jac_translation (A := 1) (b := 0) ((pen_rate h).atZ hu)
    ((pen_rate h).atZ (shift_mem hu (lateral hv).1))
    (eventually_of_mem (disc_mem_nhdsZ s.shirt) (fun _ hd => by
      rw [Matrix.one_mulVec, zero_add]
      exact pen_desc h _ (disc_U hu hd) _ hv))
  exact eq.trans (one_mul _)

variable [AxK.Theory]

theorem boost_shift {v : K4} (hu : u ∈ s.U) (h₂ : v 2 = 0) (h₃ : Turn (v 3)) :
    r.boost s (u + v) = AxK.rotM (s.frame.z v) * r.boost s u := by
  apply jac_translation (b := s.frame.t v • AxK.dt)
    ((pen_rate h).atZ hu) ((pen_rate h).atZ (shift_mem hu h₂))
  apply eventually_of_mem (disc_mem_nhdsZ s.shirt)
  intro z hz
  rw [pen_shift h (disc_U hu hz) h₂ h₃, AxK.rotM_mulVec, AxK.shiftT_eq_add_smul, add_comm]

theorem boost_rev (hu : u ∈ s.U) :
    r.boost s (rev u) = AxK.revM * r.boost s u * revM := by
  apply jac_rev ((pen_rate h).atZ hu) ((pen_rate h).atZ hu)
  exact eventually_of_mem (disc_mem_nhdsZ s.shirt) fun _ hd =>
    (pen_rev h (disc_U hu hd)).trans (AxK.revM_mulVec _).symm

end Symmetries

omit [ArcTheory] in
theorem norm_specs (h : r.WellCut s G) :
    0 < r.norm s ∧ Price (s.fy (-1)) (r.norm s) ∧
    Price (s.fy (1 - s.β) - s.fee) ((r.norm s)⁻¹) := by
  refine ⟨inv_pos.mpr (pow_pos (mul_pos h.len.pos (αpos s)) _), ?_⟩
  unfold norm
  dprice s.weight_pos [αexact s, h.len.val, h.len.priceLow]

theorem blockKit [AxK.Theory] [TransferTheory] [FilterTheory] (h : r.WellCut s G) :
    r.BlockKit s where
  pen_nice hu := Cal.niceV_zoom.mpr ((pen_rate h).atZ hu)
  boost_det := boost_det h
  tick_pos hu := abs_pos.mpr (boost_det h hu)
  norm_pos := (norm_specs h).1
  boost_price hu := (pen_rate h).price_jac hu
  lower_price := lower_price h
  tick_price := tick_price h
  tick_inv_price := tick_inv_price h
  norm_price := (norm_specs h).2.1
  norm_inv_price := (norm_specs h).2.2
  boost_adapted := (boost_reg h).1
  lower_adapted := (lower_reg h).1
  tick_adapted := (tick_reg h).1
  tick_inv_adapted := (tick_inv_reg h).1
  boost_unscaled := (boost_reg h).2
  lower_unscaled := (lower_reg h).2
  tick_unscaled := (tick_reg h).2
  tick_inv_unscaled := (tick_inv_reg h).2
  boost_desc := boost_desc h
  lower_desc _ hu _ hv := by unfold lower; rw [boost_desc h _ hu _ hv]
  tick_desc _ hu _ hv := by unfold tick; rw [boost_desc h _ hu _ hv]
  boost_shift := boost_shift h
  lower_shift hu h₂ h₃ := by
    have eq (z) : (AxK.rotM z)⁻¹ = (AxK.rotM z)ᵀ := by
      apply Matrix.inv_eq_right_inv
      rw [AxK.transpose_rotM, ← AxK.rotM_add, add_neg_cancel, AxK.rotM_zero]
    unfold lower
    rw [boost_shift h hu h₂ h₃, Matrix.mul_inv_rev, eq]
  tick_shift hu h₂ h₃ := by
    unfold tick
    rw [boost_shift h hu h₂ h₃, Matrix.det_mul, AxK.det_rotM, one_mul]
  boost_rev := boost_rev h
  lower_rev hu := by
    unfold lower
    rw [boost_rev h hu, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.inv_eq_right_inv revM_mul, Matrix.inv_eq_right_inv AxK.revM_mul_self,
      mul_assoc]
  tick_rev hu := by
    unfold tick
    rw [boost_rev h hu, Matrix.det_mul, Matrix.det_mul, AxK.det_revM, revM_det,
      neg_mul, one_mul, mul_neg_one, neg_neg]

/-! ## Field operations -/

section Field

open EE.Spot Cal

omit [ArcTheory]

theorem pullG_eq (r : Room) (s : Stage) (g : Metric) :
    r.pullG s g = (fun y => r.norm s • EE.Spot.pull (r.pen s) g y) := rfl

theorem pen_chart (h : r.BlockKit s) (hu : u ∈ s.U) : IsChartAt (r.pen s) u :=
  ⟨h.pen_nice hu, h.boost_det hu⟩

variable [Cal.ZoomTheory]

theorem pullG_metric (h : r.BlockKit s) (hu : u ∈ s.U) {g : Metric}
    (hg : IsMetricAt g (r.pen s u)) : IsMetricAt (r.pullG s g) u := by
  rw [pullG_eq]
  exact (hg.pull (pen_chart h hu)).smul (nice_const _) h.norm_pos.ne'

theorem vol_norm (r : Room) (s : Stage) (g : Metric) (u) :
    vol (r.pullG s g) u = r.norm s ^ 2 * vol (EE.Spot.pull (r.pen s) g) u := by
  rw [pullG_eq]
  exact vol_smul (Fintype.card_fin _) (fun _ => r.norm s)

theorem pullG_vol (r : Room) (s : Stage) (g : Metric) (u) :
    vol (r.pullG s g) u = (r.norm s ^ 2 * r.tick s u) * vol g (r.pen s u) := by
  rw [vol_norm, vol_pull, mul_assoc]
  rfl

omit [Request] [Design] [Forecast] in
theorem boundary_smul {a : K} (ha : a ≠ 0) {g h : Metric} (hg : niceM g u) (hh : niceM h u)
    {ν μ : K4 → K} (hμ : ν u = a ^ 2 * μ u) :
    boundary ν (fun y => a • g y) (fun y => a • h y) u = a • boundary μ g h u := by
  unfold boundary
  rw [dm_const_smul _ hg, dm_const_smul _ hh, inv_smul ha, hμ]
  have e := EE.boundary_rescale (mul_inv_cancel₀ ha) 1 (a ^ 2)
    (μ u) (g u)⁻¹ (dm g u) (h u) (dm h u)
  simp only [mul_one] at e
  rwa [sq, mul_assoc a a a⁻¹, mul_inv_cancel₀ ha, mul_one, ← sq] at e

variable [EE.Theory]

theorem pullG_density (h : r.BlockKit s) (Λ : K) (hu : u ∈ s.U) {g : Metric}
    (hg : IsMetricAt g (r.pen s u)) :
    density ((r.norm s)⁻¹ * Λ) (vol (r.pullG s g)) (r.pullG s g) u =
      r.toPenD s u (density Λ (vol g) g (r.pen s u)) := by
  have hc := pen_chart h hu
  refine (density_smul h.norm_pos.ne' (hg.pull hc).nice Λ _ (vol_norm r s g u)).trans ?_
  exact eq_of_push (J := r.boost s u) (h.boost_det hu).isUnit
    (hc.density_push hg Λ (vol g) (r.tick s u) vol_pull)

theorem pullG_boundary (k : r.BlockKit s) (hu : u ∈ s.U) {g h : Metric}
    (hg : IsMetricAt g (r.pen s u)) (hh : IsSymmAt h (r.pen s u)) :
    boundary (vol (r.pullG s g)) (r.pullG s g) (r.pullG s h) u =
      r.toPenB s u (boundary (vol g) g h (r.pen s u)) := by
  have hc := pen_chart k hu
  refine (boundary_smul k.norm_pos.ne' (hg.pull hc).nice (hh.pull hc.nice).nice
    (vol_norm r s g u)).trans ?_
  have e := hc.boundary_pull hg hh (vol g) (r.tick s u) vol_pull
  change r.boost s u *ᵥ _ = _ at e
  change _ = (r.norm s * r.tick s u) • (r.lower s u *ᵥ _)
  rw [mul_smul, ← Matrix.mulVec_smul, ← e, Matrix.mulVec_mulVec,
    k.lower_boost hu, Matrix.one_mulVec]

end Field

omit [Request] [Design] [Forecast] [ArcTheory] in
theorem dilate_eq (a : K) (g : Metric) (u) :
    dilate a g u = (a ^ 2)⁻¹ • ((dilM a)ᵀ * g (dil a u) * dilM a) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    smul_eq_mul, dilate, Matrix.of_apply, div_eq_mul_inv]
  karith

theorem pullG_dilate (h : r.WellCut s G) (hu : u ∈ s.U) {g m : Metric}
    (e : (r.len ^ 2)⁻¹ • T.Glide.pull g r.φ (dil s.α u) = m (dil s.α u)) :
    r.pullG s g u = dilate s.α m u := by
  change r.norm s • ((r.boost s u)ᵀ * g (r.φ _) * r.boost s u) = _
  rw [boost_eq h hu, Matrix.transpose_mul, dilate_eq, ← e, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, norm, mul_pow, mul_inv_rev, T.Glide.pull]
  simp only [Matrix.mul_assoc]

variable [Cal.ZoomTheory] [EE.Theory]

theorem tensorKit (h : r.WellCut s G) (k : r.BlockKit s) :
    r.TensorKit s G where
  pullG_ann hu := pullG_dilate h hu (h.metric hu)
  pullG_metric hu := pullG_metric k hu
  pullG_vol _ _ := pullG_vol r s _ _
  pullG_density Λ _ _ hu := pullG_density k Λ hu
  pullG_boundary hu hg hn hh := pullG_boundary k hu hg ⟨hn,hh⟩

theorem kit [TransferTheory] [FilterTheory] [AxK.Theory] (h : r.Proper s G) :
    r.Kit s G :=
  let w := h.toWellCut
  let k := blockKit w
  ⟨localKit w, coordKit w, mountKit h, k, tensorKit w k⟩

end Room.Gallery
end

section

open ZoomCalc

theorem roomTheory [ArcTheory] [TransferTheory] [FilterTheory]
    [AxK.Theory] [Cal.ZoomTheory] [EE.Theory] : RoomTheory where
  kit h := Room.Gallery.kit h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.roomTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
