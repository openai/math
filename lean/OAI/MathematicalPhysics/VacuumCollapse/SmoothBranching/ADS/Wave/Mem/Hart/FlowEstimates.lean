module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow.Engine

/-!
# Potential estimates between active species

Reflecting ADS §hmem. All widths here are within a haze factor of one.

* `trim`: removal of the logarithmic tail in a single crossing
  contribution.
* Estimates on `trim`, on the raw trap, and for changes in width
  and crossing angle. At the receiver we retain the same Sobolev
  order on trimming or changing width. For exchange, i.e. rougher
  source against smooth receiver, we retain it even on raw contributions;
  in fact we have a gain of one order, though we spend this gain when
  varying widths.
* `core`: the resulting trilinear remainder of the potential.
  For unit orbitals we have a fixed logarithmic tail to within a
  mean-zero angular weight. Using `sob_qMeanTrap_zero`, this lets
  us vary state **and** parameters without loss of order.
* Exchange around a solution: smoothing, L² to sup in longitude,
  stability, and with further losses Lipschitz regularity at the
  output longitude. Also estimates on the diagonal and pin couplings.

Some vocabulary:

* `Holds j M u` bound by M in Sobolev order j with haze loss.
* `Caps` sup over longitude/species, `Rest` L² in longitude.
* `Close` active parameters. `Backdrop` a solution on active species;
  `Nearby` includes solution closeness. `Mobile` includes some Lipschitz
  properties in longitude; can be obtained from shift estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped OClear OEst ZoomCalc.KGrow

section

open Pack ZoomCalc
open scoped ComplexConjugate

namespace Flow

variable [Zoom]

section
structure Holds (j : ℕ) (M : K) (u : Orbital) : Prop where
  soft : SoftZ u
  bound : sob j u ≲ₖ[haze] M

structure Wide (s : K) : Prop where
  pos : 0 < s
  size : s ≐ₖ[haze] 1

namespace Wide

variable {s t : K}

theorem nz (h : Wide s) : s ≠ 0 := h.pos.ne'
theorem bound (h : Wide s) : s ≲ₖ[haze] 1 := h.size.1
theorem price (h : Wide s) : Price 0 s := by kgrow [h.size]

theorem div (h : Wide s) (k : Wide t) : Wide (s/t) :=
  ⟨div_pos h.pos k.pos, by kgrow [h.size, k.size]⟩

theorem log (h : Wide s) : K.log s ≲ₖ[haze] 1 := by
  have a {x : K} (hx : 0 < x) : K.log x ≤ x := by
    exact le_add_of_nonneg_right zero_le_one |>.trans <|
      (K.add_one_le_exp (ExpOK.log x)).trans (K.exp_log hx).le
  have b := a (inv_pos.mpr h.pos)
  rw [K.log_inv] at b
  rcases le_total 0 s.log with hs|hs <;> kgrow [hs, b, a h.pos, h.size]

theorem poly (h : Wide s) (j : ℕ) : (1 + |s|)^j ≲ₖ[haze] 1 := by
  simpa only [one_pow] using (KBound.rfl.add h.bound.abs).pow j

theorem inv (h : Wide s) : s⁻¹ ≲ₖ[haze] 1 := by kgrow [h.size]

theorem interval (h : Wide s) (k : Wide t) {x} (hx : x ∈ Set.uIcc s t) : Wide x := by
  rcases Set.mem_uIcc.mp hx with ⟨l, r⟩|⟨l, r⟩
  · exact ⟨h.pos.trans_le l, by kgrow [h.pos, h.size, k.size, l, r]⟩
  · exact ⟨k.pos.trans_le l, by kgrow [k.pos, k.size, h.size, l, r]⟩

theorem width {primary : Bool} {p : Pairing} (h : p.Sound primary)
    {i} (hi : i ∈ active primary) (ψ) :
    Wide (p.width i ψ) :=
  ⟨h.width_pos (present_of_active hi) _, h.width hi _⟩

end Wide

variable {j k : ℕ} {M N : K} {u v : Orbital}

theorem Holds.weaken (h : Holds j M u) (l : M ≲ₖ[haze] N) : Holds j N u :=
  ⟨h.soft, h.bound.trans l⟩

theorem Holds.self (h : SoftZ u) (j : ℕ) : Holds j (sob j u) u :=
  ⟨h, .rfl⟩

variable [Engine]

namespace Holds

theorem zero : Holds j M 0 := ⟨.zero, by oest⟩

theorem null (h : Holds j 0 u) : u = 0 :=
  (sob_eq_zero h.soft _).mp (kbound_zero_iff.mp h.bound)

theorem add (h : Holds j M u) (l : Holds j M v) : Holds j M (u+v) :=
  ⟨h.soft.add l.soft, by oest [h.soft, h.bound, l.soft, l.bound]⟩

theorem sub (h : Holds j M u) (l : Holds j M v) : Holds j M (u-v) :=
  ⟨h.soft.sub l.soft, by oest [h.soft, h.bound, l.soft, l.bound]⟩

theorem neg (h : Holds j M u) : Holds j M (-u) :=
  ⟨h.soft.neg, by oest [h.bound]⟩

theorem symm (h : Holds j M (u-v)) : Holds j M (v-u) :=
  neg_sub u v ▸ h.neg

theorem trans {w : Orbital} (h : Holds j M (u-v)) (l : Holds j M (v-w)) :
    Holds j M (u-w) :=
  sub_add_sub_cancel u v w ▸ h.add l

theorem down (h : Holds j M u) (l : k ≤ j) : Holds k M u :=
  ⟨h.soft, (KBound.of_le (sob_nonneg ..) (sob_mono h.soft l)).trans h.bound⟩

theorem norm (h : Holds j M u) : knorm2 u ≲ₖ[haze] M := by
  simpa only [sob_zero h.soft] using (h.down (Nat.zero_le j)).bound

theorem kip (h : Holds j M u) (l : Holds k N v) :
    (kip2 u v).abs ≲ₖ[haze] M*N := by
  oest [h.soft, h.norm, l.soft, l.norm]

theorem kipLeft (h : Holds j M u) (l : Holds k 1 v) : (kip2 u v).abs ≲ₖ[haze] M := by
  simpa only [mul_one] using h.kip l

theorem kipRight (h : Holds j 1 u) (l : Holds k N v) : (kip2 u v).abs ≲ₖ[haze] N := by
  simpa only [one_mul] using h.kip l

theorem smul (h : Holds j M u) {a : K} (l : a ≲ₖ[haze] N) :
    Holds j (N*M) (a • u) :=
  ⟨o_smul _ h.soft, by oest [l, h.bound]⟩

theorem smulLeft (h : Holds j 1 u) {a : K} (l : a ≲ₖ[haze] N) :
    Holds j N (a • u) := by
  simpa only [mul_one] using h.smul l

theorem smulRight (h : Holds j M u) {a : K} (l : a ≲ₖ[haze] 1) :
    Holds j M (a • u) := by
  simpa only [one_mul] using h.smul l

theorem csmul (h : Holds j M u) {a : KC} (l : a.abs ≲ₖ[haze] N) :
    Holds j (N*M) (a • u) :=
  ⟨o_csmul _ h.soft, by oest [l, h.bound]⟩

theorem csmulLeft (h : Holds j 1 u) {a : KC} (l : a.abs ≲ₖ[haze] N) :
    Holds j N (a • u) := by
  simpa only [mul_one] using h.csmul l

theorem csmulRight (h : Holds j M u) {a : KC} (l : a.abs ≲ₖ[haze] 1) :
    Holds j M (a • u) := by
  simpa only [one_mul] using h.csmul l

theorem smul_sub (h : Holds j (N*M) (u-v)) (hv : Holds j M v)
    {a b : K} (la : a ≲ₖ[haze] 1) (l : a-b ≲ₖ[haze] N) :
    Holds j (N*M) (a • u - b • v) := by
  simpa only [_root_.smul_sub, sub_smul, sub_add_sub_cancel] using
    (h.smulRight la).add (hv.smul l)

theorem proj (h : Holds j M u) : Holds j M (kProj ceiling u) := by
  constructor
  · exact softZ_kProj _ h.soft
  · oest [h.soft, h.bound]

theorem perp (h : Holds j 1 u) (l : Holds j M v) : Holds j M (perp u v) :=
  l.sub (h.csmulLeft (h.kipRight l))

theorem mirror (h : Holds j M u) (i) : Holds j M (mirror i u) :=
  ⟨soft_mirror _ h.soft, by rw [sob_mirror _ h.soft]; exact h.bound⟩

theorem sum {ι : Type} {f : ι → Orbital} {s : Finset ι}
    (h : ∀ i ∈ s, Holds j M (f i)) :
    Holds j M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem circle {f : K → Orbital} {r : ℝ} (hf : Clear r f)
    (h : ∀ x, Holds j M (f x)) :
    Holds j M (oint circleZ f) := by
  have h' := hf.mono (Set.subset_univ circleZ.set)
  exact ⟨⟨_, h'.band_oint⟩, by oest (width := r) [fun x => (h x).bound]⟩

end Holds

structure Orders (j a b c : ℕ) : Prop where
  w : j ≤ a
  v : j ≤ b
  u : j ≤ c
  wv : j + 8 ≤ a + b
  vu : j + 8 ≤ b + c
  uw : j + 8 ≤ c + a

omit [Engine] [Zoom] in
theorem Orders.trap (j : ℕ) : Orders j (max j 8) (max j 8) j := by
  constructor <;> omega

variable {s t s' t' W V U δ : K} {a b c : ℕ} {w : Orbital}

/-! ## Changing widths -/

theorem raw_width (hs : Wide s) (ht : Wide t)
    (hw : Holds a W w) (hv : Holds b V v) (hu : Holds c U u)
    (o : Orders j a b c) (i : TrapD) (hi : i ≠ .angle) (θ) :
    Holds j (W*V*U) (logTrapβ [i] s t θ w v u) := by
  have B : (1 + |s/t|)^j * (1 + |K.log (s/t)|) * (1 + |t/s|) ≲ₖ[haze] 1 := by
    oest [(hs.div ht).poly j, (hs.div ht).log, (ht.div hs).bound]
  refine ⟨soft_logTrapβ hw.soft hv.soft hu.soft hs.nz ht.nz _ _, ?_⟩
  refine (sob_logTrap_width hw.soft hv.soft hu.soft hs.nz ht.nz i hi _ _ _ _
    o.w o.v o.u o.wv o.vu o.uw θ).up.trans ?_
  oest [B, hw.bound, hv.bound, hu.bound]
theorem holds_mean {a b : K} {f g : K → Orbital} {r : ℝ}
    (hf : ClearOn r f (Set.uIcc a b)) (hg : ClearOn r g (Set.uIcc a b))
    (d : ∀ x ∈ Set.uIcc a b, HasDifZ f x 1 (g x))
    (m : ∀ x ∈ Set.uIcc a b, Holds j M (g x)) (l : b-a ≲ₖ[haze] δ) :
    Holds j (δ*M) (f b - f a) := by
  obtain ⟨x, hx, k⟩ := mean_sob (u := f) (fun _ => hf.eval (.const _)) hg.lifts hg.band
    (fun t ht y => (d t (Set.uIoo_subset_uIcc_self ht)).apply y) j
  refine ⟨SoftZ.sub ⟨_, hf.band b Set.right_mem_uIcc⟩ ⟨_, hf.band a Set.left_mem_uIcc⟩, ?_⟩
  exact (KBound.of_le (sob_nonneg ..) k).trans (l.abs.mul (m x hx).bound)

omit [Engine] in
theorem soft3 (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u) :
    ∃ r, 0 ≤ r ∧ Band r w ∧ Band r v ∧ Band r u := by
  obtain ⟨p, hp⟩ := hw
  obtain ⟨q, hq⟩ := hv
  obtain ⟨r, hr⟩ := hu
  refine ⟨max (max 0 p) (max q r), ?_, hp.mono ?_ ?_, hq.mono ?_ ?_, hr.mono ?_ ?_⟩ <;> simp

section
variable {α A : Type} [Reps α A] {S : Set α} {r : ℝ}

/-- Crossing integrand with active widths, all inputs same bandwidth. -/
theorem clear_raw {w v u : α → Orbital} {s t θ : α → K} (d)
    (hw : ClearOn r w S) (hv : ClearOn r v S) (hu : ClearOn r u S)
    (ls : LiftsOn s S) (lt : LiftsOn t S) (lθ : LiftsOn θ S)
    (hr : 0 ≤ r) (hs : ∀ x ∈ S, Wide (s x)) (ht : ∀ x ∈ S, Wide (t x)) :
    ClearOn r (fun x => logTrapβ d (s x) (t x) (θ x) (w x) (v x) (u x)) S :=
  Pairing.clear_trap_cross hw hv hu ls lt lθ hr hr (fun _ hx => (hs _ hx).nz)
    (fun _ hx => (ht _ hx).nz) (fun _ hx => by
      rw [sub_self]; exact ((hs _ hx).div (ht _ hx)).price) d

end
attribute [local oclear] clear_raw

theorem raw_s (hs : Wide s) (hs' : Wide s') (ht : Wide t)
    (hw : Holds a W w) (hv : Holds b V v) (hu : Holds c U u)
    (o : Orders j a b c) (ds : s-s' ≲ₖ[haze] δ) (θ) :
    Holds j (δ*(W*V*U)) (logTrapβ [] s t θ w v u - logTrapβ [] s' t θ w v u) := by
  obtain ⟨r, hr, bw, bv, bu⟩ := soft3 hw.soft hv.soft hu.soft
  have ok := fun x hx => @Wide.interval _ _ _ hs' hs x hx
  refine holds_mean (r := r)
    (f := fun x => logTrapβ [] x t θ w v u)
    (g := fun x => x⁻¹ • logTrapβ [.s] x t θ w v u) ?_ ?_ ?_ ?_ ds
  · oclear only [bw, bv, bu, hr, ht, fun x hx => ok x hx]
  · oclear only [bw, bv, bu, hr, ht, fun x hx => (ok x hx).nz, fun x hx => ok x hx]
  · intro x hx
    have nx := (ok x hx).nz
    have d := hasDifZ_logTrapβ hw.soft hv.soft hu.soft nx ht.nz [] θ .s
    apply (d.dir_smul x⁻¹).congr_line
    exact Filter.Eventually.of_forall fun y => by simp [TrapD.field, nx]
  · intro x hx
    have ax := ok x hx
    exact (raw_width ax ht hw hv hu o .s (by decide) θ).smulRight ax.inv

theorem raw_t (hs : Wide s) (ht : Wide t) (ht' : Wide t')
    (hw : Holds a W w) (hv : Holds b V v) (hu : Holds c U u)
    (o : Orders j a b c) (dt : t-t' ≲ₖ[haze] δ) (θ) :
    Holds j (δ*(W*V*U)) (logTrapβ [] s t θ w v u - logTrapβ [] s t' θ w v u) := by
  obtain ⟨r, hr, bw, bv, bu⟩ := soft3 hw.soft hv.soft hu.soft
  have ok := fun x hx => @Wide.interval _ _ _ ht' ht x hx
  refine holds_mean (r := r)
    (f := fun x => logTrapβ [] s x θ w v u)
    (g := fun x => x⁻¹ • logTrapβ [.t] s x θ w v u) ?_ ?_ ?_ ?_ dt
  · oclear only [bw, bv, bu, hr, hs, fun x hx => ok x hx]
  · oclear only [bw, bv, bu, hr, hs, fun x hx => (ok x hx).nz, fun x hx => ok x hx]
  · intro x hx
    have nx := (ok x hx).nz
    have d := hasDifZ_logTrapβ hw.soft hv.soft hu.soft hs.nz nx [] θ .t
    apply (d.dir_smul x⁻¹).congr_line
    exact Filter.Eventually.of_forall fun y => by simp [TrapD.field, nx]
  · intro x hx
    have ax := ok x hx
    exact (raw_width hs ax hw hv hu o .t (by decide) θ).smulRight ax.inv

theorem raw_change (hs : Wide s) (ht : Wide t) (hs' : Wide s') (ht' : Wide t')
    (hw : Holds a W w) (hv : Holds b V v) (hu : Holds c U u)
    (o : Orders j a b c) (ds : s-s' ≲ₖ[haze] δ) (dt : t-t' ≲ₖ[haze] δ) (θ) :
    Holds j (δ*(W*V*U)) (logTrapβ [] s t θ w v u - logTrapβ [] s' t' θ w v u) :=
  (raw_s hs hs' ht hw hv hu o ds θ).trans (raw_t hs' ht ht' hw hv hu o dt θ)

/-! ## Rough source; gain -/

theorem raw_gain (hs : Wide s) (ht : Wide t)
    (hw : Holds a W w) (hv : Holds b V v) (hu : Holds (j+8) U u)
    (o : Orders j a b (j+8)) (θ) :
    Holds (j+1) (W*V*U) (logTrapβ [] s t θ w v u) := by
  refine ⟨soft_logTrapβ hw.soft hv.soft hu.soft hs.nz ht.nz _ _, ?_⟩
  refine (sob_logTrap_gain hw.soft hv.soft hu.soft hs.nz ht.nz _ _ _
    o.w o.v o.wv θ).up.trans ?_
  oest [(hs.div ht).poly j, hs.log, ht.log, hw.bound, hv.bound, hu.bound]

theorem Holds.rotate (h : Holds j M w) (θ) : Holds j M (qRot θ w) :=
  ⟨soft_qRot h.soft _, by rw [sob_qRot h.soft]; exact h.bound⟩

theorem Holds.rot (h : Holds (j+2) M w) {θ} (d : θ ≲ₖ[haze] δ) :
    Holds j (δ*M) (qRot θ w - w) := by
  refine ⟨(h.rotate θ).soft.sub h.soft, ?_⟩
  have := sob_qRot_sub h.soft θ 0 j
  rw [qRot_zero h.soft, sub_zero] at this
  exact (KBound.of_le (sob_nonneg ..) this).trans (d.abs.mul h.bound)

section
variable (d : List TrapD) (s t θ : K) (w v u w' v' u' : Orbital)
omit [Engine]

theorem raw_sub_w :
    logTrapβ d s t θ (w-w') v u =
      logTrapβ d s t θ w v u - logTrapβ d s t θ w' v u := by
  rw [eq_sub_iff_add_eq, ← logTrapβ_add_w, sub_add_cancel]

theorem raw_sub_v :
    logTrapβ d s t θ w (v-v') u =
      logTrapβ d s t θ w v u - logTrapβ d s t θ w v' u := by
  rw [eq_sub_iff_add_eq, ← logTrapβ_add_v, sub_add_cancel]

theorem raw_sub_u :
    logTrapβ d s t θ w v (u-u') =
      logTrapβ d s t θ w v u - logTrapβ d s t θ w v u' := by
  rw [eq_sub_iff_add_eq, ← logTrapβ_add_u, sub_add_cancel]

end

theorem raw_eight (hs : Wide s) (ht : Wide t)
    (hw : Holds 8 W w) (hv : Holds 8 V v) (hu : Holds 8 U u) (θ) :
    Holds 0 (W*V*U) (logTrapβ [] s t θ w v u) :=
  (raw_gain hs ht hw hv (j := 0) hu (by constructor <;> decide) θ).down (by decide)
theorem raw_angle (hs : Wide s) (ht : Wide t)
    (hw : Holds 10 W w) (hv : Holds 10 V v) (hu : Holds 10 U u)
    {θ θ'} (d : θ-θ' ≲ₖ[haze] δ) :
    Holds 0 (δ*(W*V*U)) (logTrapβ [] s t θ w v u - logTrapβ [] s t θ' w v u) := by
  have h := raw_gain hs ht hw hv (j := 1) (hu.down (by decide)) (by constructor <;> decide) θ'
  let r := θ - θ'
  have e := qRot_logTrapβ hw.soft hv.soft hu.soft hs.nz ht.nz [] θ' r
  rw [show θ'+r = θ by exact add_sub_cancel _ _] at e
  refine Holds.trans ?_ (h.rot (j := 0) d)
  rw [e]
  apply Holds.symm
  have u8 := hu.down (show 8 ≤ 10 by decide)
  have v8 := hv.down (show 8 ≤ 10 by decide)
  have rw8 := (hw.down (show 8 ≤ 10 by decide)).rotate r
  have rv8 := v8.rotate r
  refine Holds.trans (v := logTrapβ [] s t θ (qRot r w) (qRot r v) u) ?_ ?_
  · rw [← raw_sub_u]
    exact (raw_eight hs ht rw8 rv8 (hu.rot d) θ).weaken (by oest)
  refine Holds.trans (v := logTrapβ [] s t θ (qRot r w) v u) ?_ ?_
  · rw [← raw_sub_v]
    exact (raw_eight hs ht rw8 (hv.rot d) u8 θ).weaken (by oest)
  · rw [← raw_sub_w]
    exact (raw_eight hs ht (hw.rot d) v8 u8 θ).weaken (by oest)

/-! ## Receiver estimate, after trimming -/

/-- Unit orbital for reference tail. -/
def test : Orbital := Species.narrow.template

theorem test_ok : GoodShape .narrow test := Species.template_good _

def tail (θ : K) (u : Orbital) : Orbital :=
  logTrapβ [] 1 1 θ test test u

/-- Trap with charge times reference tail removed. -/
def trim (s t θ : K) (w v u : Orbital) : Orbital :=
  logTrapβ [] s t θ w v u - kip2 v w • tail θ u

omit [Engine] in
theorem Wide.one : Wide 1 := ⟨one_pos, by rfl⟩

section
variable {α A : Type} [Reps α A] {S : Set α} {r : ℝ}

theorem clear_tail {u : α → Orbital} {θ : α → K} (hu : ClearOn r u S)
    (lθ : LiftsOn θ S) (hr : 0 ≤ r) :
    ClearOn r (fun x => tail (θ x) (u x)) S := by
  unfold tail
  oclear [test_ok.band, Wide.one]

attribute [local oclear] clear_tail

theorem clear_trim {w v u : α → Orbital} {s t θ : α → K}
    (hw : ClearOn r w S) (hv : ClearOn r v S) (hu : ClearOn r u S)
    (ls : LiftsOn s S) (lt : LiftsOn t S) (lθ : LiftsOn θ S)
    (hr : 0 ≤ r) (hs : ∀ x ∈ S, Wide (s x)) (ht : ∀ x ∈ S, Wide (t x)) :
    ClearOn r (fun x => trim (s x) (t x) (θ x) (w x) (v x) (u x)) S := by
  unfold trim
  oclear

end
theorem trim_unit
    (hw : Holds (max j 8) W w) (hv : Holds (max j 8) V v) (hu : Holds j U u) (θ) :
    Holds j (W*V*U) (trim 1 1 θ w v u) := by
  obtain ⟨r, hr, bw, bv, _⟩ := soft3 hw.soft hv.soft hu.soft
  have bt := test_ok.band.mono hr hr
  have price : Price (r-r) ((1 : K)/1) := by
    rw [sub_self, div_one]; exact Wide.one.price
  let F := qPot 1 1 θ w v - kip2 v w • qPot 1 1 θ test test
  have fld : QField r F :=
    (field_qPot bw bv hr one_ne_zero price θ).sub
      ((field_qPot bt bt hr one_ne_zero price θ).csmul _)
  have act : trim 1 1 θ w v u = qAct θ F u := by
    rw [← qActLinear_apply]
    dsimp only [F]
    rw [map_sub, map_smul]
    rfl
  have h := fieldBound_qPot_ref hw.soft hv.soft one_ne_zero one_ne_zero
    test_ok.soft test_ok.unit θ j
  simp only [K.log_one, KC.ofK_zero, zero_add] at h
  rw [act]
  refine ⟨soft_qAct fld hu.soft _, ?_⟩
  refine (sob_qAct fld hu.soft h θ).up.trans ?_
  have le : max j 4 ≤ max j 8 := by omega
  oest [(hw.down le).bound, (hv.down le).bound, hu.bound,
    test_ok.sob_bound, (Wide.one.div Wide.one).poly, (Wide.one.div Wide.one).log]

theorem trim_change (hs : Wide s) (ht : Wide t) (hs' : Wide s') (ht' : Wide t')
    (hw : Holds (max j 8) W w) (hv : Holds (max j 8) V v) (hu : Holds j U u)
    (ds : s-s' ≲ₖ[haze] δ) (dt : t-t' ≲ₖ[haze] δ) (θ) :
    Holds j (δ*(W*V*U)) (trim s t θ w v u - trim s' t' θ w v u) := by
  rw [trim, trim, sub_sub_sub_cancel_right]
  exact raw_change hs ht hs' ht' hw hv hu (.trap _) ds dt θ

theorem holds_trim (hs : Wide s) (ht : Wide t)
    (hw : Holds (max j 8) W w) (hv : Holds (max j 8) V v) (hu : Holds j U u) (θ) :
    Holds j (W*V*U) (trim s t θ w v u) := by
  have h := trim_change hs ht .one .one hw hv hu
    (hs.bound.sub .rfl) (ht.bound.sub .rfl) θ
  rw [one_mul] at h
  simpa only [sub_add_cancel] using h.add (trim_unit hw hv hu θ)

section
variable (s t θ : K) (w v u w' v' u' : Orbital)
omit [Engine]

theorem trim_sub_u :
    trim s t θ w v (u-u') =
      trim s t θ w v u - trim s t θ w v u' := by
  unfold trim tail
  rw [raw_sub_u, raw_sub_u, smul_sub, sub_sub_sub_comm]

theorem trim_sub_w :
    trim s t θ (w-w') v u =
      trim s t θ w v u - trim s t θ w' v u := by
  unfold trim
  rw [raw_sub_w, kip2_sub_right, sub_smul, sub_sub_sub_comm]

theorem trim_sub_v :
    trim s t θ w (v-v') u =
      trim s t θ w v u - trim s t θ w v' u := by
  unfold trim
  rw [raw_sub_v, kip2_sub_left, sub_smul, sub_sub_sub_comm]

end

end

/-! ## Distances -/

variable {primary : Bool} {p q : Pairing} {i : Species} {δ ε : K}

/-- Control on active-chamber parameters (ignoring satellite). -/
structure Close (primary : Bool) (p q : Pairing) (δ : K) : Prop where
  left : p.Sound primary
  right : q.Sound primary
  radius : p.R - q.R ≲ₖ[haze] δ
  mass {i : Species} : i ∈ active primary → ∀ ψ, p.m i ψ - q.m i ψ ≲ₖ[haze] δ
  freq {i : Species} : i ∈ active primary → ∀ ψ, p.f i ψ - q.f i ψ ≲ₖ[haze] δ

namespace Close

theorem of_near (h : p.Near q primary δ) (hp : p.Sound primary) (hq : q.Sound primary) :
    Close primary p q δ :=
  ⟨hp, hq, h.radius, fun hi => h.mass _ hi, fun hi ψ =>
    (h.freq _ (present_of_active hi) ψ).trans (.mul_right .rfl (hp.f hi ψ).1)⟩

theorem refl (h : p.Sound primary) : Close primary p p δ :=
  ⟨h, h, by rw [sub_self]; exact .zero,
    fun _ _ => by rw [sub_self]; exact .zero, fun _ _ => by rw [sub_self]; exact .zero⟩

variable (h : Close primary p q δ)
include h

theorem weaken (l : δ ≲ₖ[haze] ε) : Close primary p q ε :=
  ⟨h.left, h.right, h.radius.trans l, fun hi ψ => (h.mass hi ψ).trans l,
    fun hi ψ => (h.freq hi ψ).trans l⟩

theorem symm : Close primary q p δ :=
  ⟨h.right, h.left, by rw [← neg_sub]; exact h.radius.neg,
    fun hi ψ => by rw [← neg_sub]; exact (h.mass hi ψ).neg,
    fun hi ψ => by rw [← neg_sub]; exact (h.freq hi ψ).neg⟩

theorem trans {r : Pairing} (k : Close primary q r δ) : Close primary p r δ :=
  ⟨h.left, k.right, by simpa only [sub_add_sub_cancel] using h.radius.add k.radius,
    fun hi ψ => by simpa only [sub_add_sub_cancel] using (h.mass hi ψ).add (k.mass hi ψ),
    fun hi ψ => by simpa only [sub_add_sub_cancel] using (h.freq hi ψ).add (k.freq hi ψ)⟩

theorem D (hi : i ∈ active primary) (ψ) : p.D i ψ - q.D i ψ ≲ₖ[haze] δ := by
  have hi' := present_of_active hi
  have e : (p.D i ψ - q.D i ψ) * (p.D i ψ + q.D i ψ) =
      (p.R-q.R) * p.f i ψ + q.R * (p.f i ψ - q.f i ψ) := by
    rw [mul_comm, ← sq_sub_sq, Pairing.D, Pairing.D,
      K.sq_sqrt (mul_pos h.left.r_pos (h.left.freq_pos hi' _)).le,
      K.sq_sqrt (mul_pos h.right.r_pos (h.right.freq_pos hi' _)).le]
    ring
  kgrow [e, h.radius, h.freq hi ψ, h.left.f hi ψ, h.right.r.mono mist_le_haze,
    h.left.D_pos hi' ψ, h.right.D_pos hi' ψ, h.left.D hi ψ]

theorem invD (hi : i ∈ active primary) (ψ) : (p.D i ψ)⁻¹ - (q.D i ψ)⁻¹ ≲ₖ[haze] δ := by
  rw [inv_sub_inv (h.left.D_pos (present_of_active hi) _).ne'
    (h.right.D_pos (present_of_active hi) _).ne']
  kgrow [h.symm.D hi ψ, h.left.D hi ψ, h.right.D hi ψ]

theorem width (hi : i ∈ active primary) (ψ) : p.width i ψ - q.width i ψ ≲ₖ[haze] δ := by
  have e : p.width i ψ - q.width i ψ = (p.R-q.R) * (p.D i ψ)⁻¹ +
      q.R * ((p.D i ψ)⁻¹ - (q.D i ψ)⁻¹) := by
    rw [Pairing.width, Pairing.width]
    ring
  rw [e]
  kgrow [h.invD hi ψ, h.radius, h.left.D hi ψ, h.right.r.mono mist_le_haze]

end Close
end Flow

namespace Covered

variable [Zoom] {primary : Bool} {r : ℝ} {w v : States}

theorem zero : Covered primary r 0 := fun _ _ => by
  change Clear r (fun _ => 0); oclear

theorem add (hw : Covered primary r w) (hv : Covered primary r v) :
    Covered primary r (w+v) := fun i hi => (hw i hi).add (hv i hi)

theorem sub (hw : Covered primary r w) (hv : Covered primary r v) :
    Covered primary r (w-v) := fun i hi => (hw i hi).sub (hv i hi)

theorem neg (hw : Covered primary r w) : Covered primary r (-w) :=
  fun i hi => (hw i hi).neg

theorem smul (hw : Covered primary r w) (c : K) : Covered primary r (c • w) :=
  fun i hi => (hw i hi).smul (.const c)

end Covered

namespace Flow

variable [Zoom] {primary : Bool} {p q : Pairing} {i : Species} {δ : K}

/-! ## Sup estimates -/

structure Caps (primary : Bool) (j : ℕ) (M : K) (w : States) : Prop where
  cov : Covered primary 10 w
  at_angle {i : Species} : i ∈ active primary → ∀ ψ, Holds j M (w i ψ)

structure UnitStates (primary : Bool) (w : States) : Prop where
  val {i : Species} : i ∈ active primary → ∀ ψ, kip2 (w i ψ) (w i ψ) = 1

variable {j k : ℕ} {W V U : K} {w v : States}

namespace Caps

theorem weaken (h : Caps primary j W w) (l : W ≲ₖ[haze] V) : Caps primary j V w :=
  ⟨h.cov, fun hi ψ => (h.at_angle hi ψ).weaken l⟩
theorem of (hw : Covered primary 10 w)
    (h : ∀ i ∈ active primary, ∀ ψ, sob j (w i ψ) ≲ₖ[haze] W) :
    Caps primary j W w :=
  ⟨hw, fun hi ψ => ⟨hw.soft hi ψ, h _ hi ψ⟩⟩

variable [Engine]

theorem down (h : Caps primary j W w) (l : k ≤ j) : Caps primary k W w :=
  ⟨h.cov, fun hi ψ => (h.at_angle hi ψ).down l⟩

theorem zero : Caps primary j W 0 := ⟨.zero, fun _ _ => .zero⟩

theorem add (h : Caps primary j W w) (l : Caps primary j W v) : Caps primary j W (w+v) :=
  ⟨h.cov.add l.cov, fun hi ψ => (h.at_angle hi ψ).add (l.at_angle hi ψ)⟩

theorem sub (h : Caps primary j W w) (l : Caps primary j W v) : Caps primary j W (w-v) :=
  ⟨h.cov.sub l.cov, fun hi ψ => (h.at_angle hi ψ).sub (l.at_angle hi ψ)⟩

theorem neg (h : Caps primary j W w) : Caps primary j W (-w) :=
  ⟨h.cov.neg, fun hi ψ => (h.at_angle hi ψ).neg⟩

theorem symm (h : Caps primary j W (w-v)) : Caps primary j W (v-w) :=
  neg_sub w v ▸ h.neg

theorem trans {z : States} (h : Caps primary j W (w-v)) (l : Caps primary j W (v-z)) :
    Caps primary j W (w-z) :=
  sub_add_sub_cancel w v z ▸ h.add l

theorem refl : Caps primary j W (w-w) := by rw [sub_self]; exact zero

end Caps

/-! ## The trimmed core -/

def sources (primary b : Bool) := (active primary).filter (·.side ≠ b)
def sideSign (b : Bool) : K := if b then -1 else 1

def weight (p : Pairing) (i : Species) (ψ t : K) :=
  (1-K.cos t) * p.m i (ψ-t)

def trimmed (p : Pairing) (i : Species) (s : K) (w v : States) (ψ t : K) (u : Orbital) :=
  weight p i ψ t • trim s (p.width i (ψ-t)) (-i.σ*t/2) (w i (ψ-t)) (v i (ψ-t)) u

def core (primary : Bool) (p : Pairing) (w v : States) (b : Bool) (s ψ : K) (u : Orbital) :=
  ∑ i ∈ sources primary b, oint circleZ fun t => trimmed p i s w v ψ t u

def total (primary : Bool) (p : Pairing) (b : Bool) (ψ t : K) :=
  ∑ i ∈ sources primary b, weight p i ψ t

def bulk (primary : Bool) (p : Pairing) (b : Bool) (ψ : K) (u : Orbital) :=
  oint circleZ fun t => total primary p b ψ t • tail (sideSign b*t/2) u

variable {b : Bool}

omit [Zoom] in
theorem active_source (hi : i ∈ sources primary b) : i ∈ active primary :=
  (Finset.mem_filter.mp hi).1

theorem sign_source (hi : i ∈ sources primary b) : -i.σ = sideSign b := by
  have := (Finset.mem_filter.mp hi).2
  unfold Species.σ sideSign
  revert this; cases i.side <;> cases b <;> simp

section
variable (primary p w v b) (s ψ : K) (u : Orbital)

theorem core_sub_w (w' : States) :
    core primary p (w-w') v b s ψ u =
      core primary p w v b s ψ u - core primary p w' v b s ψ u := by
  simp only [core, trimmed, Pi.sub_apply, trim_sub_w, smul_sub, oint_sub, Finset.sum_sub_distrib]

theorem core_sub_v (v' : States) :
    core primary p w (v-v') b s ψ u =
      core primary p w v b s ψ u - core primary p w v' b s ψ u := by
  simp only [core, trimmed, Pi.sub_apply, trim_sub_v, smul_sub, oint_sub, Finset.sum_sub_distrib]

theorem core_sub_u (u' : Orbital) :
    core primary p w v b s ψ (u-u') =
      core primary p w v b s ψ u - core primary p w v b s ψ u' := by
  simp only [core, trimmed, trim_sub_u, smul_sub, oint_sub, Finset.sum_sub_distrib]

theorem bulk_eq :
    bulk primary p b ψ u =
      ∑ i ∈ sources primary b, oint circleZ fun t =>
        weight p i ψ t • tail (sideSign b*t/2) u := by
  simp only [bulk, total, Finset.sum_smul, oint_sum]

variable {primary w v}

theorem split_V (hw : UnitStates primary w) :
    p.potential primary w w b s ψ u = core primary p w w b s ψ u + bulk primary p b ψ u := by
  rw [core, bulk_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Pairing.fromOne_eq, ← oint_add]
  refine oint_congr fun t _ => ?_
  rw [trimmed, trim, hw.val (active_source hi), one_smul, ← sign_source hi,
    smul_sub, sub_add_cancel]
  rfl

theorem split_perp (h : ∀ i ∈ active primary, ∀ ψ, kip2 (v i ψ) (w i ψ) = 0) :
    p.potential primary w v b s ψ u = core primary p w v b s ψ u := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Pairing.fromOne_eq]
  refine oint_congr fun t _ => ?_
  rw [trimmed, trim, h i (active_source hi), zero_smul, sub_zero]
  rfl

end

theorem holds_weight (hp : p.Sound primary) (hi : i ∈ active primary) (ψ t) :
    weight p i ψ t ≲ₖ[haze] 1 := by
  unfold weight
  oest [hp.m hi]

theorem Close.weight (h : Close primary p q δ) (hi : i ∈ active primary) (ψ t) :
    weight p i ψ t - weight q i ψ t ≲ₖ[haze] δ := by
  unfold Flow.weight
  rw [← mul_sub]
  oest [h.mass hi]

theorem lifts_weight (hp : p.Sound primary) (hi : i ∈ active primary) (ψ) :
    Lifts (weight p i ψ) := by
  unfold weight
  oclear [(hp.mass hi).lifts]

theorem lifts_total (hp : p.Sound primary) (b ψ) :
    Lifts (total primary p b ψ) := by
  unfold total
  oclear [fun i (hi : i ∈ sources primary b) => lifts_weight hp (active_source hi) ψ]

theorem Close.total (h : Close primary p q δ) (b ψ t) :
    total primary p b ψ t - total primary q b ψ t ≲ₖ[haze] δ := by
  unfold Flow.total
  rw [← Finset.sum_sub_distrib]
  exact .sum fun _ hi => h.weight (active_source hi) ψ t

variable [Engine]
attribute [local oclear] clear_trim

theorem clear_trimmed (hp : p.Sound primary) (hi : i ∈ active primary) {s} (hs : Wide s)
    (hw : Covered primary 10 w) (hv : Covered primary 10 v)
    {u : Orbital} {r : ℝ} (hr : 10 ≤ r) (hu : Band r u) (ψ) :
    Clear r (fun t => trimmed p i s w v ψ t u) := by
  unfold trimmed
  have := (show (0:ℝ) ≤ 10 by norm_num).trans hr
  oclear [hw i hi, hv i hi, lifts_weight hp hi ψ,
    hp.width_lifts (present_of_active hi), Wide.width hp hi]
  norm_num

variable {s s' : K} {u : Orbital}

omit [Engine] in
theorem softTen (hu : SoftZ u) : ∃ r, 10 ≤ r ∧ Band r u :=
  let ⟨p, h⟩ := hu
  ⟨max 10 p, le_max_left .., h.mono (le_max_right ..) (le_max_right ..)⟩

theorem holds_core (hp : p.Sound primary) (hs : Wide s)
    (hw : Caps primary (max j 8) W w) (hv : Caps primary (max j 8) V v)
    (hu : Holds j U u) (b ψ) :
    Holds j (W*V*U) (core primary p w v b s ψ u) := by
  obtain ⟨_, hr, hb⟩ := softTen hu.soft
  refine .sum fun i hi => ?_
  have hi := active_source hi
  refine .circle (clear_trimmed hp hi hs hw.cov hv.cov hr hb ψ) fun t => ?_
  exact (holds_trim hs (Wide.width hp hi _) (hw.at_angle hi _) (hv.at_angle hi _) hu _).smulRight
    (holds_weight hp hi _ _)

theorem Close.core (h : Close primary p q δ)
    (hs : Wide s) (hs' : Wide s') (ds : s-s' ≲ₖ[haze] δ)
    (hw : Caps primary (max j 8) W w) (hv : Caps primary (max j 8) V v)
    (hu : Holds j U u) (b ψ) :
    Holds j (δ*(W*V*U)) (core primary p w v b s ψ u - core primary q w v b s' ψ u) := by
  obtain ⟨_, hr, hb⟩ := softTen hu.soft
  rw [Flow.core, Flow.core, ← Finset.sum_sub_distrib]
  refine .sum fun i hi => ?_
  have hi := active_source hi
  rw [← oint_sub]
  refine Holds.circle ((clear_trimmed h.left hi hs hw.cov hv.cov hr hb ψ).sub
    (clear_trimmed h.right hi hs' hw.cov hv.cov hr hb ψ)) fun t => ?_
  have x := hw.at_angle hi (ψ-t)
  have y := hv.at_angle hi (ψ-t)
  have a := Wide.width h.left hi (ψ-t)
  have b := Wide.width h.right hi (ψ-t)
  exact (trim_change hs a hs' b x y hu ds (h.width hi _) _).smul_sub
    (holds_trim hs' b x y hu _) (holds_weight h.left hi _ _) (h.weight hi _ _)

/-! ## Mean-zero cancellation -/

omit [Engine] in
theorem periodic_sub_left {A : Type} {f : K → A} (h : PeriodicAngle f) (ψ : K) :
    PeriodicAngle (fun x => f (ψ-x)) := by
  simpa only [sub_eq_add_neg] using (h.translate' ψ).comp_neg

theorem circle_sub_left {f : K → K} (p : PeriodicAngle f) (l : Lifts f) (ψ : K) :
    ∫ᶻ x, f (ψ-x) ∂circleZ = integralZ circleZ f := by
  have l' : Lifts (fun x => f (x+ψ)) := by oclear
  calc
    _ = ∫ᶻ x, f (-x+ψ) ∂circleZ := by simp_rw [sub_eq_add_neg, add_comm ψ]
    _ = ∫ᶻ x, f (x+ψ) ∂circleZ := circleZ_neg (p.translate ψ) l'
    _ = _ := circleZ_translate ψ p l

section
variable (hp : p.Sound primary)
include hp

omit [Engine] in
theorem periodic_weight (hi : i ∈ active primary) (ψ) :
    PeriodicAngle (weight p i ψ) :=
  ((PeriodicAngle.const _).sub .cos).mul (periodic_sub_left (hp.mass hi).periodic ψ)

omit [Engine] in
theorem periodic_total (b ψ) : PeriodicAngle (total primary p b ψ) :=
  .sum fun _ hi => periodic_weight hp (active_source hi) ψ

theorem mean_weight (hi : i ∈ active primary) (ψ) :
    integralZ circleZ (weight p i ψ) = integralZ circleZ (p.m i) := by
  have e (t : K) : weight p i ψ t + weight p i ψ (t+K.pi) = 2 * p.m i (ψ-t) := by
    have ht := (hp.mass hi).half (ψ-(t+K.pi))
    rw [← sub_sub, sub_add_cancel] at ht
    rw [weight, weight, ← sub_sub, ← ht, K.cos_add]
    simp
    ring
  have h := congrArg (integralZ circleZ) (funext e)
  rw [integralZ_add, circleZ_translate _ (periodic_weight hp hi ψ) (lifts_weight hp hi ψ),
    integralZ_const_mul, circle_sub_left (hp.mass hi).periodic (hp.mass hi).lifts] at h
  linarith only [h]

theorem mean_total (b ψ) : integralZ circleZ (total primary p b ψ) = 1 := by
  unfold total
  rw [integralZ_sum, ← hp.total (!b), ← filter_opposite]
  exact Finset.sum_congr rfl fun i hi => mean_weight hp (active_source hi) ψ

end

theorem holds_tail_mean {m : K → K} (l : Lifts m) (p : PeriodicAngle m)
    (z : integralZ circleZ m = 0) (small : ∀ t, m t ≲ₖ[haze] δ)
    (hu : Holds j U u) (b : Bool) :
    Holds j (δ*U) (oint circleZ fun t => m t • tail (sideSign b*t/2) u) := by
  let f := fun t => (m t : KC)
  have lf : Lifts f := by unfold f; oclear
  have pf : PeriodicAngle f := p.post _
  have zf : integralZ circleZ f = 0 := by
    apply KC.ext
    · simpa [re_integralZ, f]
    · simp [im_integralZ, f]
  have h : (∫ᶻ t, (f t).abs ^ 2 ∂circleZ) ≲ₖ[haze] δ^2 := by
    unfold f
    oest [small]
  have a : sideSign b ^ 2 = 1 := by unfold sideSign; split <;> norm_num
  have e : (oint circleZ fun t => m t • tail (sideSign b*t/2) u) =
      qMeanTrap [] f (sideSign b) 1 1 test test u := by
    funext y
    exact integralZ_congr fun t _ => KC.smul_def (m t) _
  rw [e]
  refine ⟨soft_qMeanTrap test_ok.soft test_ok.soft hu.soft one_ne_zero one_ne_zero lf _ _, ?_⟩
  refine (sob_qMeanTrap_zero test_ok.soft test_ok.soft hu.soft lf pf a zf j).up.trans ?_
  kgrow [h, test_ok.sob_bound (max j 4), hu.bound]

theorem Close.bulk (h : Close primary p q δ)
    (hu : Holds j U u) (b ψ) :
    Holds j (δ*U) (bulk primary p b ψ u - bulk primary q b ψ u) := by
  rw [Flow.bulk, Flow.bulk, ← oint_sub]
  simp_rw [← sub_smul]
  refine holds_tail_mean ((lifts_total h.left _ _).sub (lifts_total h.right _ _))
    ((periodic_total h.left _ _).sub (periodic_total h.right _ _)) ?_
    (h.total b ψ) hu b
  rw [integralZ_sub, mean_total h.left, mean_total h.right, sub_self]

/-! ## Perturbation -/

theorem core_vs (hp : p.Sound primary) (hs : Wide s)
    (hw : Caps primary (max j 8) 1 w) (hv : Caps primary (max j 8) 1 v)
    (dw : Caps primary (max j 8) δ (w-v)) (hu : Holds j U u) (b ψ) :
    Holds j (δ*U) (core primary p w w b s ψ u - core primary p v v b s ψ u) := by
  refine Holds.trans (v := core primary p v w b s ψ u) ?_ ?_
  · simpa only [mul_one, core_sub_w] using holds_core hp hs dw hw hu b ψ
  · simpa only [one_mul, core_sub_v] using holds_core hp hs hv dw hu b ψ

namespace Close

theorem potential (h : Close primary p q δ)
    (hs : Wide s) (hs' : Wide s') (ds : s-s' ≲ₖ[haze] δ)
    (hw : Caps primary (max j 8) 1 w) (hv : Caps primary (max j 8) 1 v)
    (uw : UnitStates primary w) (uv : UnitStates primary v)
    (dw : Caps primary (max j 8) δ (w-v)) (hu : Holds j U u) (b ψ) :
    Holds j (δ*U)
      (p.potential primary w w b s ψ u - q.potential primary v v b s' ψ u) := by
  rw [split_V p _ _ _ _ uw, split_V q _ _ _ _ uv, add_sub_add_comm]
  refine Holds.add ((core_vs h.left hs hw hv dw hu b ψ).trans ?_) (h.bulk hu b ψ)
  simpa only [one_mul] using h.core hs hs' ds hv hv hu b ψ
theorem op (h : Close primary p q δ)
    (hw : Caps primary (max j 8) 1 w) (hv : Caps primary (max j 8) 1 v)
    (uw : UnitStates primary w) (uv : UnitStates primary v)
    (dw : Caps primary (max j 8) δ (w-v)) (hi : i ∈ active primary)
    (hu : Holds j U u) (ψ) :
    Holds j (δ*U) (p.op primary w i ψ u - q.op primary v i ψ u) :=
  h.potential (.width h.left hi ψ) (.width h.right hi ψ) (h.width hi ψ)
    hw hv uw uv dw hu i.side ψ

end Close
structure Tangent (primary : Bool) (w v : States) : Prop where
  zero_at {i : Species} : i ∈ active primary → ∀ ψ, kip2 (w i ψ) (v i ψ) = 0

omit [Engine] in
theorem Tangent.symm (h : Tangent primary w v) : Tangent primary v w :=
  ⟨fun hi _ => by rw [← kip2_conj_symm, h.zero_at hi, map_zero]⟩

omit [Engine] in
theorem Tangent.exchange (h : Tangent primary w v) (p : Pairing) (i ψ) :
    p.exchange primary w v i ψ =
      core primary p v w i.side (p.width i ψ) ψ (w i ψ) +
      core primary p w v i.side (p.width i ψ) ψ (w i ψ) :=
  congrArg₂ (·+·)
    (split_perp p _ _ _ _ (fun _ hi => h.zero_at hi))
    (split_perp p _ _ _ _ (fun _ hi => h.symm.zero_at hi))

/-- Secant estimate used for contraction. Varying unit sources from
v to w, freeze the linearization at base data q, z. Use ε for proximity
to the base and δ for w-v; x approximates this increment in the transversal. -/
theorem op_diff_exchange {ε : K} {z x : States} (hj : 8 ≤ j)
    (h : Close primary p q ε)
    (hz : Caps primary j 1 z)
    (uw : UnitStates primary w) (uv : UnitStates primary v)
    (rw' : Caps primary j ε (w-z)) (rv : Caps primary j ε (v-z))
    (dw : Caps primary j δ (w-v))
    (t : Tangent primary z x) (acc : Caps primary j (ε*δ) (w-v-x))
    (hi : i ∈ active primary) (ψ) :
    Holds j (ε*δ)
      ((p.op primary w i ψ (z i ψ) - p.op primary v i ψ (z i ψ)) -
        q.exchange primary z x i ψ) := by
  unfold Pairing.op
  rw [split_V p _ _ _ _ uw, split_V p _ _ _ _ uv, add_sub_add_right_eq_sub, t.exchange,
    ← sub_add_sub_cancel (core _ _ _ _ _ _ _ _)
      (core primary p v w i.side (p.width i ψ) ψ (z i ψ)),
    ← core_sub_w, ← core_sub_v, add_sub_add_comm]
  have le : max j 8 ≤ j := max_le le_rfl hj
  have bz := hz.down le
  have d := dw.down le
  have hu := hz.at_angle hi ψ
  have a := Wide.width h.left hi ψ
  have b := Wide.width h.right hi ψ
  have ds := h.width hi ψ
  apply Holds.add
  · have h₁ := holds_core h.left a d (rw'.down le) hu i.side ψ
    have h₂ := h.core a b ds d bz hu i.side ψ
    have h₃ := holds_core h.right b (acc.down le) bz hu i.side ψ
    rw [mul_one, mul_comm, core_sub_v] at h₁
    rw [mul_one, mul_one] at h₂
    rw [mul_one, mul_one, core_sub_w] at h₃
    exact h₁.trans (h₂.trans h₃)
  · have h₁ := holds_core h.left a (rv.down le) d hu i.side ψ
    have h₂ := h.core a b ds bz d hu i.side ψ
    have h₃ := holds_core h.right b bz (acc.down le) hu i.side ψ
    rw [mul_one, core_sub_w] at h₁
    rw [mul_one, one_mul] at h₂
    rw [mul_one, one_mul, core_sub_v] at h₃
    exact h₁.trans (h₂.trans h₃)

end Flow
end

open Pack ZoomCalc
open scoped ComplexConjugate

namespace Flow

variable [Zoom]

/-! ## Longitude L² bounds -/

/-- L² bound on the circle. -/
structure Mean (M : K) (f : K → K) : Prop where
  lifts : Lifts f
  sq : (∫ᶻ x, f x ^ 2 ∂circleZ) ≲ₖ[haze] M ^ 2

/-- Periodicity on active species. -/
structure Cyclic (primary : Bool) (w : States) : Prop where
  val {i} : i ∈ active primary → PeriodicAngle (w i)

variable {primary : Bool} {p q : Pairing} {i : Species} {δ M N : K}
  {w v : States} {j a b : ℕ} {W V U : K}

theorem Cyclic.sub (h : Cyclic primary w) (k : Cyclic primary v) : Cyclic primary (w-v) :=
  ⟨fun hi => (h.val hi).sub (k.val hi)⟩

theorem Cyclic.add (h : Cyclic primary w) (k : Cyclic primary v) : Cyclic primary (w+v) :=
  ⟨fun hi => (h.val hi).add (k.val hi)⟩

variable [Engine] {f g : K → K}

theorem circle_int (h : Lifts f) : IntegrableZ f circleZ :=
  (h.mono (Set.subset_univ _)).integrableZ

theorem circle_nonneg (h : Lifts f) (pos : ∀ x, 0 ≤ f x) : 0 ≤ integralZ circleZ f :=
  integralZ_nonneg (circle_int h) fun x _ => pos x
omit [Engine] in
theorem haze_of_all {x y : K} (hy : 0 ≤ y)
    (h : ∀ z, 0 ≤ z → 1 ≺ₖ[haze] z → |x| ≤ z*y) :
    x ≲ₖ[haze] y := by
  by_contra hx
  obtain rfl | yp := hy.eq_or_lt
  · kgrow [hx, h K.logSize K.logSize_pos.le (by kgrow [])]
  have l := h (|x|/y/2) (by positivity) (by kgrow [hx, yp])
  rw [div_right_comm, div_mul_cancel₀ _ yp.ne'] at l
  have : |x| = 0 := by linarith only [l, abs_nonneg x]
  exact hx (by rw [abs_eq_zero.mp this]; exact .zero)

omit [Engine] in
theorem haze_to {x y z : K} (h : x ≲ₖ[haze] y)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (l : 1 ≺ₖ[haze] z) :
    |x| ≤ z*y := by
  kgrow [h, hy, hz, l]

theorem circle_bound (hf : Lifts f) (hg : Lifts g) (pg : ∀ x, 0 ≤ g x)
    (h : ∀ x, f x ≲ₖ[haze] g x) :
    integralZ circleZ f ≲ₖ[haze] integralZ circleZ g := by
  refine haze_of_all (circle_nonneg hg pg) fun z hz l => ?_
  refine (abs_integralZ_le_integralZ_abs (circle_int hf)).trans ?_
  rw [← integralZ_const_mul]
  exact integralZ_mono (circle_int (by oclear)) (circle_int (by oclear))
    fun x _ => haze_to (h x) (pg x) hz l

theorem circle_scale (hf : Lifts f) (hg : Lifts g) (pg : ∀ x, 0 ≤ g x)
    (h : ∀ x, f x ≲ₖ[haze] δ * g x) :
    integralZ circleZ f ≲ₖ[haze] δ * integralZ circleZ g := by
  have a := circle_bound hf (g := fun x => |δ| * g x) (by oclear)
    (fun x => mul_nonneg (abs_nonneg _) (pg x)) (fun x => by kgrow [h x])
  rw [integralZ_const_mul] at a
  oest [a]

namespace Mean

omit [Engine] in
theorem weaken (h : Mean M f) (l : M ≲ₖ[haze] N) : Mean N f :=
  ⟨h.lifts, h.sq.trans (l.pow _)⟩

theorem of_sup (hf : Lifts f) (h : ∀ x, f x ≲ₖ[haze] M) : Mean M f :=
  ⟨hf, by oest [h]⟩

theorem const (x : K) : Mean x (fun _ => x) := of_sup (.const _) fun _ => .rfl

theorem of (h : Mean M f) (lg : Lifts g) (l : ∀ x, g x ≲ₖ[haze] f x) : Mean M g :=
  ⟨lg, (circle_bound (lg.pow _) (h.lifts.pow _) (fun _ => sq_nonneg _)
    (fun x => (l x).pow _)).trans h.sq⟩

theorem absVal (h : Mean M f) : Mean M (fun x => |f x|) :=
  h.of (by oclear [h.lifts]) fun _ => KBound.rfl.abs
theorem scaleOf (h : Mean M f) (lg : Lifts g) (l : ∀ x, g x ≲ₖ[haze] δ*f x) :
    Mean (δ*M) g := by
  refine ⟨lg, ?_⟩
  rw [mul_pow]
  refine (circle_scale (lg.pow _) (h.lifts.pow _) (fun _ => sq_nonneg _)
    (δ := δ^2) (fun x => by rw [← mul_pow]; exact (l x).pow _)).trans ?_
  exact .mul .rfl h.sq

theorem product (h : Mean M f) (k : Mean N g) :
    (∫ᶻ x, f x * g x ∂circleZ) ≲ₖ[haze] M*N := by
  have : (∫ᶻ x, f x * g x ∂circleZ) ^ 2 ≲ₖ[haze] M^2 * N^2 :=
    (KBound.of_le (sq_nonneg _)
      (integralZ_mul_sq_le (circle_int h.lifts) (circle_int k.lifts))).trans (h.sq.mul k.sq)
  kgrow [this]

theorem integral (h : Mean M f) : integralZ circleZ f ≲ₖ[haze] M := by
  simpa only [mul_one] using h.product (const 1)

theorem add (h : Mean M f) (k : Mean M g) : Mean M (fun x => f x + g x) := by
  refine ⟨h.lifts.add k.lifts, ?_⟩
  simp only [add_sq', integralZ_add, mul_assoc, integralZ_const_mul]
  oest [h.sq, k.sq, h.product k]

end Mean

theorem Holds.mean2 {r : ℝ} {z : K → Orbital} (hz : Clear r z)
    (h : Mean M f) (k : Mean N g)
    (l : ∀ x, Holds j (δ * (f x * g x)) (z x)) :
    Holds j (δ*(M*N)) (oint circleZ z) := by
  have z' := hz.mono (Set.subset_univ circleZ.set)
  refine ⟨⟨_, z'.band_oint⟩,
    (KBound.of_le (sob_nonneg ..) (sob_integral_le z'.lifts z'.band j)).trans ?_⟩
  refine (circle_scale (hz.lifts_sob _) (h.absVal.lifts.mul k.absVal.lifts)
    (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (δ := δ)
    (fun x => by kgrow [(l x).bound])).trans ?_
  exact .mul .rfl (h.absVal.product k.absVal)

structure Rest (primary : Bool) (j : ℕ) (M : K) (w : States) : Prop where
  cov : Covered primary 10 w
  cyclic : Cyclic primary w
  mean {i : Species} : i ∈ active primary → Mean M (fun ψ => sob j (w i ψ))

theorem Caps.rest (h : Caps primary j M w) (p : Cyclic primary w) : Rest primary j M w :=
  ⟨h.cov, p, fun hi => Mean.of_sup ((h.cov _ hi).lifts_sob _) fun ψ => (h.at_angle hi ψ).bound⟩
namespace Rest

omit [Engine] in
theorem weaken (h : Rest primary j M w) (l : M ≲ₖ[haze] N) : Rest primary j N w :=
  ⟨h.cov, h.cyclic, fun hi => (h.mean hi).weaken l⟩

theorem of (h : Rest primary a M w)
    (cv : Covered primary 10 v) (pv : Cyclic primary v)
    (l : ∀ i ∈ active primary, ∀ ψ, Holds j (sob a (w i ψ)) (v i ψ)) :
    Rest primary j M v :=
  ⟨cv, pv, fun hi => (h.mean hi).of ((cv _ hi).lifts_sob _) fun ψ => (l _ hi ψ).bound⟩

theorem scaleOf (h : Rest primary a M w)
    (cv : Covered primary 10 v) (pv : Cyclic primary v)
    (l : ∀ i ∈ active primary, ∀ ψ, Holds j (δ*sob a (w i ψ)) (v i ψ)) :
    Rest primary j (δ*M) v :=
  ⟨cv, pv, fun hi => (h.mean hi).scaleOf ((cv _ hi).lifts_sob _) fun ψ => (l _ hi ψ).bound⟩

theorem down (h : Rest primary a M w) (l : j ≤ a) : Rest primary j M w :=
  h.of h.cov h.cyclic fun _ hi ψ => (Holds.self (h.cov.soft hi ψ) a).down l

theorem zero : Rest primary j M 0 := Caps.zero.rest ⟨fun _ => .const _⟩

theorem add (h : Rest primary j M w) (k : Rest primary j M v) :
    Rest primary j M (w+v) :=
  ⟨h.cov.add k.cov, h.cyclic.add k.cyclic, fun hi =>
    ((h.mean hi).add (k.mean hi)).of ((h.cov.add k.cov _ hi).lifts_sob _) fun ψ =>
      (OEst.sob_add _ (h.cov.soft hi ψ) (k.cov.soft hi ψ)).up⟩
theorem sub (h : Rest primary j M w) (k : Rest primary j M v) :
    Rest primary j M (w-v) :=
  ⟨h.cov.sub k.cov, h.cyclic.sub k.cyclic, fun hi =>
    ((h.mean hi).add (k.mean hi)).of ((h.cov.sub k.cov _ hi).lifts_sob _) fun ψ =>
      (OEst.sob_sub _ (h.cov.soft hi ψ) (k.cov.soft hi ψ)).up⟩

end Rest

/-! ## Integrate in source longitude -/

def hit (p : Pairing) (i : Species) (w v : States) (s ψ : K) (u : Orbital) (φ : K) :=
  p.ray i (w i) (v i) s (ψ-φ) φ u

variable {s s' : K} {u : Orbital}

theorem hit_eq (hp : p.Sound primary) (hs : Wide s)
    (hw : Rest primary a W w) (hv : Rest primary b V v)
    (hu : SoftZ u) (side ψ) :
    p.potential primary w v side s ψ u =
      ∑ i ∈ sources primary side, oint circleZ (hit p i w v s ψ u) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := active_source hi
  exact hp.fromOne_source hi (hw.cov _ hi) (hv.cov _ hi)
    (hw.cyclic.val hi) (hv.cyclic.val hi) hu hs.nz _

attribute [local oclear] clear_raw

theorem clear_hit (hp : p.Sound primary) (hs : Wide s)
    (hw : Rest primary a W w) (hv : Rest primary b V v)
    {r : ℝ} (hr : 10 ≤ r) (hu : Band r u)
    (hi : i ∈ active primary) (ψ) :
    Clear r (hit p i w v s ψ u) := by
  unfold hit Pairing.ray
  have r0 : 0 ≤ r := (show (0 : ℝ) ≤ 10 by norm_num).trans hr
  oclear [hw.cov i hi, hv.cov i hi, (hp.mass hi).lifts,
    hp.width_lifts (present_of_active hi), Wide.width hp hi]
  norm_num

theorem gain (hp : p.Sound primary) (hs : Wide s)
    (hw : Rest primary a W w) (hv : Rest primary b V v)
    (hu : Holds (j+8) U u) (o : Orders j a b (j+8)) (side ψ) :
    Holds (j+1) (U*(W*V)) (p.potential primary w v side s ψ u) := by
  obtain ⟨_, hr, bu⟩ := softTen hu.soft
  rw [hit_eq hp hs hw hv hu.soft]
  refine .sum fun i hi => ?_
  have hi := active_source hi
  refine .mean2 (clear_hit hp hs hw hv hr bu hi ψ) (hw.mean hi) (hv.mean hi) (fun φ => ?_)
  unfold hit Pairing.ray
  refine ((raw_gain hs (.width hp hi φ)
    (.self (hw.cov.soft hi φ) _) (.self (hv.cov.soft hi φ) _) hu o _).weaken
      ?_).smulRight ?_
  · oest
  · oest [hp.m hi]

theorem Close.gain_change (h : Close primary p q δ)
    (hs : Wide s) (hs' : Wide s') (ds : s-s' ≲ₖ[haze] δ)
    (hw : Rest primary a W w) (hv : Rest primary b V v)
    (hu : Holds (j+8) U u) (o : Orders j a b (j+8)) (side ψ) :
    Holds j (δ * (U*(W*V)))
      (p.potential primary w v side s ψ u - q.potential primary w v side s' ψ u) := by
  obtain ⟨_, hr, bu⟩ := softTen hu.soft
  rw [hit_eq h.left hs hw hv hu.soft, hit_eq h.right hs' hw hv hu.soft,
    ← Finset.sum_sub_distrib, ← mul_assoc]
  refine .sum fun i hi => ?_
  have hi := active_source hi
  rw [← oint_sub]
  refine .mean2 ((clear_hit h.left hs hw hv hr bu hi ψ).sub
    (clear_hit h.right hs' hw hv hr bu hi ψ)) (hw.mean hi) (hv.mean hi) (fun φ => ?_)
  have x := Holds.self (hw.cov.soft hi φ) a
  have y := Holds.self (hv.cov.soft hi φ) b
  have a₁ := Wide.width h.left hi φ
  have a₂ := Wide.width h.right hi φ
  unfold hit Pairing.ray
  refine ((raw_change hs a₁ hs' a₂ x y hu o ds (h.width hi φ) _).smul_sub
    ((raw_gain hs' a₂ x y hu o _).down (by omega)) ?_ ?_).weaken ?_
  · oest [h.left.m hi]
  · rw [← mul_sub]; oest [h.mass hi]
  · oest

theorem gain_angle (hp : p.Sound primary) (hs : Wide s)
    (hw : Rest primary 10 W w) (hv : Rest primary 10 V v)
    (hu : Holds 10 U u) {ψ ψ' : K} (d : ψ-ψ' ≲ₖ[haze] δ) (side) :
    Holds 0 (δ * (U*(W*V)))
      (p.potential primary w v side s ψ u - p.potential primary w v side s ψ' u) := by
  obtain ⟨_, hr, bu⟩ := softTen hu.soft
  rw [hit_eq hp hs hw hv hu.soft, hit_eq hp hs hw hv hu.soft,
    ← Finset.sum_sub_distrib, ← mul_assoc]
  refine .sum fun i hi => ?_
  have hi := active_source hi
  rw [← oint_sub]
  refine .mean2 ((clear_hit hp hs hw hv hr bu hi ψ).sub
    (clear_hit hp hs hw hv hr bu hi ψ')) (hw.mean hi) (hv.mean hi) (fun φ => ?_)
  have x := Holds.self (hw.cov.soft hi φ) 10
  have y := Holds.self (hv.cov.soft hi φ) 10
  have a := Wide.width hp hi φ
  have d' : -i.σ * (ψ-φ)/2 - -i.σ * (ψ'-φ)/2 ≲ₖ[haze] δ := by
    rw [← sub_div, ← mul_sub, sub_sub_sub_cancel_right]
    have b : i.σ ≲ₖ 1 := by unfold Species.σ; split <;> oest
    kgrow [d, b]
  unfold hit Pairing.ray
  have le : 8 ≤ 10 := by decide
  refine ((raw_angle hs a x y hu d').smul_sub (raw_eight hs a
    (x.down le) (y.down le) (hu.down le) _) ?_ ?_).weaken ?_
  · oest [hp.m hi]
  · rw [← sub_mul, sub_sub_sub_cancel_left]
    have k := K.abs_cos_sub_cos_le (ψ'-φ) (ψ-φ)
    rw [sub_sub_sub_cancel_right, abs_sub_comm ψ'] at k
    exact KBound.mul_right ((KBound.of_abs_le k).trans d) (hp.m hi φ).1
  · oest

theorem Close.gain_near {w' v' : States} {u' : Orbital}
    (h : Close primary p q δ)
    (hs : Wide s) (hs' : Wide s') (ds : s-s' ≲ₖ[haze] δ)
    (hw : Rest primary a W w) (hv : Rest primary b V v)
    (hw' : Rest primary a W w') (hv' : Rest primary b V v')
    (dw : Rest primary a (δ*W) (w-w')) (dv : Rest primary b (δ*V) (v-v'))
    (hu : Holds (j+8) U u) (du : Holds (j+8) (δ*U) (u-u'))
    (o : Orders j a b (j+8)) (side ψ) :
    Holds j (δ * (U*(W*V)))
      (p.potential primary w v side s ψ u - q.potential primary w' v' side s' ψ u') := by
  have h₁ := h.gain_change hs hs' ds hw hv hu o side ψ
  have h₂ := gain h.right hs' dw hv hu o side ψ
  have h₃ := gain h.right hs' hw' dv hu o side ψ
  have h₄ := gain h.right hs' hw' hv' du o side ψ
  rw [Pairing.potential_sub_w] at h₂
  rw [Pairing.potential_sub_v] at h₃
  rw [Pairing.potential_sub_u] at h₄
  refine h₁.trans (Holds.down ?_ (Nat.le_succ _))
  exact ((h₂.weaken (by oest)).trans (h₃.weaken (by oest))).trans (h₄.weaken (by oest))

/-! ## Around a regular solution -/

structure Backdrop (primary : Bool) (p : Pairing) (w : States) : Prop
    extends ActiveShape primary w where
  sound : p.Sound primary
  cyclic : Cyclic primary w
  half {i : Species} : i ∈ active primary → ∀ ψ, w i (ψ+K.pi) = w i ψ
  station {i : Species} : i ∈ active primary → ∀ ψ,
    p.op primary w i ψ (w i ψ) = p.cost primary w i ψ • w i ψ

structure Nearby (primary : Bool) (p q : Pairing) (w v : States) (δ : K) : Prop where
  left : Backdrop primary p w
  right : Backdrop primary q v
  close : Close primary p q δ
  caps (j : ℕ) : Caps primary j δ (w-v)

namespace Backdrop

omit [Engine] in
theorem unmod (h : Unmod primary p w) : Backdrop primary p w where
  toActiveShape := h.toActiveShape
  sound := h.sound
  cyclic := ⟨fun hi ψ _ _ => (h.const hi _).trans (h.const hi ψ).symm⟩
  half hi ψ := (h.const hi _).trans (h.const hi ψ).symm
  station := h.station

variable (h : Backdrop primary p w)
include h

omit [Engine] in
theorem unit : UnitStates primary w := ⟨fun hi ψ => (h.good hi ψ).unit⟩

theorem wave {r : ℝ} (hr : 0 ≤ r) : ActiveWave primary r w where
  lifts _ hi := h.lifts hi
  band _ hi ψ := (h.good hi ψ).band.mono hr hr
  periodic _ hi := h.cyclic.val hi
  half _ hi ψ y := by
    rw [h.half hi, ((h.good hi ψ).centered y).2, smul_smul, Species.parity_mul, one_smul]

theorem cov : Covered primary 0 w := (h.wave le_rfl).covered

theorem holds (j) (hi : i ∈ active primary) (ψ) : Holds j 1 (w i ψ) :=
  ⟨(h.good hi ψ).soft, ((h.good hi ψ).sob_bound _).up⟩

theorem caps (j) : Caps primary j 1 w :=
  ⟨h.cov.widen (by norm_num), fun hi => h.holds j hi⟩

theorem rest (j) : Rest primary j 1 w := (h.caps j).rest h.cyclic

theorem op (hu : Holds (j+8) M u) (hi : i ∈ active primary) (ψ) :
    Holds j M (p.op primary w i ψ u) := by
  have g := gain h.sound (.width h.sound hi ψ) (h.rest (j+8)) (h.rest (j+8))
    hu (by constructor <;> omega) i.side ψ
  rw [mul_one, mul_one] at g
  exact g.down (Nat.le_succ j)

theorem cost (hi : i ∈ active primary) (ψ) :
    p.cost primary w i ψ ≲ₖ[haze] 1 :=
  (OEst.abs_re _).up.trans
    ((h.holds 0 hi ψ).kipRight (h.op (j := 0) (h.holds _ hi ψ) hi ψ))

theorem exchange (hv : Rest primary j M v) (hi : i ∈ active primary) (ψ) :
    Holds (j+1) M (p.exchange primary w v i ψ) := by
  have x := h.holds (j+8) hi ψ
  have y := h.rest (j+8)
  have a := Wide.width h.sound hi ψ
  have x₁ := gain h.sound a hv y x (by constructor <;> omega) i.side ψ
  have x₂ := gain h.sound a y hv x (by constructor <;> omega) i.side ψ
  simp only [one_mul, mul_one] at x₁ x₂
  exact x₁.add x₂
theorem exchange_angle (hv : Rest primary 10 M v) (hi : i ∈ active primary)
    {ψ ψ' : K} (d : ψ-ψ' ≲ₖ[haze] δ)
    (ds : p.width i ψ - p.width i ψ' ≲ₖ[haze] δ)
    (dw : Holds 10 δ (w i ψ - w i ψ')) :
    Holds 0 (δ*M) (p.exchange primary w v i ψ - p.exchange primary w v i ψ') := by
  have claim {w₁ w₂ : States} {M N : K} (a : Rest primary 10 M w₁) (b : Rest primary 10 N w₂) :
      Holds 0 (δ*(M*N))
        (p.potential primary w₁ w₂ i.side (p.width i ψ) ψ (w i ψ) -
         p.potential primary w₁ w₂ i.side (p.width i ψ') ψ' (w i ψ')) := by
    have s₁ := Wide.width h.sound hi ψ
    have s₂ := Wide.width h.sound hi ψ'
    have o : Orders 0 10 10 (0+8) := by constructor <;> decide
    have x := gain_angle h.sound s₁ a b (h.holds 10 hi ψ) d i.side
    have y := (Close.refl h.sound).gain_change s₁ s₂ ds a b (h.holds _ hi ψ) o i.side ψ'
    rw [one_mul] at x y
    refine (x.trans y).trans ?_
    rw [← Pairing.potential_sub_u]
    exact (gain h.sound s₂ a b (dw.down (by decide)) o i.side ψ').down (by decide)
  have x := claim hv (h.rest 10)
  have y := claim (h.rest 10) hv
  rw [mul_one] at x
  rw [one_mul] at y
  rw [Pairing.exchange, Pairing.exchange, add_sub_add_comm]
  exact x.add y

end Backdrop

namespace Nearby
variable (h : Nearby primary p q w v δ)
include h

theorem symm : Nearby primary q p v w δ :=
  ⟨h.right, h.left, h.close.symm, fun j => (h.caps j).symm⟩

omit [Engine] in
theorem diff (j) (hi : i ∈ active primary) (ψ) : Holds j δ (w i ψ - v i ψ) :=
  (h.caps j).at_angle hi ψ

theorem rest (j) : Rest primary j δ (w-v) :=
  (h.caps j).rest (h.left.cyclic.sub h.right.cyclic)

theorem op (hu : Holds j M u) (hi : i ∈ active primary) (ψ) :
    Holds j (δ*M) (p.op primary w i ψ u - q.op primary v i ψ u) :=
  h.close.op (h.left.caps _) (h.right.caps _) h.left.unit h.right.unit (h.caps _) hi hu ψ

theorem cost (hi : i ∈ active primary) (ψ) :
    p.cost primary w i ψ - q.cost primary v i ψ ≲ₖ[haze] δ := by
  let a := w i ψ
  let b := v i ψ
  let P := p.op primary w i ψ
  let Q := q.op primary v i ψ
  have m : Holds 0 δ (P a - Q b) := by
    have x := h.op (h.left.holds 0 hi ψ) hi ψ
    rw [mul_one] at x
    refine x.trans ?_
    have y := h.right.op (j := 0) (h.diff _ hi ψ) hi ψ
    rw [Pairing.op, Pairing.potential_sub_u] at y
    exact y
  have n : Holds 0 1 (Q b) := h.right.op (h.right.holds _ hi ψ) hi ψ
  change (kip2 a (P a)).re - (kip2 b (Q b)).re ≲ₖ[haze] δ
  rw [← KC.sub_re, ← sub_add_sub_cancel _ (kip2 a (Q b)),
    ← kip2_sub_right, ← kip2_sub_left]
  have x : (kip2 a (P a - Q b)).abs ≲ₖ[haze] δ := (h.left.holds 0 hi ψ).kipRight m
  have y : (kip2 (a-b) (Q b)).abs ≲ₖ[haze] δ := (h.diff 0 hi ψ).kipLeft n
  oest [x, y]

theorem diagonal (hu : Holds j M u) (hi : i ∈ active primary) (ψ) :
    Holds j (δ*M)
      (p.diagonal primary w i ψ u - q.diagonal primary v i ψ u) := by
  rw [Pairing.diagonal, Pairing.diagonal, sub_sub_sub_comm, ← sub_smul]
  exact (h.op hu hi ψ).sub (hu.smul (h.cost hi ψ))

theorem exchange {x y : States}
    (hx : Rest primary j M x) (hy : Rest primary j M y)
    (dx : Rest primary j (δ*M) (x-y))
    (hi : i ∈ active primary) (ψ) :
    Holds j (δ*M)
      (p.exchange primary w x i ψ - q.exchange primary v y i ψ) := by
  have r := h.left.rest (j+8)
  have r' := h.right.rest (j+8)
  have d : Rest primary (j+8) (δ*1) (w-v) := by rw [mul_one]; exact h.rest _
  have u := h.left.holds (j+8) hi ψ
  have du : Holds (j+8) (δ*1) (w i ψ - v i ψ) := by rw [mul_one]; exact h.diff _ hi ψ
  have s := Wide.width h.left.sound hi ψ
  have s' := Wide.width h.right.sound hi ψ
  have ds := h.close.width hi ψ
  have a := h.close.gain_near s s' ds hx r hy r' dx d u du (by constructor <;> omega) i.side ψ
  have b := h.close.gain_near s s' ds r hx r' hy d dx u du (by constructor <;> omega) i.side ψ
  simp only [one_mul, mul_one] at a b
  rw [Pairing.exchange, Pairing.exchange, add_sub_add_comm]
  exact a.add b

end Nearby
/-! ## The other coupling: pins -/

structure SmallPin (M : K) (g : Pin) : Prop where
  at_index (k) : g k ≲ₖ[haze] M

namespace SmallPin

omit [Engine]
variable {g f : Pin}

theorem zero : SmallPin M 0 := ⟨fun _ => KBound.zero⟩

theorem weaken (h : SmallPin M g) (k : M ≲ₖ[haze] N) : SmallPin N g :=
  ⟨fun l => (h.at_index l).trans k⟩

theorem add (h : SmallPin M g) (k : SmallPin M f) : SmallPin M (g+f) :=
  ⟨fun l => (h.at_index l).add (k.at_index l)⟩

theorem sub (h : SmallPin M g) (k : SmallPin M f) : SmallPin M (g-f) :=
  ⟨fun l => (h.at_index l).sub (k.at_index l)⟩

theorem neg (h : SmallPin M g) : SmallPin M (-g) := ⟨fun l => (h.at_index l).neg⟩

end SmallPin

section
variable {ψ φ : K} {g : Pin}

theorem Holds.Y (h : Holds (j+1) M u) (k) : Holds j M (yOp k u) :=
  ⟨soft_yOp _ h.soft, (sob_yOp _ h.soft j).up.trans h.bound⟩

theorem Holds.P (h : Holds (j+1) M u) (k) : Holds j M (pOp k u) :=
  ⟨soft_pOp _ h.soft, (sob_pOp _ h.soft j).up.trans h.bound⟩
omit [Engine] in
theorem invD (hp : p.Sound primary) (ψ) :
    (p.D .narrow ψ)⁻¹ ≲ₖ[haze] 1 :=
  Wide.inv ⟨hp.D_pos (present_of_active (narrow_active _)) _, hp.D (narrow_active _) _⟩

theorem Holds.pin (h : Holds (j+1) M u) (hp : p.Sound primary) (ψ k) :
    Holds j M (p.pin ψ k u) :=
  ⟨soft_pinLead _ _ _ _ _ h.soft, (sob_pinLead_haze _ _ _ _ _ h.soft
    (hp.r.mono mist_le_haze).1 .rfl (invD hp _) _).trans h.bound⟩

omit [Engine] in
theorem coeff_diff
    (hp : p.Sound primary)
    (hq : q.Sound primary)
    (dr : p.R - q.R ≲ₖ[haze] δ)
    (dd : (p.D .narrow ψ)⁻¹ - (q.D .narrow φ)⁻¹ ≲ₖ[haze] δ)
    (d : ψ - φ ≲ₖ[haze] δ) (k) :
    pinY p.R (p.D .narrow ψ) ψ k - pinY q.R (q.D .narrow φ) φ k ≲ₖ[haze] δ ∧
    pinP 1 (p.D .narrow ψ) ψ k - pinP 1 (q.D .narrow φ) φ k ≲ₖ[haze] δ := by
  have ds := (KBound.of_abs_le (K.abs_sin_sub_sin_le ψ φ)).trans d
  have dc := (KBound.of_abs_le (K.abs_cos_sub_cos_le ψ φ)).trans d
  have claim {a b : K} (l : b ≲ₖ[haze] 1) (h : a-b ≲ₖ[haze] δ) :
      (p.D .narrow ψ)⁻¹*a - (q.D .narrow φ)⁻¹*b ≲ₖ[haze] δ := by
    rw [← sub_add_sub_cancel _ ((p.D .narrow ψ)⁻¹*b), ← mul_sub, ← sub_mul]
    exact ((invD hp _).mul_left h).add (dd.mul_right l)
  have neg {a b : K} (h : a-b ≲ₖ[haze] δ) : -a - -b ≲ₖ[haze] δ := by
    convert h.neg using 1; ring
  fin_cases k
  · exact ⟨claim (hq.r.mono mist_le_haze).1.neg (neg dr),
      claim .zero (by simp [KBound.zero])⟩
  · exact ⟨claim .zero (by simp [KBound.zero]),
      claim (KBound.rfl.neg) (by simp [KBound.zero])⟩
  · simpa [pinY, pinP] using And.intro (claim (by oest) ds) (claim (by oest) dc)
  · simpa [pinY, pinP] using And.intro (claim (by oest) (neg dc)) (claim (by oest) ds)

theorem Backdrop.columns (h : Backdrop primary p w) (ψ k j) :
    Holds j 1 (p.pin ψ k (w .narrow ψ)) :=
  (h.holds _ (narrow_active _) _).pin h.sound _ _

theorem Backdrop.pinOp (h : Backdrop primary p w) (hg : SmallPin M g) (i ψ j) :
    Holds j M (p.pinOp i ψ g (w i ψ)) := by
  unfold Pairing.pinOp
  split
  · subst i; exact Holds.sum fun k _ => (h.columns _ k _).smulLeft (hg.at_index _)
  · exact .zero

theorem columns_change
    (hw : Backdrop primary p w) (hv : Backdrop primary q v)
    (dr : p.R - q.R ≲ₖ[haze] δ)
    (dd : (p.D .narrow ψ)⁻¹ - (q.D .narrow φ)⁻¹ ≲ₖ[haze] δ)
    (d : ψ - φ ≲ₖ[haze] δ)
    (dw : Holds (j+1) δ (w .narrow ψ - v .narrow φ)) (k) :
    Holds j δ (p.pin ψ k (w .narrow ψ) - q.pin φ k (v .narrow φ)) := by
  refine Holds.trans (v := p.pin ψ k (v .narrow φ)) ?_ ?_
  · have n := narrow_active primary
    simpa only [Pairing.pin, pinLead_sub _ _ _ _ _ (hw.good n ψ).soft (hv.good n φ).soft] using
      dw.pin hw.sound ψ k
  obtain ⟨x, y⟩ := coeff_diff hw.sound hv.sound dr dd d k
  rw [Pairing.pin, Pairing.pin, pinLead_eq, pinLead_eq, add_sub_add_comm, ← sub_smul, ← sub_smul]
  have a := hv.holds (j+1) (narrow_active _) φ
  exact ((a.Y _).smulLeft x).add ((a.P _).smulLeft y)

theorem pinOp_change (hg : SmallPin M g)
    (d : ∀ k, Holds j δ (p.pin ψ k (w .narrow ψ) - q.pin φ k (v .narrow φ))) (i) :
    Holds j (δ*M) (p.pinOp i ψ g (w i ψ) - q.pinOp i φ g (v i φ)) := by
  unfold Pairing.pinOp
  split
  · subst i
    rw [← Finset.sum_sub_distrib, mul_comm]
    exact Holds.sum fun k _ => by rw [← smul_sub]; exact (d k).smul (hg.at_index _)
  · rw [sub_zero]
    exact .zero

theorem Nearby.columns (h : Nearby primary p q w v δ) (ψ k j) :
    Holds j δ (p.pin ψ k (w .narrow ψ) - q.pin ψ k (v .narrow ψ)) :=
  columns_change h.left h.right h.close.radius (h.close.invD (narrow_active _) ψ)
    (by rw [sub_self]; exact .zero) (h.diff _ (narrow_active _) ψ) k

theorem Nearby.pinOp (h : Nearby primary p q w v δ) (hg : SmallPin M g) (i ψ j) :
    Holds j (δ*M) (p.pinOp i ψ g (w i ψ) - q.pinOp i ψ g (v i ψ)) :=
  pinOp_change hg (fun k => h.columns _ k _) i

end

def pinRow (p : Pairing) (w v : States) (k : Fin 4) (ψ : K) : K :=
  p.m .narrow ψ * (2 * (kip2 (p.pin ψ k (w .narrow ψ)) (v .narrow ψ)).re)

omit [Engine] in
theorem moment_eq (p : Pairing) (w v : States) (k) :
    p.moment w v k = integralZ circleZ (pinRow p w v k) := rfl

theorem Backdrop.lifts_row (h : Backdrop primary p w)
    (hv : Covered primary 10 v) (k) :
    Lifts (pinRow p w v k) := by
  have i := narrow_active primary
  have l := h.sound.joint.pin (fun _ _ => h.sound) LiftsOn.id ((h.caps 0).cov _ i) k
  unfold pinRow
  oclear (width := 10) [l, hv _ i, (h.sound.mass i).lifts]

theorem Backdrop.moment (h : Backdrop primary p w)
    (hv : Rest primary j M v) :
    SmallPin M (p.moment w v) := by
  have i := narrow_active primary
  refine ⟨fun k => ((hv.mean i).of (h.lifts_row hv.cov k) ?_).integral⟩
  intro ψ
  unfold pinRow
  oest [(h.columns ψ k 0).kipRight (Holds.self (hv.cov.soft i ψ) j), h.sound.m i]

theorem Nearby.moment (h : Nearby primary p q w v δ) {x : States}
    (hx : Rest primary j M x) :
    SmallPin (δ*M) (p.moment w x - q.moment v x) := by
  have i := narrow_active primary
  refine ⟨fun k => ?_⟩
  rw [Pi.sub_apply, moment_eq, moment_eq, ← integralZ_sub]
  refine ((hx.mean i).scaleOf
    ((h.left.lifts_row hx.cov k).sub (h.right.lifts_row hx.cov k)) ?_).integral
  intro ψ
  rw [pinRow, pinRow,
    ← sub_add_sub_cancel _ (p.m .narrow ψ * (2 * (kip2
      (q.pin ψ k (v .narrow ψ)) (x .narrow ψ)).re)),
    ← mul_sub, ← mul_sub, ← KC.sub_re, ← kip2_sub_left,
    ← sub_mul]
  have u := Holds.self (hx.cov.soft i ψ) j
  oest [(h.columns ψ k 0).kip u, (h.right.columns ψ k 0).kipRight u,
    h.close.mass i, h.left.sound.m i]

/-! ## Angular regularity -/

/-- Shift the argument; used also for shifts that act on the pin coordinates
in tandem. -/
def turn (t : K) (w : States) : States := fun i ψ => w i (ψ+t)

/-- Angular Lipschitz properties of a solution and its diagonal.
In the modulated problem no particular size on L required for inversion;
at uniform data we can take L=1. -/
structure Mobile (primary : Bool) (p : Pairing) (w : States) (L : K) : Prop
    extends Backdrop primary p w where
  large : 1 ≤ L
  move (j : ℕ) {i : Species} : i ∈ active primary → ∀ ψ φ,
    Holds j (L*(ψ-φ)) (w i ψ - w i φ)
  width {i : Species} : i ∈ active primary → ∀ ψ φ,
    p.width i ψ - p.width i φ ≲ₖ[haze] L*(ψ-φ)
  pin (ψ φ) : (p.D .narrow ψ)⁻¹ - (p.D .narrow φ)⁻¹ ≲ₖ[haze] L*(ψ-φ)
  diagonal {i : Species} : i ∈ active primary → ∀ {u M}, Holds 0 M u → ∀ ψ φ,
    Holds 0 (L*(ψ-φ)*M) (p.diagonal primary w i ψ u - p.diagonal primary w i φ u)
/-- Active parameters after longitude shift. -/
structure Spun (primary : Bool) (t : K) (p q : Pairing) : Prop where
  radius : q.R = p.R
  mass {i : Species} : i ∈ active primary → ∀ ψ, q.m i ψ = p.m i (ψ+t)
  freq {i : Species} : i ∈ active primary → ∀ ψ, q.f i ψ = p.f i (ψ+t)

/-- Active orbitals after shift. -/
structure Turned (primary : Bool) (t : K) (w v : States) : Prop where
  eq {i : Species} : i ∈ active primary → ∀ ψ, v i ψ = w i (ψ+t)

variable {t L : K}

omit [Engine] in
theorem turned : Turned primary t w (turn t w) := ⟨fun _ _ => rfl⟩

omit [Engine] in
theorem Turned.unmod (h : Unmod primary p w) : Turned primary t w w :=
  ⟨fun hi _ => (h.const hi _).trans (h.const hi _).symm⟩

namespace Spun

omit [Engine]

theorem shift : Spun primary t p (p.shift t) := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem uniform (h : p.Uniform primary) : Spun primary t p p :=
  ⟨rfl, fun hi _ => (h.mass _ hi _).trans (h.mass _ hi _).symm,
    fun hi _ => (h.freq _ (present_of_active hi) _).trans
      (h.freq _ (present_of_active hi) _).symm⟩

variable (h : Spun primary t p q)
include h

theorem D (hi : i ∈ active primary) (ψ) : q.D i ψ = p.D i (ψ+t) := by
  rw [Pairing.D, h.radius, h.freq hi]; rfl
theorem width (hi : i ∈ active primary) (ψ) : q.width i ψ = p.width i (ψ+t) := by
  rw [Pairing.width, h.radius, h.D hi]; rfl

variable (hw : Turned primary t w v) {x y : States}
include hw

theorem potential (hx : Turned primary t x y) (side s ψ u) :
    q.potential primary v y side s ψ u = p.potential primary w x side s (ψ+t) u :=
  Pairing.potential_at_congr _ _ _ _ _
    (fun _ hi _ => by rw [h.mass hi, add_sub_right_comm])
    (fun _ hi _ => by rw [h.width hi, add_sub_right_comm])
    (fun _ hi _ => by rw [hw.eq hi, add_sub_right_comm])
    (fun _ hi _ => by rw [hx.eq hi, add_sub_right_comm])

theorem op (hi : i ∈ active primary) (ψ u) :
    q.op primary v i ψ u = p.op primary w i (ψ+t) u := by
  rw [Pairing.op, h.width hi, h.potential hw hw]; rfl

theorem cost (hi : i ∈ active primary) (ψ) :
    q.cost primary v i ψ = p.cost primary w i (ψ+t) := by
  rw [Pairing.cost, hw.eq hi, h.op hw hi]; rfl

theorem diagonal (hi : i ∈ active primary) (ψ u) :
    q.diagonal primary v i ψ u = p.diagonal primary w i (ψ+t) u := by
  rw [Pairing.diagonal, h.op hw hi, h.cost hw hi]; rfl

theorem exchange (hi : i ∈ active primary) (hx : Turned primary t x y) (ψ) :
    q.exchange primary v y i ψ = p.exchange primary w x i (ψ+t) := by
  rw [Pairing.exchange, h.width hi, hw.eq hi, h.potential hx hw, h.potential hw hx]; rfl

end Spun
theorem Nearby.refl (h : Backdrop primary p w) : Nearby primary p p w w δ :=
  ⟨h, h, .refl h.sound, fun _ => .refl⟩

namespace Mobile

theorem of (h : Backdrop primary p w) (hl : 1 ≤ L)
    (move : ∀ t, ∃ q v, Spun primary t p q ∧ Turned primary t w v ∧
      Nearby primary p q w v (L*t)) :
    Mobile primary p w L where
  toBackdrop := h
  large := hl
  move j _ hi ψ φ := by
    obtain ⟨_, _, _, tw, n⟩ := move (ψ-φ)
    simpa only [tw.eq hi, add_sub_cancel] using n.symm.diff j hi φ
  width hi ψ φ := by
    obtain ⟨_, _, sp, _, n⟩ := move (ψ-φ)
    simpa only [sp.width hi, add_sub_cancel] using n.close.symm.width hi φ
  pin ψ φ := by
    obtain ⟨_, _, sp, _, n⟩ := move (ψ-φ)
    have i := narrow_active primary
    simpa only [sp.D i, add_sub_cancel] using n.close.symm.invD i φ
  diagonal hi _ _ hu ψ φ := by
    obtain ⟨_, _, sp, tw, n⟩ := move (ψ-φ)
    simpa only [sp.diagonal tw hi, add_sub_cancel] using n.symm.diagonal hu hi φ

theorem unmod (h : Unmod primary p w) : Mobile primary p w 1 :=
  of (.unmod h) le_rfl fun _ =>
    ⟨p, w, .uniform h.uniform, .unmod h, .refl (.unmod h)⟩

variable (h : Mobile primary p w L)
include h

omit [Engine] in
theorem large_mul (x : K) : x ≲ₖ[haze] L*x := by
  simpa only [one_mul] using (KBound.of_le (b := haze) zero_le_one h.large).mul (KBound.refl x)

theorem exchange (hv : Rest primary 10 M v) (hi : i ∈ active primary) (ψ φ) :
    Holds 0 (L*(ψ-φ)*M)
      (p.exchange primary w v i ψ - p.exchange primary w v i φ) :=
  h.toBackdrop.exchange_angle hv hi (h.large_mul _) (h.width hi ψ φ) (h.move 10 hi ψ φ)

theorem pinOp {g : Pin} (hg : SmallPin M g) (i ψ φ j) :
    Holds j (L*(ψ-φ)*M)
      (p.pinOp i ψ g (w i ψ) - p.pinOp i φ g (w i φ)) :=
  pinOp_change hg (columns_change h.toBackdrop h.toBackdrop (by rw [sub_self]; exact .zero)
    (h.pin ψ φ) (h.large_mul _) (h.move _ (narrow_active _) ψ φ)) _

end Mobile

end Flow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart
