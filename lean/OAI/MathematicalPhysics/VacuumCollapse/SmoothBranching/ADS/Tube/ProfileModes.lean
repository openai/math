module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileHarmonic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileRays

/-!
# Hard modes

Our finite expansions have a distinguished soft amplitude field
and a hard array of complex amplitude fields (all nonzero charges).
The angle has a correction per phase, a periodic field in ray
coordinates. The size scale for differentiation of the waves is
w⁻²; the amplitudes cost at most w⁻¹.

* `Tune`: admissible phase corrections.
* `Fair`: reality, regularity, support of a hard array.
* `Envelope v`: admissible pair (soft, hard) with the generic amplitude
  bounds at size v. Its synthesis is soft + perform correction hard.
* We give the charge arithmetic and general facts about these notions.
  `roll` is the finite charge list of the whole band. For closure of the
  expansions under products we exploit little-range support within
  that band (`SmallCharge`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Toll.Tactic FilterAll Ultra.Grow

open Ultra CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

variable {E F : Type}

abbrev Chord := Bool → Fld ℝ

/-- Smooth periodic phase correction in each chart. -/
structure ClearChord (c : Chord) : Prop where
  cd (s : Bool) : ContDiff ℝ ∞ (c s)
  deck (s : Bool) : RayPer (c s)

variable [Setup]

section
variable [UIdx]

def roll : Finset Charge :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(depth : ℤ)) depth

variable [Load]

/-- Phase-gradient correction, obtained by differentiating a
periodic increment. Extended off joint support. -/
def kick (c : Chord) (k : Charge) : Fld (V 4) :=
  ∑ s, (winding s (k s) : ℝ) • parts (viaCollar s (c s))

/-- Full phase gradient on joint support. -/
def tone (c : Chord) (k : Charge) : Fld (V 4) :=
  (w^2)⁻¹ • moment k + kick c k

/-- Modulate the amplitude at one frequency. -/
def swirl [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Chord) (k : Charge) (f : Fld (CX E)) : Fld (CX E) :=
  fun x => spinC (angle c k x) (f x)

end

/-- Little in the winding band. -/
def SmallCharge (k : Hy Charge) : Prop :=
  ‖k‖ ≺ Nat.cast depth

/-- Admissible corrections. -/
structure Tune [Pick] (c : Hy Chord) : Prop where
  clear : Ev (ClearChord c)
  kickSpot (k : Hy Charge) : Ev (Band k) →
    Spot slab q (-0.1) (kick c k)

/-- Carried by joint support. -/
def Carried [Load] [Zero E] (k : Charge) (f : Fld E) : Prop :=
  ∀ x ∉ joint k, f x = 0

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Legal [Load] (a : Hard E) : Prop extends HardBasic a where
  fine (k : Charge) : Fine (a k)
  carried (k : Charge) : Carried k (a k)

/-- Admissible hard array: reality, smoothness, support conditions. -/
structure Fair [Pick] (a : Hy (Hard E)) : Prop where
  legal : Ev (Legal a)
  little : LittleRange a

/-- Coarse envelope estimates. In particular the amplitudes
differentiate at strictly slower rate than the phases. -/
structure Envelope [Pick] (v : ℝ) (f : HF E) (a : Hy (Hard E)) : Prop extends Fair a where
  soft : Spot slab 1 v f
  hard (k : Hy Charge) : Spot slab 1 v (a k)

end

/-! ## Winding band -/

section
variable [UIdx]

lemma band_zero : Band 0 := by
  rw [Band, norm_zero]
  exact Nat.cast_nonneg _

lemma band_neg {k : Charge} : Band (-k) ↔ Band k := by
  simp [Band]

lemma mem_roll {k : Charge} : k ∈ roll ↔ Band k := by
  have h (i : ℤ) : ‖i‖ ≤ depth ↔ i ∈ Finset.Icc (-(depth : ℤ)) depth := by
    rw [Int.norm_eq_abs, abs_le, Finset.mem_Icc]
    norm_cast
  simp only [roll, Fintype.mem_piFinset, Band, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _), h]

lemma card_roll : roll.card = (depth+1+depth)^8 := by
  have h : ((depth : ℤ) + 1 - -↑depth).toNat = depth+1+depth := by omega
  simp only [roll, Fintype.card_piFinset, Int.card_Icc, h, Finset.prod_const, Finset.card_univ]
  simp [← pow_mul]

end

lemma roll_cost [Ready] : Size 0 (Nat.cast (R := ℝ) roll.card) := by
  rw [Size.real]
  simp only [card_roll, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.rpow_zero]
  have h := Size.real.mp Ready.winds.subpower
  simp only [Real.rpow_zero] at h
  vgrow [h]

variable {k k' : Hy Charge}

lemma SmallCharge.zero [Ready] : SmallCharge 0 := by
  unfold SmallCharge
  simp only [norm_zero]; ugrow [Ready.winds.many]

lemma SmallCharge.neg (h : SmallCharge k) : SmallCharge (-k) := by
  simpa only [SmallCharge, norm_neg] using h

lemma SmallCharge.add (h : SmallCharge k) (h' : SmallCharge k') :
    SmallCharge (k+k') := by
  unfold SmallCharge at *
  vgrow [h, h']

lemma SmallCharge.sub (h : SmallCharge k) (h' : SmallCharge k') :
    SmallCharge (k-k') := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

lemma SmallCharge.band (h : SmallCharge k) : Ev (Band k) := by
  unfold Band; unfold SmallCharge at h
  ugrow [h, show Ev (0 ≤ (depth : ℝ)) from .of_forall (Nat.cast_nonneg _)]

lemma band_turns [Ready] {s : Bool} (h : Ev (Band k)) (hs : Ev (k s ≠ 0)) :
    Int.cast (winding s (k s)) ≐[loss] w ^ (-2 : ℝ) := by
  refine Ready.winds.turns s _ ?_
  filter_upwards [h, hs] with i b n
  exact ⟨n, (norm_le_pi_norm k s).trans b⟩

lemma wp_n2 [UIdx] : w ^ (-2 : ℝ) = (w^2)⁻¹ := by
  rw [Real.rpow_neg wpos.le, Real.rpow_two]

lemma n2_cost : Size (-2) ((w^2)⁻¹) := by
  simpa only [wp_n2] using Size.wp (-2)

lemma band_beat [Ready] {s : Bool} (h : Ev (Band k)) (hs : Ev (k s ≠ 0)) :
    beat s k ≐[loss] 1 := by
  have t := band_turns h hs
  simp only [wp_n2] at t
  unfold beat
  vgrow [t, show Ev (0 < w) from .of_forall wpos]

lemma turn_cost [Ready] (h : Ev (Band k)) (s : Bool) :
    Size (-2) (Int.cast (R := ℝ) (winding s (k s))) := by
  by_cases hs : Ev (k s ≠ 0)
  · exact Size.real.mpr (band_turns h hs).1
  · refine Size.zero.congr ?_
    filter_upwards [ev_not.mpr hs] with i hi
    simp [not_ne_iff.mp hi]

lemma beat_cost [Ready] (h : Ev (Band k)) (s : Bool) : Size 0 (beat s k) := by
  simp only [beat, sq]
  toll [Size.width, turn_cost h s]

/-! ## Types of charge -/

section
omit [Setup]
variable {c : Charge} {s t : Bool}

lemma active_sheet (hc : c ≠ 0) : ∃ s, c s ≠ 0 := by
  by_contra! h
  exact hc (funext h)

lemma Single.ne (h : Single s c) : c ≠ 0 := by
  rintro rfl
  exact h.1 rfl

lemma Mixed.ne (h : Mixed c) : c ≠ 0 := by
  rintro rfl
  exact h false rfl

lemma Single.sheet (h : Single s c) (ht : c t ≠ 0) : s = t :=
  by_contra fun n => ht (h.2 t n)

lemma Single.not_mixed (h : Single s c) : ¬Mixed c := by
  intro g
  exact g (!s) (h.2 (!s) (by cases s <;> decide))

lemma single_or_mixed (hs : c s ≠ 0) : Single s c ∨ Mixed c := by
  by_cases h : c (!s) = 0
  · left
    refine ⟨hs, fun t n => ?_⟩
    cases s <;> cases t <;> first | exact h | exact (n rfl).elim
  · right
    intro t
    cases s <;> cases t <;> assumption

lemma single_neg : Single s (-c) ↔ Single s c := by simp [Single]
lemma mixed_neg : Mixed (-c) ↔ Mixed c := by simp [Mixed]

lemma ev_active_sheet (h : Ev (k ≠ 0)) : ∃ s, Ev (k s ≠ 0) := by
  by_cases hf : Ev (k false ≠ 0)
  · exact ⟨_, hf⟩
  · refine ⟨true, ?_⟩
    filter_upwards [ev_not.mpr hf, h] with i hf hn
    obtain ⟨_ | _, hs⟩ := active_sheet hn
    · contradiction
    · exact hs

end

/-! ## Joint support -/

section
open SmoothBranching.Extensions
variable [Load] {c d : Charge}

lemma closed_joint (c : Charge) : IsClosed (joint c) := by
  simp only [joint, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure

lemma joint_add : joint c ∩ joint d ⊆ joint (c+d) := by
  intro x hx s h
  by_cases hs : c s = 0
  · exact hx.2 s (by simpa only [Pi.add_apply, hs, zero_add] using h)
  · exact hx.1 s hs

lemma joint_neg : joint (-c) = joint c := by simp [joint]

lemma joint_sub : joint c ∩ joint d ⊆ joint (c-d) := by
  simpa only [joint_neg, sub_eq_add_neg] using joint_add (c := c) (d := -d)

variable [NormedAddCommGroup E] {f g : Fld E}

lemma carried_iff :
    Carried c f ↔ ∀ s, c s ≠ 0 → InTube s f := by
  constructor
  · intro h s n x hnx
    exact h x fun hx => hnx (hx s n)
  · intro h x hnx
    by_contra ne
    exact hnx fun s n => by_contra fun out => ne (h s n x out)

lemma Carried.zero : Carried (E := E) c 0 :=
  fun _ _ => rfl

lemma Carried.add (h : Carried c f) (h' : Carried c g) :
    Carried c (f+g) :=
  fun x n => by rw [Pi.add_apply, h x n, h' x n, add_zero]

lemma Carried.post [Zero F] {u : Fld F} (h : Carried c f)
    (hu : ∀ x, f x = 0 → u x = 0) :
    Carried c u :=
  fun x n => hu x (h x n)

open _root_.Filter Topology

lemma Carried.off (h : Carried c f) {x : V 4} (hx : x ∉ joint c) :
    f =ᶠ[𝓝 x] 0 := by
  filter_upwards [(closed_joint c).isOpen_compl.mem_nhds hx] with y hy
  exact h y hy

protected lemma Carried.pd [NormedSpace ℝ E] (h : Carried c f) (i : Fin 4) :
    Carried c (pd i f) := by
  intro x hx
  exact (h.off hx).pd_eq.trans pd_zero

end

/-! ## Additive phase data -/

section
variable [UIdx]

lemma beat_neg (s : Bool) (c : Charge) : beat s (-c) = -beat s c := by
  simp [beat]

lemma beat_add (s : Bool) (c d : Charge) :
    beat s (c+d) = beat s c + beat s d := by
  simp [beat, mul_add]

lemma beat_vanish {s : Bool} {c : Charge} (h : c s = 0) : beat s c = 0 := by
  simp [beat, h]

lemma beat_norm (s : Bool) (c : Charge) :
    (w^2)⁻¹ * beat s c = winding s (c s) := by
  rw [beat, inv_mul_cancel_left₀ (pow_ne_zero _ wpos.ne')]

variable [Load]

protected lemma Single.moment {s : Bool} {c : Charge} (h : Single s c) :
    moment c = beat s c • optic s := by
  refine Fintype.sum_eq_single s ?_
  intro t n
  rw [beat_vanish (h.2 t (Ne.symm n)), zero_smul]

lemma moment_add (c d : Charge) : moment (c+d) = moment c + moment d := by
  simp [moment, beat_add, add_smul, Finset.sum_add_distrib]

lemma moment_neg (c : Charge) : moment (-c) = -moment c := by
  simp [moment, beat_neg, Finset.sum_neg_distrib]

lemma moment_sub (c d : Charge) : moment (c-d) = moment c - moment d := by
  simp [sub_eq_add_neg, moment_add, moment_neg]

/-- Lifted phase homomorphism, for use with `sing`. -/
def angleHom (χ : Chord) (x : V 4) : Charge →+ ℝ where
  toFun k := angle χ k x
  map_zero' := by simp [angle]
  map_add' := by simp [angle, add_mul, Finset.sum_add_distrib]

lemma angle_neg (χ : Chord) (c : Charge) (x : V 4) :
    angle χ (-c) x = - angle χ c x :=
  map_neg (angleHom χ x) c

lemma angle_add (χ : Chord) (c d : Charge) (x : V 4) :
    angle χ (c+d) x = angle χ c x + angle χ d x :=
  map_add (angleHom χ x) c d

lemma angle_zero (χ : Chord) (x : V 4) :
    angle χ 0 x = 0 :=
  map_zero (angleHom χ x)

lemma tone_neg (χ : Chord) (c : Charge) : tone χ (-c) = -tone χ c := by
  simp [tone, kick, moment_neg, Finset.sum_neg_distrib]
  abel

lemma tone_add (χ : Chord) (c d : Charge) :
    tone χ (c+d) = tone χ c + tone χ d := by
  simp [tone, kick, moment_add, smul_add, add_smul, Finset.sum_add_distrib]
  abel

end

/-! ## Little range and finiteness -/

section
variable [Zero E] {a : Hy (Hard E)}

lemma little_iff :
    LittleRange a ↔ ∀ k : Hy Charge, (¬ SmallCharge k) → Ev (a k = 0) := by
  constructor
  · intro h k hs; exact by_contra fun n => hs (h k (ev_not.mpr n))
  · intro h k n; exact by_contra fun hs => (ev_not.mp n) (h k hs)

lemma LittleRange.vanish (h : LittleRange a) (hk : ¬SmallCharge k) :
    Ev (a k = 0) :=
  little_iff.mp h k hk

lemma LittleRange.subset_roll (h : LittleRange a) :
    Ev (Function.support a ⊆ ↑roll) := by
  apply ev_forall.mpr
  intro k
  apply ev_imp.mpr
  intro hk
  exact filter_all _ => mem_roll.mpr ¡((show SmallCharge k from h k hk).band)

lemma LittleRange.post [Zero F] {c : Hy (Hard F)} (h : LittleRange a)
    (hc : ∀ k : Hy Charge, Ev (a k = 0) → Ev (c k = 0)) :
    LittleRange c :=
  little_iff.mpr fun k n => hc k (h.vanish n)

lemma LittleRange.zero : LittleRange (E := E) 0 :=
  little_iff.mpr fun _ _ => .of_forall rfl

end

/-! ## Fair arrays and synthesis -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable [UIdx] [Load] (χ : Chord)

lemma swirl_zero (c : Charge) : swirl (E := E) χ c 0 = 0 :=
  funext fun _ => (spinC_lin _).map_zero

lemma swirl_lin (c : Charge) : IsLinearMap ℝ (swirl (E := E) χ c) :=
  ⟨fun _ _ => funext fun _ => (spinC_lin _).map_add _ _,
   fun _ _ => funext fun _ => (spinC_lin _).map_smul _ _⟩

protected lemma Carried.swirl {c : Charge} {f : Fld (CX E)} (h : Carried c f) :
    Carried c (swirl χ c f) :=
  fun x n => by rw [swirl, h x n, (spinC_lin _).map_zero]

lemma perform_sing (a : Hard E) (x : V 4) :
    perform χ a x = sing (angleHom χ x) (fun k => a k x) := rfl

lemma perform_finset {a : Hard E} {s : Finset Charge} (ha : Function.support a ⊆ s) :
    perform χ a = ∑ c ∈ s, (Prod.fst ∘ swirl χ c (a c)) := by
  funext x
  rw [Finset.sum_apply, perform]
  refine finsum_eq_sum_of_support_subset _ fun c h => ha ?_
  intro e
  apply h
  change (swirl χ c (a c) x).1 = 0
  rw [e, swirl_zero]
  rfl

lemma perform_zero : perform (E := E) χ 0 = 0 :=
  funext fun x => sing_zero (angleHom χ x)

end

protected lemma LittleRange.perform [Pick] (χ : Hy Chord) {a : Hy (Hard E)} (ha : LittleRange a) :
    Ev (perform χ a = ∑ c ∈ roll, (Prod.fst ∘ swirl χ c (a c))) :=
  filter_all _ => perform_finset χ ¡ha.subset_roll

section
variable [Pick] {a a' : Hy (Hard E)}

lemma Fair.intro (little : LittleRange a)
    (mean : Ev (a 0 = 0))
    (reality : ∀ k : Hy Charge, Ev (∀ x, a (-k) x = conjC (a k x)))
    (fine : ∀ k : Hy Charge, Ev (Fine (a k)))
    (carried : ∀ k : Hy Charge, Ev (Carried k (a k))) :
    Fair a := by
  refine ⟨?_, little⟩
  have r : Ev (∀ k x, a (-k) x = conjC (a k x)) := ev_forall.mpr reality
  have f : Ev (∀ k, Fine (a k)) := ev_forall.mpr fine
  have c : Ev (∀ k, Carried k (a k)) := ev_forall.mpr carried
  exact filter_all _ => ⟨⟨¡mean, ¡r⟩, ¡f, ¡c⟩

lemma Fair.mean (ha : Fair a) : Ev (a 0 = 0) :=
  filter_all _ => (¡ha.legal).mean

lemma Fair.reality (ha : Fair a) (k : Hy Charge) :
    Ev (∀ x, a (-k) x = conjC (a k x)) :=
  filter_all _ => (¡ha.legal).reality k

lemma Fair.fine (ha : Fair a) (k : Hy Charge) : Ev (Fine (a k)) :=
  filter_all _ => (¡ha.legal).fine k

lemma Fair.carried (ha : Fair a) (k : Hy Charge) : Ev (Carried k (a k)) :=
  filter_all _ => (¡ha.legal).carried k

lemma Fair.congr (ha : Fair a) (e : Ev (a = a')) : Fair a' :=
  ⟨filter_all _ => ¡e ▸ ¡ha.legal, ha.little.post fun _ h => filter_all _ => ¡e ▸ ¡h⟩

lemma Fair.zero : Fair (E := E) 0 :=
  ⟨.of_forall ⟨⟨rfl, fun _ _ => conjC_lin.map_zero.symm⟩,
    fun _ => Fine.zero, fun _ => Carried.zero⟩,
    .zero⟩

lemma Fair.add (ha : Fair a) (ha' : Fair a') : Fair (a+a') := by
  constructor
  · filter_upwards [ha.legal, ha'.legal] with i h h'
    refine ⟨⟨?_, ?_⟩, fun k => (h.fine k).add (h'.fine k),
      fun k => (h.carried k).add (h'.carried k)⟩
    · rw [Pi.add_apply, h.mean, h'.mean, add_zero]
    · intro k x
      simp only [Pi.add_apply, h.reality, h'.reality, conjC_lin.map_add]
  · refine little_iff.mpr fun k n => ?_
    filter_upwards [ha.little.vanish n, ha'.little.vanish n] with i h h'
    rw [Pi.add_apply, h, h', add_zero]

lemma Fair.neg (ha : Fair a) : Fair (-a) := by
  constructor
  · filter_upwards [ha.legal] with i h
    refine ⟨⟨?_, ?_⟩, fun k => (h.fine k).neg, ?_⟩
    · rw [Pi.neg_apply, h.mean, neg_zero]
    · intro k x
      simp only [Pi.neg_apply, h.reality, conjC_lin.map_neg]
    · intro k x n
      simp only [Pi.neg_apply, h.carried k x n, neg_zero]
  · exact ha.little.post fun k z => filter_all _ => by rw [Pi.neg_apply, ¡z, neg_zero]

lemma Fair.sub (ha : Fair a) (ha' : Fair a') : Fair (a-a') := by
  simp only [sub_eq_add_neg]
  exact ha.add ha'.neg

lemma Fair.map [FiniteDimensional ℝ E] (ha : Fair a) {L : E → F}
    (h : IsLinearMap ℝ L) :
    Fair (fun k x => mapC L (a k x)) := by
  constructor
  · filter_upwards [ha.legal] with i g
    refine ⟨⟨?_, ?_⟩, fun k => (g.fine k).map (mapC_lin h), ?_⟩
    · funext x
      exact (congrArg (fun f : Fld (CX E) => mapC L (f x)) g.mean).trans (mapC_lin h).map_zero
    · exact fun k x => (congrArg _ (g.reality k x)).trans (conjC_map h _).symm
    · exact fun k => (g.carried k).post fun x hx =>
        (congrArg _ hx).trans (mapC_lin h).map_zero
  · refine ha.little.post fun k z => ?_
    filter_upwards [z] with i hz
    funext x
    exact (congrArg (fun f : Fld (CX E) => mapC L (f x)) hz).trans (mapC_lin h).map_zero

end

/-! ## Basic modulation estimates -/

lemma size_unitC (θ : Hy ℝ) : Size 0 (unitC θ) :=
  Size.of_le (.of_forall (by intro; rw [Real.rpow_zero]; exact norm_unitC_le _))

lemma Size.spin [FiniteDimensional ℝ E] {v : ℝ} {x : Hy (CX E)}
    (h : Size v x) (θ : Hy ℝ) : Size v (spinC θ x) := by
  unfold spinC
  toll [size_unitC θ, h]

omit [Setup] in
lemma ClearChord.zero : ClearChord 0 :=
  ⟨fun _ => contDiff_const, fun _ _ _ => rfl⟩

lemma kick_zero [UIdx] [Load] (c : Charge) : kick 0 c = 0 := by
  have h (s : Bool) : viaCollar (E := ℝ) s 0 = 0 := by
    funext x; simp [viaCollar, viaRay]
  have g : parts (0 : Fld ℝ) = 0 := funext fun _ => funext fun _ => pd_zero
  simp [kick, h, g]

lemma Tune.zero [Pick] : Tune 0 :=
  ⟨.of_forall ClearChord.zero, fun k _ =>
    Spot.zero.congr (.of_forall (kick_zero k).symm)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
