module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Cook

/-!
# Encoding profiles

First we characterize the Fourier support constraints at a point:
grade, standardness, and permission. Permission is the subtle one,
since it involves masks depending on clock angles.

We also show that stripping just multiplies each Fourier coefficient
by a known factor — despite the clock-dependent shear by paint.

We can then pass to functionality over a whole mesh:

a family of profiles in a given signal can be encoded by its
**stripped** Fourier coefficients. On the amplitude side we have

* a fringe bound (uniform in frequency),
* support criteria for where a mode can be nonzero,
* a partial-series condition expressing mask localization.

The amplitude family can have extra (dummy) parameters: it encodes
profiles via its diagonal. In fact, we'll use a solver for amplitudes
that needs such a parameter in order to recover the mask localization.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc
open scoped FastAdd

variable [Zoom]

-- Internal results stated in uniform context throughout.

set_option linter.unusedSectionVars false
section
open Classical

/-! ## Frequency bookkeeping -/

theorem pair_ang (k θ : Ang) : pairZ k θ = ∑ i, k i * θ i := by
  simp only [pairZ_pi, pairZ_k]

theorem pair_keep (S) (k θ) :
    pairZ k (Profile.keep S θ) = pairZ (Profile.keep S k) θ := by
  rw [pair_ang, pair_ang]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [keep_apply, keep_apply]
  split <;> simp

theorem pair_parts (k θ : Ang) :
    pairZ k θ =
      (∑ d, (clk d k * clk d θ + key d k ⬝ᵥ key d θ + tagAng d k ⬝ᵥ tagAng d θ)) +
      ∑ l, visitor l k * visitor l θ := by
  rw [pair_ang, ← Pin.equiv.sum_comp (fun i => k i * θ i)]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib, add_assoc]
  rfl

theorem pair_hand (k d a b) :
    pairZ k (hand d a b) = key d k ⬝ᵥ a + tagAng d k ⬝ᵥ b := by
  rw [pair_parts]
  simp only [clk_hand, key_hand, tagAng_hand, visitor_hand, mul_zero, zero_add,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single d]
  · rw [ite_eq_left rfl, ite_eq_left rfl]
  · intro _ _ hd
    rw [ite_eq_right hd, ite_eq_right hd, dotProduct_zero, dotProduct_zero, add_zero]
  · simp

variable [GenericTheory] [IntegrationTheory] [FourierTheory]

local notation "coeff" => fourierCoeffZ

variable {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  [Module KC B] [IsScalarTower K KC B]
  {f g : Ang → B} {k : Ang}

/-! ## Projection and grade -/

theorem Torus.coeff_inj (h : Torus f) (j : Torus g)
    (e : ∀ k, CartInt k → coeff f k = coeff g k) : f = g :=
  fourierCoeffZ_inj h.lift h.periodic j.lift j.periodic e

theorem Torus.coeff_proj (h : Torus f) (S) (hk : CartInt k) :
    coeff (proj S f) k = if Profile.keep S k = 0 then coeff f k else 0 := by
  rw [show proj S f = fun θ => ∫ᶻ δ, f (θ + Profile.keep S δ) ∂unitZ from rfl]
  rw [coeff_integral (h.lift.comp
    ((LiftsOn.id.fst).add (LiftsOn.id.snd.linear (Profile.keep S))) (fun _ _ => trivial))]
  have e δ : waveZ k (Profile.keep S δ) = waveZ (Profile.keep S k) δ :=
    congrArg _ (pair_keep S k δ)
  simp_rw [fourierCoeffZ_translate h.lift h.periodic _ hk, e]
  rw [integralZ_csmul_const, unitZ_waveZ (cartInt_keep hk S)]
  split <;> simp

theorem Torus.coeff_slice (h : Torus f) (s) (hk : CartInt k) :
    coeff (slice s f) k = if grade k = s then coeff f k else 0 := by
  refine Signal.of_sums (g := fun s => fourierCoeffZLinear (slice s f) k)
    (h := fun s => if grade k = s then coeff f k else 0) (fun t => ?_) s
  rw [← Finset.sum_apply, ← map_sum, sum_slice_le, fourierCoeffZLinear_apply,
    h.coeff_proj _ hk]
  simp only [keep_tail_eq_zero, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

theorem Torus.slice_eq_iff (h : Torus f) (s) :
    slice s f = f ↔ ∀ k, CartInt k → coeff f k ≠ 0 → grade k = s := by
  constructor
  · intro e k hk hn
    by_contra g
    exact hn (by rw [← e, h.coeff_slice s hk, ite_eq_right g])
  intro g
  refine (h.sliced s).coeff_inj h fun k hk => ?_
  rw [h.coeff_slice s hk]
  split
  · rfl
  exact (not_not.mp (mt (g k hk) ‹_›)).symm

theorem Torus.ignores_coeff (h : Torus f) (S) :
    Ignores S f ↔ ∀ k, CartInt k → coeff f k ≠ 0 → Held Sᶜ k := by
  have e (k) : Profile.keep S k = 0 ↔ Held Sᶜ k := by
    simp only [funext_iff, keep_apply, Pi.zero_apply, ite_eq_right_iff, Held,
      Set.mem_compl_iff, not_not]
  rw [← h.proj_eq_iff]
  simp_rw [← e]
  constructor
  · intro g k hk hn
    by_contra he
    exact hn (by rw [← g, h.coeff_proj S hk, ite_eq_right he])
  intro g
  refine (h.projected S).coeff_inj h fun k hk => ?_
  rw [h.coeff_proj S hk]
  split
  · rfl
  exact (not_not.mp (mt (g k hk) ‹_›)).symm

theorem Torus.coeff_translate (h : Torus f) (y) (hk : CartInt k) :
    coeff (fun θ => f (θ + y)) k = waveZ k y • coeff f k :=
  fourierCoeffZ_translate h.lift h.periodic y hk

/-- Invariance under a full line is encoded by a dot product. -/
theorem Torus.invariant (h : Torus f) (v) :
    (∀ (t : K) θ, f (θ + t • v) = f θ) ↔
      ∀ k, CartInt k → coeff f k ≠ 0 → pairZ k v = 0 := by

  constructor
  · intro hv k hk hn
    by_contra g
    obtain ⟨t, ht⟩ := exists_waveZ_neg_one g
    have w : waveZ k (t • v) = -1 := by
      rwa [waveZ, pairZ_k, mul_comm, ← pairZ_smul_right] at ht
    have e := h.coeff_translate (t • v) hk
    rw [funext (hv t), w] at e
    have z : (1-(-1) : KC) • coeff f k = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
    exact hn ((smul_eq_zero.mp z).resolve_left (by norm_num))
  intro hv t
  apply congrFun
  refine (h.translate (t • v)).coeff_inj h fun k hk => ?_
  rw [h.coeff_translate _ hk]
  by_cases hn : coeff f k = 0
  · rw [hn, smul_zero]
  rw [waveZ, pairZ_smul_right, hv k hk hn, mul_zero, KC.wave_zero, one_smul]

/-! ## Probe lines -/

variable {A A₀ : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
  {D D₀ : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
  [Reps D D₀] [AddCommGroup D₀] [Module ℝ D₀] [RepsCart D D₀]

theorem coeff_coeff {f : A → D → B} (h : Lifts (Function.uncurry f)) (k m) :
    coeff (fun x => coeff (f x) m) k =
      coeff (fun y => coeff (fun x => f x y) k) m := by
  have eq (x) := fourierCoeffZ_apply (f x) m
  simp_rw [eq]
  have l := ((LiftsOn.const (-m)).pairZ LiftsOn.id.snd).wave.csmul h
  rw [coeff_integral (l.mono (Set.subset_univ _))]
  simp_rw [fourierCoeffZ_smul]
  exact (fourierCoeffZ_apply _ _).symm

theorem Probe.cartInt {v} (hv : Probe v) : CartInt v :=
  cartInt_pi.mpr fun i => cartInt_k.mpr (hv.std i).int

private theorem coeff_line (h : Torus f) {v : Ang} (cv : CartInt v) (hk : CartInt k)
    {m : K} (hm : CartInt m) :
    coeff (fun θ => coeff (fun t => f (θ + t • v)) m) k =
      if m = pairZ k v then coeff f k else 0 := by
  rw [coeff_coeff (h.lift.comp (.add (.fst .id) (.smul (.snd .id) (.const v)))
    (fun _ _ => trivial))]
  have w (t : K) : waveZ k (t • v) = waveZ (pairZ k v) t := by
    rw [waveZ, pairZ_smul_right, waveZ, pairZ_k, mul_comm]
  simp_rw [h.coeff_translate _ hk, w]
  rw [fourierCoeffZ_waveZ_smul _ (cartInt_k.mpr (hk.pairZ cv)) hm]
  split_ifs <;> rfl

private theorem probe_single (i : Pin) (hi : i.fine) :
    Probe (Pi.single i 1) where
  std j := by rw [Pi.single_apply]; split; exact .one; exact .zero
  held j hj := by
    rw [Pi.single_apply, ite_eq_right (show j ≠ i from fun e => hj (e.symm ▸ hi))]

private theorem std_pair {v} (hv : Probe v) (hk : ∀ i, i.fine → StdZ (k i)) :
    StdZ (pairZ k v) := by
  rw [pair_ang]
  refine Finset.sum_induction _ _ (fun _ _ => StdZ.add) StdZ.zero ?_
  intro i _
  by_cases hi : i.fine
  · exact (hk i hi).mul (hv.std i)
  rw [hv.held i hi, mul_zero]
  exact .zero

theorem Torus.thin_iff (h : Torus f) :
    Thin f ↔ ∀ k, CartInt k → coeff f k ≠ 0 → ∀ i, i.fine → StdZ (k i) := by
  rw [thin_complex]
  constructor
  · intro g k hk hn i hi
    by_contra hs
    have hp := probe_single i hi
    have hj := cartInt_pi.mp hk i
    have e := coeff_line h hp.cartInt hk hj
    have w : pairZ k (Pi.single i 1) = k i := by simp [pair_ang, Pi.single_apply]
    rw [w, ite_eq_left rfl, funext (fun θ => g θ _ hp _ hj hs), fourierCoeffZ_zero] at e
    exact hn e.symm

  intro g θ v hv m hm ns
  have w : Torus (fun θ => coeff (fun t => f (θ + t • v)) m) := by
    refine ⟨liftsOn_fourierCoeffZ (h.lift.comp (.add (.fst .id) (.smul (.snd .id) (.const v)))
      (fun _ _ => trivial)) (.const m), fun θ z hz => ?_⟩
    simp only [add_right_comm θ z, h.periodic _ z hz]
  refine congrFun (w.coeff_inj (.const 0) (fun k hk => ?_)) θ
  rw [coeff_line h hv.cartInt hk hm, fourierCoeffZ_zero]
  split
  · subst m
    by_contra hn
    exact ns (std_pair hv (g k hk hn))
  · rfl

/-! ## Partial coefficients at a clock

`stop` freezes the clock; `part` then Fourier transforms.
-/

variable {d : Plane}

theorem setClk_apply (d t θ i) :
    setClk d t θ i = if i = .clk d then t else θ i := by
  cases i with
  | clk p =>
    change (if p = d then t else _) = _
    have e : Pin.clk p = Pin.clk d ↔ p = d :=
      ⟨fun h => Option.some.inj (congrArg Pin.plane h), congrArg _⟩
    simp [e, clk_apply]
  | _ => rw [ite_eq_right (by nofun)]; rfl

@[simp]
theorem setClk_repeat (d t r θ) :
    setClk d t (setClk d r θ) = setClk d t θ := by
  funext i; simp only [setClk_apply]; split <;> rfl

@[simp]
theorem setClk_self (d θ) :
    setClk d (clk d θ) θ = θ := by
  funext i; rw [setClk_apply]
  split
  · subst i; rfl
  · rfl

theorem setClk_add (d t r θ ρ) :
    setClk d (t+r) (θ+ρ) = setClk d t θ + setClk d r ρ := by
  funext i; simp only [setClk_apply, Pi.add_apply]; split <;> rfl

theorem cartInt_setClk (d) {t : K} (ht : CartInt t) (hk : CartInt k) :
    CartInt (setClk d t k) := by
  refine cartInt_pi.mpr fun i => ?_
  rw [setClk_apply]
  split
  · exact ht
  · exact cartInt_pi.mp hk i

theorem lift_setClk {J J₀ : Type} [Reps J J₀] {s : Set J} {r θ} (d)
    (h : LiftsOn r s) (g : LiftsOn θ s) :
    LiftsOn (fun j => setClk d (r j) (θ j)) s := by
  refine .pi fun i => ?_
  simp only [setClk_apply]
  split
  · exact h
  · exact g.apply i

private def beat (d : Plane) : Ang := setClk d 1 0

private theorem setClk_line (d t θ) :
    setClk d t θ = θ + (t + -clk d θ) • beat d := by
  funext i
  by_cases e : i = .clk d <;>
    simp [beat, setClk_apply, e, clk_apply]

private theorem beat_pair (d k) : pairZ k (beat d) = clk d k := by
  simp [pair_ang, beat, setClk_apply, clk_apply]

private theorem beat_int (d) {t : K} (ht : CartInt t) : CartInt (t • beat d) := by
  have e : t • beat d = setClk d t 0 := by rw [setClk_line]; simp
  rw [e]
  exact cartInt_setClk d ht .zero

def stop (d) (f : Ang → B) (r : K) (θ) := f (setClk d r θ)

/-- Partial coefficient. -/
def part (d) (f : Ang → B) (k : Ang) (r) := coeff (stop d f r) k

theorem Torus.stopped (h : Torus f) (d r) : Torus (stop d f r) where
  lift := h.lift.comp (lift_setClk d (.const r) .id) (fun _ _ => trivial)
  periodic θ z hz := by
    simp only [stop, show setClk d r (θ + z) = _ from
      (add_zero r) ▸ setClk_add d r 0 θ z]
    exact h.periodic _ _ (cartInt_setClk d .zero hz)

private theorem Torus.stop_lift (h : Torus f) (d) :
    Lifts (Function.uncurry (stop d f)) :=
  h.lift.comp (lift_setClk d (.fst .id) (.snd .id)) (fun _ _ => trivial)

theorem Torus.lift_part (h : Torus f) (d k) : Lifts (part d f k) :=
  liftsOn_fourierCoeffZ ((h.stop_lift d).mono (Set.subset_univ _)) (.const k)

theorem Torus.periodic_part (h : Torus f) (d k) : PeriodicZ (part d f k) := by
  intro r z hz
  unfold part
  have e : stop d f (r + z) = stop d f r := by
    funext θ
    have j := setClk_add d r z θ 0
    rw [add_zero] at j
    rw [stop, j]
    exact h.periodic _ _ (cartInt_setClk d hz .zero)
  rw [e]

theorem Torus.coeff_part (h : Torus f) (hk : CartInt k) (hk0 : clk d k = 0)
    {m : K} (hm : CartInt m) :
    coeff (part d f k) m = coeff f (setClk d m k) := by
  have step (θ : Ang) :
      coeff (fun t => stop d f t θ) m =
        waveZ (-(m • beat d)) θ • coeff (fun t : K => f (θ + t • beat d)) m := by
    have l : Lifts (fun t : K => f (θ + t • beat d)) :=
      h.lift.comp (.add (.const θ) (.smul .id (.const (beat d)))) (fun _ _ => trivial)
    have p : PeriodicZ (fun t : K => f (θ + t • beat d)) := by
      intro t z hz
      simp only [add_smul, ← add_assoc]
      exact h.periodic _ _ (beat_int d hz)
    have e : waveZ (-(m • beat d)) θ = waveZ m (-clk d θ) := by
      rw [waveZ, pairZ_neg_left, pairZ_comm, pairZ_smul_right, beat_pair,
        waveZ, pairZ_k, mul_neg]
    rw [e]
    simp only [stop, setClk_line]
    exact fourierCoeffZ_translate l p _ hm
  have cb : CartInt (beat d) := cartInt_setClk d (cartInt_k.mpr StdZ.one.int) .zero
  have e : k - -(m • beat d) = setClk d m k := by
    rw [setClk_line, hk0, neg_zero, add_zero, sub_neg_eq_add]
  unfold part
  rw [coeff_coeff (h.stop_lift d)]
  simp_rw [step]
  rw [fourierCoeffZ_modulate, e, coeff_line h cb (cartInt_setClk d hm hk) hm,
    beat_pair, clk_setClk, ite_eq_left rfl, ite_eq_left rfl]

theorem Torus.clk_zero (h : Torus f) (hk : CartInt k) {r}
    (hn : part d f k r ≠ 0) : clk d k = 0 := by
  rw [← beat_pair]
  refine ((h.stopped d r).invariant (beat d)).mp ?_ k hk hn
  intro t θ
  unfold stop
  apply congrArg
  funext i
  simp only [beat, setClk_apply, Pi.add_apply, Pi.smul_apply]
  split <;> simp

theorem Torus.part_to_full (h : Torus f) (hk : CartInt k) {r}
    (hn : part d f k r ≠ 0) : ∃ m, CartInt m ∧ coeff f (setClk d m k) ≠ 0 := by
  by_contra! g
  have e : part d f k = fun _ => 0 :=
    fourierCoeffZ_inj (h.lift_part d k) (h.periodic_part d k)
      (.const _) (fun _ _ _ => rfl)
      (fun m hm => by rw [h.coeff_part hk (h.clk_zero hk hn) hm, g m hm, fourierCoeffZ_zero])
  exact hn (congrFun e r)

theorem Torus.coeff_as_part (h : Torus f) (hk : CartInt k) (d) :
    coeff f k = coeff (part d f (setClk d 0 k)) (clk d k) := by
  rw [h.coeff_part (cartInt_setClk d .zero hk) (by simp)
    (show CartInt (clk d k) from cartInt_pi.mp hk (.clk d)),
    setClk_repeat, setClk_self]

theorem Torus.full_to_part (h : Torus f) (hk : CartInt k)
    (hn : coeff f k ≠ 0) (d) : ∃ r, part d f (setClk d 0 k) r ≠ 0 := by
  by_contra! g
  exact hn (by rw [h.coeff_as_part hk d, funext g, fourierCoeffZ_zero])

theorem Torus.synth_part (h : Torus f) (s : GridSupportZ (coeff f))
    (hk : CartInt k) (hk0 : clk d k = 0) :
    synthZ (fun m => coeff f (setClk d m k)) = part d f k := by
  have e {m} := h.coeff_part (m := m) hk hk0
  have b : GridSupportZ (coeff (part d f k)) := by
    obtain ⟨p,hp⟩ := s
    refine ⟨p, fun m hm hn => ?_⟩
    rw [e hm] at hn
    have c : Price p (clk d (setClk d m k)) :=
      hp _ (cartInt_setClk d hm hk) hn (.clk d)
    simpa using c
  refine Eq.trans ?_ (synthZ_fourierCoeffZ (h.lift_part ..) (h.periodic_part d k) b)
  funext t
  rw [synthZ_apply, synthZ_apply]
  exact integralZ_congr' fun _ hm => by rw [e hm]

/-! ## Permissions at stripped angles -/

variable {X : Type} {a : Prism X} {x : X}

/-- The matching test at stripped angles. -/
def Permit (a : Prism X) (x : X) (f : Ang → B) : Prop :=
  ∀ θ ρ, a.Match x 0 θ ρ → f θ = f ρ

/-- A frequency uses only lit/hosting pins. -/
structure Allowed (a : Prism X) (x : X) (k : Ang) : Prop where
  lit : ∀ p, Active p k → x ∈ a.lit p
  hosting : ∀ l, visitor l k ≠ 0 → x ∈ a.hosting l

theorem allowed_iff : Allowed a x k ↔ Held (a.shining x) k := by
  constructor
  · intro h i hi
    by_contra hn
    cases i with
    | clk d => exact hi (h.lit _ (.inl hn))
    | key d j =>
      exact hi (h.lit _ (.inr (.inl fun e => hn (congrFun e j))))
    | tag d j =>
      exact hi (h.lit _ (.inr (.inr fun e => hn (congrFun e j))))
    | visitor l => exact hi (h.hosting _ hn)
  intro h
  refine ⟨fun d hd => ?_, fun l hl => ?_⟩
  · by_contra hn
    rcases hd with t|t|t
    · exact t (h (.clk d) hn)
    · exact t (funext fun j => h (.key d j) hn)
    · exact t (funext fun j => h (.tag d j) hn)
  · by_contra he
    exact hl (h (.visitor l) he)

theorem Permit.ignores (p : Permit a x f) : Ignores (a.shining x)ᶜ f := by
  intro θ δ hδ
  apply p
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rw [map_add, add_eq_left]
    exact hδ _ (not_not.mpr hd)
  · intro l hl
    rw [map_add, add_eq_left]
    exact hδ _ (not_not.mpr hl)
  intro d hd _ _
  have e : key d δ = 0 := funext fun j => hδ _ (not_not.mpr hd)
  have e' : tagAng d δ = 0 := funext fun j => hδ _ (not_not.mpr hd)
  exact Or.inl (by rw [add_sub_cancel_left, e, e', smul_zero, add_zero])

private def Balanced (a : Prism X) (d : Plane) (r : K) (v w : Palm) : Prop :=
  ∀ m, r ∈ a.mask d m → a.Shut d m (v + m • w)

variable {r : K} {v w : Palm}

private theorem shut_smul {m : K} (e : a.Shut d m v) (t : K) :
    a.Shut d m (t • v) := by
  rcases e with rfl|⟨b,u,h,rfl⟩
  · exact Or.inl (smul_zero _)
  · exact Or.inr ⟨_,u,h,(mul_smul _ _ _).symm⟩

theorem setClk_add_null {δ} (h : clk d δ = 0) (r θ) :
    setClk d r (θ + δ) = setClk d r θ + δ := by
  have e := setClk_add d r (clk d δ) θ δ
  rwa [setClk_self, h, add_zero] at e

private theorem Permit.balanced (p : Permit a x f)
    (h : Balanced a d r v w) (t : K) (θ) :
    stop d f r (θ + t • hand d v w) = stop d f r θ := by
  unfold stop
  rw [setClk_add_null (by simp)]
  apply p
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  intro d' _ m hm
  rw [add_sub_cancel_left]
  by_cases hd : d' = d
  · subst d'
    have e : r ∈ a.mask d m := by simpa using hm
    rw [map_smul, map_smul, key_hand, tagAng_hand, ite_eq_left rfl, ite_eq_left rfl,
      smul_comm m t, ← smul_add]
    exact shut_smul (h m e) t
  · exact Or.inl (by simp [hd])

private theorem permit_of_balanced
    (g : Ignores (a.shining x)ᶜ f)
    (h : ∀ d r v w, Balanced a d r v w → ∀ θ,
      stop d f r (θ + hand d v w) = stop d f r θ) :
    Permit a x f := by
  intro θ ρ m
  let u d := hand d (key d (θ - ρ)) (tagAng d (θ - ρ))
  have step d (hd : x ∈ a.lit d) z (hz : clk d z = clk d ρ) :
      f (z + u d) = f z := by
    have e := h d (clk d z) (key d (θ - ρ)) (tagAng d (θ - ρ)) (by
      intro b hb
      apply m.lock d hd
      rwa [Pi.zero_apply, add_zero, m.clk_eq d hd, ← hz]) z
    unfold stop at e
    rwa [setClk_add_null (by simp), setClk_self] at e
  have close (s : Finset Plane) (hs : ∀ d ∈ s, x ∈ a.lit d) :
      f (ρ + ∑ d ∈ s, u d) = f ρ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert d s hd ih =>
      rw [Finset.forall_mem_insert] at hs
      rw [Finset.sum_insert hd, add_comm (u d), ← add_assoc,
        step d hs.1 _ (by simp [u]), ih hs.2]

  let s := Finset.univ.filter fun d => x ∈ a.lit d
  rw [← close s (fun _ hs => (Finset.mem_filter.mp hs).2)]
  apply g.eq
  simp only [Set.mem_compl_iff, not_not]
  intro i hi
  cases i with
  | clk d =>
    change clk d θ = clk d (ρ + ∑ d ∈ s, u d)
    simp [m.clk_eq d hi,u]
  | visitor l =>
    change visitor l θ = visitor l (ρ + ∑ d ∈ s, u d)
    simp [m.visitor_eq l hi,u]
  | key d j =>
    suffices e : key d θ = key d (ρ + ∑ d ∈ s, u d) from congrFun e j
    have hs : d ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    simp [u,hs]
  | tag d j =>
    suffices e : tagAng d θ = tagAng d (ρ + ∑ d ∈ s, u d) from congrFun e j
    have hs : d ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    simp [u,hs]

private theorem palm_zero (h : v ⬝ᵥ v = 0) : v = 0 := by
  apply pairZ_self_eq_zero.mp
  simp only [pairZ_pi, pairZ_k]
  exact h

theorem mark_eq {m : K} (n : key d k ≠ 0) (e : tagAng d k = m • key d k) : mark d k = m := by
  rw [mark, e, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ (mt palm_zero n)]

private theorem knows_of_annihilate (hk : Live d k)
    (disj : ∀ m n, r ∈ a.mask d m → r ∈ a.mask d n → m = n)
    (h : ∀ v w, Balanced a d r v w →
      key d k ⬝ᵥ v + tagAng d k ⬝ᵥ w = 0) :
    Knows a d k ∧ r ∈ a.mask d (mark d k) := by
  obtain ⟨m,hm⟩ : ∃ m, r ∈ a.mask d m := by
    by_contra! he
    have b v w : Balanced a d r v w := fun m e => (he m e).elim
    rcases hk with t|t
    · exact t (palm_zero (by simpa only [dotProduct_zero,add_zero] using h (key d k) 0 (b _ _)))
    · exact t (palm_zero (by simpa only [dotProduct_zero,zero_add] using h 0 (tagAng d k) (b _ _)))
  have b v w (hs : a.Shut d m (v + m • w)) : Balanced a d r v w := by
    intro n hn
    rw [disj n m hn hm]
    exact hs
  have f w : (tagAng d k - m • key d k) ⬝ᵥ w = 0 := by
    have e := h (-(m • w)) w (b _ _ (Or.inl (neg_add_cancel _)))
    rw [dotProduct_neg, dotProduct_smul, add_comm] at e
    rw [sub_dotProduct, smul_dotProduct, sub_eq_add_neg]
    exact e
  have et : tagAng d k = m • key d k := sub_eq_zero.mp (palm_zero (f _))

  have n : key d k ≠ 0 := by
    intro he
    rcases hk with t|t
    · exact t he
    · exact t (by rw [et,he,smul_zero])
  have e := mark_eq n et
  subst m
  refine ⟨⟨n,et,⟨_,hm⟩,fun v hv => ?_⟩,hm⟩
  simpa only [dotProduct_zero,add_zero] using
    h v 0 (b _ _ (Or.inr ⟨1,v,hv,by rw [smul_zero,add_zero,one_smul]⟩))

private theorem Knows.annihilate (h : Knows a d k)
    (hm : r ∈ a.mask d (mark d k)) (b : Balanced a d r v w) :
    key d k ⬝ᵥ v + tagAng d k ⬝ᵥ w = 0 := by
  rw [h.tag_eq, smul_dotProduct, ← dotProduct_smul, ← dotProduct_add]
  rcases b _ hm with e|⟨t,u,hu,e⟩
  · rw [e, dotProduct_zero]
  · rw [e, dotProduct_smul, h.ortho _ hu, smul_zero]

variable {M : Mesh X}

theorem Permit.part (p : Permit a x f) (h : Torus f) (u : a.Tuned M)
    (hk : CartInt k) (hn : part d f k r ≠ 0) (hl : Live d k) :
    Knows a d k ∧ r ∈ a.mask d (mark d k) := by
  refine knows_of_annihilate hl (u.disjoint d r) fun v w b => ?_
  rw [← pair_hand]
  exact ((h.stopped d r).invariant _).mp (p.balanced b) k hk hn

theorem Permit.allowed (p : Permit a x f) (h : Torus f)
    (hk : CartInt k) (hn : coeff f k ≠ 0) : Allowed a x k :=
  allowed_iff.mpr (by simpa only [compl_compl] using
    (h.ignores_coeff _).mp p.ignores k hk hn)

theorem setClk_live (e d t k) :
    Live e (setClk d t k) ↔ Live e k := .rfl

theorem setClk_mark (e d t k) :
    mark e (setClk d t k) = mark e k := rfl

theorem setClk_knows (a : Prism X) (e d t k) :
    Knows a e (setClk d t k) ↔ Knows a e k := by
  constructor <;> rintro ⟨h,i,j,p⟩ <;> exact ⟨h,i,j,p⟩

theorem Permit.knows (p : Permit a x f) (h : Torus f) (u : a.Tuned M)
    (hk : CartInt k) (hn : coeff f k ≠ 0) (hl : Live d k) : Knows a d k := by
  obtain ⟨r,hr⟩ := h.full_to_part hk hn d
  exact (setClk_knows ..).mp (p.part h u (cartInt_setClk d .zero hk) hr hl).1

theorem Torus.permit (h : Torus f)
    (full : ∀ k, CartInt k → coeff f k ≠ 0 →
      Allowed a x k ∧ ∀ d, Live d k → Knows a d k)
    (mask : ∀ d k, CartInt k → clk d k = 0 → Live d k →
      ∀ r, part d f k r ≠ 0 → r ∈ a.mask d (mark d k)) :
    Permit a x f := by
  apply permit_of_balanced
  · rw [h.ignores_coeff, compl_compl]
    exact fun k hk hn => allowed_iff.mp (full k hk hn).1
  intro d r v w b θ
  rw [← one_smul K (hand d v w)]
  refine ((h.stopped d r).invariant _).mpr (fun k hk hn => ?_) _ _
  rw [pair_hand]
  by_cases hl : Live d k
  · obtain ⟨m,hm,e⟩ := h.part_to_full hk hn
    have kn := (full _ (cartInt_setClk d hm hk) e).2 d hl
    exact ((setClk_knows ..).mp kn).annihilate (mask d k hk (h.clk_zero hk hn) hl r hn) b
  · simp only [Live, not_or, not_not, Ne] at hl
    simp [hl.1,hl.2]

/-! ## Dressing is diagonal -/

namespace Dress

private def shear (a : Prism X) (x : X) (d : Plane) (θ : Ang) :=
  θ + hand d (a.paint d (clk d θ) x) 0

private theorem shear_permit (p : Permit a x f) (d) :
    Permit a x (fun θ => f (shear a x d θ)) := by
  intro θ ρ m
  apply p
  unfold shear
  refine ⟨?_, ?_, ?_⟩
  · intro j hj; simp [m.clk_eq j hj]
  · intro l hl; simp [m.visitor_eq l hl]
  intro j hj r hr
  have e := m.lock j hj r (by simpa using hr)
  by_cases hjd : j = d
  · subst j
    rw [m.clk_eq d hj, add_sub_add_right_eq_sub]
    exact e
  · simpa [hjd] using e

private theorem sheared (h : Torus f) (u : a.Tuned M) (hx : x ∈ M.s) (d)
    (l : Lifts (fun t => a.paint d t x)) :
    Torus (fun θ => f (shear a x d θ)) where
  lift := by
    have e := l.comp (U := Set.univ) (LiftsOn.id.linear (clk d)) (fun _ _ => trivial)
    refine h.lift.comp (LiftsOn.id.add (.pi ?_)) (fun _ _ => trivial)
    intro i
    cases i with
    | key j m =>
      change Lifts (fun θ => (if j = d then a.paint d (clk d θ) x else 0) m)
      split
      · exact e.apply m
      · exact .const _
    | tag j m =>
      change Lifts (fun _ => (if j = d then (0 : Palm) else 0) m)
      exact .const _
    | _ => exact .const _

  periodic θ z hz := by
    have e : IntK (clk d z) := cartInt_k.mp (cartInt_pi.mp hz _)
    simp only [shear, map_add, u.repeat_paint d _ e _ _ hx, add_right_comm θ z]
    exact h.periodic _ _ hz

private def handNote (a : Prism X) (x : X) (d : Plane) (k : Ang) :=
  key d k ⬝ᵥ a.ink d (mark d k) x

private theorem shear_part (p : Permit a x f) (h : Torus f)
    (u : a.Tuned M) (hx : x ∈ M.s) (d) (hk : CartInt k) (r) :
    part d (fun θ => f (shear a x d θ)) k r =
      KC.wave (handNote a x d k) • part d f k r := by
  have e : stop d (fun θ => f (shear a x d θ)) r =
      fun θ => stop d f r (θ + hand d (a.paint d r x) 0) := by
    funext θ
    simp only [stop, shear, clk_setClk, ↓reduceIte]
    rw [setClk_add_null (by simp)]
  unfold part
  rw [e, (h.stopped d r).coeff_translate _ hk, waveZ, pair_hand, dotProduct_zero, add_zero]
  unfold handNote
  by_cases hn : coeff (stop d f r) k = 0
  · rw [hn, smul_zero, smul_zero]
  by_cases hl : key d k = 0
  · rw [hl, zero_dotProduct, zero_dotProduct]
  rw [u.ink _ _ _ (p.part h u hk hn (.inl hl)).2 _ hx]

private theorem shear_coeff (p : Permit a x f) (h : Torus f)
    (u : a.Tuned M) (hx : x ∈ M.s) (d)
    (l : Lifts (fun t => a.paint d t x))
    (hk : CartInt k) :
    coeff (fun θ => f (shear a x d θ)) k =
      KC.wave (handNote a x d k) • coeff f k := by
  rw [(sheared h u hx d l).coeff_as_part hk d, h.coeff_as_part hk d,
      funext (shear_part p h u hx d (cartInt_setClk d .zero hk)), fourierCoeffZ_smul]
  rfl

private def groupMove (a : Prism X) (x : X) (s : Finset Plane) (θ : Ang) :=
  θ + ∑ d ∈ s, hand d (a.paint d (clk d θ) x) 0

private theorem insert_move {s : Finset Plane} (hd : d ∉ s) (θ) :
    groupMove a x (insert d s) θ = groupMove a x s (shear a x d θ) := by
  simp only [groupMove, shear, Finset.sum_insert hd, map_add, clk_hand,
    add_zero, add_assoc]

private theorem group_coeff (p : Permit a x f) (h : Torus f)
    (u : a.Tuned M) (hx : x ∈ M.s) (l : ∀ d, Lifts (fun t => a.paint d t x))
    (s) (hk : CartInt k) :
    Permit a x (fun θ => f (groupMove a x s θ)) ∧
    Torus (fun θ => f (groupMove a x s θ)) ∧
    coeff (fun θ => f (groupMove a x s θ)) k =
      KC.wave (∑ d ∈ s, handNote a x d k) • coeff f k := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [groupMove, Finset.sum_empty, add_zero, KC.wave_zero, one_smul]
    exact ⟨p,h,trivial⟩
  | insert d s hd ih =>
    obtain ⟨p',h',e⟩ := ih
    simp_rw [insert_move hd]
    refine ⟨shear_permit p' d, sheared h' u hx d (l d),
      (shear_coeff p' h' u hx d (l d) hk).trans ?_⟩
    rw [e, Finset.sum_insert hd, KC.wave_add, mul_smul]

private def offset (a : Prism X) (x : X) :=
  build (fun d => a.C d x) 0 0 (fun l => a.Ψ l x)

private theorem attach (θ) :
    a.attach x θ = groupMove a x Finset.univ (θ + offset a x) := by
  apply ang_ext <;> simp [Prism.attach, groupMove, offset]

private theorem phase_eq (k) :
    chime a (trueToken k) x = pairZ k (offset a x) + ∑ d, handNote a x d k := by
  rw [chime, pair_parts]
  simp only [offset, clk_build, key_build, tagAng_build, Pi.zero_apply, visitor_build,
    dotProduct_zero, add_zero]
  rw [Finset.sum_add_distrib, add_right_comm]
  rfl

/-- Dressing is diagonal. -/
theorem coeff_attach (p : Permit a x f) (h : Torus f)
    (u : a.Tuned M) (hx : x ∈ M.s) (l : ∀ d, Lifts (fun t => a.paint d t x))
    (hk : CartInt k) :
    coeff (fun θ => f (a.attach x θ)) k =
      KC.wave (chime a (trueToken k) x) • coeff f k := by
  obtain ⟨_, t, e⟩ := group_coeff p h u hx l Finset.univ hk
  simp_rw [attach]
  refine (t.coeff_translate (offset a x) hk).trans ?_
  rw [e, phase_eq, KC.wave_add, mul_smul]
  rfl

end Dress

end

/-! ## Profile and amplitude families -/

open Mono

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [FourierTheory] [Theory]
variable {I I₀ : Type} [Reps I I₀]
  {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
  [Module KC Y] [IsScalarTower K KC Y] [PriceSMul KC Y]
  {P : Pad I} {M : Mesh X} {a : I → Prism X} {s : Signal} {N : Set X}
  {p q : ℝ} {f : I → Ang → X → Y} {A : I × Token → X → Y} {i : I} {x : X} {k : Ang}

/-- Profile class for a single row of a coupled system. -/
structure Row (P : Pad I) (M : Mesh X) (a : I → Prism X) (s : Signal) (N : Set X)
    (p : ℝ) (f : I → Ang → X → Y) : Prop where
  stitch : Stitch P M a p f
  along : ∀ i ∈ P.s, Along M s N (f i)

/-- Single profile, with no parameters. -/
structure Piece (M : Mesh X) (a : Prism X) (s : Signal) (N : Set X)
    (p : ℝ) (f : Ang → X → Y) : Prop where
  pat : Pat M a p f
  along : Along M s N f

theorem Row.mono (h : Row P M a s N p f) (e : q ≤ p) :
    Row P M a s N q f :=
  ⟨h.stitch.mono e,h.along⟩

theorem Piece.family {a : Prism X} {f : Ang → X → Y}
    (h : Piece M a s N p f) :
    Row soloPad M (fun _ => a) s N p (fun _ => f) :=
  ⟨h.pat, fun _ _ => h.along⟩

/-- Desk for the amplitude side of a row. -/
abbrev score (P : Pad I) (M : Mesh X) (a : I → Prism X) (s : Signal) (N : Set X) :=
  mute (canvas P M a s) N

/-- Family of amplitudes on the token space. -/
abbrev Notes (P : Pad I) (M : Mesh X) (a : I → Prism X) (s : Signal) (N : Set X)
    (p : ℝ) (A : I × Token → X → Y) :=
  (score P M a s N).Runs p A

/-- Single amplitude. -/
abbrev Note (M : Mesh X) (a : Prism X) (s : Signal) (N : Set X)
    (u : Token) (p : ℝ) (g : X → Y) :=
  Hem M.pad {x | Hello s a u.1 x ∧ x ∉ N} p g

namespace Notes

variable (h : Notes P M a s N p A) (hi : i ∈ P.s) {u : Token}
include h hi

theorem note (hu : Authorized u) :
    Note M (a i) s N u p (A (i,u)) where
  toFringe := h.toFringe.fixLeft ⟨hi,hu⟩
  vanish {x} hx := h.vanish (x := ((i,u),x)) ⟨⟨hi,hu⟩,hx⟩

theorem support (hu : Authorized u) (hx : x ∈ M.s) (hn : A (i,u) x ≠ 0) :
    Hello s (a i) u.1 x ∧ x ∉ N := by
  by_contra e
  exact hn ((h.note hi hu).vanish hx e)

end Notes

/-- Mask localization criterion, for angular amplitudes. -/
def Masked (a : Prism X) (c : Ang → Y) : Prop :=
  ∀ d k, CartInt k → clk d k = 0 → Live d k →
    ∀ r, r ∉ a.mask d (mark d k) → synthZ (fun j => c (setClk d j k)) r = 0

/-- Mask criterion on the diagonal. -/
def Masks (P : Pad I) (M : Mesh X) (a : I → Prism X) (A : I × Token → X → Y) : Prop :=
  ∀ i ∈ P.s, ∀ x ∈ M.s, Masked (a i) (fun k => A (i,trueToken k) x)

/-- Dress one amplitude with the chime. -/
def soundNote (a : Prism X) (u : Token) (g : X → Y) (x : X) :=
  KC.wave (chime a u x) • g x

/-! ## Analysis -/

def tune (a : Prism X) (f : Ang → X → Y) (k : Ang) (x : X) :=
  fourierCoeffZ (fun θ => a.strip f θ x) k

def encode (a : I → Prism X) (f : I → Ang → X → Y) (t : I × Token) :=
  tune (a t.1) (f t.1) t.2.1

namespace Stitch

variable (h : Stitch P M a p f) (u : Sound P M a) (hi : i ∈ P.s)
include h hi

theorem air_strip (hx : x ∈ M.s) :
    Fringe air.pad p (fun θ => (a i).strip (f i) θ x) :=
  (h.strip.fixLeft hi).fixRight hx

include u

theorem torus_strip (hx : x ∈ M.s) :
    Torus (fun θ => (a i).strip (f i) θ x) :=
  ⟨(h.air_strip hi hx).lift, h.periodic_strip hi (u.tuned i hi) hx⟩

omit u in
theorem permit_strip (hx : x ∈ M.s) :
    Permit (a i) x (fun θ => (a i).strip (f i) θ x) :=
  fun _ _ => h.permission_strip hi hx

/-- Physical Fourier coefficients are exactly the dressed amplitudes. -/
theorem tune_pair :
    Pair M (f i) (fun k => soundNote (a i) (trueToken k) (tune (a i) (f i) k)) where
  lifts hx := (h.torus u hi hx).lift
  periodic hx := (h.torus u hi hx).periodic
  hol hx := (Filter.eventually_ge_atTop ΛG).mono fun _ hr θ =>
    (h.hol u hi θ hx).mono (disc_anti hr)
  coeff hx _ hk := by
    have e := Dress.coeff_attach (h.permit_strip hi hx) (h.torus_strip u hi hx)
      (u.tuned i hi) hx (fun d => (((u.paint d).fixLeft hi).fixRight hx).lift) hk
    refine Eq.trans ?_ e
    simp only [Prism.strip, Prism.off_attach]

theorem tune_band (hx : x ∈ M.s) :
    ∀ k, CartInt k → tune (a i) (f i) k x ≠ 0 → Price (-μG) k :=
  let t := h.torus_strip u hi hx
  (hol_iff_fourierCoeffZ t.lift t.periodic).mp
    fun _ => (h.air_strip hi hx).hol_disc air_cozy trivial

theorem tune_pure :
    PureOn s (f i) M.s ↔
      ∀ x ∈ M.s, ∀ k, CartInt k → tune (a i) (f i) k x ≠ 0 → grade k = s := by
  have e {x} (hx : x ∈ M.s) {k} (hk : CartInt k) :
      fourierCoeffZ (fun θ => f i θ x) k ≠ 0 ↔ tune (a i) (f i) k x ≠ 0 := by
    rw [(h.tune_pair u hi).coeff hx hk, soundNote]
    simp [KC.wave_ne_zero]
  constructor
  · intro g x hx k hk hn
    exact ((h.torus u hi hx).slice_eq_iff s).mp (g.slice_eq hx) k hk ((e hx hk).mpr hn)
  intro g x hx θ
  exact congrFun (((h.torus u hi hx).slice_eq_iff s).mpr
    (fun k hk hn => g x hx k hk ((e hx hk).mp hn))) θ

theorem tune_masks (hx : x ∈ M.s) :
    Masked (a i) (fun k => tune (a i) (f i) k x) := by
  intro d k hk hk0 hl r hr
  unfold tune
  have t := h.torus_strip u hi hx
  rw [t.synth_part ⟨_,h.tune_band u hi hx⟩ hk hk0]
  by_contra hn
  exact hr ((h.permit_strip hi hx).part t (u.tuned i hi) hk hn hl).2

omit hi in
theorem encode_masks : Masks P M a (encode a f) :=
  fun _ hi _ => h.tune_masks u hi

end Stitch

theorem Row.notes (h : Row P M a s N p f) (u : Sound P M a) :
    Notes P M a s N p (encode a f) where
  vanish := by
    rintro ⟨⟨i,w⟩,x⟩ ⟨⟨hi,(hw : Authorized w)⟩,hx⟩ e
    change tune (a i) (f i) w.1 x = 0
    by_contra hn
    have t := h.stitch.torus_strip u hi hx
    have j := h.stitch.permit_strip hi hx
    have allow := j.allowed t hw.int hn
    have pure := (h.stitch.tune_pure u hi).mp (h.along i hi).pure
    refine e ⟨{ int := hw.int
                grade_eq := pure x hx _ hw.int hn
                price := h.stitch.tune_band u hi hx _ hw.int hn
                std := t.thin_iff.mp ((h.stitch.thin i hi x hx).off _ _) _ hw.int hn
                knows := fun _ => j.knows t (u.tuned i hi) hw.int hn
                lit := allow.lit
                hosting := allow.hosting },fun hxN => hn ?_⟩
    simp only [tune, Prism.strip, fun θ => (h.along i hi).silent θ x hx hxN, fourierCoeffZ_zero]
  price ht := by
    have g := h.stitch.air_strip ht.1.1 ht.2
    exact price_fourierCoeffZ (g.lift.mono (Set.subset_univ _))
      (fun _ _ => g.price trivial) _
  lift := by
    apply liftsOn_fourierCoeffZ
    · exact h.stitch.strip.lift.comp (.pair (.fst (.fst (.fst .id)))
        (.pair (.snd .id) (.snd (.fst .id)))) (fun _ ht => ⟨ht.1.1.1,trivial,ht.1.2⟩)
    · exact LiftsOn.id.fst.snd.fst
  arc {g} hg := by
    have t r (hr : r ∈ delta) := h.stitch.torus_strip u (hg.maps hr).1.1 (hg.maps hr).2
    have w := arc_iff_fourierCoeffZ (fun _ hr => (t _ hr).lift) (fun _ hr => (t _ hr).periodic)
    have ha : Authorized (g 0).1.2 := hg.zero.1.2
    refine (w.mp (fun _ => h.stitch.strip.arc
      (hg.fst.fst.pair (.pair (.const trivial) hg.snd))) _ ha.int).congr ?_
    exact fun _ hr => congrArg _ (hg.plot.1.2.1 _ hr).symm

theorem Piece.note {a : Prism X} {f : Ang → X → Y}
    (h : Piece M a s N p f) (u : a.Good M) (hk : CartInt k) :
    Note M a s N (trueToken k) p (tune a f k) :=
  (h.family.notes u).note (i := 0) trivial (authorized_trueToken hk)

/-! ## Synthesis costs -/

private theorem cost_synth (p : ℝ) :
    p - 10^38 ≤ p + Nat.card (Cart.Index Ang) * min (-μG) 0 := by
  have e : Nat.card (Cart.Index Ang) = Nat.card Pin := by
    change Nat.card ((_ : Pin) × Unit) = _
    simp [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [min_eq_left (by rarith), e, ← Nat.card_congr Pin.equiv]
  simp only [Nat.card_sum, Nat.card_prod, Plane, Digit, Act, Nat.card_fin]
  rw [show Nat.card Bool = 2 by simp]
  push_cast
  rw [nAct_cast]
  rarith

theorem Stitch.price_of_tune
    (h : Stitch P M a p f) (u : Sound P M a) (hi : i ∈ P.s) (θ) (hx : x ∈ M.s)
    (b : ∀ k, CartInt k → Price q (tune (a i) (f i) k x)) :
    Price (q - 10^38) (f i θ x) := by
  have t := h.torus_strip u hi hx
  have l := (lifts_fourierCoeffZ t.lift).mono (Set.subset_univ gridZ.set)
  have e := price_synthZ l (h.tune_band u hi hx) b ((a i).attach x θ)
  rw [synthZ_fourierCoeffZ t.lift t.periodic ⟨_,h.tune_band u hi hx⟩] at e
  simp only [Prism.strip, Prism.off_attach] at e
  exact e.mono (cost_synth _)

/-! ## Decoding -/

variable [ElemTheory]

def record (A : I × Token → X → Y) (i) (x) (k) :=
  A (i,trueToken k) x

def castNotes (A : I × Token → X → Y) (i) (θ) (x) :=
  synthZ (record A i x) θ

def decode (a : I → Prism X) (A : I × Token → X → Y) (i : I) : Ang → X → Y :=
  (a i).dress (castNotes A i)

theorem Hello.price_coord {a : Prism X} (h : Hello s a k x) (j : Pin) :
    Price (-j.cost) (k j) := by
  by_cases e : j.fine
  · have v : j.cost = 0 := by cases j <;> first | rfl | exact e.elim
    rw [v, neg_zero]
    exact (h.std j e).price
  have v : j.cost = μG := by cases j <;> first | rfl | exact (e trivial).elim
  rw [v]
  exact h.price j

theorem Hello.wave_arc {a : Prism X} (h : Hello s a k x)
    {θ} (g : air.pad.Path θ) :
    Arc (fun t => waveZ k (θ t)) := by
  apply Arc.wave
  · simp only [pair_ang]
    exact .sum fun _ _ => .mul (.const _) (g.plot.1.apply _)
  · intro t ht
    rw [← pairZ_sub_right, pair_ang]
    exact .sum fun j _ => by
      simpa only [neg_add_cancel, Pi.sub_apply] using
        (h.price_coord j).mul (g.plot.2 ht j).price

namespace Notes

variable (h : Notes P M a s N p A)
include h

private theorem lift_record {J J₀ : Type} [Reps J J₀] {D : Set J}
    {i : J → I} (hi : LiftsOn i D) (mi : Set.MapsTo i D P.s)
    {x : J → X} (hx : LiftsOn x D) (mx : Set.MapsTo x D M.s)
    {k : J → Ang} (hk : LiftsOn k D) (mk : Set.MapsTo k D gridZ.set) :
    LiftsOn (fun t => record A (i t) (x t) (k t)) D :=
  h.lift.comp (.pair (.pair hi (.pair hk (.pi fun d => hk.linear (clk d)))) hx)
    (fun _ ht => ⟨⟨mi ht,authorized_trueToken (mk ht)⟩,mx ht⟩)

section
variable (hi : i ∈ P.s) (hx : x ∈ M.s)
include hi hx

private theorem record_lift : LiftsOn (record A i x) gridZ.set :=
  h.lift_record (.const _) (fun _ _ => hi) (.const _) (fun _ _ => hx) .id (fun _ => id)

private theorem band (k) (hk : CartInt k) (hn : record A i x k ≠ 0) : Price (-μG) k :=
  (h.support hi (authorized_trueToken hk) hx hn).1.price

theorem torus_cast : Torus (fun θ => castNotes A i θ x) where
  lift := lifts_synthZ (h.record_lift hi hx) ⟨_,h.band hi hx⟩
  periodic := periodicZ_synthZ _

theorem coeff_cast (hk : CartInt k) :
    fourierCoeffZ (fun θ => castNotes A i θ x) k = record A i x k :=
  fourierCoeffZ_synthZ (h.record_lift hi hx) ⟨_,h.band hi hx⟩ hk

theorem hello_cast (hk : CartInt k) (hn : fourierCoeffZ (fun θ => castNotes A i θ x) k ≠ 0) :
    Hello s (a i) k x ∧ x ∉ N := by
  rw [h.coeff_cast hi hx hk] at hn
  exact h.support hi (authorized_trueToken hk) hx hn

theorem price_cast (θ) : Price (p-10^38) (castNotes A i θ x) :=
  (price_synthZ (h.record_lift hi hx) (h.band hi hx)
    (fun _ hk => (h.note hi (authorized_trueToken hk)).price hx) θ).mono (cost_synth _)

theorem permit_cast (m : Masks P M a A) :
    Permit (a i) x (fun θ => castNotes A i θ x) := by
  have t := h.torus_cast hi hx
  apply t.permit
  · intro k hk hn
    have l := (h.hello_cast hi hx hk hn).1
    exact ⟨⟨l.lit,l.hosting⟩,l.knows⟩
  intro d k hk hk0 hl r hn
  rw [← t.synth_part ⟨_, fun _ hj e => (h.hello_cast hi hx hj e).1.price⟩ hk hk0] at hn
  by_contra hr
  apply hn
  refine Eq.trans ?_ (m i hi x hx d k hk hk0 hl r hr)
  rw [synthZ_apply, synthZ_apply]
  exact integralZ_congr' fun j hj => congrArg _ (h.coeff_cast hi hx (cartInt_setClk d hj hk))

end

private theorem cast_arc {i} (hi : P.Path i) {x} (hx : M.pad.Path x)
    {θ} (g : air.pad.Path θ) :
    Arc (fun t => castNotes A (i t) (θ t) (x t)) := by
  have t r (hr : r ∈ delta) := h.torus_cast (hi.maps hr) (hx.maps hr)
  have t' r hr := (t r hr).translate (θ r)
  have e := arc_iff_fourierCoeffZ (fun _ hr => (t' _ hr).lift) (fun _ hr => (t' _ hr).periodic)
  refine (e.mpr ?_ 0).congr (fun _ _ => by simp only [zero_add])
  intro k hk
  suffices b : Arc (fun r => waveZ k (θ r) • record A (i r) (x r) k) from
    b.congr fun r hr => by
      rw [(t r hr).coeff_translate _ hk, h.coeff_cast (hi.maps hr) (hx.maps hr) hk]
  by_cases z : ∀ r ∈ delta, record A (i r) (x r) k = 0
  · exact (Arc.const 0).congr fun r hr => by rw [z r hr, smul_zero]
  push Not at z
  obtain ⟨r, hr, hn⟩ := z
  have w := authorized_trueToken hk
  have l := (h.support (hi.maps hr) w (hx.maps hr) hn).1
  exact (l.wave_arc g).smul' (h.arc ((hi.pair (.const w)).pair hx))

theorem cast_fringe :
    Fringe (P.prod (air.pad.prod M.pad)) (p-10^38) (fun t => castNotes A t.1 t.2.1 t.2.2) where
  lift := liftsOn_synthZ
    (h.lift_record LiftsOn.id.fst.fst (fun _ ht => ht.1.1)
      LiftsOn.id.fst.snd.snd (fun _ ht => ht.1.2.2)
      LiftsOn.id.snd (fun _ ht => ht.2))
    ⟨_,fun _ ht => h.band ht.1 ht.2.2⟩ LiftsOn.id.snd.fst
  price ht := h.price_cast ht.1 ht.2.2 _
  arc hg := h.cast_arc hg.fst hg.snd.snd hg.snd.fst

variable (u : Sound P M a) (m : Masks P M a A)
include u m

theorem row : Row P M a s N (p-10^38) (decode a A) := by
  have st : Stitch P M a (p-10^38) (decode a A) :=
    stitch_dress u.tuned h.cast_fringe
      (fun _ hi _ hx => (h.torus_cast hi hx).periodic)
      (fun _ hi _ hx => h.permit_cast hi hx m)
      (fun _ hi _ hx => (h.torus_cast hi hx).thin_iff.mpr
        (fun _ hk hn => (h.hello_cast hi hx hk hn).1.std))
  refine ⟨st, fun i hi => ⟨(st.tune_pure u hi).mpr ?_, ?_⟩⟩
  · intro x hx k hk
    simp only [tune, decode, Prism.strip_dress]
    exact fun hn => (h.hello_cast hi hx hk hn).1.grade_eq
  · intro θ x hx hxN
    refine congrFun ((h.torus_cast hi hx).coeff_inj (.const 0) (fun k hk => ?_)) ((a i).attach x θ)
    rw [fourierCoeffZ_zero]
    by_contra hn
    exact (h.hello_cast hi hx hk hn).2 hxN

theorem decode_pair (hi : i ∈ P.s) :
    Pair M (decode a A i) (fun k => soundNote (a i) (trueToken k) (A (i,trueToken k))) := by
  refine { ((h.row u m).stitch.tune_pair u hi) with coeff := ?_ }
  intro x hx k hk
  rw [((h.row u m).stitch.tune_pair u hi).coeff hx hk]
  simp only [soundNote, tune, decode, Prism.strip_dress, h.coeff_cast hi hx hk, record]

end Notes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile
