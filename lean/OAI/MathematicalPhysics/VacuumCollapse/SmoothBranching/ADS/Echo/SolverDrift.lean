module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Tape

/-!
# Differentiation and Einstein operators on palettes

* `Family.Bulk.D`, with detuning.
* `Family.Metric.divB`; `Plan.Metric.divB_price`, `Plan.Metric.divB_lip`.
  These estimates actually require no fit conditions.
* Interpolating at a fixed plan: `chord` construction (cf. `Tape`).
* `Family.Metric.res_basic`: first bound for the residual. And
  `Family.Metric.linRes`. Use filtered algebra of the polynomials,
  then smooth division.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab
open scoped Matrix

/-! ## Detuned differentiation -/

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R] {F : Family X} {p q : ℝ}

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Splitting out the two derivatives in a detuned derivative. -/
theorem D_split [ArcTheory] {u : TField A} {θ x} (h : HolAt (Function.uncurry u) (θ,x))
    {ν : Phase} (i) (hb : Price 0 ((Pi.single i 1 : KV 4) 0 • ν)) :
    D ν i u θ x = kDderiv i (u θ) x + dPhase ((Pi.single i 1 : KV 4) 0 • ν) u θ x := by
  let v := (Pi.single i 1 : KV 4)
  let b := v 0 • ν
  -- Restrict to a line in the phase variable to apply finite-dimensional
  -- calculus.
  let f := fun y : K × KV 4 => u (θ + y.1 • b) y.2
  have hf : HolAt f (0,x) := by
    obtain ⟨r,hr⟩ := h
    refine ⟨r, fun γ ha hm => hr ((ArcModule.add (.const θ) (ArcModule.smul ha.fst (.const b))).pair
      ha.snd) ?_⟩
    rw [disc_prod] at hm ⊢
    intro t ht
    refine ⟨?_, (hm ht).2⟩
    have e : High r ((γ t).1 - 0) := (hm ht).1
    change High r (θ + (γ t).1 • b - θ)
    obtain ⟨p',lt,e⟩ := e
    rw [sub_zero] at e
    rw [add_sub_cancel_left]
    exact (e.smul hb).high (by rwa [add_zero])
  calc
    _ = difZ f (0,x) ((0,v)+(1,0)) := by
      refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
      change u ((θ - x 0 • ν) + (x 0 + t * v 0) • ν) (x + t • v) =
        u (θ + (0 + t * (0+1)) • b) (x + t • (v+0))
      rw [add_smul, mul_smul, ← add_assoc, sub_add_cancel, zero_add, zero_add,
        mul_one, add_zero]
    _ = _ := by
      rw [hf.difZ_dir_add]
      congr 1
      · refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
        change u (θ + (0 + t * 0) • b) (x + t • v) = _
        rw [zero_add, mul_zero, zero_smul, add_zero]
      · refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
        change u (θ + (0 + t * 1) • b) (x + t • (0 : KV 4)) = _
        rw [zero_add, mul_one, smul_zero, add_zero]

variable {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

include T

theorem Plan.Bulk.hol_thick {P : Plan} {k} {u : TField A}
    (h : P.Bulk k u) (θ x) (hx : x ∈ kThick (2*k) kTube) :
    HolAt (Function.uncurry u) (θ,x) := by
  refine ⟨2*k, h.regularZ.thick.hol _ ?_⟩
  rw [kThick_prod,kThick_univ]
  exact ⟨trivial,hx⟩

/-- Budgeting for one detuned derivative. -/
theorem Family.Bulk.D [PaletteTheory] [PhasePaletteTheory] [ArcTheory]
    {u : X → TField A} {ν : X → Phase}
    (h : F.Bulk p u) (hp : F.Valid) (hv : F.Item 0 ν) (i) :
    F.Bulk (p - 2*F.k) (fun a => Lab.D (ν a) i (u a)) := by
  have hb : F.Item 0 (fun a => (Pi.single i 1 : KV 4) 0 • ν a) := by
    simp only [Pi.single_apply]
    split_ifs
    · simpa only [one_smul]
    · simp only [zero_smul]; exact .zero
  refine ((h.kDderiv hp i).add ((h.dPhase hb hp).mono ?_)).congr hp ?_
  · linarith only [echo_cost hp.lower]
  · intro a ha θ x hx
    exact (D_split ((h.bulk a ha).hol_thick θ x hx) i (hb.price a ha)).symm

end

/-! ## Recentered samples -/

def sample {A : Type} (ν : Phase) (f : TField A) (θ : Phase) (x : KV 4) : KV 4 → A :=
  stamp ν f (θ - x 0 • ν)

theorem sample_self {A : Type} (ν) (f : TField A) (θ x) :
    sample ν f θ x x = f θ x := by
  rw [sample, stamp_apply, sub_add_cancel]

theorem sample_D {A : Type} [Sub A] [SMul K A] [Prices A] (ν) (f : TField A) (θ x i) :
    sample ν (Lab.D ν i f) θ x = kDderiv i (sample ν f θ x) := by
  funext y
  rw [sample, stamp_apply, Lab.D, stamped_apply, add_sub_cancel_right]
  rfl

/-! ## Divergence -/

open Ext

theorem divB_sample (ν) (g H : LabTen) (θ x) :
    Lab.divB ν g H θ x =
      kZ x • EE.divDen
        (EE.christ (g θ x)⁻¹ (EE.Spot.dm (sample ν g θ x) x))
        (H θ x) (EE.Spot.dm (sample ν H θ x) x) +
      EE.pair (g θ x) (H θ x) • ((g θ x)⁻¹ *ᵥ WAction.dz K kZ x) := by
  change WAction.divB kZ (sample ν g θ x) (sample ν H θ x) x = _
  rw [WAction.divB, EE.Spot.divDen, EE.Spot.christ, sample_self, sample_self]

namespace Family

variable [PaletteTheory] [PhasePaletteTheory] [ArcTheory]

theorem Bulk.dm {g : X → LabTen} {ν : X → Phase}
    (h : F.Bulk p g) (hp : F.Valid) (hv : F.Item 0 ν) (i) :
    F.Bulk (p - 2*F.k) (fun a θ x => EE.Spot.dm (sample (ν a) (g a) θ x) x i) :=
  matrix (fun j k => (h.entry j k).D hp hv i)

omit [PaletteTheory] [ArcTheory] in
theorem Valid.bulk_half (hp : F.Valid) : F.Bulk 0 (fun _ _ _ => (EE.half : K)) := by
  apply Bulk.const hp
  rw [EE.half,map_inv₀,map_ofNat]
  exact Price.one.of_le (by norm_num) (by norm_num)

omit [PaletteTheory] [ArcTheory] in
theorem Bulk.mulVec {m n : Type} [Fintype n] [Finite m] {g : X → TField (Matrix m n K)}
    {v : X → TField (n → K)} (h : F.Bulk 0 g) (j : F.Bulk p v) (hp : F.Valid) :
    F.Bulk p (fun a θ x => g a θ x *ᵥ v a θ x) := by
  refine pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact sum fun l _ => (h.entry i l).lmul (j.apply l) hp

variable [KmanTheory]

omit [PhasePaletteTheory] in
theorem Valid.bulk_dz (hp : F.Valid) : F.Bulk 0 (fun _ _ => WAction.dz K kZ) :=
  Bulk.pi (fun i => (Fixture.depth.D i).bulk hp)

variable {g H : X → LabTen}

/-- Conservation defect, near background. -/
theorem Bulk.divB {ν : X → Phase} (h : F.Bulk p H) (hp : F.Valid) (hv : F.Item 0 ν)
    (d : F.Bulk q (fun a θ x => g a θ x - kBg x)) (hpos : 0 < q) :
    F.Bulk (p - 2*F.k) (fun a => Lab.divB (ν a) (g a) (H a)) := by
  have g0 := (Fixture.back.bulk hp).via (d.mono hpos.le)
  have j := (g0.volume hp hpos d.price).1
  have m := g0.dm hp hv
  have c (i l k) : F.Bulk (0 - 2*F.k) (fun a θ x =>
      EE.christ (g a θ x)⁻¹ (EE.Spot.dm (sample (ν a) (g a) θ x) x) i l k) :=
    hp.bulk_half.lmul (sum (fun n _ => (j.entry i n).lmul
      ((((m l).entry k n).add ((m k).entry l n)).sub ((m n).entry l k)) hp)) hp
  change F.Bulk _ (fun a θ x => _)
  simp only [divB_sample]
  refine ((Fixture.depth.bulk hp).lsmul (pi fun i =>
    (sum fun l _ => (h.dm hp hv l).entry l i).add
      (sum fun l _ => sum fun k _ => ?_)) hp).add ?_
  · exact ((c i l k).mul (h.entry l k) hp).mono (by linarith only)
  · exact ((sum fun i _ => sum fun k _ => (g0.entry i k).lmul (h.entry i k) hp).rsmul
      (j.mulVec hp.bulk_dz hp) hp).mono
        (show p - 2*F.k ≤ p by linarith only [echo_cost hp.lower])

theorem Metric.divB {σ : X → Speed}
    (hg : F.Metric σ q g) (hp : F.Valid) (hs : F.Item q σ) (hpos : 0 < q) (h : F.Bulk p H) :
    F.Bulk (p - 2*F.k) (fun a => Lab.divB (σ a).ν (g a) (H a)) :=
  h.divB hp (hs.ν.mono hpos.le) (hg.perturb hp hs hpos.le) hpos

end Family

/-! ## Chords -/

section

variable {A : Type} [AddCommGroup A] [Module K A]

omit [Loom]

/-- Line through two points (in-flight parameter goes from 0 to 1;
the first point is the destination). -/
def chord (u v : A) (t : K) : A := v + t • (u - v)

theorem chord_one (u v : A) : chord u v 1 = u := by
  rw [chord, one_smul, add_sub_cancel]

theorem chord_zero (u v : A) : chord u v 0 = v := by
  rw [chord, zero_smul, add_zero]

theorem chord_sub (u v j : A) (t) :
    chord u v t - j = chord (u-j) (v-j) t := by
  rw [chord, chord, sub_sub_sub_cancel_right, add_sub_right_comm]

variable [Prices A] [PriceGroup A] {u v : A}

omit [Request] [Design] [Block] [Module K A] in
private theorem chord_two_price (hu : Price p u) (hv : Price p v) (h : Price (p+q) (u-v)) :
    Price (p+max 0 q) (u-v) := by
  rcases le_total 0 q with hq | hq
  · rwa [max_eq_right hq]
  · rw [max_eq_left hq,add_zero]
    exact hu.sub hv

theorem chord_price [PriceSMul K A] (hu : Price p u) (hv : Price p v) (h : Price (p+q) (u-v))
    {t} (ht : t ∈ breadth q) : Price p (chord u v t) :=
  hv.add (((show Price _ t from ht).smul (chord_two_price hu hv h)).mono (by linarith only))

end

variable {P : Plan} {k : ℝ}

namespace Family

variable {A T : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]

theorem Item.chord [ArcModule A] [PriceSMul K A] [PriceGroup A] [Reps A T] [AddCommGroup T]
    [SMul ℝ T] [RepsSMul K ℝ A T] [RepsGroup A T] {u v : A}
    (hu : Price p u) (hv : Price p v) (h : Price (p+q) (u-v)) :
    (P.reel k q).Item p (Echo.chord u v) := by
  exact (const hv).add ((reel.smul (const (chord_two_price hu hv h))).mono (by linarith only))

variable [Cart A] [PhasePaletteTheory]

theorem Bulk.chord {u v : TField A} (hu : (P.reel k q).Bulk p (fun _ => u))
    (hv : (P.reel k q).Bulk p (fun _ => v)) (hp : P.Valid k)
    (h : PriceT (p+q) (u-v)) :
    (P.reel k q).Bulk p (Echo.chord u v) := by
  have hd := (hu.sub hv).reprice (fun t ht θ x hx => chord_two_price
    (hu.price t ht θ x hx) (hv.price t ht θ x hx) (h θ x hx))
  exact hv.add (((of_item Item.reel (hp.reel _)).smul hd (hp.reel _)).mono (by linarith only))

theorem Face.chord {u v : WField A} (hu : (P.reel k q).Face p (fun _ => u))
    (hv : (P.reel k q).Face p (fun _ => v)) (hp : P.Valid k)
    (h : Price (p+q) (u-v)) :
    (P.reel k q).Face p (Echo.chord u v) := by
  have hd := (hu.sub hv).reprice (fun t ht θ x => chord_two_price
    (hu.price t ht θ x) (hv.price t ht θ x) (h θ x))
  exact hv.add (((of_item Item.reel (hp.reel _)).smul hd (hp.reel _)).mono (by linarith only))

end Family

namespace Plan

variable [PhasePaletteTheory] {σ : Speed}

theorem Signal.chord {u v} (hu : P.Signal k p u) (hv : P.Signal k p v)
    (hp : P.Valid k) (h : Price (p+q) (u-v)) :
    (P.reel k q).Signal p (Echo.chord u v) where
  signal t _ := hv.signal.add ((hu.signal.sub hv.signal).smul t)
  face := (hu.fixed _).face.chord (hv.fixed _).face hp h

variable [Box.StepTheory]

theorem Source.chord {u v} (hu : P.Source k p u) (hv : P.Source k p v)
    (hp : P.Valid k) (h : PriceT (p+q) (u-v)) :
    (P.reel k q).Source p (Echo.chord u v) where
  ready t _ := hv.ready.add ((hu.ready.sub hv.ready).smul t)
  bulk := (hu.fixed _).bulk.chord (hv.fixed _).bulk hp h

theorem Variation.chord [LinearTheory] {u v} (hu : P.Variation k σ p u) (hv : P.Variation k σ p v)
    (hp : P.Valid k) (h : PriceT (p+q) (u-v)) :
    (P.reel k q).Variation (fun _ => σ) p (Echo.chord u v) where
  ready t _ := hv.ready.add ((hu.ready.sub hv.ready).smul t)
  bulk := (hu.fixed _).bulk.chord (hv.fixed _).bulk hp h

/-! ## Stability of divergence -/

variable [PaletteTheory] [ArcTheory] [KmanTheory]
variable {g H : LabTen}

/-- Joint stability. The input is the same, and we allow different
speeds. No fit conditions are used in the estimate. -/
theorem Metric.divB_joint {j} {τ : Speed}
    (hg : P.Metric k σ k g) (hj : P.Metric k τ k j) (hp : P.Valid k)
    (hs : Price k σ) (ht : Price k τ) (hd : Price q (σ - τ)) (hc : PriceT q (g - j))
    (hf : P.Bulk k H) (hw : PriceT p H) :
    PriceT (p + q - 3*k) (divB σ.ν g H - divB τ.ν j H) := by
  have e : k+(q-k) = q := add_sub_cancel ..
  have hk := echo_cost hp.lower
  have valid := hp.reel (q-k)
  have hs' : (P.reel k (q-k)).Item k (chord σ τ) := .chord hs ht (e.symm ▸ hd)
  let b : LabTen := fun _ => kBg
  have d : (P.reel k (q-k)).Bulk k (fun t => chord g j t - b) := by
    simp only [chord_sub]
    exact Family.Bulk.chord
      ((hg.fixed _).perturb valid (.const hs) hk.le)
      ((hj.fixed _).perturb valid (.const ht) hk.le) hp (by rwa [e,sub_sub_sub_cancel_right])
  have m := ((hf.fixed hw _).divB valid (hs'.ν.mono hk.le) d hk).lip
  rw [chord_one,chord_zero,chord_one,chord_zero] at m
  rw [show p+q-3*k = p-2*k+(q-k) by ring]
  exact m

theorem Metric.divB_lip {j} (hg : P.Metric k σ (toll k) g) (hr : P.Run k σ)
    (hj : P.Metric k σ (toll k) j) (hc : PriceT q (g - j))
    (hf : P.Bulk k H) (hw : PriceT p H) :
    PriceT (p + q - toll k) (divB σ.ν g H - divB σ.ν j H) := by
  have hk := echo_cost hr.valid.lower
  have kt : k ≤ toll k := by unfold toll; linarith only [hk]
  have hs : Price k σ := hr.speed.mono (by unfold reserve; linarith only [hk,kt])
  exact ((hg.mono kt).divB_joint (hj.mono kt) hr.valid hs hs
    (by rw [sub_self]; exact Price.zero) hc hf hw).mono (by unfold toll; linarith only [hk])

omit [Box.StepTheory] in
theorem Metric.divB_price (hg : P.Metric k σ (toll k) g) (hr : P.Run k σ)
    (hf : P.Bulk k H) (hw : PriceT p H) :
    PriceT (p - toll k) (divB σ.ν g H) := by
  have hk := echo_cost hr.valid.lower
  have kt : k ≤ toll k := by unfold toll; linarith only [hk]
  have hs := hr.single.speed.mono (show toll k ≤ reserve k by unfold reserve; linarith only [hk,kt])
  exact PriceT.mono (Family.bulk_singleton.mp (hg.single.divB hr.single.valid hs (hk.trans_le kt)
    (Family.bulk_singleton.mpr ⟨hf,hw⟩))).2
      (show p - toll k ≤ p - 2*k by unfold toll; linarith only [hk])

end Plan

/-! ## Evaluating Einstein polynomials in the field algebra

We use the filtered algebra structure on scalar families, with
filtration step equal to the differentiation fee. The filtration
here uses the entire bulk condition, not just prices on a tube.

This gives immediate budgets from the fee estimates for the
polynomials themselves. Variations of arbitrary price are handled
by normalization with a monomial, then rescaling the answer using
multilinearity.
-/

open WAction

namespace Bank

abbrev FieldRing (X : Type) := X → TField K

def eval (a : X) (θ : Phase) (x : KV 4) : FieldRing X →+* K where
  toFun f := f a θ x
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl

local notation "i4" => Fin 4

section

variable (p : ℝ) (ν : X → Phase) (g : X → LabTen)

def normJet : Raw.MJ i4 (FieldRing X) :=
  let j a θ x := mon (-p) • jet (sample (ν a) (g a) θ x) x
  (Matrix.of (fun l k a θ x => (j a θ x).1 l k),
   fun i => Matrix.of (fun l k a θ x => (j a θ x).2.1 i l k),
   fun i h => Matrix.of (fun l k a θ x => (j a θ x).2.2 i h l k))

def cash : Raw.MJ i4 (FieldRing X) :=
  Raw.weight
    (fun _ _ => kZ)
    (fun i _ _ x => dz K kZ x i)
    (Matrix.of fun i j _ _ x => ddz K kZ x i j)
    (normJet p ν g)

def vault (μ : FieldRing X) : Raw.State i4 (FieldRing X) :=
  (cash 0 ν g, Matrix.of (fun i j a θ x => (g a θ x)⁻¹ i j), μ)

omit [Reps X R]

theorem eval_cash (a θ x) :
    Raw.mapJet (eval a θ x) (cash p ν g) = mon (-p) • wjet kZ (sample (ν a) (g a) θ x) x := by
  rw [cash, Raw.mapJet_weight, wjet, ← (Raw.weight_linear ..).map_smul]
  rfl

theorem eval_vault (μ) (a θ x) :
    Raw.mapState (eval a θ x) (vault ν g μ) =
      data kZ (μ a θ) (sample (ν a) (g a) θ x) x := by
  simp only [vault, Raw.mapState, data, eval_cash, neg_zero, mon_zero, one_smul, sample_self]
  rfl

end

variable [PhasePaletteTheory]

/-- Testing the first ring element against the filtration. -/
def credit (hp : F.Valid) : EE.Rel (FieldRing X) (FieldRing X) where
  r n f _ := F.Bulk (0 - n*(2*F.k)) f
  mono h le := h.mono (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by linarith only [echo_cost hp.lower])) _)
  add h j := h.add j
  neg h := h.neg
  zero := Family.Bulk.zero
  one := by
    simp only [Nat.cast_zero,zero_mul,sub_zero]
    exact Family.Bulk.one hp
  half := by
    simp only [Nat.cast_zero,zero_mul,sub_zero]
    exact hp.bulk_half
  mul h j := (h.mul j hp).mono (by rw [Nat.cast_add]; linarith only)

private theorem credit_norm (hp : F.Valid) (n : ℕ) {f : FieldRing X}
    (h : F.Bulk (p - n*(2*F.k)) f) (f') :
    (credit hp).r n (fun a θ x => mon (-p) * f a θ x) f' := by
  change F.Bulk (0 - n*(2*F.k)) _
  rw [show 0 - n*(2*F.k) = -p + (p - n*(2*F.k)) by ring]
  exact (Family.Bulk.const hp (Price.mon _)).mul h hp

variable [PaletteTheory] [ArcTheory]
variable {ν : X → Phase} {g : X → LabTen}

theorem normJet_credit (h : F.Bulk p g) (hp : F.Valid) (hv : F.Item 0 ν) :
    (credit hp).jet 1 0 (normJet p ν g) (normJet p ν g) where
  val i j := by
    have j0 : F.Bulk p (fun a θ x => sample (ν a) (g a) θ x x) := by
      simp only [sample_self]; exact h
    exact credit_norm hp 0 (p := p) ((j0.entry i j).mono (by simp)) _
  first i l k := credit_norm hp 1 (p := p)
    (((h.dm hp hv i).entry l k).mono (by simp)) _
  second i j l k := by
    let f := fun a θ x => g a θ x l k
    have h2 : F.Bulk (p - 2*F.k - 2*F.k) (fun a => Lab.D (ν a) i (Lab.D (ν a) j (f a))) :=
      ((h.entry l k).D hp hv j).D hp hv i
    change F.Bulk _ (fun a θ x => kDderiv i (sample (ν a) (Lab.D (ν a) j (f a)) θ x) x) at h2
    simp only [sample_D] at h2
    exact credit_norm hp 2 (p := p) (h2.mono (by norm_num; linarith only)) _

variable [KmanTheory]

theorem cash_credit (h : F.Bulk p g) (hp : F.Valid) (hv : F.Item 0 ν) :
    (credit hp).jet 1 0 (cash p ν g) (cash p ν g) := by
  have unit (n : ℕ) {f} (hf : F.Bulk 0 f) : (credit hp).r n f f :=
    hf.mono (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (by linarith only [echo_cost hp.lower])))
  exact (credit hp).weight (unit 0 (Fixture.depth.bulk hp))
    (fun i => unit _ (hp.bulk_dz.apply i)) (fun i j => unit _ (((Fixture.depth.D j).D i).bulk hp))
      (normJet_credit h hp hv)

theorem vault_credit (h : F.Bulk 0 g) (hp : F.Valid) (hv : F.Item 0 ν)
    (hi : F.Bulk 0 (fun a θ x => (g a θ x)⁻¹)) {μ : FieldRing X} (hm : F.Bulk 0 μ) :
    (credit hp).state 1 0 (vault ν g μ) (vault ν g μ) :=
  ⟨cash_credit h hp hv, fun i j => (hi.entry i j).mono (by simp), hm.mono (by simp)⟩

omit [PaletteTheory] [ArcTheory] [KmanTheory] in
theorem withdraw {y : Matrix i4 i4 (FieldRing X)} {f : X → LabTen} {hp : F.Valid}
    {n : ℕ} (hy : (credit hp).mat n y y) (hn : n = 2)
    (e : ∀ a θ x, f a θ x = mon p • y.map (eval a θ x)) :
    F.Bulk (p - 4*F.k) f := by
  rw [show p - 4*F.k = p + (0 - (2:ℕ)*(2*F.k)) by norm_num; ring]
  subst n
  rw [show f = _ from funext (fun a => funext fun θ => funext fun x => e a θ x)]
  exact (Family.Bulk.const hp (Price.mon _)).smul (Family.Bulk.matrix hy) hp

variable (h : F.Bulk 0 g) (hp : F.Valid) (hv : F.Item 0 ν)
    (hi : F.Bulk 0 (fun a θ x => (g a θ x)⁻¹)) {μ : FieldRing X} (hm : F.Bulk 0 μ)

include h hp hv hi hm

theorem wholesale (o : Kind) :
    F.Bulk (0 - 4*F.k) (fun a θ x =>
      T o kZ (μ a θ) (sample (ν a) (g a) θ x) x) := by
  refine withdraw (hp := hp) ((credit hp).T o (vault_credit h hp hv hi hm)) rfl ?_
  intro a θ x
  rw [Raw.map_T, eval_vault, mon_zero, one_smul]
  rfl

theorem wholesale_d (o : Kind) {u : X → LabTen} (hu : F.Bulk p u) :
    F.Bulk (p - 4*F.k) (fun a θ x =>
      dT o kZ (μ a θ) (sample (ν a) (g a) θ x) (sample (ν a) (u a) θ x) x) := by
  refine withdraw (hp := hp)
    ((credit hp).dT o (vault_credit h hp hv hi hm) (cash_credit hu hp hv)) rfl ?_
  intro a θ x
  rw [Raw.map_dT, eval_vault, eval_cash, (Raw.dT_linear ..).map_smul, smul_smul,
    ← mon_add, add_neg_cancel, mon_zero, one_smul]
  rfl

end Bank

namespace Family.Metric

variable [PaletteTheory] [PhasePaletteTheory] [ArcTheory] [KmanTheory]

variable {σ : X → Speed} {g : X → LabTen} (hg : F.Metric σ q g) (hp : F.Valid)
    (hs : F.Item q σ) (hpos : 0 < q)

include hg hp hs hpos

theorem N :
    F.Bulk (0 - 4*F.k) (fun a => Lab.N (σ a).ν (g a)) :=
  Bank.wholesale (hg.unit hp (hs.mono hpos.le) hpos.le) hp (hs.ν.mono hpos.le)
    (hg.volume hp hs hpos).1 Family.Bulk.zero .ric

theorem S :
    F.Bulk (0 - 4*F.k) (fun a => Lab.S (σ a).ν (g a)) := by
  obtain ⟨hi,hm⟩ := hg.volume hp hs hpos
  apply (Bank.wholesale (hg.unit hp (hs.mono hpos.le) hpos.le) hp
    (hs.ν.mono hpos.le) hi hm .den).congr hp
  intro a _ θ x _
  let G := sample (σ a).ν (g a) θ x
  change _ = T .den kZ (EE.Spot.vol G) G x
  simp only [T,data,EE.Spot.vol,G,sample_self]

theorem dS {u : X → LabTen} (hu : F.Bulk p u) :
    F.Bulk (p - 4*F.k) (fun a => Lab.dS (σ a).ν (g a) (u a)) := by
  obtain ⟨hi,hm⟩ := hg.volume hp hs hpos
  apply (Bank.wholesale_d (hg.unit hp (hs.mono hpos.le) hpos.le) hp
    (hs.ν.mono hpos.le) hi hm .den hu).congr hp
  intro a _ θ x _
  let G := sample (σ a).ν (g a) θ x
  change _ = dT .den kZ (EE.Spot.vol G) G (sample (σ a).ν (u a) θ x) x
  simp only [dT,data,EE.Spot.vol,G,sample_self]

end Family.Metric

/-! ## Smooth division

In this direction it suffices that the computed quotient is smooth;
vanishing follows. We use this to give bulk-family bounds from the
output laws of `DetuneTheory`.
-/

section

omit [Loom] in
theorem strip_fixed_time {f g : KV 4 → K} {x} (h : ∀ y, y 0 = x 0 → f y = g y) (n : ℕ) :
    FG.strip n f x = FG.strip n g x := by
  have e := funext (fun y => h (Collar.pt y (x 0) (Collar.tail x)) rfl)
  rw [FG.strip, FG.strip, FG.rayCoef, FG.rayCoef, h x rfl, e]

theorem res_by_strip (ν) (g : LabTen) (θ x i j) :
    Lab.res ν g θ x i j = FG.strip 4 (fun y => Lab.S ν g θ y i j) x := by
  let G := sample ν g θ x
  change FG.strip 4 (fun y => WAction.S kZ (EE.Spot.vol G) G y i j) x = _
  refine strip_fixed_time (fun y h => ?_) _
  rw [Lab.S, stamped_apply, h]
  rfl

theorem linRes_by_strip (ν) (g h : LabTen) (θ x i j) :
    Lab.linRes ν g h θ x i j = FG.strip 4 (fun y => Lab.dS ν g h θ y i j) x := by
  let G := sample ν g θ x
  let H := sample ν h θ x
  change FG.strip 4 (fun y => WAction.dS kZ (EE.Spot.vol G) G H y i j) x = _
  refine strip_fixed_time (fun y he => ?_) _
  rw [Lab.dS, stamped₂, unstamp, he]
  rfl

theorem hol_of_smoothT {A T : Type} [Reps A T] [Arcs A] {u : TField A} {V}
    (h : SmoothT u V) (θ) {x} (hx : x ∈ V) : HolAt (u θ) x := by
  obtain ⟨r,hr⟩ := h.smooth
  exact ⟨r, fun _ ha hm => (hr.hol (θ,x) ⟨trivial,hx⟩) ((Arc.const θ).pair ha)
    (fun _ ht => mem_kBall_prod.mpr ⟨mem_kBall, hm ht⟩)⟩

theorem readyF_of_output {u : LabTen} (h : Output 0 u) : ReadyF u where
  symm θ x hx := h.symm θ x (Trim.shell_full.symm ▸ hx)
  deck := Trim.shell_full ▸ h.deck
  invt := Trim.shell_full ▸ h.invt

variable [Cal.ZoomTheory] [Collar.Theory]

omit [Loom] in
theorem order_of_strip {n : ℕ} {f : KV 4 → K} {x}
    (h : Cal.nice f x) (j : Cal.nice (FG.strip n f) x) : FG.Order n f x := by
  let g := fun y => Collar.z y ^ n • FG.strip n f y
  have m : Cal.nice g x := ((Collar.nice_z x).pow n).mul j
  have e (y) (hy : Collar.z y ≠ 0) : f y = g y := by
    dsimp only [g]
    rw [FG.strip_of_ne hy, smul_inv_smul₀ (pow_ne_zero _ hy)]
  refine ⟨j, (h.eventually.and m.eventually).mono fun y hy => ?_⟩
  by_cases s : Collar.z y = 0
  · exact FG.side_eq hy.1 hy.2 s.ge (FG.side_pos.mono fun z hz => e z hz.ne')
  · exact e y s

namespace Family

variable [PaletteTheory]

theorem Bulk.source_of_strip {u v : X → LabTen}
    (h : F.Bulk (p - 4*F.k) u) (hp : F.Valid)
    (j : ∀ a ∈ F.dom, Output 0 (v a))
    (e : ∀ a θ x i k, v a θ x i k = FG.strip 4 (fun y => u a θ y i k) x) :
    F.Source (p - 12*F.k) v := by
  refine ⟨fun a ha => readyF_of_output (j a ha), matrix (fun i k => ?_)⟩
  simp only [e]
  rw [show p - 12*F.k = p - 4*F.k - 2*(4:ℕ)*F.k by norm_num; ring]
  apply (h.entry i k).strip hp
  intro a ha θ t w
  have hx : Collar.put t w.1 ∈ kTube := (kTube_iff _).mpr (FG.z_put w.2).ge
  apply FG.Order.vanish _ w.2
  apply order_of_strip (Cal.niceM_zoom.mpr
    (hol_of_smoothT (h.bulk a ha).smoothT θ hx) i k)
  rw [← funext (fun x => e a θ x i k)]
  exact Cal.niceM_zoom.mpr (hol_of_smoothT (j a ha).toSmoothT θ (Trim.shell_full.symm ▸ hx)) i k

namespace Metric

variable [PhasePaletteTheory] [ArcTheory] [KmanTheory] [DetuneTheory]
variable {σ : X → Speed} {g u : X → LabTen}
    (hg : F.Metric σ q g) (hp : F.Valid) (hs : F.Item q σ) (hpos : 0 < q)
    (hc : ∀ a ∈ F.dom, Clean (σ a).ν (g a))

include hg hp hs hpos hc

theorem res_basic : F.Source (0 - 12*F.k) (fun a => Lab.res (σ a).ν (g a)) :=
  (hg.S hp hs hpos).source_of_strip hp
    (fun a ha => DetuneTheory.output_res (hg.ready a ha).toFitG (hc a ha))
    (fun _ => res_by_strip _ _)

theorem linRes (hu : F.Variation σ p u) (hd : ∀ a ∈ F.dom, CleanVar (σ a).ν (g a) (u a)) :
    F.Source (p - 12*F.k) (fun a => Lab.linRes (σ a).ν (g a) (u a)) :=
  (hg.dS hp hs hpos hu.bulk).source_of_strip hp
    (fun a ha => DetuneTheory.output_linRes (hg.ready a ha).toFitG
      (hu.ready a ha).toFitH (hc a ha) (hd a ha))
    (fun _ => linRes_by_strip _ _ _)

end Metric
end Family
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
