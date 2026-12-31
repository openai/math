module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APITube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace

/-!
# Elementary operations on tubes

With finite motions, and helper lemmas about `ess`, `Pos`, `RadBand` etc.

`locus_lemmas` in this file generates `.zero .add .neg .sub .smul .smulK .sum`
for linear predicates. For motions we give linearity as `IsLinearMap`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Pack

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- A predicate describing a `KC`-linear subspace. -/
structure CLocus {A : Type} [AddCommGroup A] [Module KC A] (P : A → Prop) : Prop where
  zero : P 0
  add : ∀ {x y}, P x → P y → P (x+y)
  smul : ∀ {x}, P x → ∀ c : KC, P (c • x)

namespace CLocus

variable {A : Type} [AddCommGroup A] [Module KC A] {P : A → Prop}
  (h : CLocus P) {x y : A}

include h

theorem neg (hx : P x) : P (-x) := by
  simpa only [neg_one_smul] using h.smul hx (-1)

theorem sub (hx : P x) (hy : P y) : P (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add hx (h.neg hy)

theorem smulK [Module K A] [IsScalarTower K KC A] (hx : P x) (c : K) : P (c • x) := by
  simpa only [IsScalarTower.algebraMap_smul] using h.smul hx (algebraMap K KC c)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → A} (hf : ∀ i ∈ s, P (f i)) :
    P (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => h.add) h.zero hf

end CLocus

/- Derive the principal dot-notation lemmas of a linear predicate. Local
macro only, assuming these names for the arguments are fresh. -/

set_option hygiene false in
local macro "locus_lemmas " n:ident ": " P:term " ← " h:term : command =>
  `(namespace $n
    theorem zero : $P 0 := CLocus.zero $h
    theorem add {x y} : $P x → $P y → $P (x+y) := CLocus.add $h
    theorem neg {x} : $P x → $P (-x) := CLocus.neg $h
    theorem sub {x y} : $P x → $P y → $P (x-y) := CLocus.sub $h
    theorem smul {x} : $P x → ∀ c : KC, $P (c • x) := CLocus.smul $h
    theorem smulK {x} : $P x → ∀ c : K, $P (c • x) := CLocus.smulK $h
    theorem sum {ι : Type*} {t : Finset ι} {f : ι → _} :
        (∀ i ∈ t, $P (f i)) → $P (∑ i ∈ t, f i) :=
      CLocus.sum $h
    end $n)

/-! ## General packets -/

theorem ess.locus : CLocus ess where
  zero := ⟨SoftZ.zero, helic.zero⟩
  add hx hy := ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  smul hx c := ⟨hx.1.const_smul c, hx.2.smul c⟩

locus_lemmas ess : ess ← ess.locus

theorem Pos.locus : CLocus Pos where
  zero := ⟨SoftZ.zero, chiral.zero⟩
  add hx hy := ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  smul hx c := ⟨hx.1.const_smul c, hx.2.smul c⟩

locus_lemmas Pos : Pos ← Pos.locus

variable {p p' : ℝ}

-- Pointwise support helpers.

omit [Zoom] in
private theorem support_add {A : Type} [AddZeroClass A] {x y : A} {P : Prop}
    (hx : x ≠ 0 → P) (hy : y ≠ 0 → P) :
    x+y ≠ 0 → P := by
  contrapose!
  intro h
  rw [not_ne_iff.mp (mt hx h), not_ne_iff.mp (mt hy h), add_zero]

private theorem support_smul {A : Type} [Zero A] [SMulZeroClass KC A] {x : A} {P : Prop}
    (hx : x ≠ 0 → P) (c : KC) :
    c • x ≠ 0 → P :=
  fun h => hx fun e => h (by rw [e, smul_zero])

theorem RadBand.locus : CLocus (RadBand p) where
  zero := ⟨PhaseBand.zero, helic.zero, fun _ h => (h rfl).elim⟩
  add hx hy := ⟨hx.band.add hy.band, hx.helic.add hy.helic,
    fun z => support_add (hx.annular z) (hy.annular z)⟩
  smul hx c := ⟨hx.band.const_smul c, hx.helic.smul c,
    fun z => support_smul (hx.annular z) c⟩

locus_lemmas RadBand : RadBand p ← RadBand.locus

theorem RadNice.locus : CLocus RadNice where
  zero := ⟨0, .zero⟩
  add hx hy :=
    let ⟨p, px⟩ := hx
    let ⟨q, py⟩ := hy
    ⟨max p q, (px.mono (le_max_left ..)).add (py.mono (le_max_right ..))⟩
  smul hx c :=
    let ⟨_, px⟩ := hx
    ⟨_, px.smul c⟩

locus_lemmas RadNice : RadNice ← RadNice.locus

open Filter

section

variable {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {P : A → Prop}

omit [Zoom] in
theorem closedPack_of_limZ (h : ∀ y : ℝ → A, (∀ t, P (y t)) → ∀ x, LimZ atTop y x → P x) :
    ClosedPack P := by
  intro x hx
  choose y hy py using hx
  exact h y hy x fun a =>
    (eventually_ge_atTop a).mono fun t ht => (py t).sub_symm.mono ht

omit [Zoom] in
theorem ClosedPack.limZ (h : ClosedPack P) {ι : Type} {l : Filter ι} [l.NeBot] {y : ι → A}
    (hy : ∀ᶠ t in l, P (y t)) {x : A} (hx : LimZ l y x) :
    P x :=
  h fun a =>
    let ⟨_, h₁, h₂⟩ := (hy.and (hx a)).exists
    ⟨_, h₁, h₂.sub_symm⟩

omit [Zoom] in
private theorem support_lim {y : ℝ → A} {x : A} (hx : LimZ atTop y x)
    {R : Prop} (hy : ∀ t, y t ≠ 0 → R) :
    x ≠ 0 → R := by
  contrapose!
  intro h
  exact hx.uniq ((LimZ.const 0).congr (.of_forall fun t =>
    (not_ne_iff.mp (mt (hy t) h)).symm))

end

theorem closed_phaseBand [ArcTheory]
    {A R B S : Type} [Reps A R] [Sub A] [Prices A] [Arcs A] [Reps B S]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S] :
    ClosedPack (PhaseBand p p' : (A → B) → Prop) := by
  refine closedPack_of_limZ fun y hy x hx => ⟨?_, ?_, ?_⟩
  · exact LiftsOn.limit fun a =>
      let ⟨t, ht⟩ := (hx a).exists
      ⟨_, (hy t).lifts, fun z _ => ht.apply z⟩
  · exact fun z => support_lim (hx.apply z) (fun t => (hy t).support z)
  · intro z γ hγ hmem
    exact arc_of_limZ (g := fun t r => y t (γ r))
      (.of_forall fun t => (hy t).hol z hγ hmem) (fun _ _ => hx.apply _)

theorem closed_helic : ClosedPack helic :=
  closedPack_of_limZ fun _ hy _ hx θ z i =>
    ((hx.apply _).apply i).uniq
      (((LimZ.const _).mul ((hx.apply z).apply i)).congr
        (.of_forall fun t => (hy t θ z i).symm))

theorem closed_radBand [ArcTheory] : ClosedPack (RadBand p) :=
  closedPack_of_limZ fun y hy _ hx =>
    ⟨closed_phaseBand.limZ (y := y) (.of_forall fun t => (hy t).band) hx,
      closed_helic.limZ (y := y) (.of_forall fun t => (hy t).helic) hx,
      fun z => support_lim (hx.apply z) (fun t => (hy t).annular z)⟩

/-! ## Tubes -/

variable {s s' : RayRow} {q u : K}

section

variable {a : K} {ω : K → K} {A : Type}

theorem FilmHol.mono [SMul KC A] [Arcs A] {g : Polar → A}
    (h : FilmHol p s a ω g) (le : p ≤ p') :
    FilmHol p' s a ω g :=
  fun z => (h z).mono fun _ hy => ⟨hy.1.mono le, hy.2.mono le⟩

variable [AddCommGroup A] [Module K A] [Module KC A] [IsScalarTower K KC A]
  [Prices A] [Arcs A] [Cart A]

theorem FilmHol.locus : CLocus (FilmHol p s a ω (A := A)) where
  zero := by
    intro z
    simp only [Pi.zero_apply, smul_zero]
    exact Hol.const _
  add hx hy := by
    intro z
    simp only [Pi.add_apply, smul_add]
    exact (hx z).add (hy z)
  smul hx c := by
    intro z
    simp_rw [Pi.smul_apply, smul_comm (KC.phase _) c]
    exact (Hol.const c).smul' (hx z)

locus_lemmas FilmHol : FilmHol p s a ω (A := A) ← FilmHol.locus

end

theorem Tube.locus : CLocus (Tube p s) where
  zero := by
    refine ⟨.zero, ?_, ?_⟩ <;> rw [polar_zero]
    · exact fun _ _ _ h => (h rfl).elim
    · exact .zero
  add hx hy := by
    refine ⟨hx.ess.add hy.ess, ?_, ?_⟩ <;> rw [polar_add]
    · exact fun t φ z => support_add (hx.support t φ z) (hy.support t φ z)
    · exact hx.hol.add hy.hol
  smul hx c := by
    refine ⟨hx.ess.smul c, ?_, ?_⟩ <;> rw [polar_smul]
    · exact fun t φ z => support_smul (hx.support t φ z) c
    · exact hx.hol.smul c

theorem PolarTube.locus : CLocus (PolarTube p s) where
  zero := ⟨LiftsOn.const _, fun _ _ _ _ _ => rfl, fun _ _ _ h => (h rfl).elim, .zero⟩
  add hx hy := ⟨hx.lifts.add hy.lifts,
    fun t φ z _ h => congrArg₂ (· + ·) (hx.periodic t φ z h) (hy.periodic t φ z h),
    fun t φ z => support_add (hx.support t φ z) (hy.support t φ z), hx.hol.add hy.hol⟩
  smul hx c := ⟨(LiftsOn.const c).smul hx.lifts,
    fun t φ z _ h => congrArg (c • ·) (hx.periodic t φ z h),
    fun t φ z => support_smul (hx.support t φ z) c, hx.hol.smul c⟩

theorem ScreenTube.locus : CLocus (ScreenTube p s) where
  zero := ⟨LiftsOn.const _, fun _ _ _ _ _ => rfl, fun _ _ _ h => (h rfl).elim, .zero⟩
  add hx hy := ⟨hx.lifts.add hy.lifts,
    fun t φ z _ h => congrArg₂ (· + ·) (hx.periodic t φ z h) (hy.periodic t φ z h),
    fun t φ z => support_add (hx.support t φ z) (hy.support t φ z), hx.hol.add hy.hol⟩
  smul hx c := ⟨(LiftsOn.const c).smul hx.lifts,
    fun t φ z _ h => congrArg (c • ·) (hx.periodic t φ z h),
    fun t φ z => support_smul (hx.support t φ z) c, hx.hol.smul c⟩

theorem WallTube.locus : CLocus (WallTube q u p s) where
  zero := ⟨LiftsOn.const _, fun _ _ _ h => (h rfl).elim, FilmHol.zero⟩
  add hx hy := ⟨hx.lifts.add hy.lifts,
    fun t φ z => support_add (hx.support t φ z) (hy.support t φ z), hx.hol.add hy.hol⟩
  smul hx c := ⟨(LiftsOn.const c).smul hx.lifts,
    fun t φ z => support_smul (hx.support t φ z) c, hx.hol.smul c⟩

locus_lemmas Tube : Tube p s ← Tube.locus
locus_lemmas PolarTube : PolarTube p s ← PolarTube.locus
locus_lemmas ScreenTube : ScreenTube p s ← ScreenTube.locus
locus_lemmas WallTube : WallTube q u p s ← WallTube.locus

private theorem price_pair_mono {a b : K} (h : Price (-p) a ∧ Price (-p) b) (le : p ≤ p') :
    Price (-p') a ∧ Price (-p') b :=
  ⟨h.1.mono (neg_le_neg le), h.2.mono (neg_le_neg le)⟩

theorem Tube.mono {x : Rad} (hx : Tube p s x) (le : p ≤ p') :
    Tube p' s x :=
  ⟨hx.ess, fun t φ z h => price_pair_mono (hx.support t φ z h) le, hx.hol.mono le⟩

theorem PolarTube.mono {x : Film} (hx : PolarTube p s x) (le : p ≤ p') :
    PolarTube p' s x :=
  ⟨hx.lifts, hx.periodic, fun t φ z h => price_pair_mono (hx.support t φ z h) le, hx.hol.mono le⟩

theorem ScreenTube.mono {x : Film} (hx : ScreenTube p s x) (le : p ≤ p') :
    ScreenTube p' s x :=
  ⟨hx.lifts, hx.periodic, fun t φ z h => price_pair_mono (hx.support t φ z h) le, hx.hol.mono le⟩

theorem WallTube.mono {x : K → KS2 → KC} (hx : WallTube q u p s x) (le : p ≤ p') :
    WallTube q u p' s x :=
  ⟨hx.lifts, fun t φ z h => price_pair_mono (hx.support t φ z h) le, hx.hol.mono le⟩

/-! ## Blends -/

section

variable {A : Type} [AddCommGroup A] {P Q : A → Prop} {x : A}

omit [Zoom] in
theorem Blend.left (h : P x) (g : Q 0) : Blend P Q x :=
  ⟨_, _, h, g, (add_zero _).symm⟩

omit [Zoom] in
theorem Blend.right (g : P 0) (h : Q x) : Blend P Q x :=
  ⟨_, _, g, h, (zero_add _).symm⟩

omit [Zoom] in
theorem Blend.mono_pred {P' Q' : A → Prop} (h : Blend P Q x)
    (hP : ∀ ⦃x⦄, P x → P' x) (hQ : ∀ ⦃x⦄, Q x → Q' x) :
    Blend P' Q' x :=
  let ⟨_, _, ha, hb, e⟩ := h
  ⟨_, _, hP ha, hQ hb, e⟩

omit [Zoom] in
theorem Blend.symm (h : Blend P Q x) : Blend Q P x :=
  let ⟨_, _, ha, hb, e⟩ := h
  ⟨_, _, hb, ha, e.trans (add_comm ..)⟩

theorem CLocus.blend [Module KC A] (hp : CLocus P) (hq : CLocus Q) :
    CLocus (Blend P Q) where
  zero := Blend.left hp.zero hq.zero
  add := by
    rintro _ _ ⟨_, _, ha, hb, rfl⟩ ⟨_, _, ha', hb', rfl⟩
    exact ⟨_, _, hp.add ha ha', hq.add hb hb', add_add_add_comm ..⟩
  smul hx c := hx.map (c • ·) (fun _ ha => hp.smul ha c)
    (fun _ hb => hq.smul hb c) (fun _ _ _ _ => smul_add ..)

end

theorem BlendTube.locus : CLocus (BlendTube p s s') :=
  Tube.locus.blend Tube.locus

theorem BlendWall.locus : CLocus (BlendWall q u p s s') :=
  have h := (WallTube.locus (q := q) (u := u) (p := p) (s := s)).blend
    (WallTube.locus (q := q) (u := u) (p := p) (s := s'))
  ⟨h.zero, fun hx hy => h.add hx hy, fun hx => h.smul hx⟩

locus_lemmas BlendTube : BlendTube p s s' ← BlendTube.locus
locus_lemmas BlendWall : BlendWall q u p s s' ← BlendWall.locus

theorem BlendTube.mono {x : Rad} (hx : BlendTube p s s' x) (le : p ≤ p') :
    BlendTube p' s s' x :=
  hx.mono_pred (fun _ ha => ha.mono le) (fun _ hb => hb.mono le)

theorem BlendWall.mono {x : KCyl → KC} (hx : BlendWall q u p s s' x) (le : p ≤ p') :
    BlendWall q u p' s s' x := by
  unfold BlendWall at *
  exact hx.mono_pred (fun _ ha => ha.mono le) (fun _ hb => hb.mono le)

theorem BlendTube.rad [TubeTheory] {x : Rad} (hx : BlendTube p s s' x) (hs : RowPair p s s') :
    RadBand p x := by
  obtain ⟨_, _, ha, hb, rfl⟩ := hx
  exact (ha.rad hs.fst).add (hb.rad hs.snd)

/-! ## Finite motions

Linearity (`.map_add`, `.map_smul` etc). Actual representation laws,
see also `TubeTheory` and `helic.rflip_rflip`.
-/

theorem rflip_linear : IsLinearMap KC rflip :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem rspin_linear (r : KS3) : IsLinearMap KC (rspin r) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem rshift_linear (t : K) : IsLinearMap KC (rshift t) where
  map_add _ _ := funext fun _ => smul_add _ _ _
  map_smul c x := funext fun z => smul_comm (KC.phase (t * erg z)) c (x z)

theorem rdil_linear (a : K) : IsLinearMap KC (rdil a) where
  map_add _ _ := funext fun _ => smul_add _ _ _
  map_smul c x := funext fun z => smul_comm a c (x (K.sqrt a • z))

theorem rshift_zero (x : Rad) : rshift 0 x = x := by
  funext z
  rw [rshift, zero_mul, KC.phase_zero, one_smul]

theorem rshift_add (t t' : K) (x : Rad) :
    rshift (t+t') x = rshift t (rshift t' x) := by
  funext z
  rw [rshift, add_mul, KC.phase_add, mul_smul]
  rfl

theorem rdil_one (x : Rad) : rdil 1 x = x := by
  funext z
  rw [rdil, K.sqrt_one, one_smul, one_smul]

theorem rdil_mul {a : K} (ha : 0 ≤ a) (b : K) (x : Rad) :
    rdil (a*b) x = rdil a (rdil b x) := by
  funext z
  rw [rdil, K.sqrt_mul ha, mul_smul, mul_smul, smul_comm (K.sqrt a)]
  rfl

theorem erg_smul (t : K) (z : Sp) : erg (t • z) = t^2 * erg z := by
  rw [erg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, erg]
  ring

theorem rdil_rshift {a : K} (ha : 0 ≤ a) (t : K) (x : Rad) :
    rdil a (rshift t x) = rshift (a*t) (rdil a x) := by
  funext z
  rw [rdil, rshift, erg_smul, K.sq_sqrt ha, ← mul_assoc, mul_comm t a, smul_comm]
  rfl

/-! ## Liftability of motions -/

section

open Matrix

def realSpin (r : S3) (z : V 4) : V 4 :=
  Spin.asReal (Spin.qmat r.val *ᵥ Spin.asSpin z)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads.packSpin
    {r : KS3} {z : Sp} {a : Ultra.Hy S3} {x : Ultra.Hy (V 4)}
    (hr : Reads r a) (hz : Reads z x) :
    Reads (spin r z) (realSpin a x) :=
  (hr.ksph_val.qmat.mulVec hz.asSpin).asReal

theorem lifts_spin : Lifts (Function.uncurry spin) :=
  ⟨fun p => realSpin p.1 p.2, fun _ _ _ h => h.fst.packSpin h.snd⟩

theorem lifts_antip : Lifts antip :=
  ⟨fun z => Spin.asReal (arr2 (conj (Spin.asSpin z 1)) (-conj (Spin.asSpin z 0))), by
    intro z _ w h
    apply Reads.asReal
    intro i
    fin_cases i
    · exact (h.asSpin.apply 1).conj
    · exact (h.asSpin.apply 0).conj.neg⟩

theorem lifts_erg : Lifts erg := by
  have hh : Lifts (fun z : Sp => z ⬝ᵥ z) :=
    .sum fun i _ => (LiftsOn.id.apply i).mul (LiftsOn.id.apply i)
  exact hh.div (.const 4) (by intros; norm_num)

variable {A R : Type} [Reps A R] {U : Set A} {x : A → Rad}

theorem lifts_rflip (hx : LiftPacket x U) :
    LiftPacket (fun t => rflip (x t)) U := by
  have ha : LiftsOn (fun p : A × Sp => x p.1 (antip p.2)) (Prod.fst ⁻¹' U) :=
    hx.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.post lifts_antip)) (fun _ h => h)
  exact .pi fun j => ha.apply j.rev

theorem lifts_rshift {q : A → K} (hq : LiftsOn q U) (hx : LiftPacket x U) :
    LiftPacket (fun t => rshift (q t) (x t)) U := by
  have ha : LiftsOn (fun p : A × Sp => q p.1) (Prod.fst ⁻¹' U) :=
    hq.comp LiftsOn.id.fst fun _ h => h
  exact (ha.mul (LiftsOn.id.snd.post lifts_erg)).phase.smul hx

theorem lifts_rdil {a : A → K} (ha : LiftsOn a U) (hx : LiftPacket x U) :
    LiftPacket (fun t => rdil (a t) (x t)) U := by
  have hb : LiftsOn (fun p : A × Sp => a p.1) (Prod.fst ⁻¹' U) :=
    ha.comp LiftsOn.id.fst fun _ h => h
  exact hb.smul (hx.comp (LiftsOn.id.fst.pair (hb.sqrt.smul LiftsOn.id.snd)) (fun _ h => h))

theorem lifts_rspin {r : A → KS3} (hr : LiftsOn r U) (hx : LiftPacket x U) :
    LiftPacket (fun t => rspin (r t) (x t)) U := by
  have li : Lifts (fun b : KS3 => b⁻¹) :=
    ⟨fun b => b⁻¹, fun _ _ _ h => h.ks3_inv⟩
  have ha : LiftsOn (fun p : A × Sp => (r p.1)⁻¹) (Prod.fst ⁻¹' U) :=
    (hr.post li).comp LiftsOn.id.fst fun _ h => h
  exact hx.comp (LiftsOn.id.fst.pair ((ha.pair LiftsOn.id.snd).post lifts_spin)) (fun _ h => h)

end

/-! ## Row parameters -/

namespace RowGood

variable (hs : RowGood p s)
include hs

theorem neF (φ : K) : s.F φ ≠ 0 := (hs.positive φ).ne'

theorem scale : ∃ r : ℝ, p < 2*r ∧ r ≤ p ∧ ExactPrice (-2*r) (s.F 0) := by
  obtain ⟨e, he⟩ := exists_exact (hs.neF 0)
  have h₁ := hs.upper.le he.low
  have h₂ := hs.lower.lt he.inv.low
  exact ⟨-e/2, by linarith, by linarith, by rwa [show -2 * (-e/2) = e by ring]⟩

theorem width_pos : 0 < p := by
  obtain ⟨_, h₁, h₂, -⟩ := hs.scale
  linarith

theorem exactF {e : ℝ} (h : ExactPrice e (s.F 0)) (φ : K) :
    ExactPrice e (s.F φ) := by
  simpa only [zero_add, div_mul_cancel₀ _ (hs.neF 0)] using (hs.sizeF φ).mul h

theorem priceF {e : ℝ} (h : Price e (s.F 0)) (φ : K) :
    Price e (s.F φ) := by
  simpa only [zero_add, div_mul_cancel₀ _ (hs.neF 0)] using (hs.sizeF φ).price.mul h

theorem priceG {e : ℝ} (h : Price e (s.F 0)) (φ : K) :
    Price e (s.G φ) := by
  simpa only [zero_add, div_mul_cancel₀ _ (hs.neF 0)] using (hs.sizeG φ).mul h

theorem rotate (r : KS3) : RowGood p (s.rotate r) :=
  {hs with}

theorem shift {t : K} (ht : Price 0 t) : RowGood p (s.shift t) :=
  {hs with time := ht.add hs.time}

theorem dilate {a : K} (ha : 0 < a) (pa : ExactPrice 0 a) :
    RowGood p (s.dilate a) where
  time := (pa.price.mul hs.time).mono (le_of_eq (zero_add _).symm)
  positive φ := div_pos (hs.positive φ) ha
  upper := (hs.upper.div pa.low).mono (le_of_eq (sub_zero _).symm)
  lower := by
    simpa only [RayRow.dilate, div_eq_mul_inv, mul_inv, inv_inv, add_zero]
      using hs.lower.mul_price pa.price
  sizeF φ := by simpa only [RayRow.dilate, div_div_div_cancel_right₀ ha.ne'] using hs.sizeF φ
  sizeG φ := by
    simpa only [RayRow.dilate, div_div_eq_mul_div, add_zero, div_mul_eq_mul_div]
      using (hs.sizeG φ).mul pa.price
  oscF h := by
    simpa only [RayRow.dilate, ← sub_div, sub_zero] using (hs.oscF h).div pa.low
  oscG := hs.oscG
  periodF φ _ h := congrArg (· / a) (hs.periodF φ h)
  periodG := hs.periodG

theorem reframe (θ : K) : RowGood p (s.reframe θ) := by
  obtain ⟨r, hr, _, he⟩ := hs.scale
  have slide (a b : K) : a+b+θ = a+θ+b := add_right_comm ..
  have slidePrice {a b : K} (h : Price p (a-b)) : Price p (a+θ-(b+θ)) := by simpa using h
  exact
    { time := hs.time
      positive := fun _ => hs.positive _
      upper := hs.priceF hs.upper _
      lower := (hs.exactF he _).inv.price.high (by linarith)
      sizeF := fun _ => by
        simpa only [RayRow.reframe, sub_self] using
          (hs.exactF he (_+θ)).div (hs.exactF he (0+θ))
      sizeG := fun φ => by
        simpa only [RayRow.reframe, sub_self] using
          (hs.priceG he.price (φ+θ)).div (hs.exactF he (0+θ)).low
      oscF := fun h => hs.oscF (slidePrice h)
      oscG := fun h => hs.oscG (slidePrice h)
      periodF := fun φ _ h => (congrArg _ (slide ..)).trans (hs.periodF (φ+θ) h)
      periodG := fun φ _ h => (congrArg _ (slide ..)).trans (hs.periodG (φ+θ) h) }

end RowGood

namespace RowPair

variable (h : RowPair p s s')
include h

theorem symm : RowPair p s' s := by
  refine ⟨h.snd, h.fst, h.frame.symm, h.gap.imp Eq.symm (fun he => ?_)⟩
  rw [← neg_sub]
  exact he.neg

theorem rotate (r : KS3) : RowPair p (s.rotate r) (s'.rotate r) :=
  ⟨h.fst.rotate r, h.snd.rotate r, congrArg (r * ·) h.frame,
    h.gap.imp (congrArg (RayRow.rotate · r)) id⟩

theorem shift {t : K} (ht : Price 0 t) : RowPair p (s.shift t) (s'.shift t) :=
  ⟨h.fst.shift ht, h.snd.shift ht, h.frame,
    h.gap.imp (congrArg (RayRow.shift · t)) (by simp [RayRow.shift])⟩

theorem dilate {a : K} (ha : 0 < a) (pa : ExactPrice 0 a) :
    RowPair p (s.dilate a) (s'.dilate a) :=
  ⟨h.fst.dilate ha pa, h.snd.dilate ha pa, h.frame,
    h.gap.imp (congrArg (RayRow.dilate · a)) fun g => by
      simpa only [RayRow.dilate, ← mul_sub, zero_add] using pa.mul g⟩

theorem reframe (θ : K) : RowPair p (s.reframe θ) (s'.reframe θ) :=
  ⟨h.fst.reframe θ, h.snd.reframe θ, congrArg (· * KS3.az θ) h.frame,
    h.gap.imp (congrArg (RayRow.reframe · θ)) id⟩

end RowPair

theorem RowNear.rotate {r : KS3} (pr : Price p (s.r.1 - (r*s.r).1)) :
    RowNear p s (s.rotate r) := by
  refine ⟨pr, ?_, ?_, ?_⟩ <;> simp [RayRow.rotate]

theorem RowGood.near_shift (hs : RowGood p s) {t : K} (ht : Price p t) :
    RowNear p s (s.shift t) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [RayRow.shift]
  exact (hs.upper.mul ht).mono (by linarith)

theorem dilation_unit {a : K} (ha : High 0 (a-1)) :
    0 < a ∧ ExactPrice 0 a := by
  have habs := ha.abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at habs
  exact ⟨by linarith [habs.1], by simpa using ExactPrice.one.add ha⟩

theorem RowGood.near_dilate (hs : RowGood p s) {a : K} (ha : Price p (a-1)) :
    RowNear p s (s.dilate a) := by
  obtain ⟨ap, pa⟩ := dilation_unit (ha.high hs.width_pos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [RayRow.dilate]
  · change Price _ (_ * (s.τ - a * s.τ))
    rw [show s.τ - a * s.τ = -((a-1)*s.τ) by ring]
    exact (hs.upper.mul (ha.mul hs.time).neg).mono (by linarith)
  · intro φ
    change Price _ (s.F φ - s.F φ / a)
    rw [sub_div' ap.ne', ← mul_one (s.F φ), mul_assoc, one_mul, ← mul_sub]
    exact (((hs.priceF hs.upper φ).mul ha).div pa.low).mono (by linarith)
  · simp [RayRow.dilate]

section

variable [TubeTheory] {x : Rad}

theorem Tube.rspin_same (hx : Tube p s x) (hs : RowGood p s)
    {r : KS3} (pr : Price p (s.r.1 - (r*s.r).1)) :
    Tube p s (Pack.rspin r x) := by
  rw [tube_eq_of_near hs (hs.rotate r) (.rotate pr)]
  exact hx.rspin hs r

theorem Tube.rshift_same (hx : Tube p s x) (hs : RowGood p s) {t : K} (ht : Price p t) :
    Tube p s (Pack.rshift t x) := by
  rw [tube_eq_of_near hs (hs.shift (ht.mono hs.width_pos.le)) (hs.near_shift ht)]
  exact hx.rshift hs t

theorem Tube.rdil_same (hx : Tube p s x) (hs : RowGood p s) {a : K} (ha : Price p (a-1)) :
    Tube p s (Pack.rdil a x) := by
  obtain ⟨ap, pa⟩ := dilation_unit (ha.high hs.width_pos)
  rw [tube_eq_of_near hs (hs.dilate ap pa) (hs.near_dilate ha)]
  exact hx.rdil hs ap pa

end

end Pack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
