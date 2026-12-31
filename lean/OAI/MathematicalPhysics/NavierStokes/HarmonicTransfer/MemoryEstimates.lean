module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped FastPack

/-- Fiberwise label weight. Includes symmetry (e.g. to also handle conjugation). -/
structure LWeight where
  w : Label → ℝ
  nonneg : ∀ i, 0 ≤ w i
  le : ∀ i, w i ≤ 1
  zero : w 0 = 1
  mul : ∀ i j, w i * w j ≤ w (i + j)
  neg : ∀ i, w (-i) = w i

namespace LWeight
open Classical

set_option backward.isDefEq.respectTransparency false in
def low : LWeight where
  w i := if Label.low i then 1 else 0
  nonneg _ := by split <;> simp
  le _ := by split <;> simp
  zero := by simp [Label.low]
  mul i j := by
    simp only [Label.low, map_add]
    split_ifs with h₁ h₂ h₃
    all_goals try simp
    simp [h₁, h₂] at h₃
  neg _ := by simp [Label.low]

end LWeight

variable [Scale]
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

section Basic
variable (X) in
/-- Test data at a point. The probe takes the test point of its own space
to `x`; `allow` specifies any additional jet bounds on this probe, using
the given set of directions. -/
structure Key where
  x : X
  weight : LWeight
  phase : X → 𝓡
  reg : RegularAt phase x
  allow : ∀ {E : Type} {E₀ : ℕ → Type}
    [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E],
    Set E → (E → X) → E → Prop

namespace Key

variable (k : Key X)

/-- Jet bound along all admissible probes. -/
structure Sees (f : X → Y) (a : ℝ) : Prop where
  reg : RegularAt f k.x
  norm : ‖f k.x‖ ≤ a
  jet : ∀ {E : Type} {E₀ : ℕ → Type}
    [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    [FiniteDimensional 𝓡 E] {P : Set E} {g : E → X} {u : E},
    0 ∈ P → RegularAt g u → g u = k.x → k.allow P g u →
      JetBound P (fun e => f (g e)) u a

/-- Demodulation. -/
def dem (i : Label) (f : X → 𝓒) (x : X) : 𝓒 :=
  wave (-(Label.ω i * k.phase x)) * f x

/-- Box condition: pay plain (low only) rates in given directions.
Take a set of directions containing zero. -/
def box (P : Set X) (x : X) : Key X where
  x := x
  weight := .low
  phase _ := 0
  reg := .const _
  allow D g u := PositiveOrderJetBound D g u P

end Key

namespace Packet

/-- Packet symbol estimate. -/
structure Pays {b : Tile X} (k : Key X) (f : Packet b) (a : ℝ) : Prop where
  mem : k.x ∈ b.dom
  sees : ∀ i, k.Sees (k.dem i (f i)) (a * k.weight.w i)

end Packet

variable {k : Key X} {P : Set X} {x : X} {a c : ℝ}

namespace Key

@[simp] theorem norm_dem (i : Label) (f : X → 𝓒) : ‖k.dem i f x‖ = ‖f x‖ := by
  simp [dem]

theorem dem_box (i : Label) (f : X → 𝓒) : (box P x).dem i f = f := by
  ext; simp [dem, box]

namespace Sees

variable {g : X → Y}

theorem nonneg (h : k.Sees g a) : 0 ≤ a := (norm_nonneg _).trans h.norm

theorem mono (h : k.Sees g a) (hac : a ≤ c) : k.Sees g c where
  reg := h.reg
  norm := h.norm.trans hac
  jet hP hr hx hh := (h.jet hP hr hx hh).mono hac

variable [ModelVectorSpace X X₀]

theorem box [ModelVectorSpace Y Y₀] (h : JetBound P g x a) : (box P x).Sees g a where
  reg := h.reg
  norm := h.norm
  jet _ _ he ha := (show JetBound _ _ _ _ by rw [he]; exact h).comp ha

theorem cjet [FiniteDimensional 𝓡 X]
    (h : (Key.box P x).Sees g a) (hP : 0 ∈ P) : JetBound P g x a :=
  h.jet hP .id rfl (PositiveOrderJetBound.id hP subset_rfl)

end Sees
end Key

namespace Packet.Pays

variable {b : Tile X} {f : Packet b}

theorem mono (h : Pays k f a) (hac : a ≤ c) : Pays k f c :=
  ⟨h.mem, fun i => (h.sees i).mono <|
    mul_le_mul_of_nonneg_right hac (k.weight.nonneg _)⟩

theorem nonneg (h : Pays k f a) : 0 ≤ a := by
  simpa only [k.weight.zero, mul_one] using (h.sees 0).nonneg

theorem weight (h : Pays k f a) (i : Label) : ‖f i k.x‖ ≤ a * k.weight.w i := by
  simpa using (h.sees i).norm

theorem norm (h : Pays k f a) (i : Label) : ‖f i k.x‖ ≤ a :=
  (h.weight i).trans (mul_le_of_le_one_right h.nonneg (k.weight.le i))

theorem ev (h : Pays k f a) : ‖ev k.x f‖ ≤ a := Pack.norm_le h.norm

open Classical

set_option backward.isDefEq.respectTransparency false in
private theorem w_box (i : Label) :
    a * (Key.box P x).weight.w i = if Label.low i then a else 0 := by
  simp [Key.box, LWeight.low]

theorem box (hx : x ∈ b.dom)
    (h : ∀ i, JetBound P (f i) x (if Label.low i then a else 0)) :
    Pays (.box P x) f a := by
  let := b.model
  refine ⟨hx, fun i => ?_⟩
  rw [Key.dem_box, w_box]
  exact Key.Sees.box (h i)

theorem cjet (h : Pays (.box P x) f a) (hP : 0 ∈ P) (i : Label) :
    JetBound P (f i) x (if Label.low i then a else 0) := by
  let := b.model
  let := b.finite
  simpa only [Key.dem_box, w_box] using (h.sees i).cjet hP

end Packet.Pays

end Basic

/-! ### Closure and algebra

For closure, we first show how to pull jet limits through any fixed probe and
regular demodulator. See also `Lane.lean` for another kind of jet limit.
-/

open Filter Topology

variable {b : Tile X}

variable {ι : Type*}

/-- Jet convergence for regular germs at a fixed point. -/
structure JetLimit (l : Filter ι) (x : X) (f : ι → X → 𝓒) (g : X → 𝓒) : Prop where
  terms : ∀ i, RegularAt (f i) x
  reg : RegularAt g x
  tendsto : ∀ vs, Tendsto (fun i => cds univ vs (f i) x) l (𝓝 (cds univ vs g x))

namespace JetLimit
variable {l : Filter ι} {x : X} {f : ι → X → 𝓒} {g : X → 𝓒}

theorem fld (hx : x ∈ b.dom) {f : ι → TrigonometricField b}
    {g : TrigonometricField b} (hf : Tendsto f l (𝓝 g)) :
    JetLimit l x (fun i => ⇑(f i)) g := by
  refine ⟨fun _ => (TrigonometricField.jet _ hx).reg, (g.jet hx).reg, fun vs => ?_⟩
  simp only [← TrigonometricField.pds_apply _ _ hx]
  exact (((TrigonometricField.continuous_apply x).comp
    (TrigonometricField.pds vs).continuous).tendsto g).comp hf

theorem dir (hf : JetLimit l x f g) (v : X) :
    JetLimit l x (fun i => dirDerivWithin univ v (f i)) (dirDerivWithin univ v g) := by
  refine ⟨fun i => (hf.terms i).cd _, hf.reg.cd _, fun vs => ?_⟩
  simpa only [cds_append, cds_singleton] using hf.tendsto (vs ++ [v])

/-- Continuity after fixed regular coordinate change and multiplier;
by repeated product and chain rules. -/
theorem pull [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] {p : Y → X} {h : Y → 𝓒} {u : Y}
    (hf : JetLimit l (p u) f g) (hp : RegularAt p u) (hh : RegularAt h u) :
    JetLimit l u (fun i y => h y * f i (p y)) (fun y => h y * g (p y)) := by
  refine ⟨fun i => hh.mul ((hf.terms i).comp hp), hh.mul (hf.reg.comp hp), fun vs => ?_⟩
  induction vs using List.reverseRecOn generalizing f g h with
  | nil => exact tendsto_const_nhds.mul (hf.tendsto [])
  | append_singleton vs v ih =>
    let e := Module.finBasis 𝓡 X
    let c i y := e.repr (dirDerivWithin univ v p y) i
    have hc i : RegularAt (c i) u :=
      (hp.cd v).clm ((e.coord i).toContinuousLinearMap)
    let s i y : 𝓒 := h y * (c i y : 𝓒)
    have hs i : RegularAt (s i) u := hh.mul (hc i).ofReal
    have H (q : X → 𝓒) (hq : RegularAt q (p u)) :
        cds univ (vs ++ [v]) (fun y => h y * q (p y)) u =
        cds univ vs (fun y => dirDerivWithin univ v h y * q (p y)) u +
          ∑ i, cds univ vs (fun y => s i y * dirDerivWithin univ (e i) q (p y)) u := by
      have hr i := (hs i).mul ((hq.cd (e i)).comp hp)
      rw [← cds_sum (fun i _ => (hr i).cdr),
        ← ((hh.cd v).mul (hq.comp hp)).cdr.cds_add (RegularAt.sum (fun i _ => hr i)).cdr,
        cds_append, cds_singleton]
      apply cds_congr_nhds
      filter_upwards [hp.eventually, hh.eventually,
        hp.diff.continuousAt.eventually hq.eventually] with y hpy hhy hqy
      rw [hhy.cdr.dirDerivWithin_mul (hqy.comp hpy).cdr,
        hqy.cdr.dirDerivWithin_comp hpy.cdr (mapsTo_univ ..)]
      congr 1
      have eq : dirDerivWithin univ (dirDerivWithin univ v p y) q (p y) =
          ∑ i, c i y • dirDerivWithin univ (e i) q (p y) := by
        rw [← e.sum_repr (dirDerivWithin univ v p y)]
        simp only [dirDerivWithin, map_sum, map_smul, c]
      rw [eq, Finset.mul_sum]
      simp only [Algebra.smul_def, ← mul_assoc, s]
    simp only [H _ hf.reg, H _ (hf.terms _)]
    exact (ih hf (hh.cd v)).add (tendsto_finsetSum Finset.univ
      fun i _ => ih (hf.dir (e i)) (hs i))

end JetLimit

variable {k : Key X} {A B : ℝ}

namespace Key

namespace Sees

section

variable {f g : X → Y}

theorem congr (hf : k.Sees f A) (h : g =ᶠ[𝓝 k.x] f) : k.Sees g A where
  reg := hf.reg.congr h
  norm := h.self_of_nhds ▸ hf.norm
  jet hp hr hx ha :=
    (hf.jet hp hr hx ha).congr (h.comp_tendsto (hx ▸ hr.diff.continuousAt))

theorem const (c : Y) : k.Sees (fun _ => c) ‖c‖ where
  reg := .const c
  norm := le_rfl
  jet _ _ _ _ := .const c

theorem zero : k.Sees (fun _ => (0 : Y)) 0 := by simpa using const (k := k) (0 : Y)

variable [ModelVectorSpace Y Y₀]

theorem neg (hf : k.Sees f A) : k.Sees (fun x => -f x) A where
  reg := hf.reg.neg
  norm := by simpa using hf.norm
  jet p r x h := (hf.jet p r x h).neg

theorem add (hf : k.Sees f A) (hg : k.Sees g B) :
    k.Sees (fun x => f x + g x) (max A B) where
  reg := hf.reg.add hg.reg
  norm := (((JetBound.const (P := ∅) (x := k.x) _).add (.const _)).mono
    (max_le_max hf.norm hg.norm)).norm
  jet p r x h := (hf.jet p r x h).add (hg.jet p r x h)

theorem sub (hf : k.Sees f A) (hg : k.Sees g B) :
    k.Sees (fun x => f x - g x) (max A B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end

theorem mul {𝕜 : Type} [RCLike 𝕜] {f g : X → Col 𝕜} (hf : k.Sees f A) (hg : k.Sees g B) :
    k.Sees (fun x => f x * g x) (A * B) where
  reg := hf.reg.mul hg.reg
  norm := norm_mul_le_of_le hf.norm hg.norm
  jet p r x h := (hf.jet p r x h).mul (hg.jet p r x h)

end Sees

theorem reg_demFactor (k : Key X) (i : Label) :
    RegularAt (fun x => wave (-(Label.ω i * k.phase x))) k.x :=
  ((RegularAt.const _).mul k.reg).neg.wave

@[simp] theorem dem_zero_label (g : X → 𝓒) : k.dem 0 g = g := by
  funext x; simp [dem]

@[simp] theorem dem_low {i : Label} (h : Label.low i) (g : X → 𝓒) :
    k.dem i g = g := by
  have hw : Label.ω i = 0 := show TL.ω (Label.tl i) = 0 from h ▸ map_zero _
  funext x
  simp [dem, hw]

theorem sees_limit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] {ι : Type*}
    {l : Filter ι} [l.NeBot] {f : ι → X → 𝓒} {g : X → 𝓒} {i : Label}
    (hg : JetLimit l k.x f g)
    (hf : ∀ᶠ n in l, k.Sees (k.dem i (f n)) A) : k.Sees (k.dem i g) A := by
  have hr : RegularAt (k.dem i g) k.x := (reg_demFactor k i).mul hg.reg
  refine ⟨hr, ?_, ?_⟩
  · rw [norm_dem]
    exact le_of_tendsto (hg.tendsto []).norm (hf.mono fun n h =>
      by simpa [cds_nil] using h.norm)
  · intro _ _ _ _ _ _ _ P w u hp hw he ha
    refine ⟨(he ▸ hr : RegularAt _ (w u)).comp hw, fun vs hv => ?_⟩
    have h₁ := (he ▸ hg : JetLimit l (w u) f g).pull hw
      ((he ▸ reg_demFactor k i : RegularAt _ (w u)).comp hw)
    exact le_of_tendsto (h₁.tendsto vs).norm (hf.mono
      fun n h => (h.jet hp hw he ha).bound vs hv)

/-- Testing a single coefficient. -/
def Test (k : Key X) (i : Label) (g : TrigonometricField b) (A : ℝ) : Prop :=
  k.Sees (k.dem i g) A

namespace Test

variable {i j : Label} {g h : TrigonometricField b}

theorem nonneg (hg : k.Test i g A) : 0 ≤ A := Sees.nonneg hg

theorem mono (hg : k.Test i g A) (hle : A ≤ B) : k.Test i g B :=
  Sees.mono hg hle

theorem cong (hg : k.Test i g A) (hh : ⇑h =ᶠ[𝓝 k.x] g) : k.Test i h A :=
  Sees.congr hg (EventuallyEq.rfl.mul hh)

theorem zero : k.Test i (0 : TrigonometricField b) 0 :=
  Sees.zero.congr (Eventually.of_forall fun _ => mul_zero _)

theorem add (hg : k.Test i g A) (hh : k.Test i h B) : k.Test i (g + h) (max A B) :=
  (Sees.add hg hh).congr (Eventually.of_forall fun _ => mul_add ..)

theorem neg (hg : k.Test i g A) : k.Test i (-g) A :=
  (Sees.neg hg).congr (Eventually.of_forall fun _ => mul_neg ..)

theorem mul (hg : k.Test i g A) (hh : k.Test j h B) : k.Test (i + j) (g * h) (A * B) :=
  (Sees.mul hg hh).congr <| Eventually.of_forall fun x => by
    beta_reduce
    rw [dem, dem, dem, map_add, add_mul, neg_add, wave_add, TrigonometricField.mul_apply]
    exact mul_mul_mul_comm ..

theorem smul (hg : k.Test i g A) (c : 𝓒) : k.Test i (c • g) (‖c‖ * A) :=
  (Sees.mul (.const c) hg).congr (Eventually.of_forall fun _ => mul_left_comm ..)

theorem limit {ι : Type*} {f : ι → TrigonometricField b} {l : Filter ι} [l.NeBot]
    (hx : k.x ∈ b.dom)
    (ht : Tendsto f l (𝓝 g)) (hf : ∀ᶠ n in l, k.Test i (f n) A) : k.Test i g A := by
  let := b.model; let := b.finite
  exact sees_limit (JetLimit.fld hx ht) hf

theorem sum {ι : Type*} (hA : 0 ≤ A) (s : Finset ι) {f : ι → TrigonometricField b}
    (hf : ∀ j ∈ s, k.Test i (f j) A) :
    k.Test i (∑ j ∈ s, f j) A := by
  exact Finset.sum_induction _ (fun g => k.Test i g A)
    (fun _ _ h₁ h₂ => (h₁.add h₂).mono (max_le le_rfl le_rfl)) (zero.mono hA) hf

theorem tsum {ι : Type*} (hx : k.x ∈ b.dom) (hA : 0 ≤ A) {f : ι → TrigonometricField b}
    (hf : ∀ j, k.Test i (f j) A) :
    k.Test i (∑' j, f j) A := by
  by_cases h : Summable f
  · exact limit hx h.hasSum (Eventually.of_forall fun s => sum hA s (fun j _ => hf j))
  rw [tsum_eq_zero_of_not_summable h]
  exact zero.mono hA

end Test
end Key

namespace Packet.Pays

variable {f g : Packet b}

theorem test (h : Pays k f A) (i) : k.Test i (f i) (A * k.weight.w i) := h.sees i

theorem zero (hx : k.x ∈ b.dom) : Pays k (0 : Packet b) 0 :=
  ⟨hx, fun _ => Key.Test.zero.mono (zero_mul _).ge⟩

theorem neg (hf : Pays k f A) : Pays k (-f) A :=
  ⟨hf.mem, fun i => (hf.test i).neg⟩

theorem add_same (hf : Pays k f A) (hg : Pays k g A) : Pays k (f + g) A :=
  ⟨hf.mem, fun i => ((hf.test i).add (hg.test i)).mono (max_le le_rfl le_rfl)⟩

theorem add (hf : Pays k f A) (hg : Pays k g B) : Pays k (f + g) (max A B) :=
  (hf.mono (le_max_left ..)).add_same (hg.mono (le_max_right ..))

theorem sub (hf : Pays k f A) (hg : Pays k g B) : Pays k (f - g) (max A B) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : Pays k f A) (hg : Pays k g B) : Pays k (f * g) (A * B) := by
  refine ⟨hf.mem, fun i => ?_⟩
  rw [Pack.mul_apply]
  have h0 := mul_nonneg hf.nonneg hg.nonneg
  refine Key.Test.tsum hf.mem (mul_nonneg h0 (k.weight.nonneg i)) (fun j => ?_)
  have h := (hf.test j).mul (hg.test (i - j))
  have hw := k.weight.mul j (i - j)
  rw [add_sub_cancel] at h hw
  exact h.mono <| (mul_mul_mul_comm ..).trans_le <| mul_le_mul_of_nonneg_left hw h0

theorem smul (hf : Pays k f A) (c : 𝓒) : Pays k (c • f) (‖c‖ * A) :=
  ⟨hf.mem, fun i => ((hf.test i).smul c).mono (mul_assoc ..).ge⟩

theorem smul_real (hf : Pays k f A) (c : 𝓡) : Pays k (c • f) (‖c‖ * A) := by
  simpa using hf.smul (c : 𝓒)

theorem single (hx : k.x ∈ b.dom) (hA : 0 ≤ A) {u : TrigonometricField b} {i : Label}
    (h : k.Sees (k.dem i u) (A * k.weight.w i)) :
    Pays k (Pack.single i u) A := by
  refine ⟨hx, fun j => ?_⟩
  rw [Pack.single_apply]
  split
  · subst j; exact h
  · exact Key.Test.zero.mono (mul_nonneg hA (k.weight.nonneg _))

theorem single_zero (hx : k.x ∈ b.dom) {u : TrigonometricField b} (h : k.Sees u A) :
    Pays k (Pack.single 0 u) A :=
  single hx h.nonneg (by simpa only [Key.dem_zero_label, k.weight.zero, mul_one])

theorem one (hx : k.x ∈ b.dom) : Pays k (1 : Packet b) 1 :=
  single_zero hx (u := 1) ((Key.Sees.const 1).mono norm_one.le)

theorem algebraMap_complex (hx : k.x ∈ b.dom) (c : 𝓒) :
    Pays k (algebraMap 𝓒 (Packet b) c) ‖c‖ := by
  simpa only [Algebra.smul_def, mul_one] using (one hx).smul c

theorem natCast (hx : k.x ∈ b.dom) (n : ℕ) : Pays k (n : Packet b) 1 := by
  rw [← map_natCast (algebraMap 𝓒 (Packet b))]
  exact (algebraMap_complex hx _).mono (IsUltrametricDist.norm_natCast_le_one ..)

theorem ofNat (hx : k.x ∈ b.dom) (n : ℕ) [n.AtLeastTwo] :
    Pays k (ofNat(n) : Packet b) 1 := natCast hx n

theorem pow (hf : Pays k f A) (n : ℕ) : Pays k (f ^ n) (A ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact one hf.mem
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hf

theorem da (hf : Pays k f A) : Pays k (da f) A :=
  ⟨hf.mem, fun i => ((hf.test i).smul _).mono
    (mul_le_of_le_one_left (hf.test i).nonneg (Label.norm_im_le i))⟩

theorem part (hf : Pays k f A) (p : Label → Prop) : Pays k (f.part p) A := by
  refine ⟨hf.mem, fun i => ?_⟩
  by_cases h : p i
  · simpa [h] using hf.sees i
  · simpa [Key.Test, h] using (Key.Test.zero (k := k) (i := i) (b := b)).mono (hf.test i).nonneg

theorem mean (hf : Pays k f A) : Pays k (mean f) A := hf.part (Label.m · = 0)

theorem pane (hf : Pays k f A) : Pays k (pane f) A := hf.part (Label.m · ≠ 0)

theorem limit {ι : Type*} {u : ι → Packet b} {l : Filter ι} [l.NeBot]
    (ht : Tendsto u l (𝓝 f)) (h : ∀ᶠ n in l, Pays k (u n) A) : Pays k f A := by
  have hx := h.exists.choose_spec.mem
  exact ⟨hx, fun i =>
    Key.Test.limit hx (((Pack.continuous_apply _).tendsto f).comp ht)
      (h.mono fun _ hn => hn.test i)⟩

theorem isClosed (k : Key X) (b : Tile X) (A : ℝ) :
    IsClosed {f : Packet b | Pays k f A} := by
  rw [isClosed_iff_frequently]
  intro f h
  let l := 𝓝[{g | Pays k g A}] f
  have : l.NeBot := frequently_mem_iff_neBot.mp h
  exact limit (l := l) (u := id) nhdsWithin_le_nhds self_mem_nhdsWithin

theorem sum {ι : Type*} (hx : k.x ∈ b.dom) (hA : 0 ≤ A)
    (s : Finset ι) {u : ι → Packet b}
    (h : ∀ j ∈ s, Pays k (u j) A) : Pays k (∑ j ∈ s, u j) A := by
  exact Finset.sum_induction _ (fun g => Pays k g A) (fun _ _ => add_same)
    ((zero hx).mono hA) h

theorem congr (hf : Pays k f A) (h : ∀ i, ⇑(g i) =ᶠ[𝓝 k.x] f i) : Pays k g A :=
  ⟨hf.mem, fun i => (hf.test i).cong (h i)⟩

section Box

variable {P Q : Set X} {x : X}

theorem mono_box (hf : Pays (.box P x) f A) (hP : 0 ∈ P) (h : Q ⊆ P) :
    Pays (.box Q x) f A :=
  box hf.mem (fun i => (hf.cjet hP i).mono_set h)

/-- Unscaled direction derivative. -/
theorem pd_cap (hf : Pays (.box P x) f A) (hP : 0 ∈ P) {v : X} (hv : v ∈ P) :
    Pays (.box P x) (pd v f) A :=
  box hf.mem (fun i => TrigonometricField.jet_pd hf.mem (hf.cjet hP i) hv)

theorem pd_cost (hf : Pays (.box P x) f A) (hP : 0 ∈ P) (hB : 0 < B)
    {v : X} (hv : ∀ t : 𝓡, ‖t‖ ≤ B⁻¹ → t • v ∈ P) :
    Pays (.box P x) (pd v f) (B * A) := by
  obtain ⟨t, ht⟩ := exists_norm_col_eq hB
  have h0 := norm_pos_iff.mp (ht.symm ▸ hB)
  have h := hf.pd_cap hP (hv t⁻¹ (by rw [norm_inv, ht]))
  simpa only [ht, pd_smul_dir, smul_smul, mul_inv_cancel₀ h0, one_smul] using h.smul_real t

variable {d : Tile Y}

theorem pull_box {Q : Set Y} {u : Y → X} {hu : d.Maps b u} {y : Y}
    (hf : Pays (.box P (u y)) f A) (hP : 0 ∈ P)
    (hy : y ∈ d.dom) (h : PositiveOrderJetBound Q u y P) :
    Pays (.box Q y) (Pack.map (TrigonometricField.pull hu) f) A :=
  box hy (fun i => TrigonometricField.jet_pull hy h (hf.cjet hP i))

theorem fst_box {x : X × Y} {Q : Set (X × Y)}
    (hf : Pays (.box P x.1) f A) (hP : 0 ∈ P)
    (hx : x ∈ (b.prod d).dom) (h : MapsTo Prod.fst Q P) :
    Pays (.box Q x) (Pack.map (TrigonometricField.fst (b := d)) f) A :=
  box hx (fun i => TrigonometricField.jet_fst hx (hf.cjet hP i) h)

theorem slice_box {f : Packet (b.prod d)} {y : Y} {P : Set (X × Y)}
    (hf : Pays (.box P (x, y)) f A) (hP : 0 ∈ P) (h : MapsTo (fun v => (v, 0)) Q P) :
    Pays (.box Q x) (Pack.map (TrigonometricField.slice y) f) A :=
  box hf.mem.1 (fun i => TrigonometricField.jet_slice hf.mem.1 hf.mem.2 (hf.cjet hP i) h)

end Box
end Packet.Pays
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
