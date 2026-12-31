module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wall.Inertia

open Analysis.AsymptoticField Packet
open scoped FastPack

/-- Three uses of the exterior quotient:
* `mid` for the inertia identity from medium distances;
* `far` for the identity to higher precision far away;
* `vacant` for the ensuing pressure estimate there.
-/
inductive Reach
  | mid
  | far
  | vacant

namespace Reach

def radius : Reach → ℝ
  | mid => Real.exp (0.25 * Ex.H)
  | far | vacant => Real.exp (0.1 * Ex.P)

def ε : Reach → ℝ
  | mid => Real.exp (-0.09 * Ex.H)
  | far => Real.exp (-0.02 * Ex.P)
  | vacant => Real.exp (-0.009 * Ex.P)

lemma large (e : Reach) : Real.exp 100 ≤ e.radius := by cases e <;> simp only [radius] <;> tfast

lemma pos (e : Reach) : 0 < e.ε := by cases e <;> exact Real.exp_pos _

lemma small (e : Reach) : e.ε ≤ 1 := by cases e <;> simp only [ε] <;> tfast

lemma tiny [Scale] (e : Reach) : Real.exp 100 / min e.radius ‖P‖ ≤ e.ε := by
  cases e <;> simp only [radius, ε] <;> tfast

lemma gap [Scale] (e : Reach) : ‖duoGap‖ ≤ e.ε := by cases e <;> simp only [ε] <;> tfast

def zone [Scale] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
    (e : Reach) : Set X := {x | e.radius < ‖Frame.z x‖}

end Reach

variable [Scale]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X}

variable [Challenge]

abbrev Halo (e : Reach) (f : Duo (Packet a)) (k : ℝ) :=
  DBnd e.zone f k k

variable {e : Reach} {f g : Duo (Packet a)} {k l : ℝ}

namespace Halo

lemma mono (hf : Halo e f k) (h : k ≤ l) : Halo e f l := hf.le h h

lemma «macro» (hf : Halo e f k) (i : World) : Macro i.width (f i) :=
  (hf.all i).macro

lemma add (hf : Halo e f k) (hg : Halo e g k) : Halo e (f + g) k :=
  (DBnd.add hf hg).le (max_self _).le (max_self _).le

lemma sub (hf : Halo e f k) (hg : Halo e g k) : Halo e (f - g) k :=
  (DBnd.sub hf hg).le (max_self _).le (max_self _).le

variable [Panel a]

lemma zero (hk : 0 ≤ k) : Halo (a := a) e 0 k :=
  DBnd.zero.le hk hk

lemma one : Halo (a := a) e 1 1 := DBnd.one.le le_rfl zero_le_one

lemma mul (hf : Halo e f k) (hg : Halo e g l) : Halo e (f * g) (k * l) :=
  (DBnd.mul hf hg).le le_rfl (max_self _).le

open Filter Topology in
lemma limit {ι : Type*} {s : Filter ι} [s.NeBot] {u : ι → Duo (Packet a)}
    (hu : Tendsto u s (𝓝 f)) (h : ∀ᶠ j in s, Halo e (u j) k) : Halo e f k :=
  (DWOver.limit hu (h.mono fun _ hj => hj.bound)).dbnd fun i =>
    isClosed_macro.mem_of_tendsto (((continuous_apply i).tendsto f).comp hu)
      (h.mono fun _ hj => hj.macro i)

lemma build (h : ∀ i : World, Bnd i.width e.zone (f i) k)
    (hd : Bnd .wide e.zone (duoDiff f) k) : Halo e f k :=
  ⟨h .dry, (h .wet).wide, hd⟩

end Halo

variable [Panel a]

/-! ## Quotient ring -/

namespace Reach

variable (e a)

def bounded : Subring (Duo (Packet a)) where
  carrier := {f | Halo e f 1}
  zero_mem' := Halo.zero zero_le_one
  add_mem' := Halo.add
  neg_mem' := DBnd.neg
  one_mem' := Halo.one
  mul_mem' hf hg := (Halo.mul hf hg).mono (one_mul _).le

def faint : Ideal (bounded a e) where
  carrier := {f | Halo e f.1 e.ε}
  zero_mem' := Halo.zero e.pos.le
  add_mem' hf hg := Halo.add hf hg
  smul_mem' c _ hf := (Halo.mul c.property hf).mono (one_mul _).le

end Reach

/-- Exterior quotient ring. -/
@[no_expose] def Cloud (e : Reach) (a : Tile X) [Panel a] :=
  (e.bounded a) ⧸ (e.faint a)

@[no_expose] instance : CommRing (Cloud e a) := by unfold Cloud; infer_instance

@[no_expose] def image : (e.bounded a) → Cloud e a := Quotient.mk _

/-- The field `f` in the bounded subring represents `x` in the quotient. -/
structure Shadow (e : Reach) (f : Duo (Packet a)) (x : Cloud e a) : Prop where
  halo : Halo e f 1
  eq : image ⟨f, halo⟩ = x

variable {x y : Cloud e a}

/-- An arbitrary representative. -/
@[no_expose] def sample (x : Cloud e a) : Duo (Packet a) :=
  (Quotient.out x).val

lemma sample_spec (x : Cloud e a) : Shadow e (sample x) x :=
  ⟨(Quotient.out x).property, Quotient.out_eq _⟩

lemma Halo.exists_shadow (h : Halo e f 1) : ∃ x, Shadow e f x := ⟨_, h, rfl⟩

namespace Shadow

lemma rep (hx : Shadow e f x) (hy : Shadow e f y) : x = y :=
  hx.eq.symm.trans hy.eq

lemma transfer (hx : Shadow e f x) (hy : Shadow e g y) (h : ∀ i, f i = g i) : x = y :=
  hx.rep ((funext h).symm ▸ hy)

lemma congr (hx : Shadow e f x) (h : ∀ i, g i = f i) : Shadow e g x :=
  (funext h).symm ▸ hx

lemma rewrite (hx : Shadow e f x) (h : x = y) : Shadow e f y := h ▸ hx

lemma zero_iff : Shadow e f 0 ↔ Halo e f e.ε :=
  ⟨fun h => Ideal.Quotient.eq_zero_iff_mem.mp h.eq,
    fun h => ⟨h.mono e.small, Ideal.Quotient.eq_zero_iff_mem.mpr h⟩⟩

lemma zero : Shadow e (fun _ => (0 : Packet a)) 0 :=
  zero_iff.mpr (.zero e.pos.le)

lemma one : Shadow e (fun _ => (1 : Packet a)) 1 := ⟨.one, rfl⟩

lemma neg (hx : Shadow e f x) : Shadow e (fun i => -f i) (-x) :=
  ⟨hx.halo.neg, congrArg Neg.neg hx.eq⟩

lemma add (hx : Shadow e f x) (hy : Shadow e g y) :
    Shadow e (fun i => f i + g i) (x + y) :=
  ⟨hx.halo.add hy.halo, congrArg₂ (· + ·) hx.eq hy.eq⟩

lemma sub (hx : Shadow e f x) (hy : Shadow e g y) :
    Shadow e (fun i => f i - g i) (x - y) := by
  simp only [sub_eq_add_neg]; exact hx.add hy.neg

lemma mul (hx : Shadow e f x) (hy : Shadow e g y) :
    Shadow e (fun i => f i * g i) (x * y) :=
  ⟨(hx.halo.mul hy.halo).mono (one_mul _).le,
    congrArg₂ (· * ·) hx.eq hy.eq⟩

lemma pow (hx : Shadow e f x) (n : ℕ) : Shadow e (fun i => f i ^ n) (x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ]; exact ih.mul hx

lemma two : Shadow e (fun _ => (2 : Packet a)) 2 := by
  simp only [← one_add_one_eq_two]; exact one.add one

lemma eq_iff (hx : Shadow e f x) (hy : Shadow e g y) :
    x = y ↔ Halo e (f - g) e.ε :=
  sub_eq_zero.symm.trans (Iff.trans
    ⟨(hx.sub hy).rewrite, (hx.sub hy).rep⟩ zero_iff)

end Shadow

open Classical in
/-- Totalization of projection. -/
@[no_expose] def traceOf (e : Reach) (f : Duo (Packet a)) : Cloud e a :=
  if h : Halo e f 1 then image ⟨f, h⟩ else 0

lemma Halo.shadow (h : Halo e f 1) : Shadow e f (traceOf e f) :=
  ⟨h, by rw [traceOf, dite_eq_left h]⟩

/-! ## Depth filtration -/

/-- One increment of depth. -/
def tick := Real.exp (-0.001)

omit [Scale] [Challenge] in
lemma tick_lt : tick < 1 := by unfold tick; tfast

/-- Deep enough to be represented this small (eventually forces zero). -/
def Depth (n : ℕ) (x : Cloud e a) : Prop :=
  ∃ f, Shadow e f x ∧ Halo e f (tick ^ n)

namespace Depth

lemma trivial (x : Cloud e a) : Depth 0 x :=
  ⟨_, sample_spec x, (sample_spec x).halo.mono (pow_zero _).symm.le⟩

lemma eq_zero (h : ∀ n, Depth n x) : x = 0 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e.pos tick_lt
  obtain ⟨f, hf, hk⟩ := h n
  exact hf.rep (Shadow.zero_iff.mpr (hk.mono hn.le))

lemma add {n} (hx : Depth n x) (hy : Depth n y) : Depth n (x + y) :=
  let ⟨_, s, h⟩ := hx
  let ⟨_, t, k⟩ := hy
  ⟨_, s.add t, h.add k⟩

lemma mul {n m} (hx : Depth n x) (hy : Depth m y) : Depth (n + m) (x * y) :=
  let ⟨_, s, h⟩ := hx
  let ⟨_, t, k⟩ := hy
  ⟨_, s.mul t, (h.mul k).mono (pow_add ..).symm.le⟩

end Depth

lemma Shadow.deep (hf : Shadow e f x) (h : Halo e f tick) : Depth 1 x :=
  ⟨_, hf, h.mono (pow_one _).symm.le⟩

/-! ## Linear operators -/

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y] {b : Tile Y}
variable {L : Packet a →L[𝓒] Packet b}

/-- Sufficient criterion to pass a linear operation through the quotient. -/
def Lowers (e : Reach) (L : Packet a →L[𝓒] Packet b) : Prop :=
  ∀ ⦃w p k⦄, Bnd w e.zone p k → Bnd w e.zone (L p) k

omit [Panel a] in
lemma Halo.map_cost {k'} (hf : Halo e f k)
    (h : ∀ ⦃w p⦄, Bnd w e.zone p k → Bnd w e.zone (L p) k') :
    Halo e (fun i => L (f i)) k' :=
  ⟨h hf.dry, h hf.wet, by rw [duoDiff_mapC]; exact h hf.diff⟩

omit [Panel a] in
lemma Halo.map (hf : Halo e f k) (h : Lowers e L) : Halo e (fun i => L (f i)) k :=
  hf.map_cost fun _ _ hp => h hp

variable [Panel b]

@[no_expose] def lower (L : Packet a →L[𝓒] Packet b) (x : Cloud e a) :=
  traceOf e fun i => L (sample x i)

lemma Shadow.lower (hf : Shadow e f x) (h : Lowers e L) :
    Shadow e (fun i => L (f i)) (lower L x) := by
  have hg := sample_spec x
  have h₁ := (hf.halo.map h).shadow
  have h₂ := (hg.halo.map h).shadow
  apply h₁.rewrite
  apply (h₁.eq_iff h₂).mpr
  convert ((hf.eq_iff hg).mp rfl).map h using 1
  ext i : 1
  exact (map_sub L _ _).symm

/-- Induced map on the exterior quotient. -/
@[no_expose] def Lowers.descend (h : Lowers e L) : Cloud e a →+ Cloud e b where
  toFun := lower L
  map_zero' := (Shadow.zero.lower h).transfer Shadow.zero (fun _ => map_zero L)
  map_add' x y :=
    let s := sample_spec x
    let t := sample_spec y
    ((s.add t).lower h).transfer ((s.lower h).add (t.lower h)) fun _ => map_add L _ _

lemma Shadow.map (hf : Shadow e f x) (h : Lowers e L) :
    Shadow e (fun i => L (f i)) (h.descend x) := hf.lower h

lemma Depth.map {n} (hx : Depth n x) (h : Lowers e L) :
    Depth n (h.descend x) :=
  let ⟨_, s, k⟩ := hx
  ⟨_, s.map h, k.map h⟩

end

/-!
## Bounds in the exterior quotient

In this region every axial frequency (`κ`, width-relative) that occurs
is zero. Thus in either width all labels are low (in particular
uncharged); at narrow width they're all zero.

We also identify a square-zero ideal: pairs tiny in the narrow world.
These are tiny in each world but may have non-tiny normalized difference.
-/

lemma Reach.beyond {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
    {x : X} (e : Reach) (hz : x ∈ e.zone) : ‖B‖ < ‖Frame.z x‖ :=
  lt_trans (by tfast) (e.large.trans_lt hz)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X}
variable {w : Width} {p : Packet a} {e : Reach} {k : ℝ}

lemma bnd (hm : Macro w p)
    (h : ∀ x ∈ a.dom, x ∈ e.zone → ∀ l, ‖p l x‖ ≤ k) : Bnd w e.zone p k := by
  refine ⟨hm, fun x hx hz => WAt.const_of_K (h x hx hz) (fun _ hk hl => ?_)⟩
  exact ((hm.core.low_far hx (e.beyond hz) hl).not_isK hk).elim

lemma bnd_norm (hm : Macro w p) (h : ‖p‖ ≤ k) (e : Reach) : Bnd w e.zone p k :=
  bnd hm fun _ _ _ _ => (norm_at_le ..).trans h

variable [Challenge] [Panel a] {f g : Duo (Packet a)} {x y : Cloud e a}

lemma from_clear (h : Clear f k) (e : Reach) : Halo e f k := h.dbnd.loc _

lemma from_fits (h : Fits f k) (e : Reach) : Halo e f k := h.dbnd.loc _

lemma from_constant (h : Macro .narrow p) (hk : ‖p‖ ≤ k) (e : Reach) :
    Halo e (fun _ => p) k :=
  (DBnd.const (bnd_norm h hk e)).le le_rfl ((norm_nonneg _).trans hk)

lemma Halo.of_norm (hm : ∀ i : World, Macro i.width (f i))
    (h : ∀ i, ‖f i‖ ≤ k) (hd : ‖duoDiff f‖ ≤ k) : Halo e f k :=
  .build (fun i => bnd_norm (hm i) (h i) _)
    (bnd_norm (((hm .wet).sub (hm .dry).widen).smul _) hd e).wide

lemma Shadow.weight (h : Shadow e f 0) : DWOver f tWeight e.zone (.const e.ε) :=
  (zero_iff.mp h).bound

/-! ## Square-zero products -/

/-- Tiny in the dry world. -/
def Shy (x : Cloud e a) : Prop :=
  ∃ f, Shadow e f x ∧ Bnd .narrow e.zone (f .dry) e.ε

lemma Shadow.shy (hf : Shadow e f x)
    (hd : ∀ z ∈ a.dom, z ∈ e.zone → ∀ l, f .dry l z = 0) : Shy x :=
  ⟨_, hf, bnd (hf.halo.macro .dry) fun _ hx hz l => by
    rw [hd _ hx hz, norm_zero]; exact e.pos.le⟩

-- Difference of the product uses one tiny factor per term: even in
-- the wet world the first factor stays tiny since duoGap is tiny.
lemma Shy.mul (hx : Shy x) (hy : Shy y) : x * y = 0 := by
  obtain ⟨f, hf, df⟩ := hx
  obtain ⟨g, hg, dg⟩ := hy
  apply (hf.mul hg).rep
  apply Shadow.zero_iff.mpr
  have m := mul_le_of_le_one_right e.pos.le e.small
  have k := (mul_one _).le.trans e.gap
  exact ((hf.halo.sharpen df k).mul (hg.halo.sharpen dg k)).le m
    (max_le (one_mul _).le (mul_one _).le)

/-! ## Coefficients -/

def number (c : 𝓡) : Cloud e a := traceOf e (fun _ => c • 1)

lemma Shadow.number {c : 𝓡} (hc : ‖c‖ ≤ 1) :
    Shadow e (fun _ => (c • 1 : Packet a)) (number c) := by
  apply Halo.shadow
  apply from_constant (Macro.one.smul _)
  rw [norm_smul, norm_one, mul_one]
  exact hc

lemma Shadow.smul (hf : Shadow e f x) {c : 𝓡} (hc : ‖c‖ ≤ 1) :
    Shadow e (fun i => c • f i) (Inertia.number c * x) :=
  ((number hc).mul hf).congr fun i => by rw [smul_mul_assoc, one_mul]

lemma half_eq : 2 * number (1 / 2) = (1 : Cloud e a) := by
  apply (Shadow.two.mul (Shadow.number (by tfast))).transfer .one
  intro i
  rw [two_mul, ← add_smul, add_halves, one_smul]

end HarmonicTransfer.Wall.Inertia

end

end OAI.MathematicalPhysics.NavierStokes
