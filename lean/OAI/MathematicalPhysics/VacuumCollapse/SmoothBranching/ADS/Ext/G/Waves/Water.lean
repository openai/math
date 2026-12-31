module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.WavesLocal
import Mathlib.Tactic.Module

/-!
# Proof of the gauge reduction

1. The gauge identities before conjugation.
2. Rotation formulas for first and second order operators.
3. Reduction of the full system via the subsidiary wave equation.

Concludes with `gauge`, the proof of `Waves.GaugeTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open Filter ZoomCalc EE.Spot
open scoped Matrix

variable [Zoom]

/-! ## Algebra -/

section

lemma rev_add (g a b : M) : rev g (a+b) = rev g a + rev g b := EE.rev_add ..
lemma rev_sub (g a b : M) : rev g (a-b) = rev g a - rev g b := EE.rev_sub ..
lemma rev_zero (g : M) : rev g 0 = 0 := EE.rev_zero ..
lemma rev_neg (g a : M) : rev g (-a) = -rev g a := EE.rev_neg ..
lemma rev_smul (g a : M) (c : KC) : rev g (c • a) = c • rev g a := EE.rev_smul ..

lemma rev_isSymm {g a : M} (hg : g.IsSymm) (ha : a.IsSymm) :
    (rev g a).IsSymm :=
  EE.rev_isSymm hg _ ha

lemma sym_isSymm (a : M) : (sym a).IsSymm := by
  rw [Matrix.IsSymm, sym, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

lemma sym_eq {a : M} (ha : a.IsSymm) : sym a = a := by
  rw [sym, ha.eq, ← two_smul KC, smul_smul, EE.half_mul_two, one_smul]

lemma sym_add (a b : M) : sym (a+b) = sym a + sym b := by
  simp only [sym, Matrix.transpose_add, smul_add]; rw [add_add_add_comm]

lemma sym_sub (a b : M) : sym (a-b) = sym a - sym b := by
  simp only [sym, Matrix.transpose_sub, smul_add, smul_sub]
  abel

lemma sym_zero : sym 0 = 0 := by simp [sym]

lemma sym_smul (a : M) (c : KC) : sym (c • a) = c • sym a := by
  rw [sym, Matrix.transpose_smul, ← smul_add, smul_comm]; rfl

lemma sym_anti (a : M) : sym (anti a) = 0 := by
  rw [anti, sym_sub, sym_eq (sym_isSymm a), sub_self]

lemma slice_sub (T : V) (a b : M) : slice T (a-b) = slice T a - slice T b :=
  Matrix.vecMul_sub ..

lemma slice_smul (T : V) (a : M) (c : KC) : slice T (c • a) = c • slice T a :=
  Matrix.vecMul_smul ..

lemma eeSym_sym (a b : V) : (EE.sym a b).IsSymm := by
  ext i j : 1
  simp only [EE.sym, Matrix.transpose_apply, Matrix.of_apply]
  rw [add_comm, mul_comm (b j), mul_comm (a j)]

lemma eeSym_smul (a b : V) (c : KC) :
    EE.sym a (c • b) = c • EE.sym a b := by
  ext i j : 1
  simp only [EE.sym, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_add, mul_left_comm (a i), mul_assoc]

end

abbrev E (g h : X → M) : X → M := linEinstein (-3) g h
abbrev C (g h : X → M) : X → V := bGauge g h

/-- Fieldwise trace reversal. -/
def turn (g h : X → M) : X → M := fun x => rev (g x) (h x)

/-- Symmetric part. -/
def even (h : X → M) : X → M := fun x => sym (h x)

/-- Multiplying a field by a weight. -/
def wrap {A : Type} [SMul KC A] (w : X → KC) (f : X → A) : X → A :=
  fun x => w x • f x

section

variable (g : X → M) (T : X → V)

lemma jump_isSymm (v : X → V) (x) : (jump g T v x).IsSymm := eeSym_sym ..

lemma jump_wrap (w : X → KC) (v : X → V) :
    jump g T (wrap w v) = wrap w (jump g T v) :=
  funext fun _ => eeSym_smul ..

lemma deform_isSymm (v : X → V) (x) : (deform g v x).IsSymm := by
  ext i j : 1; exact add_comm _ _

lemma nL_isSymm (μ : KC) (θ v : X → V) (x) : (nL g μ θ v x).IsSymm :=
  ((deform_isSymm ..).smul μ).add ((eeSym_sym ..).smul KC.I)

lemma even_wrap (w : X → KC) (h : X → M) :
    even (wrap w h) = wrap w (even h) :=
  funext fun _ => sym_smul ..

lemma turn_wrap (w : X → KC) (h : X → M) :
    turn g (wrap w h) = wrap w (turn g h) :=
  funext fun _ => rev_smul ..

lemma div_turn (h : X → M) : divCov g (turn g h) = C g h := rfl

end

/-! ## Regular operators -/

variable {u : Set X} {x : X}

lemma Room.germ (hu : Room u) {A : Type} {f g : X → A}
    (e : ∀ x ∈ u, f x = g x) (hx : x ∈ u) :
    f =ᶠ[nhdsZ x] g :=
  (eventually_mem_set.mpr (hu x hx)).mono e

namespace Nice

variable {A : Type} [Arcs A] {f g : X → A}

lemma congr (hf : Nice u f) (hu : Room u) (e : ∀ x ∈ u, f x = g x) :
    Nice u g :=
  fun x hx => (hf x hx).congr (hu.germ e hx)

lemma const (a : A) : Nice u (fun _ => a) := fun _ _ => .const _

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

lemma add (hf : Nice u f) (hg : Nice u g) : Nice u (f+g) :=
  fun x hx => (hf x hx).add (hg x hx)

lemma sub (hf : Nice u f) (hg : Nice u g) : Nice u (f-g) :=
  fun x hx => (hf x hx).sub (hg x hx)

lemma neg (hf : Nice u f) : Nice u (-f) :=
  fun x hx => (hf x hx).neg

variable [Module KC A] [IsScalarTower K KC A]

lemma wrap (hf : Nice u f) {w} (hw : Nice u w) : Nice u (wrap w f) :=
  fun x hx => (hw x hx).smul' (hf x hx)

lemma smul (hf : Nice u f) (a : KC) : Nice u (a • f) :=
  hf.wrap (const a)

lemma unwrap [ArcTheory] {w : X → KC} (hf : Nice u (Waves.wrap w f))
    (hu : Room u) (hw : Nice u w) (hn : ∀ x ∈ u, w x ≠ 0) :
    Nice u f := by
  have hi : Nice u (fun x => (w x)⁻¹) := fun x hx => (hw x hx).inv (hn x hx)
  exact (hf.wrap hi).congr hu fun x hx => inv_smul_smul₀ (hn x hx) (f x)

end Nice

section

variable {A Z : Type} [Arcs A] [AddCommGroup A] [Module KC A]
  [Arcs Z] [AddCommGroup Z] [Module KC Z]

/-- Regular and linear on the water (region under consideration). -/
structure Acts (u : Set X) (L : (X → A) → X → Z) : Prop where
  nice {f} : Nice u f → Nice u (L f)
  congr {f g} {x : X} (e : ∀ x ∈ u, f x = g x) (hx : x ∈ u) : L f x = L g x
  zero (x : X) : L 0 x = 0
  add {f g} {x : X} (hf : Nice u f) (hg : Nice u g) (hx : x ∈ u) :
    L (f+g) x = L f x + L g x
  sub {f g} {x : X} (hf : Nice u f) (hg : Nice u g) (hx : x ∈ u) :
    L (f-g) x = L f x - L g x
  smul {f} {x : X} (hf : Nice u f) (a : KC) (hx : x ∈ u) :
    L (a • f) x = a • L f x

variable {L : (X → A) → X → Z}

lemma Acts.neg (h : Acts u L) {f} (hf : Nice u f) (hx : x ∈ u) :
    L (-f) x = -L f x := by simpa using h.smul hf (-1) hx

lemma Acts.of_zero (h : Acts u L) {f} (hf : ∀ x ∈ u, f x = 0)
    (hx : x ∈ u) : L f x = 0 :=
  (h.congr (g := 0) hf hx).trans (h.zero x)

variable [ArcTheory]

def bay (u : Set X) : Oven Unit X where
  Holds _ f := Nice u (f ())
  cost := 0
  mono h _ := h
  const _ := .const _
  add h k := h.add k
  mul h k x hx := (h x hx).mul (k x hx)
  diff h _ x hx := (h x hx).holAt_difZ_const _

lemma bay_tame (hx : x ∈ u) : (bay u).Tame () x := fun _ _ h => h x hx

variable [Prices A] [Bins A] [Racked A]

omit [AddCommGroup A] [Module KC A] in
lemma Nice.bay {f : X → A} {p} (hf : Nice u f) :
    (Waves.bay u).Keeps p (fun _ => f) :=
  fun i x hx => Racked.holAt_iff.mp (hf x hx) i

lemma acts [Prices Z] [Bins Z] [Racked Z] [Binned A] [Binned Z] [Module K A] [Cart A]
    (hu : Room u) {p} (h : Cooks (bay u) p (fun _ => L)) : Acts u L where
  nice hf x hx := h.holAt (bay_tame hx) (hf x hx)
  congr e hx := h.congr () (hu.germ e hx)
  zero x := h.map_zero () x
  add hf hg hx := h.map_add (bay_tame hx) (hf _ hx) (hg _ hx)
  sub hf hg hx := h.map_sub (bay_tame hx) (hf _ hx) (hg _ hx)
  smul hf a hx := h.map_smul (bay_tame hx) a (hf _ hx)

end

variable {g : X → M}

lemma holM {h : X → M} : HolAt h x ↔ Cal.niceM h x := by
  exact (holAt_pi_iff (F := fun y i j => h y i j)).trans
    (forall_congr' fun _ => holAt_pi_iff)

lemma holV {v : X → V} : HolAt v x ↔ Cal.niceV v x := holAt_pi_iff

lemma Nice.atM {h : X → M} (hh : Nice u h) (hx : x ∈ u) :
    Cal.niceM h x := holM.mp (hh x hx)

lemma Nice.atV {v : X → V} (hv : Nice u v) (hx : x ∈ u) :
    Cal.niceV v x := holV.mp (hv x hx)

lemma Nice.atSym {h : X → M} (hh : Nice u h) (hu : Room u)
    (hs : ∀ y ∈ u, (h y).IsSymm) (hx : x ∈ u) :
    IsSymmAt h x :=
  ⟨hh.atM hx, (eventually_mem_set.mpr (hu x hx)).mono hs⟩

lemma Nice.even [ArcTheory] {h : X → M} (hh : Nice u h) :
    Nice u (even h) :=
  fun x hx => cooks_sym.holAt (bay_tame hx) (hh x hx)

/-- The standing assumptions on the water. -/
structure Water (u : Set X) (g : X → M) : Prop where
  room : Room u
  sea : Sea u g

namespace Water

variable (s : Water u g)
include s

lemma metricAt (hx : x ∈ u) : IsMetricAt g x :=
  ⟨s.sea.nice.atM hx,
    (eventually_mem_set.mpr (s.room x hx)).mono s.sea.symm, s.sea.unit x hx⟩

variable [Cal.ZoomTheory]

lemma rev_rev (hx : x ∈ u) (a : M) : rev (g x) (rev (g x) a) = a :=
  (s.metricAt hx).isMetric.rev_rev (by simp) a

lemma niceU : Nice u (fun x => (g x)⁻¹) :=
  fun _ hx => holM.mpr <| (s.metricAt hx).nice.inv (s.metricAt hx).det_ne

variable [ArcTheory]

lemma fetch : Fetch (bay u) 0 (fun _ => g) :=
  ⟨le_rfl, le_rfl, s.sea.nice.bay, s.niceU.bay⟩

lemma aE : Acts u (E g) := acts s.room s.fetch.linE

lemma aDiv : Acts u (divCov g) := acts s.room s.fetch.div

lemma aTurn : Acts u (turn g) := acts s.room s.fetch.rev

lemma aC : Acts u (C g) := acts s.room (s.fetch.div.comp s.fetch.rev)

lemma aDef : Acts u (deform g) := acts s.room s.fetch.deform

lemma aP : Acts u (P g) := acts s.room s.fetch.waveP

lemma aWave : Acts u (wave g) := acts s.room s.fetch.boxM

lemma aSharp : Acts u (fun v x => (g x)⁻¹ *ᵥ v x) := acts s.room s.fetch.sharp

lemma aJump {T} (ht : Nice u T) : Acts u (jump g T) :=
  acts s.room (s.fetch.jump ht.bay)

/-! ## The identities -/

variable {h : X → M} {v : X → V}

omit [ArcTheory] in
lemma symE (hh : Nice u h) (hs : ∀ y ∈ u, (h y).IsSymm) (hx : x ∈ u) :
    (E g h x).IsSymm :=
  (s.metricAt hx).isSymmAt.linEinstein_isSymm _ (hh.atSym s.room hs hx)

variable [EE.Theory]

omit [ArcTheory] in
lemma bianchi (hh : Nice u h) (hs : ∀ y ∈ u, (h y).IsSymm) (hx : x ∈ u) :
    divCov g (E g h) x = B g h x :=
  (s.metricAt hx).divCov_linEinstein _ (hh.atSym s.room hs hx)

omit [ArcTheory] in
lemma subsidiary (hv : Nice u v) (hx : x ∈ u) :
    C g (deform g v) x = P g v x :=
  (s.metricAt hx).bGauge_deform (hv.atV hx)

lemma lie (hv : Nice u v) (hx : x ∈ u) :
    E g (deform g v) x = H g v x := by
  let a := fun y => (g y)⁻¹ *ᵥ v y
  have ha : Nice u a := s.aSharp.nice hv
  have lower : ∀ y ∈ u, g y *ᵥ a y = v y := by
    intro y hy
    dsimp only [a]
    rw [Matrix.mulVec_mulVec, (s.metricAt hy).isMetric.mul_inv,
      Matrix.one_mulVec]
  have dl : ∀ y ∈ u, lieCov a g y = deform g v y :=
    fun y hy => ((s.metricAt hy).lieCov_eq (ha.atV hy)).trans
      (s.aDef.congr (f := fun z => g z *ᵥ a z) lower hy)
  rw [← s.aE.congr dl hx]
  exact (s.metricAt hx).linEinstein_lie _ (ha.atV hx)

lemma symH (hv : Nice u v) (hx : x ∈ u) : (H g v x).IsSymm := by
  rw [← s.lie hv hx]
  exact s.symE (s.aDef.nice hv) (fun _ _ => deform_isSymm ..) hx

omit s [Cal.ZoomTheory] [ArcTheory] [EE.Theory] in
private lemma E_eq (g h : X → M) (x) :
    E g h x = rev (g x) (linRicci g h x) + remainder g x (h x) := by
  unfold E linEinstein EE.linEinstein rev EE.rev EE.linScalar
  rw [mul_add, add_smul]
  change
    linRicci g h x + (-3 - EE.half * scalar g x) • h x -
        ((EE.half * EE.pair (g x)⁻¹ (linRicci g h x)) • g x +
          (EE.half * EE.pair (EE.linInv (g x)⁻¹ (h x)) (ricci g x)) • g x)
      = _
  unfold remainder
  abel

omit [ArcTheory] in
lemma reduced (hh : Nice u h) (hs : ∀ y ∈ u, (h y).IsSymm) (hx : x ∈ u) :
    (2 : KC) • rev (g x) (E g h x) = -F g h x + deform g (C g h) x := by
  rw [E_eq, rev_add, s.rev_rev hx, smul_add,
    (s.metricAt hx).linRicci_wave (hh.atSym s.room hs hx), F, sym_eq (hs x hx)]
  unfold potential C
  abel

omit [ArcTheory] in
lemma symF (hh : Nice u h) (hs : ∀ y ∈ u, (h y).IsSymm) (hx : x ∈ u) :
    (F g h x).IsSymm := by
  have e : F g h x = deform g (C g h) x - (2 : KC) • rev (g x) (E g h x) := by
    rw [s.reduced hh hs hx]
    abel
  rw [e]
  exact (deform_isSymm ..).sub ((rev_isSymm (s.sea.symm x hx) (s.symE hh hs hx)).smul _)

end Water

section

variable (g h : X → M)

lemma nabla_tr (x : X) (i) :
    nabla g (fun y => (h y)ᵀ) x i = (nabla g h x i)ᵀ := by
  ext j k : 1
  simp only [Matrix.transpose_apply, nabla, EE.nabla, Matrix.of_apply]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ => add_comm _ _)

lemma second_tr (x : X) (i j) :
    second g (fun y => (h y)ᵀ) x i j = (second g h x i j)ᵀ := by
  ext k l : 1
  simp only [second, nablaThree, EE.nablaThree, Matrix.transpose_apply, Matrix.of_apply, nabla_tr]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ => add_right_comm ..)

lemma wave_tr (x : X) : wave g (fun y => (h y)ᵀ) x = (wave g h x)ᵀ := by
  simp [wave, second_tr, Matrix.transpose_sum]

end

namespace Water

variable [Cal.ZoomTheory] [ArcTheory] (s : Water u g) {h : X → M}
include s

lemma wave_even (hh : Nice u h) (hx : x ∈ u) :
    wave g (even h) x = sym (wave g h x) := by
  have ht : Nice u (fun y => (h y)ᵀ) :=
    fun _ hy => holM.mpr fun i j => hh.atM hy j i
  change wave g ((EE.half : KC) • (h + fun y => (h y)ᵀ)) x = _
  rw [s.aWave.smul (hh.add ht) _ hx, s.aWave.add hh ht hx, wave_tr]
  rfl

variable [EE.Theory]

lemma F_even (hh : Nice u h) (hx : x ∈ u) :
    F g (even h) x = sym (F g h x) := by
  have k : ∀ y ∈ u, (even h y).IsSymm := fun _ _ => sym_isSymm _
  rw [← sym_eq (s.symF hh.even k hx), F, s.wave_even hh hx, sym_eq (k x hx), F,
    sym_add, sym_eq (sym_isSymm _), sym_add]
  rfl

/-! ### Reduction to waves

Here are useful forms of the argument, still in physical fields.
-/

omit [ArcTheory] in
lemma reduced_iff (hh : Nice u h) (hs : ∀ y ∈ u, (h y).IsSymm)
    (hx : x ∈ u) (r : M) :
    F g h x = (-2 : KC) • rev (g x) r ↔
      (2 : KC) • (E g h x - r) = rev (g x) (deform g (C g h) x) := by
  have inject : Function.Injective (rev (g x)) :=
    Function.LeftInverse.injective (s.rev_rev hx)
  rw [← inject.eq_iff (a := (2 : KC) • _), rev_smul, rev_sub,
    s.rev_rev hx, smul_sub, s.reduced hh hs hx, neg_smul]
  constructor
  · intro e; rw [e]; abel
  · intro e; rw [sub_eq_iff_eq_add] at e
    rw [← neg_eq_iff_eq_neg, ← add_right_cancel_iff (a := deform g (C g h) x)]
    rw [e, add_comm]

variable {v : X → V} {w : X → M}

lemma gauge_iff (hw : Nice u w) (hs : ∀ y ∈ u, (w y).IsSymm) (hv : Nice u v)
    (shift : ∀ y ∈ u, h y = w y - deform g v y)
    (hx : x ∈ u) (r : M) :
    F g w x = (-2 : KC) • rev (g x) (r + H g v x) ↔
      (2 : KC) • (E g h x - r) = rev (g x) (deform g (C g w) x) := by
  rw [s.reduced_iff hw hs hx, s.aE.congr (g := w - _) shift hx,
    s.aE.sub hw (s.aDef.nice hv) hx, s.lie hv hx, sub_add_eq_sub_sub_swap]

/-- Once an equation is reduced, solving only the homogeneous subsidiary equation
suffices to know the full equation. -/
lemma recover {r : X → M} (hh : Nice u h) (hs : ∀ y ∈ u, (h y).IsSymm)
    (hr : Nice u r) (hv : Nice u v)
    (consistent : ∀ y ∈ u, divCov g r y = B g h y)
    (eq : ∀ y ∈ u, (2 : KC) • (E g h y - r y) = rev (g y) (deform g v y)) :
    (∀ y ∈ u, P g v y = 0) ∧
    ((∀ y ∈ u, v y = 0) → ∀ y ∈ u, E g h y = r y) := by
  constructor
  · intro y hy
    rw [← s.subsidiary hv hy, ← div_turn,
      ← s.aDiv.congr (f := (2 : KC) • (E g h - r)) (g := turn g _) eq hy,
      s.aDiv.smul ((s.aE.nice hh).sub hr) _ hy,
      s.aDiv.sub (s.aE.nice hh) hr hy,
      s.bianchi hh hs hy, consistent y hy, sub_self, smul_zero]
  · intro hv0 y hy
    have e := eq y hy
    rw [s.aDef.of_zero hv0 hy, rev_zero, smul_eq_zero] at e
    exact sub_eq_zero.mp (e.resolve_left (by norm_num))

end Water

/-! ### Vacuum -/

private lemma vac_dm {h : X → M} (hu : Room u) (zero : ∀ y ∈ u, h y = 0)
    (hx : x ∈ u) :
    dm h x = 0 := by
  funext i
  ext j k : 1
  have e : (fun y => h y j k) =ᶠ[nhdsZ x] fun _ => 0 :=
    hu.germ (fun y hy => by rw [zero y hy]; rfl) hx
  rw [dm_apply, Cal.D_zoom, difZ_congr e, difZ_const]
  rfl

lemma vacH (hu : Room u) (vac : ∀ y ∈ u, einstein (-3) g y = 0)
    (v : X → V) (hx : x ∈ u) : H g v x = 0 := by
  rw [H, lieCov, vac_dm hu vac hx, vac x hx]
  ext i j : 1
  simp [EE.lieCov]

lemma vacB (hu : Room u) (vac : ∀ y ∈ u, einstein (-3) g y = 0)
    (h : X → M) (hx : x ∈ u) : B g h x = 0 := by
  rw [B, varDivCov, vac_dm hu vac hx, vac x hx]
  funext i
  simp [EE.divCov, EE.nabla]

/-! ## Symmetric data -/

lemma aug_eq (g : X → M) (T : X → V) (h : X → M) (v : X → V)
    (f : M) (r : V) :
    Aug g T (fun y => (h y, v y)) x = (f, r) ↔
      E g (even h) x + anti (h x) + jump g T v x = f ∧
      slice (T x) (even h x) = r :=
  Prod.mk.injEq .. |>.to_iff

/-- The augmentation reduces to a projected Einstein equation
for symmetric data; solutions are automatically symmetric. -/
lemma Water.aug_iff [Cal.ZoomTheory] [ArcTheory]
    (s : Water u g) (T : X → V) {h : X → M} (hh : Nice u h) (v : X → V)
    {f : X → M} (hs : ∀ y ∈ u, (f y).IsSymm) (r : X → V) :
    (∀ y ∈ u, Aug g T (fun x => (h x, v x)) y = (f y, r y)) ↔
    ((∀ y ∈ u, (h y).IsSymm) ∧
     (∀ y ∈ u, E g h y + jump g T v y = f y) ∧
     (∀ y ∈ u, slice (T y) (h y) = r y)) := by
  simp only [aug_eq]
  constructor
  · intro a
    have e : ∀ y ∈ u, E g (even h) y + jump g T v y = f y := by
      intro y hy
      have he := s.symE hh.even (fun _ _ => sym_isSymm _) hy
      rw [← sym_eq (hs y hy), ← (a y hy).1, sym_add, sym_add, sym_anti,
        sym_eq he, add_zero, sym_eq (jump_isSymm ..)]
    have t : ∀ y ∈ u, h y = even h y := by
      intro y hy
      have eq := add_right_cancel <| (a y hy).1.trans (e y hy).symm
      exact sub_eq_zero.mp (add_eq_left.mp eq)
    refine ⟨?_, ?_, ?_⟩
    · intro y hy; rw [t y hy]; exact sym_isSymm _
    · intro y hy; rw [s.aE.congr t hy, e y hy]
    · intro y hy; rw [t y hy, (a y hy).2]
  · rintro ⟨symmetric, eq, row⟩ y hy
    have t : ∀ y ∈ u, even h y = h y :=
      fun y hy => sym_eq (symmetric y hy)
    rw [t y hy, row y hy, s.aE.congr t hy, anti, sym_eq (symmetric y hy),
      sub_self, add_zero, eq y hy]
    exact ⟨rfl,rfl⟩

end

/-!
# Rotation by genuine oscillations

This is part of the proof of `Waves.GaugeTheory`. Arguments at the second order
are shared via a short abstraction for bundle waves (`Surf`).
-/

section

open ZoomCalc EE.Spot
open Cal (D)
open scoped Matrix

variable [Zoom] {u : Set X} {x : X}

section

variable {A : Type} [Arcs A] [AddCommGroup A] [Module KC A]

/-- A connection, in coordinates. -/
structure Surf (u : Set X) (L : Fin 4 → (X → A) → X → A) : Prop where
  act (i) : Acts u (L i)
  wrap {f w} (hf : Nice u f) (hw : Nice u w) (i : Fin 4) {x : X} (hx : x ∈ u) :
    L i (wrap w f) x = w x • L i f x + D i w x • f x

omit [Arcs A]

variable (L : Fin 4 → (X → A) → X → A)
    (Γ : Fin 4 → Fin 4 → V) (f : X → A)

/-- The second covariant derivative. `Γ` (the pointwise Christoffel symbols)
is the only reference to the base connection. -/
def Hess (x : X) (i j : Fin 4) : A :=
  L i (L j f) x - ∑ a, Γ a i j • L a f x

/-- Trace of a two-tensor by a cometric. -/
def contract (p : M) (a : Fin 4 → Fin 4 → A) : A :=
  ∑ i, ∑ j, p i j • a i j

variable (p : M) (a b : Fin 4 → Fin 4 → A)

lemma contract_add :
    contract p (fun i j => a i j + b i j) = contract p a + contract p b := by
  simp only [contract, smul_add, Finset.sum_add_distrib]

lemma contract_sub :
    contract p (fun i j => a i j - b i j) = contract p a - contract p b := by
  simp only [contract, smul_sub, Finset.sum_sub_distrib]

lemma contract_smul (c : KC) :
    contract p (fun i j => c • a i j) = c • contract p a := by
  simp only [contract, smul_comm _ c, Finset.smul_sum]

lemma contract_scalar (c : Fin 4 → Fin 4 → KC) (v : A) :
    contract p (fun i j => c i j • v) = contract p c • v := by
  simp only [contract, smul_smul, smul_eq_mul, Finset.sum_smul]

lemma contract_sq (k : V) :
    contract p (fun i j => k i * k j) = k ⬝ᵥ (p *ᵥ k) := by
  simp only [contract, Matrix.mulVec, dotProduct, Finset.mul_sum,
    smul_eq_mul, mul_left_comm (k _) (p _ _)]

lemma contract_comm (hp : p.IsSymm) :
    contract p (fun i j => a j i) = contract p a := by
  rw [contract, contract, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hp.apply]

end

variable [ArcTheory]

lemma niceD {f : X → KC} (hf : Nice u f) (i : Fin 4) : Nice u (D i f) :=
  fun x hx => (hf x hx).holAt_difZ_const _

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Module KC A] [IsScalarTower K KC A]

lemma Surf.hess_wrap {L : Fin 4 → (X → A) → X → A} (s : Surf u L)
    (Γ : Fin 4 → Fin 4 → V) {f : X → A} {e : X → KC}
    (hf : Nice u f) (he : Nice u e) (hx : x ∈ u) (i j) :
    Hess L Γ (Waves.wrap e f) x i j =
      e x • Hess L Γ f x i j +
        (D i e x • L j f x + D j e x • L i f x) +
        Hess D Γ e x i j • f x := by
  have e₂ : L i (L j (Waves.wrap e f)) x =
      L i (Waves.wrap e (L j f) + Waves.wrap (D j e) f) x :=
    (s.act i).congr (fun _ hy => s.wrap hf he j hy) hx
  have hj := (s.act j).nice hf
  have hd := niceD he j
  rw [(s.act i).add (hj.wrap he) (hf.wrap hd) hx, s.wrap hj he i hx,
    s.wrap hf hd i hx] at e₂
  have correction :
      (∑ a, Γ a i j • L a (Waves.wrap e f) x) =
      e x • (∑ a, Γ a i j • L a f x) + (∑ a, Γ a i j • D a e x) • f x := by
    rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [s.wrap hf he a hx, smul_add, smul_comm (Γ ..) (e x), smul_assoc]
  unfold Hess
  rw [e₂, correction, smul_sub, sub_smul]
  abel

lemma Surf.box_wrap {L : Fin 4 → (X → A) → X → A} (s : Surf u L)
    (Γ : Fin 4 → Fin 4 → V) {f : X → A} {e : X → KC}
    (hf : Nice u f) (he : Nice u e) (hx : x ∈ u) {p : M} (hp : p.IsSymm) :
    contract p (Hess L Γ (Waves.wrap e f) x) =
      e x • contract p (Hess L Γ f x) +
        (2 : KC) • contract p (fun i j => D i e x • L j f x) +
        contract p (Hess D Γ e x) • f x := by
  rw [funext₂ (s.hess_wrap Γ hf he hx), contract_add, contract_add, contract_add,
    contract_smul, contract_scalar,
    contract_comm p (fun i j => D i e x • L j f x) hp, two_smul KC]

end

namespace Genuine

variable {p : X → M} {μ ρ : KC} {θ k : X → V} {d e : X → KC}
  (m : Genuine u p μ ρ θ d e k)
include m

omit [ArcTheory] in
lemma phase (hx : x ∈ u) (i) :
    μ * D i e x = KC.I * e x * θ x i := by
  rw [m.theta x hx, Pi.smul_apply, smul_eq_mul, m.diff x i hx]
  ring

lemma phase₂ (hu : Room u) (hx : x ∈ u) (i j) :
    μ * D i (D j e) x =
      KC.I * e x * D i (fun y => θ y j) x -
        μ * e x * (k x i * k x j) := by
  have near := hu.germ
    (f := fun y => μ * D j e y) (g := fun y => KC.I * e y * θ y j)
    (fun _ hy => m.phase hy j) hx
  have he := m.regular x hx
  have hj := holAt_pi_iff.mp (m.theta_regular x hx) j
  have eq := difZ_congr near (Pi.single i 1)
  rw [(HolAt.const μ).difZ_mul (niceD m.regular j x hx),
    ((HolAt.const KC.I).mul he).difZ_mul hj,
    (HolAt.const KC.I).difZ_mul he] at eq
  simp only [difZ_const, zero_mul, zero_add] at eq
  rw [Cal.D_zoom, eq, ← Cal.D_zoom i e, m.diff x i hx,
    m.theta x hx, Pi.smul_apply, smul_eq_mul, Cal.D_zoom]
  linear_combination μ * e x * k x i * k x j * KC.I_mul_I

variable (Γ : Fin 4 → Fin 4 → V)

lemma phaseHess (hu : Room u) (hx : x ∈ u) (i j) :
    μ • Hess D Γ e x i j =
      (KC.I * e x) • EE.nablaCov Γ (θ x) (dv θ x) i j -
      (μ * e x) • (k x i * k x j) := by
  have s : μ * (∑ a, Γ a i j * D a e x) = KC.I * e x * (∑ a, Γ a i j * θ x a) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm μ, m.phase hx, mul_left_comm]
  simp only [Hess, EE.nablaCov, dv, smul_eq_mul, mul_sub, s, m.phase₂ hu hx]
  exact sub_right_comm _ _ _

lemma phaseBox (hu : Room u) (hx : x ∈ u) :
    (μ * ρ) * contract (p x) (Hess D Γ e x) =
      e x * ((KC.I * ρ) * contract (p x) (EE.nablaCov Γ (θ x) (dv θ x)) - d x) := by
  rw [mul_comm μ, mul_assoc, ← smul_eq_mul μ, ← contract_smul,
    funext₂ (m.phaseHess Γ hu hx), contract_sub, contract_smul, contract_smul, contract_sq,
    m.defect x hx, smul_eq_mul, smul_eq_mul]
  ring

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Module KC A] [IsScalarTower K KC A]
  {L : Fin 4 → (X → A) → X → A} {f : X → A}

omit [ArcTheory] [Module K A] [Prices A] [Cart A] [IsScalarTower K KC A] in
lemma first (s : Surf u L) (hf : Nice u f) (hx : x ∈ u) (i) :
    μ • L i (wrap e f) x =
      e x • (μ • L i f x + KC.I • θ x i • f x) := by
  rw [s.wrap hf m.regular i hx, smul_add, smul_smul μ (D i e x), m.phase hx]
  module

lemma box (s : Surf u L) (hu : Room u) (hf : Nice u f) (hx : x ∈ u) (hp : (p x).IsSymm) :
    (μ * ρ) • contract (p x) (Hess L Γ (wrap e f) x) =
      e x • ((μ * ρ) • contract (p x) (Hess L Γ f x) +
      (KC.I * ρ) • (
        contract (p x) (EE.nablaCov Γ (θ x) (dv θ x)) • f x +
        (2 : KC) • contract (p x) (fun i j => θ x i • L j f x)) -
      d x • f x) := by
  have cross :
      μ • contract (p x) (fun i j => D i e x • L j f x) =
      (KC.I * e x) • contract (p x) (fun i j => θ x i • L j f x) := by
    rw [← contract_smul, ← contract_smul]
    refine congrArg (contract (p x)) (funext₂ fun i j => ?_)
    rw [smul_smul, m.phase hx, smul_smul]
  rw [s.box_wrap Γ hf m.regular hx hp, smul_add, smul_add,
    smul_smul (μ * ρ) (contract _ (Hess D Γ e x)), m.phaseBox Γ hu hx,
    smul_comm (μ * ρ) (2 : KC), mul_comm μ ρ, mul_smul ρ μ, mul_smul ρ μ, cross]
  module

end Genuine

/-! ## Collar wave -/

lemma surfD (hu : Room u) : Surf (A := KC) u D where
  act i := acts hu (Cooks.kc.mpr ((Mixes.input ()).D i))
  wrap hf hw _ _ hx :=
    ((hw _ hx).difZ_mul (hf _ hx) _).trans (add_comm _ _)

namespace Genuine

variable {g : X → M} {μ ρ : KC} {θ k : X → V} {d e : X → KC}
  (m : Genuine u g μ ρ θ d e k)
include m

lemma scalar_box (hu : Room u) {f} (hf : Nice u f) (hx : x ∈ u) (hg : (g x).IsSymm) :
    (μ * ρ) * (∑ a, ∑ b, g x a b * D a (D b (wrap e f)) x) =
      e x * ((μ * ρ) * (∑ a, ∑ b, g x a b * D a (D b f) x) +
        (KC.I * ρ) * (bendY g θ x * f x +
          2 * (∑ a, ∑ b, g x a b * θ x a * D b f x)) - d x * f x) := by
  simpa only [contract, Hess, Pi.zero_apply, smul_eq_mul, EE.nablaCov, zero_mul,
    Finset.sum_const_zero, sub_zero, mul_assoc, bendY, dv]
    using m.box 0 (surfD hu) hu hf hx hg

lemma scalar_first (hu : Room u) (hx : x ∈ u)
    {J : Type} [Finite J] (j : Fin 4 → J → KC)
    {v : J → X → KC} (hv : ∀ i, Nice u (v i)) :
    (μ * ρ) * (∑ a, ∑ᶠ i, j a i * D a (wrap e (v i)) x) =
      e x * ((μ * ρ) * (∑ a, ∑ᶠ i, j a i * D a (v i) x) +
        (KC.I * ρ) * (∑ a, ∑ᶠ i, j a i * θ x a * v i x)) := by
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  have h := m.first (surfD hu) (hv i) hx a
  simp only [smul_eq_mul] at h
  rw [mul_comm μ, mul_assoc, mul_left_comm μ, h]
  ring

lemma y_rot (hu : Room u) (hx : x ∈ u) (hg : (g x).IsSymm)
    {A : Type} [Bins A] [AddCommGroup A] [SMul KC A] [Binned A]
    (j : Fin 4 → Belt A → Belt A → X → KC)
    (l : Belt A → Belt A → X → KC)
    {v : X → A} (hv : ∀ i, Nice u (fun y => bin i (v y))) :
    (μ*ρ) • YY g j l (wrap e v) x =
      e x • nY g j l μ ρ θ d v x := by
  apply bin_ext
  intro i
  let f := fun i y => bin i (v y)
  have cast (i y) : bin i (wrap e v y) = wrap e (f i) y :=
    bin_smul _ _ _
  have low : (∑ᶠ k, l i k x * wrap e (f k) x) =
      e x * (∑ᶠ k, l i k x * f k x) := by
    let := Fintype.ofFinite (Belt A)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [nY, trY, bin_add, bin_sub, bin_smul, YY, Yrow, walkY, driftY, Bins.bin_rebin, cast]
  rw [low, mul_add, mul_add, m.scalar_box hu (f := f i) (hv i) hx hg,
    m.scalar_first hu hx (fun a k => j a i k x) (v := f) hv]
  dsimp only [f]
  ring

end Genuine

/-! ## Covariant derivatives -/

section

omit [ArcTheory]

variable (g : X → M)

def LV (i : Fin 4) (v : X → V) (x : X) : V :=
  nablaCov g v x i

def LM (i : Fin 4) (h : X → M) (x : X) : M :=
  nabla g h x i

lemma secondV (v : X → V) (x : X) :
    secondCov g v x = Hess (LV g) (christ g x) v x := by
  funext i j k
  let n := fun y => nablaCov g v y
  change
    D i (fun y => n y j k) x -
        (∑ a, (christ g x a i j * n x a k + christ g x a i k * n x j a)) =
      (D i (fun y => n y j k) x - (∑ a, christ g x a i k * n x j a)) -
        (∑ a, christ g x a i j • n x a) k
  rw [Finset.sum_add_distrib, Finset.sum_apply]
  exact sub_add_eq_sub_sub_swap _ _ _

lemma secondM (h : X → M) (x : X) :
    second g h x = Hess (LM g) (christ g x) h x := by
  funext i j
  ext k l : 1
  let n := fun y => nabla g h y
  change
    D i (fun y => n y j k l) x -
      (∑ a, (christ g x a i j * n x a k l +
        christ g x a i k * n x j a l + christ g x a i l * n x j k a)) =
    (D i (fun y => n y j k l) x -
      (∑ a, (christ g x a i k * n x j a l + christ g x a i l * n x j k a))) -
       (∑ a, christ g x a i j • n x a) k l
  simp only [Matrix.sum_apply, add_assoc]
  rw [Finset.sum_add_distrib]
  exact sub_add_eq_sub_sub_swap _ _ _

end

variable {g : X → M} [Cal.ZoomTheory]

namespace Water

variable (s : Water u g)
include s

lemma surfV : Surf u (LV g) where
  act i := acts s.room (s.fetch.gradV.get i)
  wrap := by
    intro f w hf hw i x hx
    funext j
    unfold LV nablaCov EE.nablaCov
    simp only [Pi.add_apply, Pi.smul_apply, dv, wrap, smul_eq_mul]
    rw [Cal.D_mul (hw x hx) (hf.atV hx j), mul_sub, Finset.mul_sum]
    simp only [mul_left_comm (christ g x _ i j) (w x)]
    abel

lemma surfM : Surf u (LM g) where
  act i := acts s.room (s.fetch.gradM.get i)
  wrap := by
    intro f w hf hw i x hx
    ext j k : 1
    unfold LM nabla EE.nabla
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, dm, wrap, smul_eq_mul]
    rw [Cal.D_mul (hw x hx) (hf.atM hx j k), mul_sub, Finset.mul_sum]
    simp only [mul_left_comm (christ g x _ i _) (w x), mul_add]
    abel

end Water

/-! ## Exterior -/

/-- The context for algebra with a genuine mode in the exterior. -/
structure Voyage (u : Set X) (g : X → M) (μ ρ : KC) (θ : X → V)
    (d e : X → KC) (k : X → V) : Prop extends Water u g where
  mode : Genuine u (fun x => (g x)⁻¹) μ ρ θ d e k

namespace Voyage

variable {μ ρ : KC} {θ k : X → V} {d e : X → KC} {v : X → V} {h : X → M}
  (s : Voyage u g μ ρ θ d e k)
include s

lemma P_rot (hv : Nice u v) (hx : x ∈ u) :
    (μ*ρ) • P g (wrap e v) x = e x • nP g μ ρ θ d v x := by
  have box : (μ*ρ) • waveCov g (wrap e v) x =
      e x • ((μ*ρ) • waveCov g v x + (KC.I*ρ) • trV g θ v x - d x • v x) := by
    unfold waveCov trV
    simp only [mul_smul ((g x)⁻¹ _ _) (θ x _), secondV]
    exact s.mode.box _ s.toWater.surfV s.room hv hx (s.sea.symm x hx).inv
  unfold nP P
  rw [smul_add, box]
  rw [wrap, Matrix.mulVec_smul, Matrix.mulVec_smul]
  module

lemma F_rot (hh : Nice u h) (hx : x ∈ u) :
    (μ*ρ) • F g (wrap e h) x = e x • nF g μ ρ θ d h x := by
  have box : (μ*ρ) • wave g (wrap e h) x =
      e x • ((μ*ρ) • wave g h x + (KC.I*ρ) • trM g θ h x - d x • h x) := by
    unfold wave trM
    simp only [mul_smul ((g x)⁻¹ _ _) (θ x _), secondM]
    exact s.mode.box _ s.toWater.surfM s.room hh hx (s.sea.symm x hx).inv
  have z : potential g x (e x • sym (h x)) = e x • potential g x (sym (h x)) :=
    (acts s.room s.toWater.fetch.potential).smul hh.even (e x) hx
  unfold nF F
  rw [smul_add, box, wrap, sym_smul, z]
  module

lemma L_rot (hv : Nice u v) (hx : x ∈ u) :
    μ • deform g (wrap e v) x = e x • nL g μ θ v x := by
  have n (i j) :
      μ * nablaCov g (wrap e v) x i j =
      e x * (μ * nablaCov g v x i j + KC.I * (θ x i * v x j)) :=
    congrFun (s.mode.first s.toWater.surfV hv hx i) j
  ext i j : 1
  simp only [Matrix.smul_apply, nL, deform, Matrix.of_apply, Matrix.add_apply,
    EE.sym, smul_eq_mul]
  rw [mul_add, n, n]
  ring

lemma D_rot (hh : Nice u h) (hx : x ∈ u) :
    μ • divCov g (wrap e h) x = e x • nD g μ θ h x := by
  funext j
  have n (a b) :
      μ * nabla g (wrap e h) x a b j =
      e x * (μ * nabla g h x a b j + KC.I * (θ x a * h x b j)) :=
    congrArg (fun t : M => t b j) (s.mode.first s.toWater.surfM hh hx a)
  have d (h) : divCov g h x j = ∑ a, ∑ b, (g x)⁻¹ a b * nabla g h x a b j := rfl
  have sig : sigDiv g θ h x j = ∑ a, ∑ b, (g x)⁻¹ a b * θ x a * h x b j := by
    simp only [sigDiv, Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [(s.sea.symm x hx).inv.apply]
  simp only [nD, Pi.smul_apply, Pi.add_apply, smul_eq_mul, d, sig,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_left_comm μ, n]
  ring

lemma C_rot (hh : Nice u h) (hx : x ∈ u) :
    μ • C g (wrap e h) x = e x • nC g μ θ h x := by
  rw [← div_turn, turn_wrap]
  exact s.D_rot (s.toWater.aTurn.nice hh) hx

lemma rack_rot {T} (ht : Nice u T) (hv : Nice u v) (hx : x ∈ u) :
    μ • Rack g T (wrap e v) x = e x • nRack g T μ θ v x := by
  rw [Rack, jump_wrap]
  exact s.D_rot ((s.toWater.aJump ht).nice hv) hx

lemma axle_rot (T) (hv : Nice u v) (hx : x ∈ u) :
    μ • Axle g T (wrap e v) x = e x • nAxle g T μ θ v x := by
  rw [Axle, ← slice_smul, s.L_rot hv hx, slice_smul]
  rfl

lemma H_rot (hv : Nice u v) (hx : x ∈ u) :
    μ • H g (wrap e v) x = e x • nH g μ θ v x := by
  let a := fun y => (g y)⁻¹ *ᵥ v y
  have ha : Nice u a := s.toWater.aSharp.nice hv
  have wa : (fun y => (g y)⁻¹ *ᵥ wrap e v y) = wrap e a :=
    funext fun _ => Matrix.mulVec_smul ..
  let E₀ := einstein (-3) g
  rw [H, wa]
  change μ • lieCov (wrap e a) E₀ x = e x •
    (μ • lieCov a E₀ x + KC.I •
      EE.lieCov 0 (fun i => θ x i • a x) (E₀ x) 0)
  have n (i j) : μ * dv (wrap e a) x i j =
      e x * (μ * dv a x i j + KC.I * (θ x i * a x j)) :=
    s.mode.first (surfD s.room) (f := fun y => a y j)
      (fun _ hy => ha.atV hy j) hx i
  ext i j : 1
  simp only [lieCov, EE.lieCov, Matrix.smul_apply, Matrix.of_apply,
    Matrix.add_apply, Pi.smul_apply, Pi.zero_apply, zero_mul, zero_add, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_add, mul_add, ← mul_assoc μ (dv _ x i b), ← mul_assoc μ (dv _ x j b), n, n]
  simp only [wrap, Pi.smul_apply, smul_eq_mul]
  ring

omit [Cal.ZoomTheory] in
lemma Γ_rot (hh : Nice u h) (hx : x ∈ u) :
    μ • linChrist g (wrap e h) x = e x •
      (μ • linChrist g h x +
        KC.I • EE.christ (g x)⁻¹ (fun i => θ x i • h x)) := by
  have dmw : μ • dm (wrap e h) x =
      e x • (μ • dm h x + KC.I • (fun i => θ x i • h x)) := by
    funext i
    ext j l : 1
    exact s.mode.first (surfD s.room) (f := fun y => h y j l)
      (fun _ hy => hh.atM hy j l) hx i
  have r := EE.christ_linear (g x)⁻¹
  have l := EE.christ_linear_left (dm g x)
  unfold linChrist EE.linChrist
  rw [smul_add, ← r.map_smul, dmw,
    show wrap e h x = e x • h x from rfl]
  simp only [r.map_smul, r.map_add, (EE.linInv_linear _).map_smul, l.map_smul]
  rw [smul_comm μ (e x)]
  simp only [smul_add]
  exact add_right_comm _ _ _

omit s [ArcTheory] [Cal.ZoomTheory] in
private lemma div_smul (c : KC) (p : M) (Γ) (h) (dh) :
    EE.divCov (c • p) Γ h dh = c • EE.divCov p Γ h dh := by
  funext i
  simp only [EE.divCov, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

omit s [ArcTheory] [Cal.ZoomTheory] in
private lemma div_linear (p : M) (h) :
    IsLinearMap KC (fun Γ => EE.divCov p Γ h 0) where
  map_add a b := by
    funext i
    simp only [EE.divCov, EE.nabla, Matrix.of_apply, Pi.add_apply,
      Pi.zero_apply, Matrix.zero_apply, zero_sub, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_add, ← neg_add, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul c a := by
    funext i
    simp only [EE.divCov, EE.nabla, Matrix.of_apply, Pi.smul_apply,
      Pi.zero_apply, Matrix.zero_apply, zero_sub, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm c, mul_neg c, Finset.mul_sum]
    simp only [mul_add, mul_assoc]

omit [Cal.ZoomTheory] in
lemma B_rot (hh : Nice u h) (hx : x ∈ u) :
    μ • B g (wrap e h) x = e x • nB g μ θ h x := by
  unfold nB B varDivCov sigB
  have f := div_linear (g x)⁻¹ (einstein (-3) g x)
  rw [smul_neg, smul_add, ← f.map_smul, s.Γ_rot hh hx,
    show wrap e h x = e x • h x from rfl,
    (EE.linInv_linear _).map_smul, div_smul, smul_comm μ (e x)]
  simp only [f.map_smul, f.map_add, smul_add, smul_neg]
  abel

end Voyage

end

/-!
# Through the wave gauge

We finish the proof of `Waves.GaugeTheory`, rotating the reduced equations
to actual fields, where the unreduced equations hold.
-/

section

open ZoomCalc EE.Spot

section

variable [Zoom]

/-- Physical gauge vector. -/
def kick (μ : KC) (e : X → KC) (b : X → V) : X → V := μ • wrap e b

namespace Voyage

variable [ArcTheory] [Cal.ZoomTheory]
  {u : Set X} {x : X} {g : X → M} {μ ρ : KC} {θ k : X → V} {d e : X → KC}
  (s : Voyage u g μ ρ θ d e k)
include s

variable {v : X → V} {w : X → M}

omit [ArcTheory] [Cal.ZoomTheory] in
lemma niceKick (hv : Nice u v) : Nice u (kick μ e v) :=
  (hv.wrap s.mode.regular).smul μ

lemma defKick (hv : Nice u v) (hx : x ∈ u) :
    deform g (kick μ e v) x = e x • nL g μ θ v x := by
  rw [kick, s.toWater.aDef.smul (hv.wrap s.mode.regular) _ hx, s.L_rot hv hx]

lemma hKick (hv : Nice u v) (hx : x ∈ u) :
    H g (kick μ e v) x = e x • nH g μ θ v x := by
  have a : Acts u (H g) := acts s.room s.toWater.fetch.errH
  rw [kick, a.smul (hv.wrap s.mode.regular) _ hx, s.H_rot hv hx]

lemma wave_eq (hw : Nice u w) (hx : x ∈ u) (t : M) :
    nF g μ ρ θ d w x = (-2*μ*ρ) • rev (g x) t ↔
      F g (wrap e w) x = (-2 : KC) • rev (g x) (e x • t) := by
  rw [← smul_right_inj (s.mode.valid x hx),
    ← s.F_rot hw hx,
    show e x • ((-2*μ*ρ) • rev (g x) t) =
      (μ*ρ) • (-2 : KC) • rev (g x) (e x • t) by rw [rev_smul]; module,
    smul_right_inj (mul_ne_zero s.mode.mu s.mode.rho)]

lemma rack_eq {T : X → V} (ht : Nice u T) {f h} (hf : Nice u f)
    (hh : Nice u h) (hv : Nice u v) (hx : x ∈ u) :
    nRack g T μ θ v x = nD g μ θ f x - nB g μ θ h x ↔
      Rack g T (wrap e v) x = divCov g (wrap e f) x - B g (wrap e h) x := by
  rw [← smul_right_inj (s.mode.valid x hx), smul_sub,
    ← s.rack_rot ht hv hx, ← s.D_rot hf hx, ← s.B_rot hh hx, ← smul_sub,
    smul_right_inj s.mode.mu]

lemma sub_p (hw : Nice u w) (hx : x ∈ u) (h : P g (C g (wrap e w)) x = 0) :
    nP g μ ρ θ d (nC g μ θ w) x = 0 := by
  have hc := s.toWater.aC.nice (hw.wrap s.mode.regular)
  have eq : ∀ y ∈ u, (μ • C g (wrap e w)) y = wrap e (nC g μ θ w) y :=
    fun _ hy => s.C_rot hw hy
  have hn := ((hc.smul μ).congr s.room eq).unwrap s.room s.mode.regular s.mode.valid
  apply (smul_right_inj (s.mode.valid x hx)).mp
  rw [← s.P_rot hn hx, ← s.toWater.aP.congr eq hx, s.toWater.aP.smul hc μ hx,
    h, smul_zero, smul_zero, smul_zero]

lemma sub_vanish (hw : Nice u w) (hx : x ∈ u) (h : nC g μ θ w x = 0) :
    C g (wrap e w) x = 0 := by
  rw [← smul_right_inj s.mode.mu, s.C_rot hw hx, h, smul_zero, smul_zero]

variable [EE.Theory]

/-! ## Wave system implies Aug -/

lemma forward {T} (ht : Nice u T) {f r b ξ h}
    (hc : Chain u g T μ ρ θ d f r w b ξ h)
    (hf : Nice u f) (hw : Nice u w) (hb : Nice u b) (hξ : Nice u ξ) (hh : Nice u h) :
    let z := nC g μ θ (even w)
    (∀ x ∈ u, nP g μ ρ θ d z x = 0) ∧
    ((∀ x ∈ u, z x = 0) →
      ∀ x ∈ u, Aug g T (fun y => e y • (h y + anti (f y), ξ y)) x =
        e x • (f x, r x)) := by
  -- The physical fields.
  let W := wrap e (even w)
  let v := kick μ e b
  let f₀ := wrap e (even f)
  let J := jump g T (wrap e ξ)
  let t := f₀ - J
  have se := s.mode.regular
  have a := s.toWater
  have nv := s.niceKick hb
  have nW : Nice u W := hw.even.wrap se
  have nf : Nice u f₀ := hf.even.wrap se
  have nJ : Nice u J := (a.aJump ht).nice (hξ.wrap se)
  have sh (x) (hx : x ∈ u) : (h x).IsSymm := by
    rw [hc.shift x hx]
    exact (sym_isSymm _).sub (nL_isSymm ..)
  have sh' : ∀ x ∈ u, (wrap e h x).IsSymm := fun x hx => (sh x hx).smul _
  have sW : ∀ x ∈ u, (W x).IsSymm := fun _ _ => (sym_isSymm _).smul _
  have shift (x) (hx : x ∈ u) : wrap e h x = W x - deform g v x := by
    rw [wrap, hc.shift x hx, smul_sub, ← s.defKick hb hx]
    rfl
  have consistent (x) (hx : x ∈ u) : divCov g t x = B g (wrap e h) x := by
    have eq : divCov g J x = _ :=
      (s.rack_eq ht hf.even hh hξ hx).mp (hc.rack x hx)
    rw [a.aDiv.sub nf nJ hx, eq, sub_sub_cancel]
  have eq (x) (hx : x ∈ u) :
      (2 : KC) • (E g (wrap e h) x - t x) = rev (g x) (deform g (C g W) x) := by
    apply (a.gauge_iff nW sW nv shift hx _).mp
    have raw : F g (wrap e w) x = (-2 : KC) • rev (g x) (t x + H g v x) := by
      have z := (s.wave_eq hw hx _).mp (hc.wave x hx)
      rw [smul_add, smul_sub, ← s.hKick hb hx,
        show e x • jump g T ξ x = J x from congrFun (jump_wrap ..).symm x] at z
      exact z
    have st : (t x).IsSymm :=
      ((sym_isSymm _).smul _).sub (jump_isSymm ..)
    rw [show W = even (wrap e w) from (even_wrap ..).symm,
      a.F_even (hw.wrap se) hx, raw, sym_eq]
    exact (rev_isSymm (a.sea.symm x hx) (st.add (a.symH nv hx))).smul _
  obtain ⟨p, sol⟩ := a.recover (hh.wrap se) sh' (nf.sub nJ) (a.aC.nice nW) consistent eq
  refine ⟨fun x hx => s.sub_p hw.even hx (p x hx), ?_⟩
  -- If subsidiary constraint vanishes, transfer back.
  intro hz x hx
  have solved := sol (fun y hy => s.sub_vanish hw.even hy (hz y hy)) x hx
  have slot : slice (T x) (h x) = r x := by
    rw [hc.shift x hx, slice_sub, ← nAxle, hc.axle x hx, sub_sub_cancel]
  let H₀ := fun y => e y • (h y + anti (f y))
  have first (y) (hy : y ∈ u) : even H₀ y = wrap e h y := by
    dsimp only [even, wrap, H₀]
    rw [sym_smul, sym_add, sym_anti, sym_eq (sh y hy), add_zero]
  apply (aug_eq g T H₀ (wrap e ξ) _ _).mpr
  rw [a.aE.congr first hx, first x hx, solved, wrap, slice_smul, slot]
  refine ⟨?_, rfl⟩
  rw [anti, ← even, first x hx]
  change
    (e x • sym (f x) - J x) +
      (e x • (h x + anti (f x)) - e x • h x) + J x = e x • f x
  rw [smul_add, add_sub_cancel_left, anti, smul_sub]
  abel

/-! ## Homogeneous converse -/

lemma impose {h : X → M} {b : X → V} (hh : Nice u h) (hb : Nice u b)
    (hx : x ∈ u) (p : μ • nP g μ ρ θ d b x = -ρ • nC g μ θ h x) :
    C g (wrap e h + deform g (kick μ e b)) x = 0 := by
  have a := s.toWater
  have se := s.mode.regular
  have nv := s.niceKick hb
  rw [a.aC.add (hh.wrap se) (a.aDef.nice nv) hx, a.subsidiary nv hx,
    kick, a.aP.smul (hb.wrap se) μ hx]
  apply (smul_right_inj (mul_ne_zero s.mode.mu s.mode.rho)).mp
  rw [smul_add, smul_zero, smul_comm (μ*ρ) μ, s.P_rot hb hx,
    smul_comm μ (e x), p, mul_comm μ, mul_smul, s.C_rot hh hx]
  module

lemma backward {T} (ht : Nice u T) {h : X → M} {ξ b : X → V}
    (aug : ∀ y ∈ u, Aug g T (fun x => e x • (h x, ξ x)) y = 0)
    (hh : Nice u h) (hξ : Nice u ξ)
    (p : ∀ y ∈ u, μ • nP g μ ρ θ d b y = -ρ • nC g μ θ h y)
    (hb : Nice u b) :
    Chain u g T μ ρ θ d 0 0 (fun x => h x + nL g μ θ b x) b ξ h := by
  let w := fun x => h x + nL g μ θ b x
  let v := kick μ e b
  let H₀ := wrap e h
  let W := wrap e w
  let J := jump g T (wrap e ξ)
  have a := s.toWater
  have se := s.mode.regular
  have nh : Nice u H₀ := hh.wrap se
  have nv := s.niceKick hb
  obtain ⟨sh, eq, row⟩ :=
    (a.aug_iff T nh (wrap e ξ) (f := fun _ => 0)
      (fun _ _ => Matrix.isSymm_zero) (fun _ => 0)).mp aug
  have proj (x) (hx : x ∈ u) : sym (w x) = w x := by
    have sh₁ : sym (h x) = h x := by
      rw [← smul_right_inj (s.mode.valid x hx), ← sym_smul]
      exact sym_eq (sh x hx)
    unfold w
    rw [sym_add, sh₁, sym_eq (nL_isSymm ..)]
  change Chain _ _ _ _ _ _ _ _ _ w _ _ _
  constructor
  · intro x hx
    have van : slice (T x) (h x) = 0 := by
      rw [← smul_right_inj (s.mode.valid x hx), smul_zero, ← slice_smul]
      exact row x hx
    rw [proj x hx, Pi.zero_apply, sub_zero]
    unfold w nAxle slice
    unfold slice at van
    rw [Matrix.vecMul_add, van, zero_add]
  · intro x hx
    rw [proj x hx]; exact (add_sub_cancel_right _ _).symm
  · intro x hx
    simp only [Pi.zero_apply, sym_zero]
    apply (s.rack_eq ht (.const 0) hh hξ hx).mpr
    have nJ := (a.aJump ht).nice (hξ.wrap se)
    have z := a.aDiv.of_zero (f := E g H₀ + J) eq hx
    rw [a.aDiv.add (a.aE.nice nh) nJ hx, a.bianchi nh sh hx, add_comm] at z
    rw [a.aDiv.of_zero (f := wrap e fun _ => 0) (fun _ _ => smul_zero _) hx]
    exact eq_sub_of_add_eq z
  · have sum (x) (hx : x ∈ u) : W x = (H₀ + deform g v) x := by
      unfold W H₀ wrap w
      rw [smul_add, ← s.defKick hb hx]
      rfl
    have shift (x) (hx : x ∈ u) : H₀ x = W x - deform g v x := by
      rw [sum x hx, Pi.add_apply, add_sub_cancel_right]
    have nW : Nice u W :=
      (nh.add (a.aDef.nice nv)).congr s.room (fun y hy => (sum y hy).symm)
    have nw := nW.unwrap s.room se s.mode.valid
    have sW (x) (hx : x ∈ u) : (W x).IsSymm := by
      rw [sum x hx]; exact (sh x hx).add (deform_isSymm ..)
    have van (x) (hx : x ∈ u) : C g W x = 0 :=
      (a.aC.congr sum hx).trans (s.impose hh hb hx (p x hx))
    intro x hx
    apply (s.wave_eq nw hx _).mpr
    rw [Pi.zero_apply, sym_zero, zero_sub, smul_add, smul_neg, ← s.hKick hb hx,
      show e x • jump g T ξ x = J x from congrFun (jump_wrap ..).symm x]
    apply (a.gauge_iff nW sW nv shift hx _).mpr
    rw [sub_neg_eq_add, show E g H₀ x + J x = 0 from eq x hx,
      smul_zero, a.aDef.of_zero van hx, rev_zero]

/-! ## Vacuum cancellation -/

lemma cancel (vac : ∀ x ∈ u, einstein (-3) g x = 0)
    {l : X → M} (hl : Nice u l) (hs : ∀ x ∈ u, (l x).IsSymm) (hw : Nice u w)
    (hwave : ∀ x ∈ u, nF g μ ρ θ d w x =
      (2*μ*ρ) • rev (g x) ((e x)⁻¹ • E g (wrap e l) x)) :
    let z := nC g μ θ (even w)
    (∀ x ∈ u, nP g μ ρ θ d z x = 0) ∧
    ((∀ x ∈ u, z x = 0) → ∀ {v}, Nice u v →
      ∀ x ∈ u, E g (wrap e (l + even w + nL g μ θ v)) x = 0) := by
  let W := wrap e (even w)
  let L := wrap e l
  let r := -E g L
  have a := s.toWater
  have se := s.mode.regular
  have nL₀ : Nice u L := hl.wrap se
  have sL : ∀ x ∈ u, (L x).IsSymm := fun x hx => (hs x hx).smul _
  have nW : Nice u W := hw.even.wrap se
  have sW : ∀ x ∈ u, (W x).IsSymm := fun _ _ => (sym_isSymm _).smul _
  have nr : Nice u r := (a.aE.nice nL₀).neg
  have consistent (x) (hx : x ∈ u) : divCov g r x = B g W x := by
    rw [a.aDiv.neg (a.aE.nice nL₀) hx, a.bianchi nL₀ sL hx,
      vacB s.room vac _ hx, vacB s.room vac _ hx, neg_zero]
  have eq (x) (hx : x ∈ u) :
      (2 : KC) • (E g W x - r x) = rev (g x) (deform g (C g W) x) := by
    have raw : F g (wrap e w) x = (-2 : KC) • rev (g x) (r x) := by
      rw [← smul_inv_smul₀ (s.mode.valid x hx) (r x), ← s.wave_eq hw hx,
        hwave x hx]
      unfold r L
      rw [Pi.neg_apply, smul_neg, rev_neg, neg_mul, neg_mul, neg_smul, smul_neg, neg_neg]
    rw [← a.reduced_iff nW sW hx,
      show W = even (wrap e w) from (even_wrap ..).symm,
      a.F_even (hw.wrap se) hx, raw, sym_eq]
    exact (rev_isSymm (s.sea.symm x hx) (a.symE nL₀ sL hx).neg).smul _
  obtain ⟨p, sol⟩ := a.recover nW sW nr (a.aC.nice nW) consistent eq
  refine ⟨fun x hx => s.sub_p hw.even hx (p x hx), ?_⟩
  intro hz v hv x hx
  have solved : E g W x = -E g L x :=
    sol (fun y hy => s.sub_vanish hw.even hy (hz y hy)) x hx
  have sum (y) (hy : y ∈ u) : wrap e (l + even w + nL g μ θ v) y =
      (L + W + deform g (kick μ e v)) y := by
    rw [wrap, Pi.add_apply, Pi.add_apply, smul_add, smul_add, ← s.defKick hv hy]
    rfl
  have nv := s.niceKick hv
  rw [a.aE.congr sum hx, a.aE.add (nL₀.add nW) (a.aDef.nice nv) hx,
    a.aE.add nL₀ nW hx, solved, add_neg_cancel, a.lie nv hx, vacH s.room vac _ hx, add_zero]

end Voyage

end

theorem gauge [Cal.ZoomTheory] [ArcTheory] [EE.Theory] : GaugeTheory where
  links hu _ hg _ ht _ _ _ _ _ _ m := by
    have s : Voyage _ _ _ _ _ _ _ _ := ⟨⟨hu, hg⟩, m⟩
    exact
      { sound := s.forward ht
        homogeneous := s.backward ht
        rack_rot := fun hv _ hx => s.rack_rot ht hv hx
        axle_rot := fun hv _ hx => s.axle_rot _ hv hx }
  y_rot hu _ hg _ _ _ _ _ _ m _ _ _ _ _ j l _ hv x hx :=
    m.y_rot hu hx (hg x hx) j l hv
  cancel hu _ hg vac _ _ _ _ _ _ m _ _ hl hs hw hf := by
    have s : Voyage _ _ _ _ _ _ _ _ := ⟨⟨hu, hg⟩, m⟩
    exact s.cancel vac hl hs hw hf

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Waves.gauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves
