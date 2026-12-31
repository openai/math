module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSchBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKIP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs

/-!
# Schwartz data up to flat errors

Packets in the reflecting argument (notably ADS chapter Q) are Schwartz
functions; we often need to work up to errors of arbitrarily high order.
For efficient estimates and algebra we use the quotient field `K`. Here
is the reading relation between raw Schwartz data (the real-world side)
and functions on `K`-spaces: `RapLift`.

A priori this is rather weak: raw seminorms of moderate growth, and value
compatibility at all inputs of moderate growth. We do **not** require any
rate (the polynomial power could grow arbitrarily fast with the seminorm
index), analyticity in the quotient, or effective compact support.
Nevertheless the data are determined up to errors flat in **every**
Schwartz seminorm, since derivatives are controlled at readable points
by calculus transfer, while at other points one can use decay.

For soft packets (`SoftZ`, functions with a finite phase-space bandwidth),
representatives always exist. One can use a renderer: start with any raw
model and filter it at a sufficiently fine scale. This works in families
with a uniform bandwidth too.

Moreover **having** a finite bandwidth is detected on any representatives
by an affine rate condition on their seminorms.

The API `BridgeTheory` here gives these facts as well as Fourier and L²
compatibility. This is part of bridging theorems in ADS on real Schwartz
data (e.g., free fields on the cylinder) with the symbolic calculations
on wave packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Pack
open ZoomCalc Ultra

variable {R S : Type}
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

variable [Zoom]

structure TameRap (g : Hy (R → S)) : Prop where
  rapid : Ev (Rapid g)
  mod (n : ℕ) : Moderate (spn n g)

section
variable {A B : Type} [Reps A R] [Reps B S]

structure RapLift (f : A → B) (g : Hy (R → S)) : Prop extends TameRap g where
  models : ModelsOn f g Set.univ

/-- An attempted raw representative. -/
def rapRep (f : A → B) : Hy (R → S) :=
  Classical.epsilon (α := Hy (R → S)) (RapLift f)

variable {f f' : A → B} {g : Hy (R → S)}

theorem RapLift.rep (h : RapLift f g) : RapLift f (rapRep f) :=
  Classical.epsilon_spec ⟨_, h⟩

theorem RapLift.lifts (h : RapLift f g) : Lifts f := ⟨_, h.models⟩

theorem RapLift.reads (h : RapLift f g) {a : A} {x : Hy R}
    (hx : Reads a x) : Reads (f a) (g x) :=
  h.models (Set.mem_univ _) hx

theorem RapLift.uniq (h : RapLift f g) (h' : RapLift f' g) : f = f' :=
  funext fun a => (h.reads (.rep a)).uniq (h'.reads (.rep a))

theorem RapLift.shadowZ_eq [Nonempty B] (h : RapLift f g) : shadowZ A B g = f :=
  funext fun _ => h.models.shadowZ_eq (Set.mem_univ _)

end

/-! ## Elementary operations -/

variable {g g' : Hy (R → S)}

namespace TameRap

theorem congr (h : TameRap g) (e : Ev (g = g')) : TameRap g' where
  rapid := (e.and h.rapid).mono fun h => h.1 ▸ h.2
  mod n := (h.mod n).congr (e.mono (congrArg (spn n)))

theorem zero : TameRap (R:=R) (S:=S) 0 where
  rapid := .of_forall rapid_zero
  mod n := by rw [spn_zero]; exact .const _

theorem add (h : TameRap g) (h' : TameRap g') : TameRap (g + g') where
  rapid := (h.rapid.and h'.rapid).mono fun h => h.1.add h.2
  mod n := ((h.mod n).add (h'.mod n)).of_bound (.of_le
    (.of_forall (spn_nonneg ..))
    ((h.rapid.and h'.rapid).mono fun h => h.1.spn_add h.2 _))

theorem neg (h : TameRap g) : TameRap (-g) where
  rapid := h.rapid.mono fun h => h.neg
  mod n := by simp only [spn_neg]; exact h.mod n

theorem sub (h : TameRap g) (h' : TameRap g') : TameRap (g - g') := by
  simp only [sub_eq_add_neg]; exact h.add h'.neg

theorem smul {L : Type} [NormedField L] [NormedSpace L S] [SMulCommClass ℝ L S]
    (h : TameRap g) {r : Hy L} (hr : Moderate ‖r‖) : TameRap (r • g) where
  rapid := h.rapid.mono fun h => h.smul _
  mod n := (hr.mul (h.mod n)).congr (h.rapid.mono fun h => (h.spn_smul ..).symm)

theorem post {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (h : TameRap g) {L : Hy (S →L[ℝ] T)} (hL : Moderate ‖L‖) :
    TameRap (fun x ↦ L (g x)) where
  rapid := h.rapid.mono fun h => h.post _
  mod n := (hL.mul (h.mod n)).of_bound (.of_le
    (.of_forall (spn_nonneg ..))
    (h.rapid.mono fun h => h.spn_post ..))

theorem fderiv (h : TameRap g) : TameRap (fderiv ℝ g) where
  rapid := h.rapid.mono fun h => h.fderiv
  mod n := (h.mod (n+1)).of_bound (.of_le
    (.of_forall (spn_nonneg ..))
    (h.rapid.mono fun h => h.spn_fderiv n))

theorem fderiv_apply (h : TameRap g) {v : Hy R} (hv : Moderate ‖v‖) :
    TameRap (fun x ↦ _root_.fderiv ℝ g x v) where
  rapid := h.rapid.mono fun h => h.fderiv_apply _
  mod n := (hv.mul (h.mod (n+1))).of_bound (.of_le
    (.of_forall (spn_nonneg ..))
    (h.rapid.mono fun h => h.spn_fderiv_apply ..))

theorem tameZ {A : Type} [Reps A R] (h : TameRap g) : TameZ g (Set.univ : Set A) :=
  fun _ _ x _ n => ⟨h.rapid.mono fun h => (h.smooth_nat n).contDiffAt,
    (h.mod n).of_bound (.of_le (.of_forall (norm_nonneg _))
      (h.rapid.mono fun h => h.norm_iter_le le_rfl x))⟩

end TameRap

namespace RapLift

variable {A B : Type} [Reps A R] [Reps B S] {f f' : A → B}

theorem congr (h : RapLift f g) (e : Ev (g = g')) : RapLift f g' where
  toTameRap := h.toTameRap.congr e
  models := fun _ _ _ hx => (h.reads hx).congr (e.mono fun e => congrFun e _)

theorem tame (h : RapLift f g) : TameZ g (Set.univ : Set A) := h.toTameRap.tameZ

theorem smul {D L : Type}
    [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D] [SMul D B]
    [NormedField L] [NormedSpace ℝ L] [Reps D L] [RepsCart D L]
    [NormedSpace L S] [SMulCommClass ℝ L S] [RepsSMul D L B S]
    (h : RapLift f g) {d : D} {r : Hy L} (hr : Reads d r) : RapLift (d • f) (r • g) where
  toTameRap := h.toTameRap.smul hr.moderate_norm
  models := fun _ _ _ hx => hr.smul (h.reads hx)

theorem post {C T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [Reps C T]
    (h : RapLift f g) {l : B → C} {L : Hy (S →L[ℝ] T)}
    (hL : Moderate ‖L‖) (hl : ModelsOn l (fun x ↦ L x) Set.univ) :
    RapLift (fun a ↦ l (f a)) (fun x ↦ L (g x)) where
  toTameRap := h.toTameRap.post hL
  models := fun _ _ _ hx => hl (Set.mem_univ _) (h.reads hx)

variable [AddCommGroup B] [RepsGroup B S]

theorem zero : RapLift (0 : A → B) 0 where
  toTameRap := .zero
  models := fun _ _ _ _ => .zero

theorem add (h : RapLift f g) (h' : RapLift f' g') : RapLift (f+f') (g+g') where
  toTameRap := h.toTameRap.add h'.toTameRap
  models := fun _ _ _ hx => (h.reads hx).add (h'.reads hx)

theorem neg (h : RapLift f g) : RapLift (-f) (-g) where
  toTameRap := h.toTameRap.neg
  models := fun _ _ _ hx => (h.reads hx).neg

theorem sub (h : RapLift f g) (h' : RapLift f' g') : RapLift (f-f') (g-g') where
  toTameRap := h.toTameRap.sub h'.toTameRap
  models := fun _ _ _ hx => (h.reads hx).sub (h'.reads hx)

end RapLift

/-! ## Families and suprema -/

section
omit [Zoom]

private theorem ev_choice_finite {ι : Type} [Finite ι] {p : Hy (ι → Prop)}
    (h : Ev (∃ i, p i)) : ∃ i, Ev (p i) := by
  obtain ⟨i,hi⟩ := Filter.frequently_exists.mp (Ultrafilter.frequently_iff_eventually.mpr h)
  exact ⟨i, Ultrafilter.frequently_iff_eventually.mp hi⟩

private theorem exists_big_deriv (n : ℕ) (f : R → S) :
    ∃ k : Fin (n+1), ∃ x,
      spn n f ≤ 2 * ((1 + ‖x‖)^n * ‖iteratedFDeriv ℝ k.val f x‖) := by
  by_cases hn : 0 < spn n f
  · by_contra! h
    have : SpBound n f (spn n f / 2) :=
      fun k hk x => (le_div_iff₀' zero_lt_two).mpr (h ⟨k,Nat.lt_succ_of_le hk⟩ x).le
    exact (half_lt_self hn).not_ge this.spn_le
  · exact ⟨0,0,(not_lt.mp hn).trans (by positivity)⟩

/-- For every hyper-family, a single test bounds the seminorm up to factor two. -/
theorem spn_le_two_mul_test (n : ℕ) (g : Hy (R → S)) :
    ∃ k ≤ n, ∃ x : Hy R,
      Ev (spn n g ≤ 2 * ((1 + ‖x‖)^n * ‖iteratedFDeriv ℝ k g x‖)) := by
  obtain ⟨k,h⟩ := ev_choice_finite (.of_forall (exists_big_deriv n g))
  exact ⟨k, Nat.le_of_lt_succ k.isLt, ev_exists.mp h⟩

theorem spn_bound_of_test {b : Budget} {n : ℕ} {c : Hy ℝ}
    (h : ∀ k ≤ n, ∀ x : Hy R, (1 + ‖x‖)^n * ‖iteratedFDeriv ℝ k g x‖ ≲[b] c) :
    spn n g ≲[b] c := by
  obtain ⟨k,hk,x,hx⟩ := spn_le_two_mul_test n g
  apply Budget.Bound.trans _ (h k hk x)
  apply b.of_at (b.const 2)
  exact hx.mono fun hx => by
    rw [abs_of_nonneg (spn_nonneg ..), abs_of_nonneg (by positivity)]
    exact hx

theorem test_bound_spn (hg : Ev (Rapid g)) (b : Budget) {k n : ℕ} (hk : k ≤ n) (x : Hy R) :
    (1 + ‖x‖)^n * ‖iteratedFDeriv ℝ k g x‖ ≲[b] spn n g :=
  Budget.Bound.of_le (.of_forall fun [_] => by positivity) (hg.mono fun h => h.bound n k hk x)

end

theorem TameRap.of_tests (h : Ev (Rapid g))
    (hm : ∀ n : ℕ, ∀ k ≤ n, ∀ x : Hy R, Moderate ((1 + ‖x‖)^n * ‖iteratedFDeriv ℝ k g x‖)) :
    TameRap g := ⟨h, fun n => spn_bound_of_test (hm n)⟩

theorem TameRap.tail_flat (h : TameRap g) {k n : ℕ} (hk : k ≤ n) {x : Hy R}
    (hx : ¬ Moderate ‖x‖) :
    Flat ((1 + ‖x‖)^n * ‖iteratedFDeriv ℝ k g x‖) := by
  by_contra hf
  have hz := (Budget.Bound.refl (1 + ‖x‖)).mul (of_not_flat hf)
  simp only [mul_one, ← mul_assoc, ← pow_succ'] at hz
  apply hx
  exact ((h.mod (n+1)).of_bound
    (hz.trans (test_bound_spn h.rapid _ (Nat.le_succ_of_le hk) x))).of_bound
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_add_of_nonneg_left zero_le_one)))

namespace RapLift

variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R] [RepsCart A R]
  [Reps B S]
  {f : A → B}

/-- Bounding seminorms only requires testing at readable inputs. -/
theorem spn_thin (h : RapLift f g) {p : ℝ} {n : ℕ}
    (ht : ∀ k ≤ n, ∀ (a : A) (x : Hy R), Reads a x →
      (1 + ‖x‖)^n * ‖iteratedFDeriv ℝ k g x‖ ≲[thin] stepR p) :
    spn n g ≲[thin] stepR p := by
  apply spn_bound_of_test
  intro k hk x
  by_cases hx : Moderate ‖x‖
  · exact ht k hk _ x hx.reads_ofZ
  · exact (h.toTameRap.tail_flat hk hx).thin _

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [RepsCart B S]

theorem price_iff (h : RapLift f g) {p : ℝ} :
    Price p f ↔ spn 0 g ≲[thin] stepR p := by
  constructor
  · intro hp
    apply h.spn_thin
    intro k hk a x hx
    rw [Nat.eq_zero_of_le_zero hk]
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul]
    exact (h.reads hx).price_norm_iff.mp (hp a)
  · intro hp a
    exact (h.reads (.rep a)).price_norm_iff.mpr
      ((Budget.Bound.of_le (.of_forall (norm_nonneg _))
        (h.rapid.mono fun h => h.norm_le 0 _)).trans hp)

theorem exists_price (h : RapLift f g) : ∃ p, Price p f := by
  obtain ⟨c,hc⟩ := (h.mod 0).exists_value
  obtain ⟨p,hp⟩ := ZoomCalc.exists_price c
  exact ⟨p,h.price_iff.mpr (hc.price_iff.mp hp)⟩

end RapLift

end Pack
end

section
namespace Pack
open ZoomCalc Ultra MeasureTheory

section
variable {R S : Type}
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Make a Schwartz representative at a sufficiently fine scale. -/
def rapRender (s : ℝ) (g : R → S) : R → S :=
  realizeRaw s ({x | ‖x‖ ≤ s⁻¹}.indicator g)
end

/-! ## Cartesian volume compatibility -/

section
variable [Zoom]

/-- Cartesian coordinates in the raw space agree with those used in the
representation, up to permutation. -/
class AlignedCart (A R : Type)
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R] [Cartesian R] : Prop where
  perm : ∃ e : Cart.Index A ≃ Cartesian.Idx R, ∀ x : R, ∀ i,
    RepsCart.coord (A := A) x i = Cartesian.coords x (e i)

instance : AlignedCart K ℝ := ⟨.refl _, fun _ _ => rfl⟩

instance {ι : Type} [Fintype ι] : AlignedCart (ι → K) (ι → ℝ) :=
  ⟨Equiv.sigmaUnique ι (fun _ => Unit), fun _ _ => rfl⟩

instance {A R B S : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
    [Cartesian R] [AlignedCart A R]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]
    [Cartesian S] [AlignedCart B S] :
    AlignedCart (A × B) (R × S) where
  perm := by
    obtain ⟨e,he⟩ := AlignedCart.perm (A := A) (R := R)
    obtain ⟨d,hd⟩ := AlignedCart.perm (A := B) (R := S)
    refine ⟨Equiv.sumCongr e d, ?_⟩
    rintro x (i|i)
    · exact he x.1 i
    · exact hd x.2 i

end

/-! ## Bridge API

From any `TameRap`, take `shadowZ`. The resulting kernel consists exactly
of those with flat seminorms. Thus e.g. any `RapOp` will descend without
ambiguity. There is no softness assumption in these statements!

The image includes all `SoftZ` packets. Moreover the representative can
be made from any raw model at any sufficiently fine scale by a single
algorithm, independent of the zoom, and so also in families. Use `rapRep`
instead if a canonical choice is desired. For such packets the integrals
are read from representatives too.
-/

-- Local shorthand for Cartesian shapes with representations

local macro "∀norm " R:ident ", " t:term : term =>
  `(∀ {$R : Type} [NormedAddCommGroup $R] [NormedSpace ℝ $R], $t)
local macro "∀shape " A:ident R:ident ", " t:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A],
      ∀norm $R, ∀ [Reps $A $R] [RepsCart $A $R], $t)
local macro "∀aligned " A:ident R:ident ", " t:term : term =>
  `(∀shape $A $R, ∀ [MeasureSpace $R] [BorelSpace $R] [Cartesian $R]
      [CartesianVol $R] [AlignedCart $A $R], $t)

class BridgeTheory : Prop where
  -- Reading and uniqueness

  rapLift_shadow : ∀ [Zoom], ∀shape A R, ∀shape B S, ∀ {g : Hy (R → S)},
    TameRap g → RapLift (shadowZ A B g) g

  eq_iff : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f f' : A → B} {g g' : Hy (R → S)}, RapLift f g → RapLift f' g' →
      (f = f' ↔ ∀ n, Flat (spn n (g-g')))

  directional : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {g : Hy (R → S)}, RapLift f g →
      ∀ {v : A} {w : Hy R}, Reads v w →
        RapLift (fun x ↦ difZ f x v) (fun y ↦ fderiv ℝ g y w)

  -- Band correspondence

  spn_of_band : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {g : Hy (R → S)}, RapLift f g →
      ∀ {p q a : ℝ}, PhaseBand p q f → 0 ≤ p → 0 ≤ q → Price a f →
        ∀ n, spn n g ≲[thin] stepR (a - n*(p+q))

  band_of_spn : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {f : A → B} {g : Hy (R → S)}, RapLift f g →
      ∀ {p a : ℝ}, (∀ n, spn n g ≲[thin] stepR (a - n*p)) → Band p f

  -- Representatives

  rapRender_rapid : ∀norm R, ∀norm S, ∀ [FiniteDimensional ℝ R] [FiniteDimensional ℝ S],
    ∀ (s : ℝ) (g : R → S), Rapid (rapRender s g)

  rapRender_support : ∀norm R, ∀norm S, ∀ [FiniteDimensional ℝ R] [FiniteDimensional ℝ S],
    ∀ {s : ℝ} {g : R → S} {x}, 0 < s → rapRender s g x ≠ 0 → ‖x‖ ≤ s⁻¹ + s

  rapLift_render : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {p : ℝ} {f : A → B} {g : Hy (R → S)}, Band p f → ModelsOn f g Set.univ →
      ∀ {r : ℝ} {s : Hy ℝ}, max p 0 < r → Ev (0 < s) → (s ≐[thin] stepR r) →
        RapLift f (rapRender s g)

  -- Integral/L²/Fourier compatibility

  reads_integral : ∀ [Zoom], ∀aligned A R, ∀shape B S,
    ∀ {f : A → B} {g : Hy (R → S)}, RapLift f g → SoftZ f →
      Reads (∫ᶻ x, f x) (∫ x, g x)

  reads_kip2 : ∀ [Zoom], ∀aligned A R,
    ∀ {f f' : A → KC} {g g' : Hy (R → ℂ)}, RapLift f g → RapLift f' g' →
      SoftZ f → SoftZ f' → Reads (kip2 f f') (ip2 g g')

  reads_knorm2 : ∀ [Zoom], ∀aligned A R,
    ∀ {f : A → KC} {g : Hy (R → ℂ)}, RapLift f g → SoftZ f →
      Reads (knorm2 f) (norm2 g)

  rapLift_sft : ∀ [Zoom], ∀aligned A R,
    ∀ {f : A → KC} {g : Hy (R → ℂ)}, RapLift f g → SoftZ f →
      RapLift (fourierZ f) (SFT g)

namespace TameRap
export BridgeTheory (rapLift_shadow)
end TameRap

namespace RapLift
export BridgeTheory (eq_iff directional spn_of_band band_of_spn
  reads_integral reads_kip2 reads_knorm2 rapLift_sft)
end RapLift

export BridgeTheory (rapRender_rapid rapRender_support rapLift_render)

/-! ## Corollaries and transport -/

variable [Zoom] [BridgeTheory]

variable {A R B S : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]
  {f : A → B} {g g' : Hy (R → S)}

/-- A canonical Schwartz representative. -/
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.SoftZ.rapLift (hf : SoftZ f) : RapLift f (rapRep f) := by
  obtain ⟨p,h⟩ := hf
  obtain ⟨g,hg⟩ := h.lifts
  exact (rapLift_render h hg (lt_add_one _)
    (.of_forall (stepR_pos (max p 0 + 1))) ⟨.rfl,.rfl⟩).rep

theorem RapLift.flat (h : RapLift f g) (h' : RapLift f g') (n : ℕ) :
    Flat (spn n (g - g')) :=
  (h.eq_iff h').mp rfl n

/-- Comparing two raw results via input seminorms (e.g., two choices of
representatives passed through a real operator). -/
theorem RapLift.flat_norm {T : Type} [NormedAddCommGroup T] {u v : Hy T}
    (h : RapLift f g) (h' : RapLift f g') {n : ℕ}
    (bound : ‖u-v‖ ≲[wide] spn n (g - g')) : Flat ‖u-v‖ :=
  (h.flat h' n).of_bound bound

/-- Joint representatives for a family indexed on a domain of parameters. -/
theorem exists_jointRapLift {α β : Type} [Reps α β] {U : Set α} {f : α → A → B} {p : ℝ}
    (hb : ∀ a ∈ U, Band p (f a))
    (hl : LiftsOn (Function.uncurry f) (U ×ˢ Set.univ)) :
    ∃ g : Hy (β → R → S), ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy β⦄, Reads a x →
      RapLift (f a) (g x) := by
  obtain ⟨g,hg⟩ := hl
  refine ⟨fun x => rapRender (stepR (max p 0 + 1)) (fun y => g (x,y)), ?_⟩
  intro a ha x hx
  exact rapLift_render (g := fun y => g (x,y)) (hb a ha)
    (fun _ ha' _ hy => hg ⟨ha,ha'⟩ (hx.pair hy))
    (lt_add_one _) (.of_forall (stepR_pos _)) ⟨.rfl,.rfl⟩

/-! ### Observables

For a fixed `RapObs` or a hyper-family with moderate operator bounds,
one can just evaluate on any representative, for instance `rapRep`.
For a parameterized observable one still needs compatibility with respect
to parameter representatives to get a joint lift.
-/

section
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

section
omit [BridgeTheory]

/-- An observable bounded by a fixed seminorm up to a moderate factor. -/
structure TameObs (L : Hy ((R → S) → T)) : Prop where
  obs : Ev (RapObs L)
  bound : ∃ (n : ℕ) (M : Hy ℝ), Moderate M ∧
    Ev (∀ a, Rapid a → ‖L a‖ ≤ M * spn n a)

theorem tameObs_const {L : (R → S) → T} (hL : RapObs L) : TameObs L where
  obs := .of_forall hL
  bound :=
    let ⟨n,M,_,h⟩ := hL.bound
    ⟨n,M,.const _, .of_forall (fun _ ha => h ha)⟩

theorem TameObs.moderate {L : Hy ((R → S) → T)} (hL : TameObs L) (hg : TameRap g) :
    Moderate ‖L g‖ :=
  let ⟨n,_,m,h⟩ := hL.bound
  (m.mul (hg.mod n)).of_bound (.of_le (.of_forall (norm_nonneg _))
    ((h.and hg.rapid).mono fun h => h.1 g h.2))

end

theorem TameObs.flat {L : Hy ((R → S) → T)} (hL : TameObs L)
    (h : RapLift f g) (h' : RapLift f g') :
    Flat ‖L g - L g'‖ := by
  obtain ⟨n,M,m,b⟩ := hL.bound
  exact ((h.flat h' n).mul_left m).of_bound (.of_le (.of_forall (norm_nonneg _))
    (((hL.obs.and b).and (h.rapid.and h'.rapid)).mono fun ⟨⟨o,b⟩,h,h'⟩ => by
      rw [← o.sub h h']
      exact b _ (h.sub h')))

variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C]
  [Cart C] [Reps C T] [RepsCart C T]

theorem TameObs.reads {L : Hy ((R → S) → T)} (hL : TameObs L)
    (h : RapLift f g) : Reads (ofZ C (L (rapRep f))) (L g) := by
  have h₁ := (hL.moderate h.rep.toTameRap).reads_ofZ (A := C)
  have h₂ := (hL.moderate h.toTameRap).reads_ofZ (A := C)
  rw [(h₁.flat_norm_sub_iff h₂).mp (hL.flat h.rep h)]
  exact h₂

end

/-! ### Operators -/

variable {T V : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : (R → S) → T → V}

omit [BridgeTheory] in
theorem TameRap.map (h : TameRap g) (hL : RapOp L) : TameRap (L g) where
  rapid := h.rapid.mono fun h => hL.rapid h
  mod n :=
    let ⟨m,C,_,b⟩ := hL.bound n
    ((Moderate.const C).mul (h.mod m)).of_bound (.of_le (.of_forall (spn_nonneg ..))
      (h.rapid.mono fun h => b h))

variable {C D : Type}
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C] [Reps C T] [RepsCart C T]
  [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D] [Reps D V] [RepsCart D V]

/-- Transport through a fixed continuous operator. -/
theorem RapLift.map (h : RapLift f g) (hL : RapOp L) :
    RapLift (shadowZ C D (L (rapRep f))) (L g) := by
  have h₁ := (h.rep.toTameRap.map hL).rapLift_shadow (A := C) (B := D)
  have h₂ := (h.toTameRap.map hL).rapLift_shadow (A := C) (B := D)
  rw [(h₁.eq_iff h₂).mpr ?_]
  · exact h₂
  intro n
  obtain ⟨m,c,_,b⟩ := hL.bound n
  exact ((h.rep.flat h m).mul_left (.const c)).of_bound (.of_le (.of_forall (spn_nonneg ..))
    ((h.rep.rapid.and h.rapid).mono fun h => by
      rw [← hL.sub h.1 h.2]
      exact b (h.1.sub h.2)))

end Pack
end

namespace Pack
open ZoomCalc Ultra

/-- For any fixed band, **all** continuous observables with moderate operator
bounds (complex-linear here) are given on that band by L² pairings with soft
testers. Thus e.g. the observable commutes with K-integrals of packets in
such a band, given hypotheses to justify Fubini. -/
class TesterTheory : Prop where
  tester : ∀ [Zoom] {ι : Type} [Fintype ι] {L : Hy (((ι → ℝ) → ℂ) → ℂ)},
    TameObs L → Ev (∀ a, Rapid a → L (Complex.I • a) = Complex.I * L a) →
      ∀ p, ∃ y : (ι → K) → KC, SoftZ y ∧
        ∀ {x} {g : Hy ((ι → ℝ) → ℂ)}, Band p x → RapLift x g →
          Reads (kip2 y x) (L g)

namespace TameObs
export TesterTheory (tester)
end TameObs

end Pack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
