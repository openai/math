module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Base
public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
public import OAI.Analysis.AsymptoticField.ValuationHistory.Retime
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Transport on the seal strip

The translations in pose registration need primitive estimates:
they respond cheaply to inputs with a cheap primitive, not necessarily
cheap themselves. We can manage this via integration by parts, for
operators like the field-at-anchor reading (with moving anchor!).

This file sets up the tool on registration time [seal, last].
Inputs are histories (càdlàg on representatives), possibly very
rough; moving operators need to be NI and weakly differentiable
with bounds.

The discrepancy between moving a primitive and integrating the
moved history has the expected derivative: prove this directly
with difference quotients. Now we can just apply FTC (in the
nearly internal calculus) for an identity, or MVT for a bound.
(For another approach if we only needed bounds, see `MCad.IILe.variation`.)

We also develop a bit of algebra, `Process`, for building the
registration as a single operator linear and nearly internal.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration.Strings

open Analysis.AsymptoticField Set View MCad
-- Cache for these MCad spaces in pose: the underlying real spaces for
-- Vc3 and FieldsAt are Fin 3 → ℝ and VJet d, respectively.
namespace FastTriple
fast_pair ℝ (Fin 3 → ℝ)
end FastTriple

open scoped FastCol FastNormed FastRealJet FastTriple

variable [Scale]

abbrev days := Hyper.colRange strip
abbrev clip := Hyper.clipCol 0.102 Age.C.last

lemma stamp_days : stamp ⊆ days := fun _ ht => ⟨moderate ht, on_strip ht⟩

lemma clip_eq {t} (ht : t ∈ days) : clip t = t.col :=
  Hyper.clipCol_eq (by rwa [span_eq])

lemma clip_mem (t) : clip t ∈ strip :=
  span_eq ▸ Hyper.clipCol_mem 0.102 Age.C.last t

lemma range_sub {a b} (ha : a ∈ strip) (hb : b ∈ strip) : uIcc a b ⊆ strip :=
  ordConnected_Icc.uIcc_subset ha hb

lemma head_cost {t} (ht : t ∈ strip) : ‖t - 0.102‖ ≤ 1 :=
  um_sub (strip_norm ht) (strip_norm seal_strip)

section
variable {X Y Z : Type} {E F G : ℕ → Type} [Model X E] [Model Y F] [Model Z G]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- A moving linear operator, nearly internal on the strip. -/
def Moves (L : 𝓡 → X →ₗ[𝓡] Y) :=
  NearlyInternalOn (fun p => L p.1 p.2) (strip ×ˢ univ)

lemma Moves.act {L : 𝓡 → X →ₗ[𝓡] Y} (h : Moves L) {t : Z → 𝓡} {x : Z → X} {s}
    (ht : NearlyInternalOn t s) (w : MapsTo t s strip) (hx : NearlyInternalOn x s) :
    NearlyInternalOn (fun z => L (t z) (x z)) s :=
  NearlyInternalOn.comp h (ht.prod hx) (fun _ hz => ⟨w hz, trivial⟩)
end

section

/-! ## Price of primitive through t -/

variable {X Y : Type} {E F : ℕ → Type}
variable [Model X E] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [ModelNorm X E]

/-- Primitive price. Like `FrameRegistration.Thin`, but on the seal strip instead
of starting at zero. Column times throughout (rather than `MCad.IILe`'s
hypertimes), and polymorphic here. -/
structure Buoy (k : MCad X) (t : 𝓡) (C : ℝ) : Prop where
  time : t ∈ strip
  cost : ∀ u ∈ uIcc 0.102 t, ‖ii 0.102 u k‖ ≤ C

namespace Buoy

variable {k : MCad X} {t : 𝓡} {C : ℝ}

omit [ModelNorm X E] in
lemma nonneg (hk : Buoy k t C) : 0 ≤ C :=
  (norm_nonneg _).trans (hk.cost _ left_mem_uIcc)

omit [ModelNorm X E] in
lemma mono (hk : Buoy k t C) {D} (h : C ≤ D) : Buoy k t D :=
  ⟨hk.time, fun u hu => (hk.cost u hu).trans h⟩

lemma add (hk : Buoy k t C) {l : MCad X} (hl : Buoy l t C) : Buoy (k + l) t C := by
  refine ⟨hk.time, fun u hu => ?_⟩
  rw [map_add]
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  exact um_add (hk.cost u hu) (hl.cost u hu)

lemma sub (hk : Buoy k t C) {l : MCad X} (hl : Buoy l t C) : Buoy (k - l) t C := by
  refine ⟨hk.time, fun u hu => ?_⟩
  rw [map_sub]
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  exact um_sub (hk.cost u hu) (hl.cost u hu)

lemma of_early (ht : t ∈ strip) (hc : 0 ≤ C)
    (h : ∀ s, clip s ∈ uIcc 0.102 t → ‖k s‖ ≤ C) : Buoy k t C := by
  refine ⟨ht, fun u hu => ?_⟩
  have hsub := uIcc_subset_uIcc left_mem_uIcc hu
  refine le_trans (norm_ii_le (M := C) (fun s hs => ?_))
    (mul_le_of_le_one_left hc (head_cost (range_sub seal_strip ht hu)))
  exact h _ ((clip_eq ⟨hs.1, range_sub seal_strip ht (hsub hs.2)⟩).symm ▸ hsub hs.2)

lemma of_norm (ht : t ∈ strip) (h : ‖k‖ ≤ C) : Buoy k t C :=
  of_early ht ((norm_nonneg _).trans h) (fun _ _ => (norm_apply_le ..).trans h)

end Buoy

lemma Buoy.of_thin [Params] {k : Fields} {t C} (ht : t ∈ strip) (hk : Thin k t C) :
    Buoy k t C := by
  refine ⟨ht, fun u hu => ?_⟩
  have hh : 0.102 ∈ Icc 0 t := ⟨by norm_num, ht.1⟩
  rw [uIcc_of_le hh.2] at hu
  rw [← ii_sub 0]
  exact um_sub (hk u ⟨hh.1.trans hu.1, hu.2⟩) (hk 0.102 hh)

lemma beat_norm [Params] [Beacon] [Beacon.Price] (k : Fields) :
    ‖Beacon.beat k‖ ≤ stepFee 545 * ‖k‖ := by
  refine Beacon.Price.price (fun u hu => ?_)
  have lo : ‖u‖ ≤ 1 :=
    (norm_mono hu.1 (hu.2.trans (by norm_num : (0.12 : 𝓡) ≤ 1))).trans_eq norm_one
  trop [lo, opNorm_ii_le (X := FieldsAt) 0 u]

/-! ## Lift a time-dependent linear operation -/

def clock : MCad 𝓡 := ofCurve 0.102 Age.C.last id

lemma clock_apply (t) : clock t = clip t :=
  ofCurve_apply NearlyInternalOn.id t

variable [Model Y F] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [ModelNorm Y F]

namespace Moves

variable {L : 𝓡 → X →ₗ[𝓡] Y}

def run (L : 𝓡 → X →ₗ[𝓡] Y) (k : MCad X) : MCad Y :=
  post (fun p => L p.1 p.2) (clock.prod k)

private lemma within (k : MCad X) (t) : (clock.prod k) t ∈ strip ×ˢ univ := by
  rw [prod_apply, clock_apply]
  exact ⟨clip_mem _, trivial⟩

lemma run_apply (h : Moves L) (k : MCad X) (t) :
    run L k t = L (clip t) (k t) := by
  rw [run, post_apply_of_mem h (within k), prod_apply, clock_apply]

/-- Application to MCad histories; operator is clamped to the strip. -/
def wire (h : Moves L) : MCad X →ₗ[𝓡] MCad Y where
  toFun := run L
  map_add' _ _ := MCad.ext fun _ => by simp [h.run_apply]
  map_smul' _ _ := MCad.ext fun _ => by simp [h.run_apply]

lemma wire_apply (h : Moves L) (k : MCad X) (t) :
    h.wire k t = L (clip t) (k t) := h.run_apply ..

lemma wire_ni (h : Moves L) : NearlyInternal h.wire := by
  have hc : NearlyInternal (fun k : MCad X => clock.prod k) := by fun_prop
  exact (niOn_post h).comp hc (fun k _ => within k)

end Moves

/-! ## Parts -/

structure Pace (L : 𝓡 → X →ₗ[𝓡] Y) (d : 𝓡 → X → Y) (P : ℝ) : Prop where
  moves : Moves L
  nonneg : 0 ≤ P
  norm : ∀ t ∈ strip, ∀ x, ‖L t x‖ ≤ P * ‖x‖
  velocity : ∀ t ∈ strip, ∀ x, ‖d t x‖ ≤ P * ‖x‖
  deriv : ∀ t ∈ strip, ∀ x, HasDerivWithinAt (fun s => L s x) (d t x) strip t

namespace Pace

variable {L : 𝓡 → X →ₗ[𝓡] Y} {d : 𝓡 → X → Y} {P : ℝ}
variable (h : Pace L d P)

include h

omit [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [ModelNorm X E] in
lemma lip {a b} (w : uIcc a b ⊆ strip) (x) {C}
    (hd : ∀ t ∈ uIcc a b, ‖d t x‖ ≤ C) :
    ‖L b x - L a x‖ ≤ ‖b - a‖ * C := by
  have hn : NearlyInternalOn (fun s => L s x) (uIcc a b) :=
    h.moves.act .id (fun _ ht => w ht) (.const x)
  exact hn.norm_sub_le' (fun _ ht => (h.deriv _ (w ht) x).mono w) hd

def discrepancy (h : Pace L d P) (x : X) (k : MCad X) (t) :=
  L t (x + ii 0.102 t k) - ii 0.102 t (h.moves.wire k)

lemma ni (x k) : NearlyInternalOn (h.discrepancy x k) strip :=
  (h.moves.act .id (mapsTo_id _) ((NearlyInternalOn.const x).add (by fun_prop))).sub (by fun_prop)

variable [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] [FiniteDimensional 𝓡 X]

-- On a short interval we can pull the operator out freezing at one
-- endpoint. Lipschitz cost × length costs one length; integrating
-- the error gives the second length.
lemma local_error (k : MCad X) {a b} (ha : a ∈ strip) (hb : b ∈ strip) :
    ‖L b (ii a b k) - ii a b (h.moves.wire k)‖ ≤
      ‖b - a‖ * (‖b - a‖ * (P * ‖k‖)) := by
  obtain ⟨v, hv, hvi⟩ := exists_map_ii (ILinear.linear (L b)) k
  rw [← hvi, ← map_sub]
  refine norm_ii_le fun t ht => ?_
  have ht' := range_sub ha hb ht.2
  rw [MCad.sub_apply, hv, Moves.wire_apply, clip_eq ⟨ht.1, ht'⟩]
  have w := range_sub ht' hb
  refine (h.lip w _ (fun _ hs => h.velocity _ (w hs) _)).trans ?_
  have w : ‖b - t.col‖ ≤ ‖b - a‖ := col_span (uIcc_subset_uIcc_right ht.2)
  exact mul_le_mul w (mul_le_mul_of_nonneg_left (norm_apply_le ..) h.nonneg)
    (mul_nonneg h.nonneg (norm_nonneg _)) (norm_nonneg _)

open Filter Topology Asymptotics in
lemma slope (x k) {t} (ht : t ∈ strip) :
    HasDerivWithinAt (h.discrepancy x k) (d t (x + ii 0.102 t k)) strip t := by
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  let z := x + ii 0.102 t k
  have hd := h.deriv t ht z
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff] at hd
  have tiny : ContinuousWithinAt (fun s => ‖s - t‖ * (P * ‖k‖)) strip t := by fun_prop
  have times : ∀ᶠ s in 𝓝[strip] t, ‖s - t‖ * (P * ‖k‖) ≤ c :=
    tiny (ge_mem_nhds (by simpa))
  filter_upwards [hd hc, times, eventually_mem_nhdsWithin] with s hds hp hs
  have e : h.discrepancy x k s - h.discrepancy x k t =
      (L s (ii t s k) - ii t s (h.moves.wire k)) + (L s z - L t z) := by
    rw [discrepancy, discrepancy, ← ii_sub 0.102 t s k, map_sub,
      ← ii_sub 0.102 t s (h.moves.wire k)]
    simp only [z, map_add]
    abel
  rw [e, add_sub_assoc]
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine um_add ?_ hds
  refine (h.local_error k ht hs).trans ?_
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)

lemma parts (x k) {t} (ht : t ∈ strip) :
    L t (x + ii 0.102 t k) =
      L 0.102 x + ii 0.102 t (h.moves.wire k) +
      intervalIntegral 0.102 t (fun r => d r (x + ii 0.102 r k)) := by
  have w := range_sub seal_strip ht
  rw [intervalIntegral_eq_sub ((h.ni x k).mono w) (fun _ hr => (h.slope x k (w hr)).mono w)]
  simp only [discrepancy, ii_self, add_zero, sub_zero]
  abel

lemma carry {k t C} (hk : Buoy k t C) :
    Buoy (h.moves.wire k) t (P * C) := by
  refine ⟨hk.time, fun u hu => ?_⟩
  have htu := range_sub seal_strip hk.time hu
  have w := range_sub seal_strip htu
  have hv : ‖L u (ii 0.102 u k) - ii 0.102 u (h.moves.wire k)‖ ≤ P * C := by
    have hd (r) (hr : r ∈ uIcc 0.102 u) : ‖d r (0 + ii 0.102 r k)‖ ≤ P * C := by
      rw [zero_add]
      exact (h.velocity r (w hr) _).trans
        (mul_le_mul_of_nonneg_left (hk.cost _ (uIcc_subset_uIcc_left hu hr)) h.nonneg)
    have hm := ((h.ni 0 k).mono w).norm_sub_le' (fun _ hr => (h.slope _ _ (w hr)).mono w) hd
    simpa [discrepancy] using hm.trans (mul_le_of_le_one_left
      (mul_nonneg h.nonneg hk.nonneg) (head_cost htu))
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  exact um_pass (um_symm hv) ((h.norm u htu _).trans
    (mul_le_mul_of_nonneg_left (hk.cost u hu) h.nonneg))

end Pace
end

/-! ## Registration algebra -/

/-- Linear and NI. -/
structure Process (X Y : Type) {E F : ℕ → Type} [Model X E] [Model Y F]
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y] where
  send : X →ₗ[𝓡] Y
  ni : NearlyInternal send

namespace Process

variable {X Y Z : Type} {E F G : ℕ → Type}
variable [Model X E] [Model Y F] [Model Z G]
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y] [NormedSpace 𝓡 Z]

def act (p : Process X Y) (x : X) := p.send x

instance : CoeFun (Process X Y) (fun _ => X → Y) := ⟨act⟩

def comp (p : Process Y Z) (q : Process X Y) : Process X Z :=
  ⟨p.send.comp q.send, p.ni.after q.ni⟩

def fst : Process (X × Y) X :=
  ⟨LinearMap.fst .., NearlyInternalOn.id.fst⟩

def snd : Process (X × Y) Y :=
  ⟨LinearMap.snd .., NearlyInternalOn.id.snd⟩

lemma comp_act (p : Process Y Z) (q : Process X Y) (x) : p.comp q x = p (q x) := rfl

instance : Zero (Process X Y) := ⟨⟨0, NearlyInternalOn.const _⟩⟩

lemma zero_act (x) : (0 : Process X Y) x = 0 := rfl

lemma act_add (p : Process X Y) (x y) : p (x + y) = p x + p y := map_add p.send ..

lemma act_sub (p : Process X Y) (x y) : p (x - y) = p x - p y := map_sub p.send ..

lemma act_smul (p : Process X Y) (r : 𝓡) (x) : p (r • x) = r • p x := map_smul p.send ..

def prod (p : Process X Y) (q : Process X Z) : Process X (Y × Z) :=
  ⟨p.send.prod q.send, p.ni.prod q.ni⟩

def ofCLM {f : X →L[𝓡] Y} (h : NearlyInternal f) : Process X Y :=
  ⟨f.toLinearMap, h⟩

section
variable [ModelVectorSpace Y F]

instance : Add (Process X Y) := ⟨fun p q => ⟨p.send + q.send, p.ni.add q.ni⟩⟩

instance : Sub (Process X Y) := ⟨fun p q => ⟨p.send - q.send, p.ni.sub q.ni⟩⟩

def smulRight (p : Process X 𝓡) (y : Y) : Process X Y :=
  ⟨p.send.smulRight y, p.ni.smul (NearlyInternalOn.const y)⟩

def toCLM [ModelVectorSpace X E] (p : Process X Y) : X →L[𝓡] Y :=
  ⟨p.send, continuousOn_univ.mp p.ni.continuousOn⟩

end

variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [ModelNorm X E]

def lift : Process X (MCad X) :=
  ⟨{ toFun := MCad.const
     map_add' := fun _ _ => MCad.ext fun _ => by simp
     map_smul' := fun _ _ => MCad.ext fun _ => by simp },
    ni_const⟩

lemma lift_act (x : X) (t) : lift x t = x :=
  const_apply ..

def integral : Process (MCad X) (MCad X) :=
  ⟨(prim 0.102 Age.C.last).toLinearMap,
    (ni_prim.after ((NearlyInternalOn.const 0.102).prod
      ((NearlyInternalOn.const Age.C.last).prod NearlyInternalOn.id)) : _)⟩

lemma integral_act (x : MCad X) (t) :
    integral x t = ii 0.102 (clip t) x :=
  prim_apply ..

def cut : Process (MCad X) (MCad X) :=
  ⟨(fromTime 0.102).toLinearMap,
    NearlyInternalOn.fromTime NearlyInternalOn.id (NearlyInternalOn.const 0.102)⟩

variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [ModelNorm Y F]

def move {L : 𝓡 → X →ₗ[𝓡] Y} (h : Moves L) : Process (MCad X) (MCad Y) :=
  ⟨h.wire, h.wire_ni⟩

lemma move_act {L : 𝓡 → X →ₗ[𝓡] Y} (h : Moves L) (x : MCad X) (t) :
    move h x t = L (clip t) (x t) :=
  h.wire_apply ..

def twin (p : Process Z (MCad X)) (q : Process Z (MCad Y)) :
    Process Z (MCad (X × Y)) :=
  ⟨{ toFun := fun z => (p.send z).prod (q.send z)
     map_add' := fun _ _ => MCad.ext fun _ => by simp
     map_smul' := fun _ _ => MCad.ext fun _ => by simp },
    (ni_prod.after (p.ni.prod q.ni) : _)⟩

end Process

end StableCascade.FrameRegistration.Strings

end

end OAI.MathematicalPhysics.NavierStokes
