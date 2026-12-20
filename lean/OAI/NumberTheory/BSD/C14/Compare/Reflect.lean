module

public import OAI.NumberTheory.BSD.C14.Compare.Signal
public import OAI.NumberTheory.BSD.C14.Tape.Early
import OAI.NumberTheory.BSD.C14.Tape.Values
import OAI.NumberTheory.RankCircuits.Cash

/-!
# The reflected flag

A good slot flag f produces a comparison flag (`reflect`) at a tape width
or on a slot (fixed-frame core). This file handles the score translations.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14.Loom

/-- Tape/slot position to get a reflected flag. -/
inductive Spot where
  | tape (d : ℝ) (hd : 0 ≤ d)
  | slot (B : Box)

/-- Position in the underlying diagram. -/
@[reducible]
def Spot.pos : Spot → RV
  | .tape d _ => .tape d
  | .slot B => .slot B 0

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr} {p r : pr}
  {X : Loom V p r} {B C : Box}
  {f g : X.Flags} {a b : ℝ}

section
variable (X)

/-- Definition in the nonnegative regime. -/
def reflectPos (f : X.Flags) : (s : Spot) → F (X.obj s.pos).DCut
  | .tape d _ => X.wire.echo (X.early f) d
  | .slot B => (X.antenna B).reply (X.early f)

/-- Lower-padding score shift; any large enough shift would do. -/
def padding (f : X.Flags) : ℝ :=
  Classical.epsilon (fun a => 0 ≤ X.raise f a)

/-- The reflected flag. -/
def reflect (f : X.Flags) (s : Spot) : F (X.obj s.pos).DCut :=
  shift (X.reflectPos (X.raise f (X.padding f)) s) (-X.padding f)

end

/-! ## Slot levels before translation

Level cut at t is characterized by mapping to the tape survivor at t
at all widths. Invariance under p-radix then follows from survivor
closure under suffixes.
-/

variable {H : X.wire.Fam} {t : ℝ}

lemma le_antenna_level {U : X.Core B} :
    U ≤ (X.antenna B).level H t ↔ ∀ w, X.out U w ≤ X.wire.g H t w := by
  rw [Wire.Antenna.level, le_iInf_iff]
  exact forall_congr' fun w => by rw [out, ← antenna_dmap, Hom.dmap_le_iff_le_dcomap]

lemma OK.invariant_antenna (ok : X.OK) :
    X.Invariant ((X.antenna B).level H t) := by
  constructor
  intro x y h
  let U : X.Core B := (X.antenna B).level H t
  have hU : ∀ w, X.out U w ≤ X.wire.g H t w := le_antenna_level.mp le_rfl
  refine eq_of_len_eq ?_ ?_
  · -- Pull both cuts to width 0.
    let W := (X.srad B p h).fiber.dmap (X.read B y U)
    obtain ⟨Q,hQ⟩ := (ok.readIso B x).surjective W
    rw [ok.readIso_apply] at hQ
    change W ≤ X.read B x U
    rw [← hQ, ok.read_le_read_iff]
    refine le_antenna_level.mpr ?_
    intro w
    let z := w + (y-x)
    have hw : w ≤ z := by unfold z; cash
    have e : X.read B w Q = (X.srad B p hw).fiber.dmap (X.read B z U) := by
      rw [← ok.walk_read Q x w, hQ]
      unfold W
      rw [← Hom.comp_dmap, ok.walk_srad B p h hw (by unfold z; ring),
          Hom.comp_dmap, ok.walk_read]
    rw [out, e, ← ok.eval_transport]
    exact (Hom.dmap_mono _ (hU z)).trans ((ok.wire_ok.stable_g H t).suf hw)
  · rw [Hom.len_dmap_of_injective (ok.srad_dbijective B p h).1, ok.len_read, ok.len_read]

lemma OK.rest_antenna (ok : X.OK) (h : C ≤ B) :
    X.rest h ((X.antenna B).level H t) = (X.antenna C).level H t := by
  apply eq_of_forall_le_iff
  intro U
  rw [← X.incl_le_iff, le_antenna_level, le_antenna_level]
  refine forall_congr' fun w => ?_
  rw [out, ok.read_incl, ← Hom.comp_dmap, ← AC.Bundle.Hom.comp_fiber, ok.res_eval, out]

/-! ## Reflection for nonnegative f -/

private lemma len_score_shift (s : Spot) (z : F (X.obj s.pos).DCut) (a : ℝ) :
    len (shift z a) = len z + (X.obj s.pos).rank * a := by
  rw [len_shift, rate_F, DCut.total_dcut]; rfl

namespace GoodFlag

section Positive
variable [A.Ambient] [TapeResults]
  (ok : X.OK) (hf : X.GoodFlag f) (h0 : 0 ≤ f)
include ok hf h0

lemma cut_reflectPos_tape (d : ℝ) (hd : 0 ≤ d) (t : ℝ) :
    cut (X.reflectPos f (.tape d hd)) t = X.wire.pulse (X.early f) d t :=
  congrFun ((hf.sharp ok h0 default).cut_echo hd) t

lemma cut_reflectPos_slot (B : Box) (t : ℝ) :
    cut (X.reflectPos f (.slot B)) t = (X.antenna B).level (X.early f) t :=
  congrFun (hf.sharp ok h0 B).cut_reply t

private lemma len_reflectPos (s : Spot) :
    len (X.reflectPos f s) = (X.obj s.pos).rank * X.mean f := by
  cases s with
  | tape d hd =>
    change _ = (X.tape d).rank * _
    apply ((hf.sharp ok h0 default).len_echo hd).trans
    rw [ok.tape_rank, max_eq_left hd]; ring
  | slot B =>
    change _ = (X.slot B 0).rank * _
    apply (hf.sharp ok h0 B).len_reply.trans
    rw [ok.slot_rank]
    change B.m * _ = _
    ring

private lemma cap_reflectPos (hb : 0 ≤ b) (h : X.Below f b) (s : Spot) :
    InCap 0 b (X.reflectPos f s) := by
  have he := hf.len_early ok h0 hb h
  cases s with
  | tape d hd => exact (hf.sharp ok h0 default).echo_inCap hd hb he
  | slot B => exact (hf.sharp ok h0 B).reply_inCap hb he

private lemma mono_reflectPos (hg : X.GoodFlag g) (l : f ≤ g) (s : Spot) :
    X.reflectPos f s ≤ X.reflectPos g s := by
  have h1 := h0.trans l
  refine le_iff_cut.mpr fun t => ?_
  cases s with
  | tape d hd =>
    rw [hf.cut_reflectPos_tape ok h0, hg.cut_reflectPos_tape ok h1]
    exact X.wire.pulse_mono (X.early_mono l) _ _
  | slot B =>
    rw [hf.cut_reflectPos_slot ok h0, hg.cut_reflectPos_slot ok h1]
    exact (X.antenna B).level_mono (X.early_mono l) _

private lemma reflectPos_raise (ha : 0 ≤ a) (s : Spot) :
    X.reflectPos (X.raise f a) s = shift (X.reflectPos f s) a := by
  have hr : 0 ≤ X.raise f a :=
    fun B => (h0 B).trans (le_shift _ ha)
  have d' (w z : ℝ) (hw : w ≤ z) (e : w = z-a) :
      (X.trad p hw).fiber.dmap (X.early (X.raise f a) z) ≤ X.early f w := by
    subst w
    exact Hom.dmap_le_iff_le_dcomap.mpr (hf.early_raise ok h0 ha z).le
  have d (w : ℝ) (hw : w ≤ w+a) := d' w (w+a) hw (add_sub_cancel_right w a).symm
  refine eq_of_len_eq (le_iff_cut.mpr fun t => ?_) ?_
  · rw [cut_shift]
    cases s with
    | tape v hv =>
      rw [(hf.raise a).cut_reflectPos_tape ok hr, hf.cut_reflectPos_tape ok h0]
      exact ok.wire_ok.pulse_suf ha (fun w => d w _) hv t
    | slot B =>
      rw [(hf.raise a).cut_reflectPos_slot ok hr, hf.cut_reflectPos_slot ok h0]
      let U : X.Core B := (X.antenna B).level (X.early (X.raise f a)) t
      have hu : X.Invariant U := ok.invariant_antenna
      change U ≤ _
      refine le_antenna_level.mpr fun w => ?_
      rw [← ok.out_suf hu (le_add_of_nonneg_right ha)]
      refine le_trans ?_ (ok.wire_ok.g_suf ha (fun z => d z _) t w)
      exact Hom.dmap_mono _ (le_antenna_level.mp le_rfl _)
  · rw [len_score_shift, (hf.raise a).len_reflectPos ok hr, hf.len_reflectPos ok h0,
      ok.mean_raise]
    ring

end Positive

/-! ## Undoing padding -/

variable (ok : X.OK) (hf : X.GoodFlag f)
include ok hf

lemma slot_bounds : ∃ a b, X.Above f a ∧ X.Below f b := by
  obtain ⟨_,l⟩ := hf.exists_above ok
  obtain ⟨_,u⟩ := hf.exists_below ok
  exact ⟨_,_,l,u⟩

lemma padded : 0 ≤ X.raise f (X.padding f) := by
  refine Classical.epsilon_spec (p:=fun a => 0 ≤ X.raise f a) ?_
  obtain ⟨a,_,l,_⟩ := hf.slot_bounds ok
  exact ⟨-a, by simpa using l.raise (-a)⟩

variable [A.Ambient] [TapeResults]

lemma reflect_eq (ha : 0 ≤ X.raise f a) (s : Spot) :
    X.reflect f s = shift (X.reflectPos (X.raise f a) s) (-a) := by
  have h {a b} (h : 0 ≤ X.raise f a) (l : a ≤ b) :
      shift (X.reflectPos (X.raise f a) s) (-a) =
        shift (X.reflectPos (X.raise f b) s) (-b) := by
    have k := (hf.raise a).reflectPos_raise ok h (sub_nonneg.mpr l) s
    rw [raise_raise, add_sub_cancel] at k
    rw [k, shift_shift, show b-a + -b = -a by ring]
  rcases le_total (X.padding f) a with l|r
  · exact h (hf.padded ok) l
  · exact (h ha r).symm

lemma reflect_of_pos (h0 : 0 ≤ f) (s : Spot) :
    X.reflect f s = X.reflectPos f s := by
  rw [hf.reflect_eq ok (a:=0) (by rwa [X.raise_zero]), X.raise_zero, neg_zero, shift_zero]

lemma reflect_raise (c : ℝ) (s : Spot) :
    X.reflect (X.raise f c) s = shift (X.reflect f s) c := by
  have h := hf.padded ok
  have e : X.raise (X.raise f c) (X.padding f - c) = X.raise f (X.padding f) := by
    rw [raise_raise, add_sub_cancel]
  rw [(hf.raise c).reflect_eq ok (h.trans e.ge), e,
      hf.reflect_eq ok h, shift_shift, neg_sub, sub_eq_add_neg, add_comm c]

lemma reflect_mono (hg : X.GoodFlag g) (l : f ≤ g) (s : Spot) :
    X.reflect f s ≤ X.reflect g s := by
  have h := hf.padded ok
  have l' := X.raise_mono (X.padding f) l
  rw [hf.reflect_eq ok h, hg.reflect_eq ok (h.trans l'), shift_le_shift_iff]
  exact (hf.raise _).mono_reflectPos ok h (hg.raise _) l' _

lemma len_reflect (s : Spot) :
    len (X.reflect f s) = (X.obj s.pos).rank * X.mean f := by
  have h := hf.padded ok
  rw [hf.reflect_eq ok h, len_score_shift, (hf.raise _).len_reflectPos ok h, ok.mean_raise]
  ring

lemma reflect_cap (l : X.Above f a) (u : X.Below f b) (s : Spot) :
    InCap a b (X.reflect f s) := by
  have h : 0 ≤ X.raise f (-a) := by simpa using l.raise (-a)
  have p : 0 ≤ b + -a := by
    have le := len_mono ((l default).trans (u default))
    rw [len_anchor, len_anchor, rate_F, ok.total_core] at le
    cash only [le, mul_pos ok.pos (Box.m_pos default)]
  rw [hf.reflect_eq ok h, neg_neg]
  simpa using ((hf.raise _).cap_reflectPos ok h p (u.raise _) s).shift a

lemma reflect_capped (s : Spot) : Capped (X.reflect f s) := by
  obtain ⟨a,b,l,u⟩ := hf.slot_bounds ok
  exact ⟨a, b, hf.reflect_cap ok l u s⟩

lemma invariant_reflect_slot (B : Box) (t : ℝ) :
    X.Invariant (cut (X.reflect f (.slot B)) t) := by
  have h := hf.padded ok
  rw [hf.reflect_eq ok h, cut_shift, (hf.raise _).cut_reflectPos_slot ok h]
  exact ok.invariant_antenna

lemma rest_reflect_slot (h : C ≤ B) (t : ℝ) :
    X.rest h (cut (X.reflect f (.slot B)) t) = cut (X.reflect f (.slot C)) t := by
  have hp := hf.padded ok
  simp_rw [hf.reflect_eq ok hp, cut_shift, (hf.raise _).cut_reflectPos_slot ok hp]
  exact ok.rest_antenna h


lemma len_level_reflect_slot (t : ℝ) :
    ∃ σ, ∀ B : Box, len (cut (X.reflect f (.slot B)) t) = X.rho * B.m * σ := by
  have hp := hf.padded ok
  let g := X.raise f (X.padding f)
  let c := X.wire.pulseRate (X.early g) (t - -X.padding f)
  refine ⟨c / X.rho, fun B => ?_⟩
  rw [hf.reflect_eq ok hp, cut_shift, (hf.raise _).cut_reflectPos_slot ok hp,
    ((hf.raise _).sharp ok hp B).len_level_all]
  change B.m * c = _
  have := ok.pos
  field_simp

open HeckeWeil.JM

lemma value_reflect_slot (h : C ≤ B)
    (len_incl : ∀ U, len (X.incl h U) = len U) :
    value (X.part h) (X.reflect f (.slot B)) = len (X.part h) * X.mean f := by
  have l : len (X.part h) = len (⊤ : X.Core C) := len_incl ⊤
  have e : len (X.part h) * X.mean f = len (X.reflect f (.slot C)) := by
    rw [hf.len_reflect ok, l, DCut.len_top]
    rfl
  rw [e, ← value_top, value_integral, value_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  rw [density, density, upper, upper, l, top_inf_eq, ← hf.rest_reflect_slot ok h]
  rw [inf_comm, ← X.incl_rest, len_incl]

end GoodFlag

end OAI.NumberTheory.BSD.C14.Loom
