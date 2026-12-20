module

public import OAI.NumberTheory.BSD.C14.Tape.Walk
public import OAI.NumberTheory.BSD.C14.Compare.Wire
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C D : Box}
open Function

/-- The wire is just the generic tape with prefix from the r-radix
and suffix from the p-radix. -/
@[implicit_reducible]
def wire (X : Loom V p r) : Wire A.G where
  tape w := (X.tape w).fiber
  rho := X.rho
  pref _ _ h := (X.trad r h).fiber
  suf _ _ h := (X.trad p h).fiber

/-- The antenna of a slot, reading from width zero. -/
@[implicit_reducible]
def antenna (X : Loom V p r) (B : Box) : X.wire.Antenna where
  obj := (X.slot B 0).fiber
  m := B.m
  eval w := X.walk B 0 w ∘ₒ (X.eval B w).fiber

namespace OK

omit [A.Tensor] in
private theorem joint_aux {M N L : A.Bundle} (f : M ⟶ᵦ L) (g : N ⟶ᵦ L)
    (h : Surjective (f.obj.desc g.obj)) :
    f.fiber.dker ⊓ g.fiber.dker = ⊥ := by
  have e : f.obj.range ⊔ g.obj.range = ⊤ := by
    refine top_unique fun z _ => ?_
    obtain ⟨x, rfl⟩ := h z
    exact Cut.mem_sup.mpr ⟨_, Hom.mem_range.mpr ⟨x.1, rfl⟩, _, Hom.mem_range.mpr ⟨x.2, rfl⟩, rfl⟩
  change f.fiber.range ⊔ g.fiber.range = ⊤
  rw [← f.generic_range, ← g.generic_range, ← AC.Bundle.generic_sup, e, L.generic_top]

variable (ok : X.OK) {a b w : ℝ}
include ok

theorem trad_id (q : pr) (w : ℝ) : X.trad q (le_refl w) = (X.tape w).id :=
  ok.tape_law.rad_id q w

theorem trad_comp (q : pr) {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    X.trad q k ∘ᵦ X.trad q h = X.trad q (h.trans k) :=
  ok.tape_law.rad_comp q h k

theorem trad_comm (q q' : pr) {a b c d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    (hac : a ≤ c) (hcd : c ≤ d) (he : b - a = d - c) :
    X.trad q' hbd ∘ᵦ X.trad q hab = X.trad q hcd ∘ᵦ X.trad q' hac :=
  ok.tape_law.rad_comm q q' hab hbd hac hcd he

theorem joint (ha : a ≤ w) (hb : b ≤ w) (he : a + b = w) :
    (X.trad r ha).fiber.dker ⊓ (X.trad p hb).fiber.dker = ⊥ :=
  joint_aux _ _ (ok.tape_ok.split ok.ne.symm (by cash) (by cash) he).2

theorem wire_ok : X.wire.OK where
  rho_nn := ok.pos.le
  vol v := (ok.tape_rank v).trans (mul_comm _ _)
  pref_self v := congrArg AC.Bundle.Hom.fiber (ok.trad_id r v)
  suf_self v := congrArg AC.Bundle.Hom.fiber (ok.trad_id p v)
  pref_comp h k := congrArg AC.Bundle.Hom.fiber (ok.trad_comp r k h)
  suf_comp h k := congrArg AC.Bundle.Hom.fiber (ok.trad_comp p k h)
  comm ha hb h₁ h₂ _ :=
    congrArg AC.Bundle.Hom.fiber (ok.trad_comm p r h₁ ha h₂ hb (by cash))
  joint ha hb he := ok.joint ha hb he

theorem eval_transport (q : pr) (h : a ≤ b) (U : (X.slot B b).DCut) :
    (X.trad q h).fiber.dmap ((X.eval B b).fiber.dmap U) =
    (X.eval B a).fiber.dmap ((X.srad B q h).fiber.dmap U) := by
  rw [← Hom.comp_dmap, ← AC.Bundle.Hom.comp_fiber, ok.eval_rad,
    AC.Bundle.Hom.comp_fiber, Hom.comp_dmap]

end OK

theorem antenna_dmap (X : Loom V p r) (w : ℝ) (U : X.Core B) :
    ((X.antenna B).eval w).dmap U = (X.eval B w).fiber.dmap (X.read B w U) :=
  Hom.comp_dmap _ _ _

namespace OK

variable (ok : X.OK) {a b w : ℝ}
include ok

theorem antenna_drange (B : Box) (w : ℝ) :
    ((X.antenna B).eval w).drange = (X.eval B w).fiber.drange := by
  rw [← Hom.dmap_top, antenna_dmap, ok.read_top, Hom.dmap_top]

theorem read_antenna_dcomap (B : Box) (w : ℝ) (U : (X.tape w).DCut) :
    X.read B w (((X.antenna B).eval w).dcomap U) = (X.eval B w).fiber.dcomap U := by
  unfold antenna read
  dsimp only
  rw [Hom.comp_dcomap,
    Hom.dmap_dcomap_of_surjective (ok.walk_dbijective B 0 w).2]

theorem antenna_pref (B : Box) (h : a ≤ b) :
    (X.antenna B).eval b ∘ₒ (X.trad r h).fiber = (X.antenna B).eval a := by
  change (X.walk B 0 b ∘ₒ _) ∘ₒ _ = X.walk B 0 a ∘ₒ _
  rw [Hom.assoc, ← AC.Bundle.Hom.comp_fiber, ok.eval_rad,
    AC.Bundle.Hom.comp_fiber, ← Hom.assoc, ← X.walk_eq B h, ok.walk_comp]

theorem antenna_ok_of_bijective (B : Box)
    (h : Bijective (X.eval B B.m).fiber) : (X.antenna B).OK where
  m_nn := B.m_pos.le
  vol := (ok.slot_rank B 0).trans (mul_comm _ _)
  pref := ok.antenna_pref B
  suf hab := by
    rw [ok.antenna_drange, ok.antenna_drange, ← Hom.dmap_top]
    rw [show X.wire.suf _ _ hab = (X.trad p hab).fiber from rfl, ok.eval_transport]
    exact Hom.dmap_le_drange _ _
  full := by
    rw [ok.antenna_drange]
    exact Hom.drange_eq_top.mpr (Hom.bijective_dapply.mpr h).2

end OK

/-- Tape images of a core cut. -/
def out (X : Loom V p r) (U : X.Core B) (w : ℝ) : (X.tape w).DCut :=
  (X.eval B w).fiber.dmap (X.read B w U)

/-- Supported on first `s`. -/
def initial (X : Loom V p r) (w : ℝ) {s : ℝ} (hs : 0 ≤ s) : (X.tape w).DCut :=
  (X.trad p (sub_le_self w hs)).fiber.dker

namespace OK

variable (ok : X.OK) {a b s w : ℝ}
include ok

theorem out_pref (U : X.Core B) (h : a ≤ b) :
    (X.trad r h).fiber.dmap (X.out U b) = X.out U a := by
  rw [out, ok.eval_transport, ok.srad_read, out]

theorem out_suf {U : X.Core B} (hu : X.Invariant U) (h : a ≤ b) :
    (X.trad p h).fiber.dmap (X.out U b) = X.out U a := by
  rw [out, ok.eval_transport, hu.transport, out]

theorem out_song {U : X.Core B} (hu : X.Invariant U) : X.wire.IsSong (X.out U) :=
  ⟨ok.out_pref U, fun h => (ok.out_suf hu h).le⟩

theorem len_out_le (U : X.Core B) (w : ℝ) : len (X.out U w) ≤ len U :=
  (Hom.len_dmap_le _ _).trans_eq (ok.len_read w U)

theorem len_out_initial {U : X.Core B} (hu : X.Invariant U) (hs : 0 ≤ s) (h : s ≤ w) :
    w * len (X.out U w ⊓ X.initial w hs) ≤ s * len U := by
  have e := (X.trad p (sub_le_self w hs)).fiber.drank (X.out U w)
  rw [ok.out_suf hu] at e
  have r : (w-s) * len (X.out U w) ≤ w * len (X.out U (w-s)) :=
    (ok.out_song hu).ratio ok.wire_ok (sub_nonneg.mpr h) (sub_le_self w hs)
  rw [initial]
  cash only [e, r, ok.len_out_le U w, hs]

theorem len_pref_of_initial (hs : 0 ≤ s) (h : s ≤ w) {H : (X.tape w).DCut}
    (hH : H ≤ X.initial w hs) :
    len ((X.trad r h).fiber.dmap H) = len H := by
  have hz : H ⊓ (X.trad r h).fiber.dker = ⊥ := by
    apply bot_unique
    rw [inf_comm, ← ok.joint h (sub_le_self w hs) (by cash)]
    exact inf_le_inf le_rfl hH
  rw [Hom.len_dmap, gap, hz, DCut.len_bot, sub_zero]

theorem suf_surjective (h : a ≤ b) : Surjective (X.trad p h).fiber.dapply :=
  Hom.drange_eq_top.mp (ok.wire_ok.suf_drange h)

theorem pref_surjective (h : a ≤ b) : Surjective (X.trad r h).fiber.dapply :=
  Hom.drange_eq_top.mp (ok.wire_ok.pref_drange h)

theorem len_initial (hs : 0 ≤ s) (h : s ≤ w) :
    len (X.initial w hs) = X.rho * s := by
  rw [initial]
  have e := (X.trad p (sub_le_self w hs)).fiber.drank ⊤
  rw [top_inf_eq, Hom.dmap_top, Hom.drange_eq_top.mpr (ok.suf_surjective _),
    DCut.len_top, DCut.len_top] at e
  change (X.tape (w-s)).rank + _ = (X.tape w).rank at e
  rw [ok.tape_rank, ok.tape_rank, max_eq_left (sub_nonneg.mpr h),
    max_eq_left (hs.trans h)] at e
  cash only [e]

theorem pref_initial_top (hs : 0 ≤ s) (h : s ≤ w) :
    (X.trad r h).fiber.dmap (X.initial w hs) = ⊤ := by
  apply eq_of_len_eq le_top
  rw [ok.len_pref_of_initial hs h le_rfl, ok.len_initial hs h, DCut.len_top]
  change _ = (X.tape s).rank
  rw [ok.tape_rank, max_eq_left hs]

theorem pref_initial (hs : 0 ≤ s) (hw : s ≤ w) (ha : a ≤ w) :
    (X.trad r ha).fiber.dmap (X.initial w hs) = X.initial a hs := by
  have h' := sub_le_sub_right ha s
  have le : (X.trad r ha).fiber.dmap (X.initial w hs) ≤ X.initial a hs := by
    rw [initial, initial, ← Hom.dmap_eq_bot, ← Hom.comp_dmap,
      ← AC.Bundle.Hom.comp_fiber,
      ok.trad_comm p r _ ha h' (sub_le_self w hs) (by cash),
      AC.Bundle.Hom.comp_fiber, Hom.comp_dmap, (Hom.dmap_eq_bot _ _).mpr le_rfl,
      Hom.dmap_bot]
  rcases le_total a s with t|t
  · refine le_antisymm le (le_trans le_top ?_)
    rw [← ok.trad_comp r t hw, AC.Bundle.Hom.comp_fiber, Hom.comp_dmap,
      ok.pref_initial_top, Hom.dmap_top, Hom.drange_eq_top.mpr (ok.pref_surjective t)]
  · refine eq_of_len_eq le ?_
    rw [← ok.len_pref_of_initial hs t le, ← Hom.comp_dmap, ← AC.Bundle.Hom.comp_fiber,
      ok.trad_comp, ok.len_pref_of_initial hs hw le_rfl, ok.len_initial hs hw,
      ok.len_initial hs t]

/-- Shortening of a cut obtained by prepending a free prefix. -/
theorem pref_pull (hs : 0 ≤ s) (hw : s ≤ w) (ha : a ≤ w)
    (U : (X.tape (w-s)).DCut) :
    (X.trad r ha).fiber.dmap ((X.trad p (sub_le_self w hs)).fiber.dcomap U) =
    (X.trad p (sub_le_self a hs)).fiber.dcomap
      ((X.trad r (sub_le_sub_right ha s)).fiber.dmap U) := by
  have e :
      (X.trad p (sub_le_self a hs)).fiber.dmap
        ((X.trad r ha).fiber.dmap ((X.trad p (sub_le_self w hs)).fiber.dcomap U)) =
      (X.trad r (sub_le_sub_right ha s)).fiber.dmap U := by
    rw [← Hom.comp_dmap, ← AC.Bundle.Hom.comp_fiber,
      ok.trad_comm p r _ ha (sub_le_sub_right ha s) (sub_le_self w hs) (by cash),
      AC.Bundle.Hom.comp_fiber, Hom.comp_dmap,
      Hom.dmap_dcomap_of_surjective (ok.suf_surjective _)]
  rw [← e, Hom.dcomap_dmap]
  refine (sup_eq_right.mpr ?_).symm
  change X.initial a hs ≤ _
  rw [← ok.pref_initial hs hw ha]
  exact Hom.dmap_mono _ (Hom.dker_le_dcomap _ _)

end OK

/-! ## Tape results (interface) -/

structure Small (X : Loom V p r) (u : X.Cuts) (σ s w : ℝ) (H : (X.tape w).DCut) :
    Prop where
  clear : (X.tape w).DClear H
  recv (B : Box) {t : ℝ} (ht : 0 < t) (hd : t ≤ B.depthLo p s) :
    X.redImage p t B w (u B) ≤ toDual ((V.place p).spec t (X.tape w) (ofDual H))
  bound (B : Box) (hm : B.m ≤ w) :
    len ((X.eval B w).fiber.dcomap H) ≤ X.rho * B.m * (s * σ / w)

structure EarlyTheory (X : Loom V p r) : Prop where
  /-- Reception, thus in particular neutrality. -/
  receives (f : X.Flags) (w : ℝ) : X.Receives f w (X.early f w)
  /-- Prefix support through the maximum score. -/
  supported {f : X.Flags} {s : ℝ} (hs : 0 ≤ s) (hb : X.Below f s) (w : ℝ) :
    X.early f w ≤ X.initial w hs
  /-- Situation of equality in the linear argument. -/
  sharp {f : X.Flags} (hf : X.GoodFlag f) (h0 : 0 ≤ f) (B : Box) :
    Wire.Sharp (X.early f) (X.antenna B) (X.rho * X.mean f)
  /-- Length at a width covering the scores. -/
  len_eq {f : X.Flags} (hf : X.GoodFlag f) (h0 : 0 ≤ f)
    {w : ℝ} (hw : 0 ≤ w) (hb : X.Below f w) :
    len (X.early f w) = X.rho * X.mean f
  /-- Raising scores prepends a free prefix. -/
  translate {f : X.Flags} (hf : X.GoodFlag f) (h0 : 0 ≤ f)
    {s : ℝ} (hs : 0 ≤ s) (w : ℝ) :
    X.early (X.raise f s) w = (X.trad p (sub_le_self w hs)).fiber.dcomap (X.early f (w-s))
  /-- Special case and consequence at a single positive score. -/
  small {u : X.Cuts} {σ : ℝ} (hu : X.Good u σ) {s w : ℝ} (hs : 0 < s) (hw : 0 < w) :
    ∃ H, X.Small u σ s w H

class TapeResults : Prop where
  theory {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} :
    X.OK → X.EarlyTheory

variable [TapeResults] [A.Ambient]

theorem OK.early_receives (ok : X.OK) (f : X.Flags) (w : ℝ) :
    X.Receives f w (X.early f w) :=
  (TapeResults.theory ok).receives f w

theorem OK.early_clear (ok : X.OK) (f : X.Flags) (w : ℝ) :
    (X.tape w).DClear (X.early f w) :=
  (ok.early_receives f w).clear

theorem OK.early_supported (ok : X.OK) {f : X.Flags} {s : ℝ} (hs : 0 ≤ s)
    (hb : X.Below f s) (w : ℝ) :
    X.early f w ≤ X.initial w hs :=
  (TapeResults.theory ok).supported hs hb w

namespace GoodFlag

variable (ok : X.OK) {f : X.Flags} (hf : X.GoodFlag f) (h0 : 0 ≤ f)
include ok hf h0

theorem sharp (B : Box) : Wire.Sharp (X.early f) (X.antenna B) (X.rho * X.mean f) :=
  (TapeResults.theory ok).sharp hf h0 B

theorem song : X.wire.IsSong (X.early f) := (hf.sharp ok h0 default).song

theorem len_early {w : ℝ} (hw : 0 ≤ w) (hb : X.Below f w) :
    len (X.early f w) = X.rho * X.mean f :=
  (TapeResults.theory ok).len_eq hf h0 hw hb

theorem early_raise {s : ℝ} (hs : 0 ≤ s) (w : ℝ) :
    X.early (X.raise f s) w = (X.trad p (sub_le_self w hs)).fiber.dcomap (X.early f (w-s)) :=
  (TapeResults.theory ok).translate hf h0 hs w

end GoodFlag

theorem GoodFlag.initial_le_early (ok : X.OK) {f : X.Flags} (hf : X.GoodFlag f)
    {s : ℝ} (hs : 0 ≤ s) (hb : X.Above f s) (w : ℝ) :
    X.initial w hs ≤ X.early f w := by
  have h := hb.raise (-s)
  rw [add_neg_cancel, above_zero] at h
  have e := (hf.raise (-s)).early_raise ok h hs w
  rw [raise_raise, neg_add_cancel, raise_zero] at e
  rw [e]
  exact Hom.dker_le_dcomap _ _

theorem Good.smallReturn (ok : X.OK) {u : X.Cuts} {σ : ℝ} (hu : X.Good u σ)
    {s w : ℝ} (hs : 0 < s) (hw : 0 < w) :
    ∃ H, X.Small u σ s w H :=
  (TapeResults.theory ok).small hu hs hw

end OAI.NumberTheory.BSD.C14.Loom
