module

public import OAI.NumberTheory.BSD.C13.Placement
public import OAI.NumberTheory.BSD.C04.BDiag.Tensor
public import OAI.NumberTheory.BSD.C14.Second.Service
public import OAI.NumberTheory.BSD.C14.Rates
public import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint
import OAI.NumberTheory.BSD.C04.Packet.Point

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14.Second

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}

@[expose] public section

abbrev Rig (A : AC) (pr : Set Nat.Primes) := C13.Placement A pr 1

/-- Bundle of a centered horizontal marker. -/
structure Line (A : AC) where
  obj : A.Bundle
  pkt : Fin 1 → Dyad → ℝ → obj.DCut

namespace Line

def game (L : Line A) (D : Rig A pr) : C13.Arena A pr 1 := ⟨D, L.obj, L.pkt⟩

/-- At any point for this marker. -/
def jet (L : Line A) (P : A.Point) (g : Dyad) (d : ℝ) : Space P L.obj :=
  P.dspec L.obj (L.pkt 0 g d)

/-- Horizontal leaf in our grid. -/
def leaf (L : Line A) (P : A.Point) (b : ℝ) (g : Dyad) : Space P L.obj :=
  L.jet P g (0.00100001 * b)

end Line

/-- Can pair this marker to the tape at any window. -/
structure Pair (V : PlaceEnv A pr) (D : Rig A pr) (C : ℝ) (L : Line A) (b : ℚ) : Prop where
  neutral : L.obj.Neutral
  rank : 0 < L.obj.rank
  horiz {P : A.Point} (hp : P.Good V.place) :
    ∃ H : Panel (Space P L.obj) Dyad, H.width = b ∧ H.pkt = L.jet P
  cone : (L.game D).Rules V 1 b
  cheap : (L.game D).Single 1 b 1 C
  radial (p : pr) (B : Box) {u w : ℝ} (h : u ≤ w) (l e : ℝ) :
    ((D.R.rten L.obj).srad B p h).fiber.dmap ((L.game D).cone B w 0 l e) =
      (L.game D).cone B u 0 l e
  pre : (D.R.rten L.obj).Pre V

namespace Rig

abbrev Y (D : Rig A pr) (R : ℝ) (B : Box) := D.R.slot B (w R)

def jet (D : Rig A pr) (R : ℝ) (B : Box) (P : A.Point) (g : Dyad) (d : ℝ) :
    Space P (D.Y R B) :=
  P.dspec (D.Y R B) (D.pkt B (w R) 0 g d)

end Rig

/-- At a fixed width b and window, shared hit through a cheap cone.
This is `Share` along with cone-to-grid containment. -/
def Engaged (V : PlaceEnv A pr) (D : Rig A pr) (R : ℝ) (N : (D.R.tape (w R)).DCut)
    (B : Box) (L : Line A) (b : ℝ) (T : L.obj.DCut) : Prop :=
  1e-41 * L.obj.rank ≤ len T ∧
  ∃ Δ, Share (D.Y R B) L.obj Δ ((D.R.eval B (w R)).fiber.dcomap N) T ∧
    ∀ {P : A.Point}, P.Good V.place → Layout P →
    ∀ S : Finset Dyad, 2 ≤ S.card * Transfer.d →
      P.dspec (D.Y R B ⊗ᵦ L.obj) Δ ≤ ⨆ g : S,
        P.dbox (D.Y R B) L.obj (D.jet R B P g Transfer.d) (L.leaf P b g)

end

variable {rel : Relabel V} {D : Rig A pr} {C R : ℝ} {p : pr}
  {B : Box} {L : Line A} {b : ℚ} {N : (D.R.tape (w R)).DCut}
  {P : A.Point}

namespace Pair

open C13

variable (m : Pair V D C L b) (h : D.Valid V rel 1 C)
  (hf : Fit B b p)

local notation "X" => L.obj
local notation "Y" => D.Y R B
local notation "G" => L.game D
local notation "δ" => Arena.cone (L.game D) B (w R) 0 (2 * b)

include m h hf in
set_option backward.isDefEq.respectTransparency false in
lemma geometry (hp : P.Good V.place) (l : Layout P) {e}
    (he : 0 < e) (ht : e < C07.harm (B.band.lower * 1) b / 4) :
    ∃ M : Panel (Space P Y) Dyad, ∃ H : Panel (Space P X) Dyad,
      M.width = 1 ∧ H.width = b ∧ M.pkt = D.jet R B P ∧ H.pkt = L.jet P ∧
      ∃ slot, slot B = ⊤ ∧
        C07.DiagRules B slot (l.leftPanel M X).pkt (l.rightPanel Y H).pkt 1 b (2 * b) e
          (P.dspec (Y ⊗ᵦ X) (δ e)) := by
  obtain ⟨H, hw, hpx⟩ := m.horiz hp
  let M := h.packet.point hp B (w R) 0
  refine ⟨M, H, ?_, hw, rfl, hpx, (G).slotAt P B (w R), ?_, ?_⟩
  · exact Rat.cast_one
  · change P.dspec (Y ⊗ᵦ X) (D.R.slotCut B (w R) B ⊗ᵈ ⊤) = ⊤
    have s : D.R.slotCut B (w R) B = ⊤ := by
      rw [D.R.slotCut_eq le_rfl, h.full.res_id, AC.Bundle.id_fiber, Hom.ker_id]
      rfl
    rw [s, l.spec, Layout.dspec_top, Layout.dspec_top, l.box, map_top, map_top, inf_top_eq]
  · have v : (G).vAt P B (w R) 0 = (l.leftPanel M X).pkt := by
      funext g t
      change P.dspec (Y ⊗ᵦ X) (_ ⊗ᵈ ⊤) = _
      rw [l.spec, Layout.dspec_top, ← l.left_eq]
      rfl
    have x : (G).hAt P B (w R) 0 = (l.rightPanel Y H).pkt := by
      funext g t
      change P.dspec (Y ⊗ᵦ X) (⊤ ⊗ᵈ _) = l.right Y X (H.pkt g t)
      rw [l.spec, Layout.dspec_top, ← l.right_eq, hpx]
      rfl
    have step := m.cone B (w R) 0 hf.upper' he (by rwa [Rat.cast_one]) hp
    have dg := step.single rfl 0
    rw [← step.spec, Rat.cast_one, v] at dg
    simp only [Pi.zero_apply, add_zero, x] at dg
    exact dg

include m h hf

lemma cover {e} (he : Threshold b e) (hp : P.Good V.place) (l : Layout P)
    (S : Finset Dyad) (size : 2 ≤ S.card * Transfer.d) :
    P.dspec (Y ⊗ᵦ X) (δ e) ≤ ⨆ g : S, P.dbox Y X (D.jet R B P g Transfer.d) (L.leaf P b g) := by
  obtain ⟨M, H, _, _, mp, hp', slot, full, rule⟩ :=
    geometry (R := R) m h hf hp l (he.pos hf.pos) (hf.threshold_lt he)
  simp only [l.box, Line.leaf, ← mp, ← hp']
  exact hf.grid he full rule (l.rightPanel Y H).mono S size

lemma bridge (hp : P.Good V.place) (l : Layout P) :
    ∃ M : Panel (Space P Y) Dyad, ∃ H : Panel (Space P X) Dyad,
      M.width = 1 ∧ H.width = b ∧ M.pkt = D.jet R B P ∧ H.pkt = L.jet P ∧
      ∃ Δ, Transfer.Bridge (l.leftPanel M X) (l.rightPanel Y H) Δ := by
  obtain ⟨M, H, mw, hw, mp, hp', slot, full, rule⟩ :=
    geometry (R := R) m h hf hp l hf.aux_threshold.1 hf.aux_threshold.2
  exact ⟨_, _, mw, hw, mp, hp', _, hf.bridge full mw hw rule⟩

local notation "J₀" => L.jet P 0 (1e-8 * (b : ℝ))

lemma gate {e} (he : Threshold b e) (hp : P.Good V.place) (l : Layout P) :
    (∃ y : Space P Y, 0.0009999 * (Y).rank ≤ len y ∧
      P.dbox Y X y J₀ ≤ P.dspec (Y ⊗ᵦ X) (δ e)) ∧
    P.dspec (Y ⊗ᵦ X) (δ e) ⊓ P.dbox Y X ⊤ J₀ ≤
      P.dbox Y X (D.jet R B P 0 target) ⊤ := by
  obtain ⟨M, H, mw, _, mp, hp', slot, full, rule⟩ :=
    geometry (R := R) m h hf hp l (he.pos hf.pos) (hf.threshold_lt he)
  rw [← mp, ← hp']
  refine ⟨⟨M.pkt 0 0.0009999, ?_, ?_⟩, ?_⟩
  · rw [M.len_pkt, mw, div_one, DCut.len_top, P.vol_obj,
      max_eq_left (by norm_num), min_eq_right (by norm_num), mul_comm]
  · rw [l.box]
    exact hf.corner he full rule 0
  rw [← l.left_eq, ← l.right_eq]
  exact hf.gate he rule (l.leftPanel M X).mono 0

variable [SlotAPI] [SharpAPI] [A.TorsionComplete]

/-- Via positive matched cone and two rebates. -/
public theorem engage (hC : 0 ≤ C) (hl : Large (cushion C) R)
    (clear : (D.R.tape (w R)).DClear N)
    (hp : P.Good V.place) (k : Desk P (dOne R * b))
    (recv : D.jet R B P 0 target ≤ preimage P (D.R.eval B (w R)) N)
    {T : L.obj.DCut}
    (t : Qualified P (dOne R * b) X J₀ T) :
    Engaged V D R N B L b T := by
  obtain ⟨e, he, good, fee⟩ := m.cheap B 0 hf.upper' hf.duration.1 hf.duration.2
    (by rw [Rat.cast_one]; exact hf.cap_le)
  rw [Rat.cast_one] at fee
  obtain ⟨ok, cost⟩ := hf.raised hl m.pre good
    (fee.trans (mul_le_mul_of_nonneg_left (hf.single hC) (AC.Bundle.rank_nonneg _)))
    (m.radial p _ _ _ _)
  have ge := Fit.threshold he
  refine ⟨t.size, δ e, k.share ?_ t, fun hp' => cover m h hf ge hp'⟩
  obtain ⟨corner, origin⟩ := gate (R := R) m h hf ge hp k.toLayout
  exact ⟨clear, m.neutral, ok, cost, hf.mass h.full.toPre hC h.degree hl,
    hf.floor hl m.pre, corner, origin.trans (k.box_mono recv le_rfl)⟩

end Pair

variable {ι : Type*}

open Transfer

@[expose] public section

/-- Horizontally replaced low grid in three variables. -/
def lowGrid (P : A.Point) (F L : Line A) (b : ℝ) (X' : A.Bundle) (S : Finset Dyad) :
    Space P (F.obj ⊗ᵦ L.obj ⊗ᵦ X') :=
  ⨆ g : S, P.dbox _ _ (F.jet P g (r * b)) (P.dbox _ _ (L.leaf P b g) ⊤)

/-- Horizontally replaced high grid in three variables. -/
def highGrid (P : A.Point) (F : Line A) (b : ℝ) (X X' : A.Bundle)
    (s : ι → Dyad) (leaf : ι → Space P X') :
    Space P (F.obj ⊗ᵦ X ⊗ᵦ X') :=
  ⨆ i, P.dbox _ _ (F.jet P (s i) (r * b)) (P.dbox _ _ ⊤ (leaf i))

/-- Horizontal criterion on the kernel K: the two grids meet inside its cylinder. -/
def Shadows (P : A.Point) (F L : Line A) (b : ℝ) (X' : A.Bundle) (S : Finset Dyad)
    (s : ι → Dyad) (leaf : ι → Space P X')
    (K : Space P (L.obj ⊗ᵦ X')) : Prop :=
  lowGrid P F L b X' S ⊓ highGrid P F b L.obj X' s leaf ≤ P.dbox _ _ ⊤ K

/-- The high grid crosses via tape-compatible injection of vertical slots
and lands in the indicated (relabeled) grid. -/
def Crossed (P : A.Point) (D : Rig A pr) (R : ℝ) (B B' : Box) (L' : Line A) (b' : ℝ)
    (S : Finset Dyad) (s : ι → Dyad) (leaf : ι → Space P L'.obj) : Prop :=
  ∃ c : P.obj (D.Y R B) ⟶ₒ P.obj (D.Y R B'), Function.Surjective c ∧
    c.comp (P.map (D.R.eval B (w R))) = P.map (D.R.eval B' (w R)) ∧
    ∀ g : S, P.dbox _ _ (c.dmap (D.jet R B' P g d)) (L'.leaf P b' g) ≤
      ⨆ i, P.dbox _ _ (D.jet R B P (s i) d) (leaf i)

end

/-- The comparison test, once low and high lines are engaged, with
a fresh horizontal line paired at low width, with a high grid crossing,
and given the bracket calculation (`Shadows`). -/
public theorem compare [Finite ι] (h : D.Valid V rel 1 C) (hf : Fit B b p)
    {F L' : Line A} (fresh : Pair V D C F b)
    {q : Nat.Primes} {t} (hc : Cleared R D.R N B q t)
    {T : L.obj.DCut} {T' : L'.obj.DCut}
    (lo : Engaged V D R N B L b T) {b' : ℝ}
    (hi : Engaged V D R N (high B q) L' b' T')
    (hp : P.Good V.place) (k : Desk P t) {S} (size : 2 ≤ (S : Finset Dyad).card * d)
    {s : ι → Dyad} {leaf : ι → Space P L'.obj}
    (cross : Crossed P D R B (high B q) L' b' S s leaf)
    {K : Space P (L.obj ⊗ᵦ L'.obj)}
    (shadow : Shadows P F L b L'.obj S s leaf K) :
    0.98 * len (T ⊗ᵈ T') ≤ len (P.dspec _ (T ⊗ᵈ T') ⊓ K) := by
  obtain ⟨sz, Δ, share, cover⟩ := lo
  obtain ⟨sz', Δ', share', cover'⟩ := hi
  obtain ⟨c, surj, comm, relabel⟩ := cross
  obtain ⟨M, H, mw, hw, mp, wp, Daux, bridge⟩ := fresh.bridge (R := R) h hf hp k.toLayout
  have v : Layout.FromBundle M := by
    intro g t
    rw [mp]
    exact ⟨_, rfl⟩
  have x : Layout.FromBundle H := by
    intro g t
    rw [wp]
    exact ⟨_, rfl⟩
  refine k.compare (h.slot_pos ..) fresh.rank (le_preimage ..) (hc.cap P k.rebate) sz sz'
    v x bridge (g := fun g : S => g) (leaf := fun g => L.leaf P b g)
    (g' := s) (leaf' := leaf) ?_ ?_ K ?_
  · unfold Grid
    rw [mw, mul_one, mp]
    exact share.low k.toLayout (cover hp k.toLayout S size)
  · unfold Grid
    rw [mw, mul_one, mp]
    apply share'.high k c surj _ _ comm _ _ (cover' hp k.toLayout S size) relabel
    rw [h.full.slot_rank, h.full.slot_rank, high_mass, mul_left_comm]
  · unfold Grid
    rw [hw, wp]
    simp only [Function.comp_apply, k.left_eq, k.right_eq]
    exact shadow

/-! ### Schedule -/

namespace Rig

open Filter

@[expose] public section

def origin (D : Rig A pr) (R : ℝ) (B : Box) : (D.Y R B).DCut :=
  D.pkt B (w R) 0 0 target

/-- All fixed-test data for comparison between widths b and qb at q.
The tape test N, rate ρ and window B can be chosen independently of q. -/
structure Scheduled (D : Rig A pr) (V : PlaceEnv A pr) (rel : Relabel V) (p : pr) (C R b : ℝ)
    (N : (D.R.tape (w R)).DCut) (B : Box) (ρ : ℚ) (q : Nat.Primes) : Prop where
  c_nn : 0 ≤ C
  large : Large (cushion C) R
  valid : D.Valid V rel 1 C
  test : TapeTest V p R D.R (D.origin R) N
  fit : Fit B b p
  cleared : Cleared R D.R N B q ((ρ : ℝ) * logp q)

end

public theorem schedule (hC : 0 ≤ C) (hl : Large (cushion C) R)
    (h : D.Valid V rel 1 C) (test : TapeTest V p R D.R (D.origin R) N)
    {b : ℝ} (hb : 0 < b) :
    ∃ B ρ, 0 < ρ ∧ ρ < 0.0001 ∧ ∀ᶠ q in cofinite, D.Scheduled V rel p C R b N B ρ q := by
  obtain ⟨B, hf⟩ := Fit.exists_low p hb
  obtain ⟨ρ, hρ, hρ', hc⟩ := test.clearance hf h.full.toPre h.rho_pos
  exact ⟨B, ρ, hρ, hρ', hc.mono fun _ k => ⟨hC, hl, h, test, hf, k⟩⟩

variable [AC.BarePlace.EvalGap] [A.TorsionComplete]

lemma point_dspec (v : A.Place) {t} (ht : 0 < t) (X : A.Bundle) (T : X.DCut) :
    (v.point _ ht).dspec X T = v.dcutK t X (v.dspec t X T) := rfl

lemma gap_point (v : A.Place) {t} (ht : 0 < t) (X : A.Bundle) (T J : X.DCut) :
    gap ((v.point _ ht).dspec X T) ((v.point _ ht).dspec X J) =
      gap (v.dspec t X T) (v.dspec t X J) / t := by
  rw [point_dspec, point_dspec]
  exact v.gap_dcutK (v.dspec t X T) (v.dspec t X J)

lemma qualified (v : A.Place) (ht : 0 < dOne R * b) {X : A.Bundle} {J T : X.DCut}
    (c : Comparing v R b X J T) :
    Qualified (v.point _ ht) (dOne R * b) X ((v.point _ ht).dspec X J) T where
  size := c.size
  good := c.good
  fee := c.fee.trans_eq (by unfold dOne; ring)
  gap_small := by
    rw [gap_point, div_le_iff₀ ht]
    exact c.gap.trans_eq (by unfold dOne; ring)

variable [SlotAPI] [SharpAPI]

/-- Desks in our place environment. -/
@[expose] public def Desks (V : PlaceEnv A pr) : Prop :=
  ∀ (p : pr) (t : ℝ) (ht : 0 < t), Nonempty (Desk ((V.place p).point t ht) t)

variable {x : ℝ} {q : Nat.Primes} {ρ : ℚ}

lemma Scheduled.engage (h : D.Scheduled V rel p C R x N B ρ q)
    (desk : Desks V) (m : Pair V D C L b) {B₁ : Box} (hf : Fit B₁ b p)
    {T : L.obj.DCut} (c : Comparing (V.place p) R b L.obj (L.pkt 0 0 (1e-8 * b)) T) :
    Engaged V D R N B₁ L b T := by
  have ht := mul_pos (dOne_pos h.large.pos) hf.pos
  obtain ⟨k⟩ := desk p _ ht
  refine m.engage h.valid hf h.c_nn h.large h.test.clear
    (AC.Place.point_good V.place p _ ht) k ?_ (qualified _ ht c)
  unfold preimage
  rw [← Hom.dmap_le_iff_le_dcomap]
  exact h.test.recv hf

section
variable {q' : pr} (ht : 0 < (ρ : ℝ) * logp q')
local notation "Pq" => AC.Place.point (V.place q') _ ht

public theorem Scheduled.compare [Finite ι] (h : D.Scheduled V rel p C R b N B ρ q')
    {b' : ℚ} (hb' : (b' : ℝ) = q'.val.val * (b : ℝ))
    (desk : Desks V)
    {F L' : Line A} (fresh : Pair V D C F b) (low : Pair V D C L b)
    (high' : Pair V D C L' b')
    {T : L.obj.DCut} {T' : L'.obj.DCut}
    (c : Comparing (V.place p) R b L.obj (L.pkt 0 0 (1e-8 * b)) T)
    (c' : Comparing (V.place p) R b' L'.obj (L'.pkt 0 0 (1e-8 * b')) T')
    {S : Finset Dyad} (size : 2 ≤ S.card * d)
    {s : ι → Dyad} {leaf : ι → Space Pq L'.obj}
    (cross : Crossed Pq D R B (high B q') L' b' S s leaf)
    {K : Space Pq (L.obj ⊗ᵦ L'.obj)}
    (shadow : Shadows Pq F L b L'.obj S s leaf K) :
    0.98 * len (T ⊗ᵈ T') ≤ len ((Pq).dspec _ (T ⊗ᵈ T') ⊓ K) := by
  obtain ⟨k⟩ := desk q' _ ht
  exact Second.compare h.valid h.fit fresh h.cleared (h.engage desk low h.fit c)
    (h.engage desk high' (hb'.symm ▸ h.fit.of_high q') c')
    (AC.Place.point_good V.place q' _ ht) k size cross shadow

end
end Rig
end OAI.NumberTheory.BSD.C14.Second
