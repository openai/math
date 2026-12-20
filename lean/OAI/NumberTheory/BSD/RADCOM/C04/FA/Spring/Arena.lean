module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Ripe
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Fee
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.PairingAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic

/-!
# Pairing at a station

Given the data for `Bay.Incoming`, we build the second-side diagram from mates.
Pairings of cuts, basic monotonicity and estimates.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring

open Lift OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

variable [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] {E : Curve} {p : Triple} {T : Tariff E} {M : Bay}

/-- Transfer input. -/
structure Bridge (M : Bay) (p : Triple) (T : Tariff E) where
  L : Type 1
  [rank : RankLat L]
  h : L → ℝ≥0∞
  δ : Delta L
  P : Pairing L M.L
  cost : P.TransfersCost h M.cost
  loc (q F s) : P.TransfersLocal h (δ q F s) (M.δ q F s)
  D : Diagram E L
  Z : OAI.NumberTheory.ShaFiniteness.F L → Prop
  valid : D.Valid p h δ Z T
  paired (f) : Z f → ∃ f', P.Rel f f'

attribute [instance] Bridge.rank

lemma exists_bridge (h : M.Incoming p T) : Nonempty (Bridge M p T) := by
  obtain ⟨L, _, h, δ, P, cost, loc, D, Z, valid, paired⟩ := h
  exact ⟨⟨L, h, δ, P, cost, loc, D, Z, valid, paired⟩⟩

namespace Bridge
variable (G : Bridge M p T)

open Classical in
def mate (x : G.L) : M.L :=
  if h : ∃ y, G.P.Cuts x y then h.choose else ⊥

lemma cuts {x} (h : Tagged G.Z x) : G.P.Cuts x (G.mate x) := by
  suffices h : ∃ y, G.P.Cuts x y by
    rw [mate, dite_eq_left h]; exact h.choose_spec
  induction h with
  | bot => exact ⟨_, .bot _⟩
  | top => exact ⟨_, .top _⟩
  | level hf t =>
    obtain ⟨_, hf'⟩ := G.paired _ hf
    exact ⟨_, hf'.cuts _⟩
  | sup _ _ ih jh =>
    exact ⟨_, ih.choose_spec.sup jh.choose_spec⟩

lemma cuts_iSup {ι : Sort*} [Finite ι] {x : ι → G.L} {y : ι → M.L}
    (h : ∀ i : ι, G.P.Cuts (x i) (y i)) :
    G.P.Cuts (⨆ i, x i) (⨆ i, y i) := by
  cases nonempty_fintype (PLift ι)
  rw [← iSup_plift_down x, ← iSup_plift_down y, ← Finset.sup_univ_eq_iSup,
    ← Finset.sup_univ_eq_iSup]
  exact .finset_sup _ (fun _ _ => h _)

/-- The second-side diagram. -/
def out : Diagram E M.L where
  stem x := G.mate (G.D.stem x)
  root x := ⟨G.mate ∘ (G.D.root x).bare, fun k c => G.mate ∘ (G.D.root x).bareC k c⟩
  shoot x v :=
    ⟨fun P β => G.mate ∘ (G.D.shoot x v).cone P β,
     fun k c P β => G.mate ∘ (G.D.shoot x v).coneC k c P β⟩

variable {x y : TI}

lemma cuts_stem (h : p.Index E x) : G.P.Cuts (G.D.stem x) (G.out.stem x) :=
  G.cuts (G.valid.stem_tagged h)

lemma stem_cost (h : p.Index E x) : M.cost (G.out.stem x) = 0 := by
  rw [← G.cost (G.cuts_stem h)]
  exact G.valid.stem_cost h

lemma stem_len (h : p.Index E x) :
    len (⊤ : M.L) - len (G.out.stem x) = p.ρ x * max (p.w x) 0 := by
  rw [← (Pairing.Cuts.top G.P).len_eq, ← (G.cuts_stem h).len_eq]
  exact G.valid.stem_len h

lemma stem_sup (hx : p.Index E x) (hy : p.Index E y) :
    G.out.stem (x ⊔ y) = G.out.stem x ⊔ G.out.stem y :=
  ((G.cuts_stem (hx.sup hy)).eq_iff ((G.cuts_stem hx).sup (G.cuts_stem hy))).mp
    (G.valid.stem_sup hx hy)

lemma stem_le (hx : p.Index E x) (hy : p.Index E y) (h : x ≤ y) :
    G.out.stem x ≤ G.out.stem y := by
  rw [← sup_eq_right, ← G.stem_sup hx hy, sup_eq_right.mpr h]

end Bridge

/-- A live tape. -/
structure Station (_G : Bridge M p T) where
  x : TI
  live : p.Live E x

def probe0 := QMat.unitRow (0 : ℕ)

omit [OAI.NumberTheory.ShaFiniteness.FlagTheory] in
lemma probe_zero (p : Triple) : Probe p.axes probe0 :=
  probe_unitRow (Finset.mem_range.mpr p.gpos)

namespace Station

variable {G : Bridge M p T} (s : Station G)
variable {v : QRow ℕ} {A B : Box} {k : ℕ} {P : E.Point KB} {β : ℝ}

abbrev R := G.D.arena p G.h G.δ s.x
abbrev R' := G.out.arena p M.cost M.δ s.x
abbrev U := G.D.root s.x
abbrev U' := G.out.root s.x
abbrev S := G.D.shoot s.x
abbrev S' := G.out.shoot s.x
abbrev a := p.span s.x

lemma here : G.D.Here p G.h G.δ G.Z T s.x :=
  G.valid.here s.live

lemma ua (hv : Probe p.axes v) : UA T s.R (s.a v) s.U (s.S v) :=
  s.here.ua hv

lemma ua0 : UA T s.R (s.a probe0) s.U (s.S probe0) :=
  s.ua (probe_zero p)

lemma base : G.P.Cuts s.R.base s.R'.base :=
  G.cuts_stem s.live.index

lemma base_cost : M.cost s.R'.base = 0 :=
  G.stem_cost s.live.index

lemma base_over : M.Over s.R'.base s.R'.base :=
  Bay.over_of_free le_rfl s.base_cost

lemma bareC (k c) (hB : B.mass ≤ s.R.w) :
    G.P.Cuts (s.U.bareC k c B) (s.U'.bareC k c B) :=
  G.cuts (s.here.tagged_bare k c hB)

lemma bare (hB : B.mass ≤ s.R.w) :
    G.P.Cuts (s.U.bare B) (s.U'.bare B) := by
  apply G.cuts
  rw [s.ua0.bare_join 0 hB]
  exact Tagged.iSup fun c => s.here.tagged_bare _ c hB

lemma bare_join (k) (hB : B.mass ≤ s.R.w) :
    s.U'.bare B = ⨆ c, s.U'.bareC k c B :=
  ((s.bare hB).eq_iff (G.cuts_iSup fun c => s.bareC k c hB)).mp
    (s.ua0.bare_join k hB)

lemma coneC (hv : Probe p.axes v) (c) (hB : B.mass ≤ s.R.w)
    (hP : P ∈ fieldLabels E k) (hβ : 0 < β) :
    G.P.Cuts ((s.S v).coneC k c P β B) ((s.S' v).coneC k c P β B) :=
  G.cuts (s.here.tagged_cone k c hv hB hP hβ)

lemma cone (hv : Probe p.axes v) (hB : B.mass ≤ s.R.w)
    (hP : P ∈ E.labels) (hβ : 0 < β) :
    G.P.Cuts ((s.S v).cone P β B) ((s.S' v).cone P β B) := by
  obtain ⟨k, hP⟩ := hP
  apply G.cuts
  rw [(s.ua hv).cone_join k hB hP hβ]
  exact Tagged.iSup fun c => s.here.tagged_cone k c hv hB hP hβ

lemma cone_join (hv : Probe p.axes v) (hB : B.mass ≤ s.R.w)
    (hP : P ∈ fieldLabels E k) (hβ : 0 < β) :
    (s.S' v).cone P β B = ⨆ c, (s.S' v).coneC k c P β B :=
  ((s.cone hv hB ⟨k, hP⟩ hβ).eq_iff (G.cuts_iSup fun c => s.coneC hv c hB hP hβ)).mp
    ((s.ua hv).cone_join k hB hP hβ)

lemma bare_mono (hB : B.mass ≤ s.R.w) (h : A ≤ B) :
    s.U'.bare A ≤ s.U'.bare B :=
  ((s.bare ((Box.mass_le_mass h).trans hB)).le_iff (s.bare hB)).mp
    (s.ua0.bare_mono hB h)

lemma cone_mono (hv : Probe p.axes v) (hB : B.mass ≤ s.R.w)
    (hP : P ∈ E.labels) (hβ : 0 < β) (h : A ≤ B) :
    (s.S' v).cone P β A ≤ (s.S' v).cone P β B :=
  ((s.cone hv ((Box.mass_le_mass h).trans hB) hP hβ).le_iff (s.cone hv hB hP hβ)).mp
    ((s.ua hv).cone_mono hB h hP hβ)

variable {u v₀ : G.L} {u' v' : M.L}

lemma r_eq (h : G.P.Cuts u u') : s.R'.r u' = s.R.r u := by
  rw [Arena.r, Arena.r, h.len_eq, s.base.len_eq]

lemma cost_eq (h : G.P.Cuts u u') : s.R'.cost u' = s.R.cost u :=
  (G.cost h).symm

lemma atMost (h : G.P.Cuts u u') {r} (hr : s.R.AtMost u r) : s.R'.AtMost u' r := by
  rw [Arena.AtMost, s.cost_eq h]
  exact hr

lemma bare_rank (hB : B.mass ≤ s.R.w) :
    s.R'.r (s.U'.bare B) = s.R.ρ * B.mass := by
  rw [s.r_eq (s.bare hB)]
  exact s.ua0.bare_rank hB

lemma bareC_cost (k c) (hB : B.mass ≤ s.R.w) :
    s.R'.AtMost (s.U'.bareC k c B)
      (s.R'.r (s.U'.bareC k c B) * boxRate T.C k B s.R.w) := by
  rw [s.r_eq (s.bareC k c hB)]
  exact s.atMost (s.bareC k c hB) (s.ua0.cost.bare k c hB)

lemma coneC_cost (hv : Probe p.axes v) (c) (hB : B.mass ≤ s.R.w)
    (hP : P ∈ fieldLabels E k) (hβ : 0 < β) :
    s.R'.AtMost ((s.S' v).coneC k c P β B) (s.R.ρ * T.cap k B (s.a v) P β s.R.w) :=
  s.atMost (s.coneC hv c hB hP hβ) ((s.ua hv).cost.cone k c hB hP hβ)

/-- Pair-meet lengths transfer by valuation. -/
lemma len_inf (hu : G.P.Cuts u u') (hv : G.P.Cuts v₀ v') :
    len (u' ⊓ v') = len (u ⊓ v₀) := by
  have h := len_val u v₀
  rw [(hu.sup hv).len_eq, hu.len_eq, hv.len_eq, ← len_val u' v'] at h
  exact (add_right_cancel h).symm

lemma r_inf (hu : G.P.Cuts u u') (hv : G.P.Cuts v₀ v') :
    s.R'.r (u' ⊓ v') = s.R.r (u ⊓ v₀) := by
  rw [Arena.r, Arena.r, len_inf hu hv, s.base.len_eq]

lemma flaw_eq (hu : G.P.Cuts u u') (hv : G.P.Cuts v₀ v') :
    s.R'.flaw u' v' = s.R.flaw u v₀ := by
  rw [Arena.flaw, Arena.flaw, s.cost_eq hu, s.cost_eq hv, s.cost_eq (hu.sup hv)]

/-- The paired defect in the input pays for the actual meet here. -/
lemma flaw_pays (hu : G.P.Cuts u u') (hv : G.P.Cuts v₀ v')
    (fu : M.cost u' ≠ ⊤) (fv : M.cost v' ≠ ⊤) :
    M.fee (u' ⊓ v') ≤ s.R.flaw u v₀ := by
  rw [← s.flaw_eq hu hv]
  exact le_sub_iff_add_le.mpr (Bay.fee_submod fu fv)

end Station

namespace Bridge

variable (G : Bridge M p T) {x y : TI} {B : Box} {v : QRow ℕ}
  {P : E.Point KB} {β : ℝ}

def atTape (hx : p.Live E x) : Station G := ⟨x, hx⟩

omit [OAI.NumberTheory.ShaFiniteness.FlagTheory] in
lemma w_le (p : Triple) (h : x ≤ y) : p.w y ≤ p.w x :=
  sub_le_sub le_rfl (DI.wt_strictMono.monotone h.2)

lemma bare_le (hx : p.Live E x) (hy : p.Live E y) (h : x ≤ y)
    (hB : B.mass ≤ p.w y) :
    (G.out.root x).bare B ≤ (G.out.root y).bare B :=
  (((G.atTape hx).bare (hB.trans (w_le p h))).le_iff
    ((G.atTape hy).bare hB)).mp (G.valid.bare_le hx hy h hB)

lemma cone_le (hx : p.Live E x) (hy : p.Live E y) (h : x ≤ y)
    (hB : B.mass ≤ p.w y) (hv : Probe p.axes v) (hP : P ∈ E.labels) (hβ : 0 < β) :
    (G.out.shoot x v).cone P β B ≤ (G.out.shoot y v).cone P β B :=
  (((G.atTape hx).cone hv (hB.trans (w_le p h)) hP hβ).le_iff
    ((G.atTape hy).cone hv hB hP hβ)).mp (G.valid.cone_le hx hy h hB hv hP hβ)

end Bridge
end OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring
