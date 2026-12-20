module
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Numbers
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Slopes
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks
import OAI.NumberTheory.BSD.C07.Pair.Mean.Expansion
import OAI.NumberTheory.BSD.C04.Packet.Slot
import OAI.NumberTheory.BSD.C04.Slot.Point
import OAI.NumberTheory.BSD.C14.Dual.Strict

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C07.Mean

def labels (n : ℕ) : Finset Dyad :=
  Finset.univ.map ⟨Dyad.ofGrid n, Dyad.ofGrid_injective n⟩

lemma card_labels (n : ℕ) : (labels n).card = 4^n := by
  rw [labels, Finset.card_map, Finset.card_univ, RankCircuits.EC.Grid.card, pow_right_comm]
  rfl

lemma killed {n : ℕ} (g : labels n) : (2^n : ℕ) • g.val = 0 := by
  rcases g with ⟨g, hg⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hg
  exact (Dyad.grid_iff_smul _ _).mp x.prop

variable {ι : Type} [Fintype ι] [DecidableEq ι]


/-- Vertical input for transfer. `R` will be the vertical packet
rectangle (including a slot cut). The age cuts are at the widened
widths `a'`. The arrow `short` gives a shortening, by dmap. -/
structure Supply {T : AC} (B : Box) (a c : ι → ℝ) (K : ℝ)
    (V : T.Bundle)
    (R : Box → (ι → ℝ) → (ι → Dyad) → V.DCut) where
  nonneg : 0 ≤ K
  slopes : V.SlopesGE 0
  a' : ι → ℝ
  wide : Wide B a c a'
  W : T.Bundle
  slopes' : W.SlopesGE 0
  rank : W.rank ≤ V.rank * stretch B a c
  age : Box → W.DCut
  mono : MonotoneOn age (Set.Iic B)
  cost {b : Box} : b ≤ B → b.band = B.band →
    W.cost (age b) ≤ (W.rank * ageFee B K : ℝ)
  short : V ⟶ᵦ W
  grids (n : ℕ) : 0 < n →
    ∃ G : Blocks W.DCut (ι → labels n),
      (∀ i, W.cost (G.block i) ≤ (len (G.block i) * B.gridBudget K a' n : ℝ)) ∧
      (∀ b, G.Split (age b)) ∧
      (∀ i b, b ≤ B → short.fiber.dmap (G.block i ⊓ age b) =
        R b (fun j => a' j / 4^n) (fun j => i j))

end OAI.NumberTheory.BSD.C07.Mean


namespace OAI.NumberTheory.BSD.C07.Mean
variable {ι : Type} [Fintype ι]

private lemma shorten_rect {C : Stage} [C.Full] {X Y : C.Obj} (f : X ⟶ₒ Y)
    (P : ι → Panel X.DCut Dyad) (Q : ι → Panel Y.DCut Dyad)
    (hc : Pairwise fun i j => (Q i).Comm (Q j))
    (he : ∀ i g d, f.dmap ((Q i).pkt g d) = (P i).pkt g d)
    (j : ι) (hw : ∀ i, i ≠ j → (P i).width = (Q i).width)
    (g : ι → Dyad) (d : ι → ℝ) :
    f.dmap (Panel.rect Q g d) = Panel.rect P g d := by
  let I := {i : ι // i ≠ j}
  have hi (i : I) : (P i).Intertwine (Q i) f :=
    ⟨hw i i.prop, fun _ _ => (he ..).le⟩
  have decomp {Z : C.Obj} (R : ι → Panel Z.DCut Dyad) :
      Panel.rect R g d = (R j).pkt (g j) (d j) ⊓
        Panel.rect (fun i : I => R i) (fun i => g i) (fun i => d i) := by
    apply le_antisymm
    · exact le_inf (iInf_le _ _) (le_iInf fun i => iInf_le _ _)
    · apply le_iInf
      intro i
      by_cases e : i = j
      · subst i; exact inf_le_left
      · exact inf_le_of_right_le (iInf_le _ (⟨i,e⟩ : I))
  have hs (i : I) : (Q i).Stable ((Q j).pkt (g j) (d j)) :=
    hc i.prop _ _
  rw [decomp Q, decomp P, Panel.dmap_inf_rect hi
    (fun {_ _} ne => hc (Subtype.val_injective.ne ne)) hs, he]

variable [RFClosed] {S : ArithSys} {E : Geo}
  {κ : Type} [Finite κ]
  {X : PacketSys S E κ} {A C : Herm κ ℚ} {u : ι → Col κ}
  {m : PktMode} {c K : ℝ}

def pktRect (X : PacketSys S E κ) (A : Herm κ ℚ) (u : ι → Col κ)
    (B : Box) (w : ℝ) (d : ι → ℝ) (g : ι → Dyad) : (X.slot A B w).DCut :=
  ⨅ i, X.Y A B w (u i) (g i) (d i)

def vertRect (X : PacketSys S E κ) (A : Herm κ ℚ) (u : ι → Col κ)
    (B : Box) (w : ℝ) (b : Box) (d : ι → ℝ) (g : ι → Dyad) : (X.slot A B w).DCut :=
  (X.R A).slotCut B w b ⊓ pktRect X A u B w d g

def Shortens (X : PacketSys S E κ) (u : ι → Col κ) (A C : Herm κ ℚ) : Prop :=
  ∀ B w, ∃ f : X.slot A B w ⟶ᵦ X.slot C B w,
    (∀ d g, f.fiber.dmap (pktRect X C u B w d g) = pktRect X A u B w d g) ∧
    ∀ b, b ≤ B → ∀ d g, f.fiber.dmap (vertRect X C u B w b d g) = vertRect X A u B w b d g

omit [Fintype ι] in
lemma Shortens.refl : Shortens X u A A :=
  fun B w => ⟨(X.slot A B w).id, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

omit [Fintype ι] in
lemma Shortens.trans {D : Herm κ ℚ}
    (h : Shortens X u A C) (k : Shortens X u C D) : Shortens X u A D := by
  intro B w
  obtain ⟨f, hf, hf'⟩ := h B w
  obtain ⟨g, hg, hg'⟩ := k B w
  refine ⟨g ∘ᵦ f, fun _ _ => ?_, fun _ hb _ _ => ?_⟩
  · rw [AC.Bundle.Hom.comp_fiber, Hom.comp_dmap, hg, hf]
  · rw [AC.Bundle.Hom.comp_fiber, Hom.comp_dmap, hg' _ hb, hf' _ hb]

section
variable (h : X.Base m c)
include h

lemma vertRect_eq (hu : m.Frame A u) {b B : Box} (e : b ≤ B) (w d g) :
    vertRect X A u B w b d g =
      ((X.R A).res e w).fiber.dmap (pktRect X A u b w d g) :=
  ((h.packets hu).dmap_res_rect e w g d).symm

variable [PacketSys.Shortening]

lemma shorten_turn (hu : m.Frame A u) (j : ι) {t : ℚ} (ht : 0 ≤ t) :
    Shortens X u A (A + t • (u j).sq ℚ) := by
  let C := A + t • (u j).sq ℚ
  have hpos := add_pos_of_pos_of_nonneg (hu.span_pos j) ht
  have hv : m.Frame C u := hu.turn hpos
  let p := WallPos.single ((u j).wall 0) ⟨t, ht⟩
  have hp : m.Active p :=
    ((m.ray_wall 0).mpr (hu.column j).ray).active _
  have he : A + WallPos.weight p = C := by simp [p, Wall.sq_wall, C]
  let f := ((X.D p).run A C).rf
  have hh (B w d g) : (f.slot B w).fiber.dmap (pktRect X C u B w d g) =
      pktRect X A u B w d g :=
    shorten_rect _ ((h.packets hu).panel B w) ((h.packets hv).panel B w)
      ((h.packets hv).pairwise B w)
      (fun _ _ _ => h.short.dmap_wall p hp he ..)
      j (fun _ ne => congrArg (fun a : ℚ => (a : ℝ)) (hu.span_turn_ne hpos ne).symm)
      g d
  change Shortens X u A C
  intro B w
  refine ⟨f.slot B w, hh B w, ?_⟩
  intro b hb d g
  rw [vertRect_eq h hv hb, vertRect_eq h hu hb, ← Hom.comp_dmap, ← AC.Bundle.Hom.comp_fiber,
    ← f.natural_res hb, AC.Bundle.Hom.comp_fiber, Hom.comp_dmap, hh]

lemma shorten_turns (hu : m.Frame A u) {t : ι → ℚ} (ht : ∀ i, 0 ≤ t i)
    (s : Finset ι) :
    Shortens X u A (A + ∑ i ∈ s, t i • (u i).sq ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero]
    exact .refl
  | @insert i s hnot ih =>
    rw [Finset.sum_insert hnot, add_comm (t i • _), ← add_assoc]
    refine ih.trans (shorten_turn h ?_ i (ht i))
    exact (hu.turns (fun j => add_pos_of_pos_of_nonneg (hu.span_pos j) (ht j)) rfl).1

lemma resize (hu : m.Frame A u) {a : ι → ℚ}
    (ha : ∀ i, A.span ((u i).vec ℚ) ≤ a i) :
    ∃ C : Herm κ ℚ, m.Frame C u ∧ (∀ i, C.span ((u i).vec ℚ) = a i) ∧
      Shortens X u A C ∧
      ∀ B w, (X.slot C B w).rank =
        (X.slot A B w).rank * (∏ i, ((a i : ℝ) / (A.span ((u i).vec ℚ) : ℝ))) := by
  obtain ⟨hv, hw, hd⟩ := hu.resize (fun i => (hu.span_pos i).trans_le (ha i)) rfl
  refine ⟨_, hv, hw, shorten_turns h hu (fun i => sub_nonneg.mpr (ha i)) _, fun B w => ?_⟩
  rw [h.rank, h.rank, hd]
  push_cast
  ring

end

section
variable [SlotAPI]
variable (h : X.Valid m c K)
include h

lemma age {b B : Box} (hb : b ≤ B) (he : b.band = B.band) :
    (X.slot A B B.m).cost ((X.R A).slotCut B B.m b) ≤
      ((X.slot A B B.m).rank * ageFee B K : ℝ) := by
  let f := (X.R A).res hb B.m
  rw [(X.R A).slotCut_eq hb]
  change (X.slot A B B.m).cost (f.fiber.dmap ⊤) ≤ _
  have hp := X.pre A
  have hg := (X.slot A b B.m).dgood_top
  refine AC.Bundle.cost_le_coe.mpr ⟨hg.dmap f,
    (f.fee_dmap_le (hp.res_fiber_surjective hb _) hg).trans ?_⟩
  rw [AC.Bundle.fee_top, hp.slot_rank, mul_assoc]
  refine (h.degree A b B.m).trans (mul_le_mul_of_nonneg_left ?_ (X.R A).rho_nonneg)
  exact ageFee_bound h.nonneg he hb.2

lemma supply [PacketSys.Shortening] [Nonempty ι] [DecidableEq ι]
    {B : Box} {a r : ι → ℝ} {D : ℝ}
    (hu : m.Frame A u) (ha : a = fun i => (A.span ((u i).vec ℚ) : ℝ))
    (hr : Regime B a r D) :
    Nonempty (Supply B a r K (X.slot A B B.m) (vertRect X A u B B.m)) := by
  subst a
  obtain ⟨q, hq⟩ := exists_wide B (fun i => (A.span ((u i).vec ℚ) : ℝ)) hr.hc
  obtain ⟨C, hv, hw, hs, hrank⟩ :=
    resize h.toBase hu (fun i => Rat.cast_le.mp (hq.gt hr.hc i).le)
  have : q = fun i => C.span ((u i).vec ℚ) := (funext hw).symm
  subst q
  obtain ⟨f, -, hshort⟩ := hs B B.m
  refine ⟨⟨h.nonneg, (X.pre A).slopesGE_slot le_rfl, _, hq, X.slot C B B.m,
    (X.pre C).slopesGE_slot le_rfl, ?_, (X.R C).slotCut B B.m,
    (fun _ _ _ hb e => ((X.pre C).boxLaw _ _).mono e hb),
    (fun hb he => age h hb he), f, ?_⟩⟩
  · rw [hrank]
    exact mul_le_mul_of_nonneg_left (hr.stretch_bound hq) (AC.Bundle.rank_nonneg _)
  intro n hn
  have hp := h.packets hv
  let P := hp.panel B B.m
  have full (i) :
      ∑ _k : labels n, max ((P i).width / 4^n) 0 = (P i).width := by
    rw [max_eq_left (div_nonneg (P i).pos.le (by positivity))]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_labels, nsmul_eq_mul]
    push_cast
    exact mul_div_cancel₀ _ (by positivity)
  refine ⟨Panel.blocksRect (hp.pairwise B B.m) (fun _ => ⟨_, Subtype.val_injective⟩)
    (fun i _ => (P i).width / 4^n) full, ?_, ?_, ?_⟩
  · intro g
    refine AC.Bundle.cost_le_coe.mpr ⟨?_, h.grid hv B hn _ (fun i => killed (g i))⟩
    exact AC.Bundle.dgood_iInf _ (fun _ => h.toBase.good ..)
  · exact fun b => Panel.split_blocksRect _ _ _ _ (fun i => hp.stable_slotCut B B.m i b)
  · intro g b hb
    rw [inf_comm]
    exact hshort b hb _ _

end

/-! ## Individual packets -/

omit [RFClosed] in
private lemma packet_bound {T : AC} {V : T.Bundle} (P : Panel V.DCut Dyad)
    (g : Dyad) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ q : ℚ, (q : ℝ) ∈ Set.Ioc 0 P.width → V.cost (P.pkt g q) ≤ r) (t : ℝ) :
    V.cost (P.pkt g t) ≤ r := by
  rcases le_or_gt t 0 with ht|ht
  · rw [P.pkt_of_nonpos _ ht, V.cost_bot]
    exact WithTop.coe_nonneg.mpr hr
  obtain ⟨y, hy, hy', he⟩ :
      ∃ y, 0 < y ∧ y ≤ P.width ∧ P.pkt g t = P.pkt g y := by
    rcases le_total t P.width with htw|htw
    · exact ⟨t, ht, htw, rfl⟩
    · exact ⟨_, P.pos, le_rfl, by rw [P.pkt_of_ge _ htw, P.pkt_width]⟩
  rw [he]
  by_contra hn
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (V.cost_closed r).isOpen_compl _ hn
  have hc : Continuous (fun x => len (P.pkt g x)) := by
    simp_rw [P.len_pkt]; fun_prop
  obtain ⟨a, ha, hw⟩ := exists_Ioc_subset_of_mem_nhds
    ((hc.tendsto y) (lt_mem_nhds (sub_lt_self _ hε))) ⟨_, hy⟩
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (max_lt hy ha)
  rw [max_lt_iff] at hq
  have hd : dist (P.pkt g q) (P.pkt g y) < ε :=
    (dist_rank_of_le (P.mono _ hq'.le)).trans_lt (sub_lt_comm.mp (hw ⟨hq.2, hq'.le⟩))
  exact hb hd (h q ⟨hq.1, hq'.le.trans hy'⟩)

/-- Enlarge along u so a chosen depth is a grid depth.
Cost of the individual cell is estimated directly; its length
scales well. -/
theorem individual [SlotAPI] [PacketSys.Shortening]
    (h : X.Valid m c K) (hA : m.PD A) {u : Col κ} (hu : m.Column u)
    (B : Box) {g : Dyad} (n : ℕ) (hg : (2^n : ℕ) • g = 0) (t : ℝ) :
    (X.slot A B B.m).fee (X.Y A B B.m u g t) ≤
      (X.slot A B B.m).rank * (K * (n+2) * B.band.lower *
        ((A.span (u.vec ℚ) : ℝ) + B.h / B.band.ell)) := by
  have hf : m.Frame A (fun _ : Unit => u) := .single hA hu
  let a : ℝ := A.span (u.vec ℚ)
  let r := (X.slot A B B.m).rank
  have ha : 0 < a := ((h.packets hf).pos ())
  have hr : 0 ≤ r := AC.Bundle.rank_nonneg _
  have hK := h.nonneg
  have hl := B.band.lower_pos
  have he := div_pos B.pos B.band.ell_pos
  change _ ≤ r * (K * (n+2) * B.band.lower * (a + B.h / B.band.ell))
  rw [← WithTop.coe_le_coe, ← (h.toBase.good ..).cost_eq]
  refine packet_bound ((h.packets hf).panel B B.m ()) g
    (mul_nonneg hr (mul_nonneg (by positivity) (add_pos ha he).le)) ?_ t
  rintro q ⟨hq, hqa⟩
  change 0 < (q : ℝ) at hq
  change (q : ℝ) ≤ a at hqa
  refine AC.Bundle.cost_le_coe.mpr ⟨h.toBase.good .., ?_⟩
  change (X.slot A B B.m).fee (X.Y A B B.m u g q) ≤ _

  -- Widen to new span 4^k*q
  obtain ⟨k, hk, hnk, ha', hnum⟩ := one_scale hq hqa n
  have hwq : A.span (u.vec ℚ) ≤ 4^k * q := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact ha'.le
  obtain ⟨C, hv, hw, hs, hrank⟩ := resize h.toBase hf (fun _ => hwq)
  obtain ⟨f, hshort, -⟩ := hs B B.m
  specialize hshort (fun _ => q) (fun _ => g)
  simp only [pktRect, iInf_unique] at hshort
  rw [← hshort]

  -- Grid bound at C
  have hg' : (2^k : ℕ) • g = 0 := by
    rw [← Dyad.grid_iff_smul] at hg ⊢
    exact grid_mono (pow_dvd_pow _ hnk) hg
  have hgrid := h.grid hv B hk _ (fun _ => hg')
  have hspan : (C.span (u.vec ℚ) : ℝ) = 4^k * q := by rw [hw ()]; push_cast; rfl
  have hdep : (C.span (u.vec ℚ) : ℝ) / 4^k = q := by
    rw [hspan, mul_div_cancel_left₀ _ (by positivity)]
  simp only [Box.gridBudget, pktCell, Fintype.sum_unique, iInf_unique, hdep] at hgrid
  refine (le_add_of_nonneg_left ?_).trans ((f.fee_add_dmap_le (h.toBase.good ..)).trans
    (hgrid.trans ?_))
  · exact ((X.pre C).slopesGE_slot le_rfl).fee_nonneg
      ((h.toBase.good ..).inf f.dgood_dker)
  have hlen : len (X.Y C B B.m u g q) = r * (q / a) := by
    rw [h.toBase.len_Y hu, hrank, Fintype.prod_unique, hspan, max_eq_left hq.le,
      min_eq_right ((div_le_one (ha.trans ha')).mpr (hqa.trans ha'.le))]
    push_cast
    change r * ((4 ^ k * q) / a) * (↑q / (4 ^ k * q)) = _
    field_simp
  rw [hlen, add_comm (B.h / _)]
  have : 0 ≤ (q : ℝ) + B.h / B.band.ell := (add_pos hq he).le
  calc
    _ = r * (K * (q / a * k) * B.band.lower * (q + B.h / B.band.ell)) := by ring
    _ ≤ _ := by gcongr

end OAI.NumberTheory.BSD.C07.Mean
