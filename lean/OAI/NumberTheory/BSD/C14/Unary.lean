module

public import OAI.NumberTheory.BSD.C13.Change.Tab
public import OAI.NumberTheory.BSD.C14.Copy
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec

/-!
# A single horizontal slot

Direction dir; slot n; center t; width c.
At zero center this is essentially a copy of the literal unary horizontal
space, allowing transfer of the small-span property and cheapness bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Mixed.Bank
open RankCircuits RankCircuits.EC ShaFiniteness HeckeWeil.AR C14
open scoped HeckeWeil.AR.DualLen

variable {X : Case} {S : ArithSys} (F : Mixed.Bank X S)
  (dir : Fin X.a) (n : ℕ) (t c : ℚ)

abbrev vo : S.A.Bundle :=
  F.obj ((slot X dir n).line t c)

abbrev vp (g : Dyad) (k : ℝ) : (F.vo dir n t c).DCut :=
  F.J _ (slot X dir n).z.row g k

def oneZ (n : ℕ) : Fin 1 ↪ ℕ :=
  ⟨fun _ => n, fun _ _ _ => Subsingleton.elim ..⟩

variable [C13.TabAPI] {c}

def vPanel (hc : 0 < c) (P : S.A.Point) (hP : P.Good (S.goodEnv X.E).place) :
    Panel (P.obj (F.vo dir n t c)).DCut Dyad :=
  F.tab_panel dir (oneZ n) (fun _ => t) hc P hP 0

theorem vPanel_pkt (hc : 0 < c) (P : S.A.Point) (hP : P.Good (S.goodEnv X.E).place) (g k) :
    (F.vPanel dir n t hc P hP).pkt g k =
    P.dspec _ (F.vp dir n t c g k) := rfl

def gPanel (hc : 0 < c) : Panel (F.vo dir n t c).DCut Dyad :=
  F.vPanel dir n t hc S.A.genPoint (S.A.genPoint_good _)

theorem gPanel_pkt (hc : 0 < c) (g k) :
    (F.gPanel dir n t hc).pkt g k = F.vp dir n t c g k := rfl

theorem gPanel_width (hc : 0 < c) :
    (F.gPanel dir n t hc).width = c := rfl

theorem rank_vo (hc : 0 < c) : (F.vo dir n t c).rank = c :=
  (F.rank_turn dir (oneZ n) (fun _ => t) hc).trans (pow_one _)

theorem neutral_vo (hc : 0 < c) : (F.vo dir n t c).Neutral :=
  F.neutral_turn dir (oneZ n) (fun _ => t) hc

theorem vp_copies (hc : 0 < c) {I : Type*} (g : I → Dyad) (k : I → ℝ) :
    Copies (Horiz.Z S.coord c) (fun i => Horiz.pkt S.coord X.E c (g i) (k i))
      (F.vo dir n 0 c) (fun i => F.vp dir n 0 c (g i) (k i)) := by
  apply Copies.unary
  obtain ⟨K,e,hK,hk,h⟩ := F.zero_iso dir (oneZ n) hc
  exact ⟨K,e,hK,hk,fun i => h 0 (g i) (k i)⟩

theorem vp_cheap [Horiz.PktAPI] (hc : 0 < c) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i n g,
      (F.vo i n 0 c).DGood (F.vp i n 0 c g k) ∧
      (F.vo i n 0 c).fee (F.vp i n 0 c g k) ≤ K * (F.vo i n 0 c).rank := by
  let B : ℝ := k * (AG.jetCost X.E * logBall c k)
  have pos : 0 < (c : ℝ) := Rat.cast_pos.mpr hc
  refine ⟨max B 0 / c, div_nonneg (le_max_right ..) pos.le, fun i n g => ?_⟩
  have h := F.vp_copies i n hc id (fun _ => k)
  have hg := Horiz.pkt_dgood S.coord hc (Dyad.horiz_algebraic X.E g) k
  refine ⟨h.dgood (i := g) hg, ?_⟩
  rw [F.rank_vo _ _ _ hc, div_mul_cancel₀ _ pos.ne']
  exact (h.fee (i := g) hg).trans_le
    ((Horiz.pkt_dyad_fee S.coord X.E hc g hk hk').trans (le_max_left ..))

end OAI.NumberTheory.BSD.Mixed.Bank
