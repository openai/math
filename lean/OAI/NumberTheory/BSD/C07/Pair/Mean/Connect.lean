module
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Fit
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Transfer
import OAI.NumberTheory.BSD.C07.Pair.Mean.Braid
import OAI.NumberTheory.BSD.C14.Tape.DMap
import OAI.NumberTheory.BSD.C14.Dual.Cylinder
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C14.Dual.BundleTensor

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj Set
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C07.Mean

variable {T : AC} [T.Tensor] {V W H : T.Bundle}

private lemma cost_cylinder (hH : H.Neutral) {x : W.DCut} {F : ℝ}
    (hx : W.cost x ≤ (len x * F : ℝ)) :
    (W ⊗ᵦ H).cost (x ⊗ᵈ ⊤) ≤ (len (x ⊗ᵈ (⊤ : H.DCut)) * F : ℝ) := by
  obtain ⟨hg,hf⟩ := AC.Bundle.cost_le_coe.mp hx
  refine AC.Bundle.cost_le_coe.mpr ⟨hg.tens H.dgood_top, ?_⟩
  rw [W.fee_tens H hg H.dgood_top, H.fee_top, hH.1, DCut.len_tens, zero_mul, mul_zero, add_zero, mul_right_comm (len x)]
  exact mul_le_mul_of_nonneg_right hf (len_nonneg _)

private def cyl {ι : Type} [Fintype ι] (G : Blocks W.DCut ι) (H : T.Bundle) :
    Blocks (W ⊗ᵦ H).DCut ι where
  block i := G.block i ⊗ᵈ ⊤
  cover := by rw [← DCut.iSup_tens, G.cover, DCut.top_tens_top]
  mass := by
    refine (Finset.sum_congr rfl (fun i _ => DCut.len_tens (G.block i) ⊤)).trans ?_
    rw [← Finset.sum_mul, G.mass, DCut.len_top, DCut.total_dcut, DCut.total_dcut]
    exact (W.rank_tens H).symm

private abbrev PrefixIdx (B : Box) := {b : Iic B // b.val.band = B.band}

private def source {C : Stage} [C.Full] [C.Tensor] {w h : C.Obj}
    (B : Box) (l : ℝ) (age : Box → w.DCut) (z : ℝ → h.DCut) (t : ℝ) :
    (w ⊗ₒ h).DCut :=
  ⨆ b : Iic B, age b ⊗ᵈ z (t - l * b.val.h)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {B : Box} {a c : ι → ℝ} {K l X : ℝ}
  {R : Box → (ι → ℝ) → (ι → Dyad) → V.DCut}
  {Z : (ι → Dyad) → ℝ → H.DCut}
  {A : ℝ → (V ⊗ᵦ H).DCut}

section
variable (s : Supply B a c K V R)
  (h : Fits B a c l X R Z A)
include h

private lemma budget {M t : ℝ} (hl : 0 ≤ l) (hM : 0 ≤ M)
    (hz : ∀ v ≤ X, H.cost (Z 0 v) ≤ (H.rank * M : ℝ))
    (ht : t ≤ X) :
    (s.W ⊗ᵦ H).cost (source B l s.age (Z 0) t)
      ≤ ((s.W ⊗ᵦ H).rank * (ageFee B K + M) : ℝ) := by
  have eq : source B l s.age (Z 0) t = ⨆ b : PrefixIdx B,
      s.age b.val ⊗ᵈ Z 0 (t - l * b.val.val.h) := by
    unfold source
    refine le_antisymm (iSup_le ?_) (iSup_le fun b => le_iSup_of_le b.val le_rfl)
    rintro ⟨b, hb : b ≤ B⟩
    let d : PrefixIdx B := ⟨⟨{b with band := B.band}, le_rfl, hb.2⟩, rfl⟩
    exact le_iSup_of_le d (DCut.tens_mono
      (s.mono hb d.val.prop ⟨hb.1, le_rfl⟩) le_rfl)
  rw [eq]
  refine AC.Bundle.cost_braid ?_ ?_ (ageFee_nn B s.nonneg) hM
    (fun b => s.cost b.val.prop b.prop)
    (fun b => hz _ ((sub_le_self _ (mul_nonneg hl b.val.val.pos.le)).trans ht))
  · intro b d
    have e := b.prop.trans d.prop.symm
    exact (le_total b.val.val.h d.val.val.h).imp
      (fun le => s.mono b.val.prop d.val.prop ⟨e.le, le⟩)
      (fun le => s.mono d.val.prop b.val.prop ⟨e.ge, le⟩)
  · exact fun _ _ => (le_total ..).imp (fun h' => h.zmono h') (fun h' => h.zmono h')

private lemma grid_match (hH : H.Neutral) (hshift : Shift H Z)
    {k : ℕ} {δ P : ℝ}
    (hg : Grid B a c (fun i => s.a' i / 4^k) k δ)
    (hle : (s.W ⊗ᵦ H).rank * B.gridBudget K s.a' k ≤ P) :
    Transfer.Match (B := s.W ⊗ᵦ H) (D := V ⊗ᵦ H)
      (source B l s.age (Z 0)) A X δ P := by
  obtain ⟨G, hG, hsplit, hd⟩ := s.grids k hg.k_pos
  let G' := cyl G H
  have hG' (g) : (s.W ⊗ᵦ H).DGood (G'.block g) ∧
      (s.W ⊗ᵦ H).fee (G'.block g) ≤ len (G'.block g) * B.gridBudget K s.a' k :=
    AC.Bundle.cost_le_coe.mp (cost_cylinder hH (hG g))
  choose f hf using hshift
  refine ⟨_, inferInstance, G', fun g => s.short ⊗ₕᵦ f (fun i => g i),
    fun g => (hG' g).1, ?_, ?_⟩
  · refine (Finset.sum_le_sum (fun g _ => (hG' g).2)).trans ?_
    rw [← Finset.sum_mul, G'.mass, DCut.total_dcut]
    exact hle
  intro t ht
  refine ⟨fun g => ⨆ b : Iic B, (G.block g ⊓ s.age b) ⊗ᵈ Z 0 (t - l * b.val.h),
    fun g => iSup_le fun _ => DCut.tens_mono inf_le_left le_top, ?_, ?_⟩
  · rw [iSup_comm, source]
    refine iSup_congr fun b => ?_
    rw [← DCut.iSup_tens]
    exact congrArg (fun x => x ⊗ᵈ _) (hsplit b)
  · refine Set.mem_of_eq_of_mem ?_ (h.sandwich hg t ht)
    unfold patch
    refine iSup_congr fun g => ?_
    rw [Hom.dmap_iSup]
    exact iSup_congr fun b => by
      rw [AC.Bundle.Hom.tens_fiber, Hom.dmap_tens, hd g b b.prop, hf]

end

public theorem connect [Nonempty ι] [T.Conv] (E : Geo)
    {F D : ℝ} (h : Fits B a c l X R Z A)
    (s : Supply B a c K V R)
    (hr : Regime B a c D) (hl : 0 ≤ l)
    (hH : H.Neutral) (hshift : Shift H Z)
    (hF : 0 ≤ F)
    (hz : ∀ v ∈ Ioc 0 X, H.cost (Z 0 v) ≤
      (H.rank * ((1 + max (AG.jetCost E) 0)*F) : ℝ)) :
    MeanBound (V ⊗ᵦ H) A X D (meanMul E K) (coneFee B a c D F) := by
  let M := (1 + max (AG.jetCost E) 0)*F
  have hM : 0 ≤ M :=
    mul_nonneg (add_nonneg zero_le_one (le_max_right ..)) hF
  have hz' (v) (hv : v ≤ X) : H.cost (Z 0 v) ≤ (H.rank * M : ℝ) := by
    rcases le_or_gt v 0 with hlo|hlo
    · rw [h.zbot hlo, H.cost_bot]
      exact WithTop.coe_nonneg.mpr (mul_nonneg H.rank_nonneg hM)
    · exact hz v ⟨hlo,hv⟩
  have hsrc : Monotone (source B l s.age (Z 0)) :=
    fun _ _ le => iSup_mono fun _ =>
      DCut.tens_mono le_rfl (h.zmono (sub_le_sub_right le _))
  have hrank : (s.W ⊗ᵦ H).rank ≤ (V ⊗ᵦ H).rank * stretch B a c := by
    rw [s.W.rank_tens, V.rank_tens, mul_right_comm]
    exact mul_le_mul_of_nonneg_right s.rank H.rank_nonneg
  refine Transfer.mean hr.pos ?_ hsrc h.mono
    (s.slopes'.tens_zero hH.slopesGE).fee_nonneg
    (s.slopes.tens_zero hH.slopesGE).fee_nonneg
    (fun t => budget s h hl hM hz')
    (hr.auction_bound E s.nonneg hF (V ⊗ᵦ H).rank_nonneg hrank) ?_
  · exact mul_nonneg (s.W ⊗ᵦ H).rank_nonneg (mul_nonneg s.nonneg hr.slack_pos.le)
  intro n
  obtain ⟨k, hg, hle⟩ := hr.grid s.wide s.nonneg n
  refine grid_match s h hH hshift hg ?_
  rw [mul_left_comm (8 + (n : ℝ))]
  exact mul_le_mul_of_nonneg_left hle (s.W ⊗ᵦ H).rank_nonneg

end OAI.NumberTheory.BSD.C07.Mean

namespace OAI.NumberTheory.BSD.C07.Mean

/-! ## Untested horizontal cost bound -/

variable [Horiz.PktAPI]

private lemma cost_pkt {T : AC} [T.Tensor] (C : T.Coord ⊤) (E : Geo)
    {w : ℚ} (hw : 0 < w) (g : Dyad) (r : ℝ) :
    (Horiz.Z C w).cost (Horiz.pkt C E w g r) ≤
      ((Horiz.Z C w).rank * ((1 + max (AG.jetCost E) 0) * w) : ℝ) := by
  have hn := Horiz.jetCost_nn E
  have hg := Dyad.horiz_algebraic E g
  rw [Horiz.rank_Z C hw, max_eq_left hn]
  refine AC.Bundle.cost_le_coe.mpr ⟨Horiz.pkt_dgood C hw hg _, (Horiz.pkt_fee C hw hg r).trans ?_⟩
  have h0 := Rat.cast_nonneg (K := ℝ) |>.mpr hw.le
  have hr := le_max_right (min r (w : ℝ)) 0
  have hrw := max_le (min_le_right r (w : ℝ)) h0
  rw [Horiz.jetAllowance, Dyad.horiz_height, mul_zero, zero_add]
  exact mul_le_mul hrw
    (mul_le_mul (by cash only) (logBall_le hr hrw) (logBall_nonneg hr hrw) (by positivity))
    (mul_nonneg hn (logBall_nonneg hr hrw)) h0

variable [RFClosed] {S : ArithSys} {E : Geo} {κ η : Type} [Finite κ] [Finite η]
  {ι : Type} [Fintype ι]

public theorem cost_stair
    (T : Board S E κ η) (hc : ∀ i, 0 < T.c i) {j : ι → η}
    (hj : Function.Injective j) (tag g : ι → Dyad) (v : ℝ) :
    T.horiz.cost (stair T j tag g v) ≤
      (T.horiz.rank * ((1 + max (AG.jetCost E) 0) * ∑ i, (T.c (j i) : ℝ)) : ℝ) := by
  rw [Finset.mul_sum]
  refine AC.Bundle.cost_braid_cyl (fun i => Horiz.Z S.coord (T.c i)) hj
    (fun (s : StairIdx ι v) i => Horiz.pkt S.coord E (T.c (j i)) ((g + tag) i) (s.d i)) ?_ ?_ ?_ ?_
  · exact fun i => mul_nonneg (add_nonneg zero_le_one (le_max_right ..))
      (Rat.cast_nonneg.mpr (hc _).le)
  · intro s s' i
    have hm := Horiz.pkt_mono S.coord (hc (j i)) (Dyad.horiz_algebraic E ((g + tag) i))
    exact (le_total (s.d i) (s'.d i)).imp (fun le => hm le) (fun le => hm le)
  · exact fun s i => cost_pkt S.coord E (hc _) ((g + tag) i) (s.d i)
  · exact fun i _ => by rw [(Horiz.neutral_Z ..).1, zero_mul]

end OAI.NumberTheory.BSD.C07.Mean
