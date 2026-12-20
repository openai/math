module

public import OAI.NumberTheory.BSD.C07.Horiz.Point.Regular
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PanelSpec
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
import OAI.NumberTheory.BSD.C04.Packet.Point
import OAI.NumberTheory.BSD.C14.Tape.DMap
import OAI.NumberTheory.BSD.Central.Point.RegularOps
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Unary packet theory

We read the ordinary dyadic packets at a Point. They move along
unary wall shorteners by exact formulas: depth decremented at the
shortened site, unchanged at other sites.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.Horiz

variable (S : ArithSys) (E : Geo) (P : S.A.Point)

/-- Specialized unary packet. -/
def Zjet (a : ℚ) (g : Dyad) (r : ℝ) :=
  P.dspec _ (pkt S.coord E a g r)

/-- Shortener at a Point. -/
def Zsh (z : Axis) (a b : ℚ) (g : Dyad) :=
  P.rhom _ _ (Zshorten S.coord E z a b g)

section Jet
variable [PktAPI]

theorem Zjet_vol (a : ℚ) : (P.obj (Z S.coord a)).vol = max (a : ℝ) 0 :=
  (P.vol_obj _).trans (unarySpace_rank _ _)

theorem Zjet_subsingleton {a : ℚ} (ha : a ≤ 0) :
    Subsingleton (P.obj (Z S.coord a)).DCut :=
  subsingleton_of_bot_eq_top (eq_of_len_eq bot_le (by
    rw [DCut.len_bot, DCut.len_top, Zjet_vol, max_eq_right (by exact_mod_cast ha)]))

theorem len_Zjet (a : ℚ) (g : Dyad) (r : ℝ) :
    len (Zjet S E P a g r) = max (min r a) 0 := by
  rcases lt_or_ge 0 a with ha | ha
  · rw [Zjet, P.len_dspec, pkt_len _ ha (g.horiz_algebraic E)]
  · rw [(Zjet_subsingleton S P ha).allEq (Zjet S E P a g r) ⊥, DCut.len_bot,
      max_eq_right (min_le_of_right_le (Rat.cast_nonpos.mpr ha))]

theorem Zjet_mono (a : ℚ) (g : Dyad) : Monotone (Zjet S E P a g) := by
  rcases lt_or_ge 0 a with ha | ha
  · intro _ _ h
    exact P.spec_mono _ (pkt_mono S.coord ha (g.horiz_algebraic E) h)
  · exact fun _ _ _ => ((Zjet_subsingleton S P ha).allEq _ _).le

theorem Zjet_bot (a : ℚ) (g : Dyad) {r : ℝ} (hr : r ≤ 0) :
    Zjet S E P a g r = ⊥ :=
  (eq_of_len_eq bot_le (by
    rw [DCut.len_bot, len_Zjet, max_eq_right (min_le_of_left_le hr)])).symm

theorem Zjet_top (a : ℚ) (g : Dyad) {r : ℝ} (hr : (a : ℝ) ≤ r) :
    Zjet S E P a g r = ⊤ :=
  eq_of_len_eq le_top (by rw [DCut.len_top, Zjet_vol, len_Zjet, min_eq_right hr])

theorem continuous_Zjet (a : ℚ) (g : Dyad) : Continuous (Zjet S E P a g) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul ?_
  simp only [NNReal.coe_one, one_mul]
  intro x y
  wlog h : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x]
    exact this y x (le_of_not_ge h)
  rw [dist_eq_d1, d1_of_le (Zjet_mono S E P a g h), len_Zjet, len_Zjet,
    dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
  cash only [h]

theorem len_sup_Zjet [PktPanelAPI]
    (hp : P.Good (fun p : goodPrimes E => S.place p))
    (a : ℚ) {g g' : Dyad} (hne : g ≠ g') (r s : ℝ) :
    len (Zjet S E P a g r ⊔ Zjet S E P a g' s) =
      min (max (a : ℝ) 0) (max r 0 + max s 0) := by
  rcases le_or_gt a 0 with ha | ha
  · rw [(Zjet_subsingleton S P ha).allEq (_ ⊔ _) ⊥, DCut.len_bot,
      max_eq_right (Rat.cast_nonpos.mpr ha), min_eq_left (by positivity)]
  classical
  have : Fact (goodPrimes E ∈ Filter.cofinite) := ⟨goodPrimes_cofinite E⟩
  have h := ((pkt_localPanel S E (pr := goodPrimes E) le_rfl ha).point hp).law
    {g,g'} (fun x => if x = g then r else s)
  have har : (0 : ℝ) < a := Rat.cast_pos.mpr ha
  rw [DCut.len_top, Zjet_vol, max_eq_left har.le] at h
  simp [hne, hne.symm] at h
  unfold Zjet
  rw [h, mul_min_of_nonneg _ _ har.le, mul_one, mul_div_cancel₀ _ har.ne',
    max_eq_left har.le]

end Jet

section
variable [UnaryAPI] [TorsAPI] {z : Axis} (hz : z.div = true)
    (hp : P.Good (fun p : goodPrimes (z.color.geo E) => S.place p))
    {a b c : ℚ}
include hz hp

theorem sync_Zsh (h : a ≤ b) (g : Dyad) :
    P.Sync _ _ (Zshorten S.coord E z a b g) (Zsh S E P z a b g) :=
  (regular_Zshorten S E P hz hp h g).sync

section
variable [ZshortAPI]

theorem Zsh_injective (h : a ≤ b) (g : Dyad) :
    Function.Injective (Zsh S E P z a b g) :=
  P_Zshorten_injective S E P hz hp h g

theorem dker_Zsh (h : a ≤ b) (g : Dyad) :
    (Zsh S E P z a b g).dker = Zjet S (z.color.geo E) P b g ((b:ℝ) - a) :=
  P_dker_Zshorten S E P hz hp h g

theorem dker_Zsh' (h : a ≤ b) (g : Dyad) {r : ℚ} (hr : b - a = r) :
    (Zsh S E P z a b g).dker = Zjet S (z.color.geo E) P b g r := by
  rw [dker_Zsh S E P hz hp h, ← hr, Rat.cast_sub]

end

variable [PlainAPI] [OKAPI]

theorem Zsh_comp (h : a ≤ b) (h' : b ≤ c) (g : Dyad) :
    Zsh S E P z b c g ∘ₒ Zsh S E P z a b g = Zsh S E P z a c g := by
  rw [← ((sync_Zsh S E P hz hp h' g).comp (sync_Zsh S E P hz hp h g)).rhom_eq,
    Zshorten_comp _ E hz h h']
  rfl

theorem Zsh_op {r : ℚ} (hr : 0 ≤ r) {s}
    (hs : s ∈ marks E ((b - a) • z.sq)) (g : Dyad) :
    P.map (Zop S.coord E z a b s) ∘ₒ Zsh S E P z (a-r) a g =
      Zsh S E P z (b-r) b g ∘ₒ P.map (Zop S.coord E z (a-r) (b-r) s) := by
  rw [← ((P.sync_map _).comp (sync_Zsh S E P hz hp (sub_le_self a hr) g)).rhom_eq,
    ← ((sync_Zsh S E P hz hp (sub_le_self b hr) g).comp (P.sync_map _)).rhom_eq,
    Zop_Zshorten _ hz (sub_le_self a hr)
      (show b-a = (b-r)-(a-r) by simp) (by simpa using hs)]

theorem Zsh_shift (h : a ≤ b) {r : ℚ} (hr : 0 ≤ r) (g g' : Dyad) :
    Zsh S E P z a b g ∘ₒ Zsh S E P z (a-r) a g' =
      Zsh S E P z (b-r) b g' ∘ₒ Zsh S E P z (a-r) (b-r) g := by
  have sync {u v} := @sync_Zsh S E P _ _ z hz hp u v
  have h' : a-r ≤ b-r := by gcongr
  rw [← ((sync h _).comp (sync (sub_le_self a hr) _)).rhom_eq,
    ← ((sync (sub_le_self b hr) _).comp (sync h' _)).rhom_eq,
    Zshorten_sq _ E hz (sub_le_self a hr) (by simp) h']

variable [ZshortAPI] [PktAPI]

theorem Zsh_dmap (h : a ≤ b) (g : Dyad) (r : ℝ) :
    (Zsh S E P z a b g).dmap (Zjet S (z.color.geo E) P b g r) =
      Zjet S (z.color.geo E) P a g (r - ((b:ℝ) - a)) := by
  have cont u := continuous_Zjet S (z.color.geo E) P u g
  induction r using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
  | hp =>
    exact isClosed_eq ((Hom.continuous_dmap _).comp (cont b))
      ((cont a).comp (continuous_id.sub continuous_const))
  | ih r =>
    rcases le_or_gt r (b-a) with hr | hr
    · have hrr : (r : ℝ) ≤ (b : ℝ) - a := by exact_mod_cast hr
      rw [Zjet_bot _ _ _ a g (sub_nonpos.mpr hrr), Hom.dmap_eq_bot, dker_Zsh S E P hz hp h]
      exact Zjet_mono _ _ _ _ _ hrr
    · have h' : b - r ≤ a := by linarith
      rw [← dker_Zsh' S E P hz hp (h'.trans h) g (sub_sub_cancel ..),
        ← Zsh_comp S E P hz hp h' h, Hom.comp_dker, Hom.dmap_dcomap_of_surjective,
        dker_Zsh S E P hz hp h', Rat.cast_sub]
      · congr 1
        abel
      · exact Hom.surjective_dapply.mpr (Zsh_injective S E P hz hp h g)

theorem Zsh_dmap_ne [PktPanelAPI] (h : a ≤ b) {g g' : Dyad} (hne : g ≠ g') (r : ℝ) :
    (Zsh S E P z a b g).dmap (Zjet S (z.color.geo E) P b g' r) =
      Zjet S (z.color.geo E) P a g' r := by
  apply eq_of_len_eq
  · induction r using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
    | hp =>
      exact isClosed_le ((Hom.continuous_dmap _).comp (continuous_Zjet ..))
        (continuous_Zjet ..)
    | ih r =>
      rcases le_or_gt r 0 with hr | hr
      · rw [Zjet_bot _ _ _ b g' (Rat.cast_nonpos.mpr hr), Hom.dmap_bot]
        exact bot_le
      rw [← dker_Zsh' S E P hz hp (sub_le_self a hr.le) g' (sub_sub_cancel ..),
        Hom.dmap_le_iff_le_dcomap, ← Hom.comp_dker, Zsh_shift S E P hz hp h hr.le,
        ← dker_Zsh' S E P hz hp (sub_le_self b hr.le) g' (sub_sub_cancel ..),
        Hom.comp_dker]
      exact Hom.dker_le_dcomap ..
  · rw [Hom.len_dmap, dker_Zsh S E P hz hp h, gap_eq]
    have v := len_val (Zjet S (z.color.geo E) P b g' r)
      (Zjet S (z.color.geo E) P b g ((b : ℝ) - a))
    rw [len_sup_Zjet S _ P hp _ hne.symm, len_Zjet, len_Zjet] at v
    rw [len_Zjet, len_Zjet]
    cash only [v, Rat.cast_le (K := ℝ) |>.mpr h]

end

theorem unaryShortening
    [UnaryAPI] [PlainAPI] [OKAPI] [TorsAPI] [ZshortAPI] [PktAPI] [PktPanelAPI] :
    UnaryShortening where
  exists_arrow S E P hp a b h g := by
    let z : Axis := ⟨.E, true, 0⟩
    have hz : z.div = true := rfl
    exact ⟨Zsh S E P z a b g, P_Zshorten_leftInverse S E P hz hp h g,
      dker_Zsh S E P hz hp h g, Zsh_dmap S E P hz hp h g,
      fun _ hne => Zsh_dmap_ne S E P hz hp h hne.symm⟩

end OAI.NumberTheory.BSD.Horiz
