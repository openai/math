module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Costs
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Step
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowAPI
public import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Sliver
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Flotilla
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height

/-!
# A single tariff for unary stages
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First OAI.NumberTheory.HeckeWeil.AR C04.FA Tape Set Filter Topology
open scoped ENNReal

namespace Bargain

variable {E : Curve} {k : ℕ} {C D a w : ℝ} {c : C04.FA.Color E k}

def vlabel (c : C04.FA.Color E k) (P : Label E k) : Label E k :=
  ⟨E.gal (NF.liftGal c)⁻¹ P, E.gal_rational_normal _ P.2⟩

def tag (c : C04.FA.Color E k) (P : grid E k) :=
  vlabel c ⟨P, E.grid_le_packetField k P.2⟩

lemma height_vlabel (P : Label E k) : E.height (vlabel c P) = E.height P :=
  E.height_gal _ _

lemma height_tag (P : grid E k) : E.height (tag c P) = 0 :=
  (height_vlabel _).trans (E.height_tors (E.grid_le_tors (by positivity) P.2))

lemma tag_injective : Function.Injective (tag c) :=
  fun _ _ h => Subtype.ext ((E.gal _).injective (congrArg Subtype.val h))

def menu (E : Curve) (C D : ℝ) : Tariff E where
  C := D
  cap k B a P _ w := B.mass * (boxRate D k B w + B.avgNu * Jet.rate E a P a)
  Unary k B a P d β w :=
    ∀ c (G : Stage C D a (c : C04.FA.Color E k) w) (t : Tariff E), t.C = D →
      0 < B.h → P ∈ fieldLabels E k → 0 < d → d < a → 0 < β →
      (roof B β d).mass ≤ w →
      UnaryCharge t G.arena a k B P
        ((root G.p G.X).bareC k c B)
        ((shoot G.p G.X G.i).coneC k c P β (roof B β d))
  Grid k B a β w :=
    ∀ c (G : Stage C D a (c : C04.FA.Color E k) w) (t : Tariff E), t.C = D →
      0 < k → 0 < B.h → 0 < β → (roof B β (pitch k a)).mass ≤ w →
      GridCharge t G.arena a k B
        ((root G.p G.X).bareC k c B)
        (fun P => (shoot G.p G.X G.i).coneC k c P β (roof B β (pitch k a)))


namespace Stage

variable (G : Stage C D a c w) {B : Box}

lemma root_run (hw : B.mass ≤ w) :
    (root G.p G.X).bareC k c B = G.run (bare B) := by
  apply G.X.cone.congr
  filter_upwards [G.base] with n ⟨_,_⟩
  exact (G.cut_bare n hw).symm

lemma rank (x) : G.arena.r x = len x := sub_eq_self.mpr len_bot

lemma cost (M) : (G.arena.cost (G.run M)).toReal = G.amt w M :=
  congrArg ENNReal.toReal (G.cost_run M)

lemma atMost [JetRowThm] (M) {u} (hw : M.B.mass ≤ w) (h : G.amt w M ≤ u) :
    G.arena.AtMost (G.run M) u :=
  ⟨(G.cost_run M).trans_ne (G.bill_finite _ hw hw), (G.cost M).le.trans h⟩

lemma shoot_run [GeometryAPI] (hw : B.mass ≤ w) (P : Label E k) {β : ℝ} (hb : 0 < β) :
    (shoot G.p G.X G.i).coneC k c P β B = G.run (tent B (vlabel c P) β) := by
  apply G.X.cone.congr
  filter_upwards [G.base] with n ⟨_,h⟩
  refine (h.page.geo.level_congr w B (Pi.single G.i β)
    (Q := fun _ _ => vlabel c P) ?_ B.h).trans ?_
  · intro g hg i hi
    simp only [horiz_colorsOver (single_mem_rational P.2 G.i) hg, Pi.single_apply]
    rw [Pi.single_apply] at hi
    split
    · rfl
    · rename_i hne; exact (hi (ite_eq_right hne)).elim

  unfold Page.level cut Motif.cut
  apply h.page.geo.event_eq_ae hw _ (named h.sub _) (lower_levelTest (by simpa using hb.le) _)
  · intro x y hy hx
    exact le_trans (add_le_add hy.1 (mul_le_mul_of_nonneg_left (hy.2 G.i) hb.le)) hx
  · filter_upwards [ae_affine_ne B.h (G.p n).span (c := 1) (b := Pi.single G.i β)
      (Or.inl one_ne_zero) B.h] with z hz
    simp [Pi.single_apply] at hz
    rw [mem_levelTest_single, lt_iff_le_and_ne, and_iff_left hz]
    rfl

lemma box_cap [JetRowThm] (hw : B.mass ≤ w) :
    let x := (root G.p G.X).bareC k c B
    G.arena.AtMost x (G.arena.r x * boxRate D k B w) := by
  rw [G.root_run hw]
  dsimp only
  rw [G.rank]
  exact G.atMost _ hw (G.bare_bound B hw)


lemma cone_cap [GeometryAPI] [JetRowThm] (hw : B.mass ≤ w) (P : Label E k)
    {β} (hb : 0 < β) :
    G.arena.AtMost ((shoot G.p G.X G.i).coneC k c P β B)
      (G.ρ * (menu E C D).cap k B a P β w) := by
  rw [G.shoot_run hw P hb]
  let M := tent B (vlabel c P) β
  apply G.atMost M hw
  calc
    _ ≤ len (G.run M) * std D a B (vlabel c P) w := G.std_bound M hw hw
    _ ≤ (G.ρ * B.mass) * std D a B (vlabel c P) w :=
      mul_le_mul_of_nonneg_right ((G.len_cap M hw).trans
        (mul_le_mul_of_nonneg_right G.scale_le B.mass_nonneg))
        (std_nonneg G.ceil G.pos.le _ _ (B.mass_nonneg.trans hw))
    _ = _ := by
      simp only [mul_assoc, menu, std, Jet.rate, height_vlabel]

end Stage

lemma dyad_rate (ha : 0 < a) (hk : 0 < k) :
    jetErr a (pitch k a) ≤ 3 * k * pitch k a := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  rw [jetErr, show a / pitch k a = (2^k)^2 by unfold pitch; field_simp,
    Real.log_pow, Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [mul_comm _ (pitch k a)]
  apply mul_le_mul_of_nonneg_left _ (pitch_pos k ha).le
  push_cast; nlinarith


variable [GeometryAPI] [JetRowThm] [RowSplitThm] [Curve.PacketFields] [Koszul]

lemma menu_unary (B : Box) (P : E.Point KB) (d : ℝ) :
    ∀ᶠ β in atTop, ∀ᶠ w in atTop, (menu E C D).Unary k B a P d β w := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hb
  simp only [menu, eventually_all (ι := C04.FA.Color E k)]
  intro c
  by_cases h : 0 < B.h ∧ P ∈ fieldLabels E k ∧ 0 < d ∧ d < a
  swap
  · exact .of_forall fun _ _ _ _ b p d' d'' => (h ⟨b,p,d',d''⟩).elim
  obtain ⟨bt,hP,hd,hda⟩ := h
  let R : Rig a := ⟨B,d,β,bt,hd,hda,hb⟩
  let P' : Label E k := ⟨P,hP⟩
  filter_upwards [Stage.unary (C := C) (D := D) (c := c) R (vlabel c P')] with
    w hw G t hD _ _ _ _ _ hw'
  rw [G.root_run (R.narrow hw'), G.shoot_run hw' P' hb]
  unfold UnaryCharge
  rw [G.rank, inf_comm, G.run_piece R _ hw', hD, ← height_vlabel P' (c := c)]
  exact hw G


variable [AngleAPI.{1,0}]

lemma menu_grid (ceil : Ceiling E C D) (k : ℕ) (B : Box) (a : ℝ) :
    ∀ᶠ β in atTop, ∀ᶠ w in atTop, (menu E C D).Grid k B a β w := by
  simp only [menu, eventually_all (ι := C04.FA.Color E k)]
  intro c
  by_cases h : 0 < k ∧ 0 < B.h ∧ 0 < a
  swap
  · exact .of_forall fun _ => .of_forall fun _ G _ _ k' b => (h ⟨k',b,G.pos⟩).elim
  obtain ⟨hk,hb,ha⟩ := h
  let d := pitch k a
  let s := E.jetC * jetErr a d
  have hd : 0 < d := pitch_pos k ha
  have hda : d < a := pitch_lt hk ha
  have card : Fintype.card (grid E k) * d = a := by
    rw [E.card_grid]
    push_cast
    unfold d pitch
    field_simp
  have hs : 0 ≤ s :=
    mul_nonneg E.jetC_nonneg (jetErr_nonneg hd.le hda.le)
  have hr (P) : Jet.rate E a (tag c P) d ≤ s := by
    rw [Jet.rate, height_tag, mul_zero, zero_add]
  have hm : B.avgNu * s < margin D k B a := by
    apply mul_lt_mul_of_pos_left _ B.avgNu_pos
    calc
      _ ≤ E.jetC * (3 * k * d) :=
        mul_le_mul_of_nonneg_left (dyad_rate ha hk) E.jetC_nonneg
      _ = (3 * E.jetC) * k * d := by ring
      _ < _ := by
        change _ < D * k * d
        gcongr
        exact (lt_add_of_pos_right _ one_pos).trans_le ceil.jet

  let z := ∑ P, std D a B (tag c P) B.mass
  have hlim : Tendsto (fun β : ℝ => B.h / β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have lim1 := hlim.const_add d
  have lim2 := ((hlim.div_const a).mul_const z).const_add (B.avgNu * s)
  rw [add_zero] at lim1
  rw [zero_div, zero_mul, add_zero] at lim2
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    lim1.eventually (ge_mem_nhds hda), lim2.eventually (gt_mem_nhds hm)] with β hβ h1 h2
  let R : Rig a := ⟨B,d,β,hb,hd,hda,hβ⟩
  filter_upwards [Stage.invoice (C := C) (D := D) (c := c)
    R (tag c) card h1 hs hr h2] with w hw G t hD _ _ _ hw'
  have he (P : grid E k) :
      (shoot G.p G.X G.i).coneC k c P β (roof B β (pitch k a)) = G.run (R.sail (tag c P)) :=
    G.shoot_run hw' ⟨P,E.grid_le_packetField k P.2⟩ hβ
  obtain ⟨hc,hi⟩ := G.flotilla R hw' (tag c) tag_injective card
  rw [G.root_run (R.narrow hw'), funext he]
  refine ⟨hc,hi,?_⟩
  rw [hD, G.cost]
  have meet (Q) : G.run (bare R.B) ⊓ G.run (R.sail Q) = G.run (R.piece Q) :=
    (inf_comm ..).trans (G.run_piece R Q hw')
  simp only [G.rank, meet]
  exact hw G

lemma covers (ceil : Ceiling E C D) : Covers C (menu E C D) where
  valid := ⟨ceil.pos.le, fun _ _ _ _ _ => menu_unary .., menu_grid ceil⟩
  costs := by
    intro Ω U T w ι fin dec p X i ρ a h
    let g (k : ℕ) (c : C04.FA.Color E k) : Stage C D a c w :=
      { Ω := Ω, U := U, T := T, ι := ι, p := p, i := i, ρ := ρ, setup := h, X := X, ceil := ceil }
    constructor
    · intro k c _ hb
      exact (g k c).box_cap hb
    · intro k c _ P _ hb hp hβ
      exact (g k c).cone_cap hb ⟨P,hp⟩ hβ
    · intro k c _ _ _ _ hb hp hd hd' hβ hw h
      exact h c (g k c) _ rfl hb hp hd hd' hβ hw
    · intro k c _ _ hk hb hβ hw h
      exact h c (g k c) _ rfl hk hb hβ hw

end Bargain

public theorem costsAPI [GeometryAPI] [JetRowThm] [RowSplitThm] [Curve.PacketFields]
    [Koszul] [AngleAPI.{1,0}] [OAI.NumberTheory.RankCircuits.PlaceAPI] : CostsAPI where
  tariff E {C} _ := by
    obtain ⟨D,h⟩ := exists_ceiling E C
    exact ⟨_, Bargain.covers h⟩

end OAI.NumberTheory.BSD.RADCOM.Jet
