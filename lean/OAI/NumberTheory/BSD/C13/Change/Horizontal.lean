module

public import OAI.NumberTheory.BSD.C13.Change.Mirrors
public import OAI.NumberTheory.BSD.C13.Change.Side
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.C04.Packet.TensorSpec
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.Lex.Length
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PanelSpec
public import OAI.NumberTheory.BSD.C07.Horiz.Translation
public import OAI.NumberTheory.BSD.C07.Horiz.Wall
public import OAI.NumberTheory.BSD.C13.Change.Motion
import OAI.NumberTheory.BSD.C15.Mixed.Attachments
import OAI.NumberTheory.BSD.C15.Mixed.Weight
import OAI.NumberTheory.BSD.C15.Mixed.ManyPacket
import OAI.NumberTheory.BSD.C07.Horiz.WallAPI
import OAI.NumberTheory.BSD.C07.Horiz.ValidAPI
import OAI.NumberTheory.BSD.C07.Horiz.Packets.Many
import OAI.NumberTheory.BSD.C04.Packet.Point
import OAI.NumberTheory.BSD.C13.Change.Rule
import OAI.NumberTheory.BSD.C14.Dual.Cylinder
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.C03.Coord.Twist
import OAI.NumberTheory.BSD.C14.Dual.Sat

noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C13
open C07

/-! ## Matching raw packets -/

section
variable {L M ι G : Type*} [RankLat L] [RankLat M]

theorem Paneled.transfer {c : ℝ} {p : ι → G → ℝ → L} {q : ι → G → ℝ → M}
    (hp : Paneled c p) (R : RankRel L M) (h : ∀ i g r, R (p i g r) (q i g r)) :
    Paneled c q :=
  ⟨fun i => R.panel (hp.panel i) (q i) (h i), fun _ => rfl, fun _ => rfl,
    fun i j ne => R.comm rfl (h i) (h j) (hp.comm ne)⟩

end

variable {S : ArithSys} {E : Geo} {ι : Type} [Fintype ι]
    {c : ℚ} {T : S.A.Bundle} {p : ι → Dyad → ℝ → T.DCut}

theorem MatchesRaw.panels [Horiz.PktPanelAPI] [LocalPanel.TensorAPI]
    (h : MatchesRaw S E c T p) (hc : 0 < c) (P : S.A.Point)
    (hP : P.Good (S.goodEnv E).place) :
    Paneled c (fun i g r => P.dspec T (p i g r)) := by
  obtain ⟨e, he⟩ := h
  have hr : Paneled c (fun (i : ι) (g : Dyad) r =>
      P.dspec (horizObj S.coord (fun _ => c)) (horizPkt S.coord E (fun _ => c) i g r)) := by
    have a := horizPkt_localPanel S E (c := fun _ : ι => c) (Set.Subset.refl _)
    refine ⟨fun i => (a i hc).point hP, fun _ => rfl, fun _ => rfl, fun i j ne => ?_⟩
    exact ((a i hc).point_spread hP).comm ((a j hc).point_spread hP)
      (horizPkt_comm S E (Set.Subset.refl _) hc hc ne)
  exact hr.transfer (e.rel P) fun i g r => e.spec (he i g r) P

theorem MatchesRaw.stat [Horiz.Translation]
    (h : MatchesRaw S E c T p) {τ : Type} (σ : ι → Dyad) (tag : τ → ι → Dyad)
    (K : S.A.Bundle) (k : τ → K.DCut) (v : ℝ) :
    len (statistic p (fun j => σ + tag j) k v) =
    len (statistic
      (fun i (g : Dyad) => horizPkt S.coord E (fun _ => c) i g)
      tag k v) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨b, hb⟩ := horizPkt_shift S.coord E (fun _ => c) σ
  refine (Echo.stat (K := K) e he _ k v).trans (iso_stat b.fiber.symm ?_ k v)
  intro j i r
  rw [b.fiber.symm.dcomap_eq, b.fiber.symm_symm, Pi.add_apply, add_comm]
  exact hb ..

theorem MatchesRaw.of_zero
    {K : S.A.Bundle} (hK : K.rank = 1)
    (b : T ≅ᵦ horizObj S.coord (fun _ : ι => c) ⊗ᵦ K)
    (hb : ∀ i (g : Dyad) r, b.fiber.hom.dmap (horizPkt S.coord E
      (fun _ => c) i g r ⊗ᵈ ⊤) = p i g r) :
    MatchesRaw S E c T p := by
  refine ⟨(Echo.cyl _ K hK).trans (.ofIso b.symm), fun i g r =>
    ⟨_, Trail.cyl_gen hK _, Trail.ofIso_gen b.symm ?_⟩⟩
  rw [b.symm.fiber.dcomap_eq, b.symm_fiber, b.fiber.symm_symm]
  exact hb i g r

theorem MatchesRaw.trans
    (h : MatchesRaw S E c T p) {U : S.A.Bundle} {q : ι → Dyad → ℝ → U.DCut}
    (e : Echo T U) (he : ∀ i g r, e.gen (p i g r) (q i g r)) :
    MatchesRaw S E c U q := by
  obtain ⟨e₀, he₀⟩ := h
  exact ⟨e₀.trans e, fun i g r => ⟨_, he₀ i g r, he i g r⟩⟩

theorem MatchesRaw.rank (h : MatchesRaw S E c T p) :
    T.rank = (horizObj S.coord (fun _ : ι => c)).rank := by
  obtain ⟨e, _⟩ := h
  simpa only [ShaFiniteness.Stage.Obj.DCut.len_top] using! e.len_eq e.gen.top

end OAI.NumberTheory.BSD.C13

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.BSD C07 C13 Mixed OrderDual

namespace OAI.NumberTheory.BSD.Mixed.Bank

variable {X : Case} {S : ArithSys} (F : Bank X S)
variable {d : ℕ} {s : Shape} {m : Width} {z : Fin d → Axis} {c : Fin d → ℚ}

section
variable [MulAPI] [Horiz.TorsAPI] [ShortAPI] [LexLength]

/-! ## Rationality -/

theorem rat_good (hs : s.Valid)
    {v} (hv : Horiz.WallRow s.z .E v) (g : Dyad) (k : ℚ) :
    (F.obj s).DGood (F.J s v g k) := by
  rw [F.J_rat hs hv]
  rcases lt_or_ge k 0 with hk | hk
  · rw [F.j_neg hk]; exact (F.obj s).dgood_bot
  rw [F.j_eq hk]
  have hi := F.short_integral (P := g)
    (.dec hs (hv.smul hs.unif_z.2 k)) hv hk
  exact (S.coord.good_tw ((k : ℝ) • Horiz.logSlack X.E) (F.obj s) _).mp hi.lift.dgood_dker

/-! ## Forward motion -/

variable [PureAPI] [Horiz.PlainAPI] [AG.EncodeAPI] [AG.stage.GradeAPI]
  [AG.stage.SetupAPI] [LexCogenAPI]

theorem wave_width [Motion] (L : Layout X d) {c : Fin d → ℚ}
    (hc : ∀ i, 0 < c i) (t : Fin d → ℚ) :
    ∃ e : Echo (F.obj (L.shape c 0)) (F.obj (L.shape c t)), ∀ i g r,
      e.gen (F.J (L.shape c 0) (L.z i).row g r) (F.J (L.shape c t) (L.z i).row g r) := by
  have m : (dance X.E L.hSplit S.A).Matches (L.hWidth c 0) (L.hWidth c t) := by
    rw [L.hWidth_zero_eq, L.hWidth_center]
    exact (Motion.ready X.E L.hSplit S.A).forward
      ((L.hPositive_iff c).mpr hc) (L.hShift_centers t)
  obtain ⟨f, hf⟩ := m
  have w : Weighed L.hSplit (F.moduleOn L.zScope L.muScope) (energy X) :=
    F.weighed L.hFrame
  refine ⟨PWave.echo (fun n => (f n).wave w.i), fun i g r => ?_⟩
  obtain ⟨p, hp⟩ := F.lex_J L.hFrame (.axis_uniform (L.z_mem i) L.z_uniform) g r
  change Follows _ (ofDual (F.J ⟨_, _, L.hWidth c 0⟩ (L.z i).row g r))
    (ofDual (F.J ⟨_, _, L.hWidth c t⟩ (L.z i).row g r))
  rw [← hp _ (L.hWidth_good ..), ← hp _ (L.hWidth_good ..)]
  exact hf w.i (x := p.eval) ⟨p, rfl⟩

end

/-! ## Diagonal identification -/

def unroll [PureAPI] [Horiz.DiagAPI] (h : s.Pure m 0) (hd : Horiz.Diag z s.z c m) :
    F.obj s ≅ᵦ horizObj S.coord c ⊗ᵦ (F.aux s.u).eval 0 :=
  (F.pureIso h).trans <|
    ((Horiz.diag S.coord X.E z s.z c m).toIso (Horiz.diag_bijective _ _ hd)).tens (.refl _)

open Filter Topology

theorem panel_left {L G : Type*} [RankLat L] (P : Panel L G) (g : G) (r : ℝ) :
    P.pkt g r = ⨆ k : ℚ, ⨆ (_ : (k : ℝ) < r), P.pkt g k := by
  symm
  apply eq_of_len (iSup₂_le fun _ hk => P.mono g hk.le)
  have c : Continuous (fun s => len (P.pkt g s)) := by
    simp_rw [P.len_pkt]
    exact continuous_const.mul (continuous_const.min
      ((continuous_id.max continuous_const).div_const _))
  apply le_of_tendsto ((c.tendsto r).mono_left (nhdsWithin_le_nhds (s := Set.Iio r)))
  refine eventually_nhdsWithin_of_forall fun s hs => len_mono ?_
  obtain ⟨k, h, h'⟩ := exists_rat_btwn (show s < r from hs)
  exact le_iSup₂_of_le k h' (P.mono g h.le)

variable [Horiz.PktPanelAPI] [LocalPanel.TensorAPI] [PureAPI] [Horiz.DiagAPI]
  [Horiz.PlainAPI] [MulAPI] [Horiz.UnaryAPI] [Horiz.ZshortAPI] [Horiz.OKAPI] [Horiz.TorsAPI]

theorem unroll_J (h : s.Pure m 0) (hd : Horiz.Diag z s.z c m)
    (hc : ∀ i, 0 < c i) (i : Fin d) (g : Dyad) (r : ℝ) :
    (F.unroll h hd).fiber.hom.dmap (horizPkt S.coord X.E c i g r ⊗ᵈ ⊤) =
      F.J s (z i).row g r := by
  let P := (horizPkt_localPanel S X.E (Set.Subset.refl _) i (c := c) (hc i)).panel
  change (F.unroll h hd).fiber.hom.dmap (P.pkt g r ⊗ᵈ ⊤) = _
  rw [panel_left P, F.J_def]
  simp_rw [DCut.iSup_tens, (F.unroll h hd).fiber.hom.dgc.l_iSup]
  refine iSup_congr fun k => iSup_congr fun _ => ?_
  rcases lt_or_ge k 0 with hk | hk
  · rw [P.pkt_of_nonpos _ (by exact_mod_cast hk.le), DCut.bot_tens, Hom.dmap_bot, F.j_neg hk]
  rw [unroll, AC.Bundle.Iso.trans_fiber, Iso.trans_hom, Hom.comp_dmap,
    AC.Bundle.Iso.tens_fiber, Iso.tens_hom, Iso.dmap_tens, AC.Bundle.Iso.refl_fiber, Iso.refl_hom,
    Hom.id_dmap]
  change (F.pureSplit s m 0).fiber.dmap
    ((Horiz.diag S.coord X.E z s.z c m).fiber.dmap
      (horizPkt S.coord (Color.E.geo X.E) c i g k) ⊗ᵈ ⊤) = _
  have e := Horiz.diag_wall S.coord X.E hd i g hk
  rw [h.unif_z.1 (hd.mem i)] at e
  rw [e]
  exact F.pureSplit_j h (.axis_uniform (hd.mem i) h.unif_z) g hk

theorem zero (L : Layout X d) {b : ℚ} (hc : 0 < b) :
    ∃ (K : S.A.Bundle)
      (e : F.turn L.dir L.slots 0 b ≅ᵦ horizObj S.coord (fun _ : Fin d => b) ⊗ᵦ K),
      K.Neutral ∧ K.rank = 1 ∧ ∀ i (g : Dyad) r,
        e.fiber.hom.dmap (horizPkt S.coord X.E (fun _ => b) i g r ⊗ᵈ ⊤) =
          F.tab L.dir L.slots 0 b i g r := by
  let c : Fin d → ℚ := fun _ => b
  refine ⟨_, F.unroll (L.shape_pure c) (L.diagonal c), ?_,
    F.aux_rank L.mu_uniform .zero, F.unroll_J (L.shape_pure c) (L.diagonal c) (fun _ => hc)⟩
  have h := F.aux_stable L.mu_uniform .zero
  rw [map_zero] at h
  exact h

variable [AG.EncodeAPI] [AG.stage.GradeAPI] [AG.stage.SetupAPI] [LexCogenAPI]
  [ShortAPI] [LexLength]

/-! ## Full side (with extra references) -/

section
variable [SplitAPI] [CenterLaw]

theorem sheet (L : Layout X d) : Nonempty (Sheet F L) := by
  have wall (i) : Horiz.WallRow L.zScope .E (L.z i).row :=
    .axis_uniform (L.z_mem i) L.z_uniform
  choose p hp using fun i g r => F.lex_J L.sideFrame (wall i) g r
  exact ⟨{
    pkt := p
    reads c := F.unroll (L.sideShape_pureW c) (L.diagonalW c)
    reads_hom _ := rfl
    raw c hc i g r :=
      (F.unroll_J (L.sideShape_pureW c) (L.diagonalW c) hc i g r).trans
        (hp i g r _ (L.side_width_good ..)).symm
    center t c _ := by
      have ec : L.extraShape.Center 1 0 0 := by
        refine ⟨L.extraShape_pure.toFrame, ?_, ?_, .zero, ?_⟩ <;> simp [Layout.extraShape]
      refine ⟨_, F.splitIso (L.sideShape_join (fun _ => c) t), F.neutral_center ec,
        (F.rank_center ec).trans ec.split.vol_one, fun i g r => ?_⟩
      exact (F.rect_J_left (L.sideShape_join (fun _ => c) t) (wall i) g r).trans
        (hp i g r _ (L.side_width_good ..)).symm
    rank c hc t := (F.rank_center (L.sideShape_center hc t)).trans (L.hVol_eq c)
    neutral c hc t := F.neutral_center (L.sideShape_center hc t)
  }⟩

public theorem sideProof : SideAPI where
  sheet F L := sheet F L

end

/-! ## Turns -/

variable [Motion]

theorem mirrors (L : Layout X d) (t : Fin d → ℚ) {b : ℚ} (hc : 0 < b) :
    MatchesRaw S X.E b (F.turn L.dir L.slots t b) (F.tab L.dir L.slots t b) := by
  obtain ⟨K, i, _, rk, hi⟩ := F.zero L hc
  obtain ⟨e, he⟩ := F.wave_width L (c := fun _ => b) (fun _ => hc) t
  exact (MatchesRaw.of_zero rk i hi).trans e he

public theorem mirrorsProof : Mirrors where
  raw F dir _ z t _ hc := F.mirrors ⟨dir, z⟩ t hc

variable [CenterLaw] [Horiz.Translation]

theorem tabLaw (L : Layout X d) (t : Fin d → ℚ) {b : ℚ} (hc : 0 < b) :
    TabLaw F L.dir L.slots t b := by
  have m := F.mirrors L t hc
  have cen := L.shape_center (c := fun _ => b) (fun _ => hc) t
  exact {
    rank := (F.rank_center cen).trans ((L.hVol_eq _).trans (by simp))
    rank_raw := m.rank
    neutral := F.neutral_center cen
    panels := m.panels hc
    dgood i g k := F.rat_good (L.shape_valid (fun _ => b) t)
      (.axis_uniform (L.z_mem i) L.z_uniform) g k
    stat := m.stat
    zero := F.zero L hc
  }

public theorem tabProof : TabAPI where
  run F dir _ z t _ hc := F.tabLaw ⟨dir, z⟩ t hc

end OAI.NumberTheory.BSD.Mixed.Bank
