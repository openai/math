module
public import OAI.NumberTheory.BSD.C13.Joint.Mount
public import OAI.NumberTheory.BSD.C13.Joint.Upgrade
public import OAI.NumberTheory.BSD.C13.Light.Criterion
public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.C04.RF.Closure
public import OAI.NumberTheory.BSD.C13.Joint.Spine
public import OAI.NumberTheory.BSD.C06.XP.BoxOK
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Core
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VerticalPacket
import OAI.NumberTheory.BSD.C06.Lex.WidthPush
import OAI.NumberTheory.BSD.C06.Lex.Scalars
import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.C06.XP.OneSlot
import OAI.NumberTheory.BSD.C06.LexCut.XP.Box
import OAI.NumberTheory.BSD.C04.RF.Price
import OAI.NumberTheory.BSD.C07.Profile.Law
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C13.Frame.Blocks

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C13.Joint
open C07 AG

variable [RFClosed] [BagAPI]
variable {X : Case} {S T : ArithSys} {G : PhaseGroup} {e : S.Ext T}
variable {R : Rot (S.goodEnv X.E) G} {R' : Rot (T.goodEnv X.E) G}
variable (v : VerticalExt X.E (lam X) R R' (e.plus.map X.E) T.k)
variable {d : ℕ} (D : Kit S X.E G (Fin d)) {K K' : ℝ} (h : D.Good K R)

variable (h' : (D.reborn h v.renew).Good K' R')

variable (B : Box) (w : ℝ)

-- Speed of Kalg instance search.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace Generic

open OrderDual Obj

section

variable {C D : Stage} [D.Tensor] [D.TensorFlat]

omit [RFClosed] [BagAPI] in
/-- Change of coordinates on cylinder cuts through a link
for the composite of push and tensoring on the right. -/
theorem cylinder {A B : C.Obj} {M N : D.Obj}
    (F : AddFun C D) [F.Exact] (Z : D.Obj)
    (l : (Z.tensRight.comp F).Link B N)
    (i : M ≅ₒ F.obj A ⊗ₒ Z)
    (e : A ≅ₒ B) {U : A.Cut} {V : B.Cut} {W : M.Cut}
    (hc : i.hom.map W = F.cut U ⊗ₛ ⊤)
    (hv : e.hom.comap V = U) :
    (l.iso.hom ∘ₒ (F.map e.hom ⊗ₕ Z.id) ∘ₒ i.hom).comap (l.cut V) = W := by
  let G := Z.tensRight.comp F
  change (l.iso.hom ∘ₒ G.map e.hom ∘ₒ i.hom).comap (l.iso.hom.map (G.cut V)) = W
  rw [Hom.comp_comap, Hom.comap_map_of_injective l.iso.injective, Hom.comp_comap,
    ← G.cut_comap, hv]
  dsimp only [G]
  rw [AddFun.comp_cut, tensRight_cut, ← hc, Hom.comap_map_of_injective i.injective]

end

variable (e) in
abbrev Y : LexMod (spineChart X d) T.A.G :=
  (Spine.modl D B w).gen.push e.F.G

variable [VerticalAPI]

omit [BagAPI] in
include h in
variable (e) in
theorem y_linear : (Y e D B w).IsLinear T.k.G.toScalars :=
  (Spine.linear D h B w).gen.push e.linear.G

variable {v D B w}
variable {F : LexMod (combChart X d) T.A.G}
variable (x : (Y e D B w).IsBox₂ v.J.gen F)
variable [stage.GradeAPI]

omit [BagAPI] in
include x h in
theorem acyclic [LexMod.XPStageAPI] [LexMod.XPAPI] :
    ∀ W ∈ grid X d, F.IsAcyclic W := by
  rintro W ⟨a,U,p⟩
  rw [p.eqn]
  exact x.isAcyclic (parts_v X d) ((Spine.good D h B w a).gen.push _)
    (v.exact_J.gen.good p.ok)

variable (e D B w) in
def mapKnot (a : Tooth X d) :
    (Y e D B w).eval a.wt ≅ₒ e.F.G.obj (Spine.slot D B w a).fiber :=
  e.F.G.mapIso (Spine.knot D h B w a).fiber

def split {a : Tooth X d} {U W} (p : Notch a U W) :
    F.eval W ≅ₒ (H v D h B w a).gen.eval U :=
  (x.splitTo (parts_v X d) a.wt U W a.valid p.ok p.eqn).trans
    ((mapKnot e D h B w a).tens (.refl _))

variable [EncodeAPI] [MarkAPI]

def rack : Rack F (fun a => (H v D h B w a).gen) where
  iso p := split h x p
  bar a b {s} _ := bar v D h B w a b s
  tooth {a U V _ _} p q {s} hs :=
    (Sq.mk (x.splitTo_naturality_right (parts_v X d)
      _ _ _ _ _ a.valid p.ok q.ok p.eqn q.eqn s hs)).vert
      ((Sq.hid (mapKnot e D h B w a).hom).tens (Sq.vid (v.J.gen.act U V s)))
  across {a b U _ _} p q {s} hs := by
    have hk : Sq (mapKnot e D h B w a).hom (mapKnot e D h B w b).hom
        ((Y e D B w).act _ _ s) (e.F.G.map (Spine.act D h B w a b s).fiber) :=
      (Sq.mk (congrArg AC.Bundle.Hom.fiber (Spine.knot_act D h B w a b s))).map e.F.G
    exact (Sq.mk (x.splitTo_naturality_left (parts_v X d)
      _ _ _ _ _ a.valid b.valid p.ok p.eqn q.eqn s hs)).vert
      (hk.tens (Sq.vid (v.J.gen.eval U).id))

def packet (i : Fin d) (g : Dyad) (t : ℝ) : F.Cut :=
  x.cyl ((D.act.packet B w (vView X d) i g t).push e.F.G)

theorem reads [LexCutXP] [LexMod.XPStageAPI] [VerticalPacketAPI]
    (a : Tooth X d) (i : Fin d) (g : Dyad) (t : ℝ) :
    ((pin v D h B w a).fiber.hom ∘ₒ ((rack h x).iso a.base).hom).dmap
        ((D.reborn h v.renew).pkt.Y a.degree B w (.axis i) g t) =
      toDual ((packet x i g t).eval (vWidth X a.val 0)) := by
  rw [pin_fiber]
  let Q := D.act.packet B w (vView X d) i g t
  have hv : (Spine.knot D h B w a).fiber.hom.comap
      (ofDual (D.pkt.Y a.degree B w (.axis i) g t)) = Q.eval a.wt :=
    congrArg ofDual ((h.act.packetLaw h.pkt.toBase (vView_valid X d) B w).reads i g t _ a.fit)
  exact congrArg toDual (cylinder e.F.G (v.J.gen.eval 0) (Spine.link D h v.renew B w a).fiber
    (x.splitTo (parts_v X d) a.wt 0 _ a.valid .zero a.base.eqn) (Spine.knot D h B w a).fiber
    (x.cyl_splitTo (parts_v X d) a.valid .zero a.base.eqn (Q.push e.F.G)) hv)

end Generic

open OrderDual

section

variable [VerticalAPI]

structure GenericBuild where
  F : LexMod (combChart X d) T.A.G
  linear : F.IsLinear T.k.G.toScalars
  acyclic (W) : W ∈ grid X d → F.IsAcyclic W
  rack : Rack F (fun a => (H v D h B w a).gen)
  bar_eq (a b : Tooth X d) {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    rack.bar a b hs = bar v D h B w a b s
  packet (i : Fin d) (g : Dyad) (t : ℝ) : F.Cut
  reads (a : Tooth X d) (i : Fin d) (g : Dyad) (t : ℝ) :
    ((pin v D h B w a).fiber.hom ∘ₒ (rack.iso a.base).hom).dmap
        ((D.reborn h v.renew).pkt.Y a.degree B w (.axis i) g t) =
      toDual ((packet i g t).eval (vWidth X a.val 0))

theorem exists_generic
    [stage.GradeAPI] [EncodeAPI] [MarkAPI] [LexMod.XPStageAPI] [LexMod.XPAPI]
    [LexCutXP] [VerticalPacketAPI] :
    Nonempty (GenericBuild v D h B w) := by
  have p := parts_v X d
  have hy := Generic.y_linear e D h B w
  let x := (p.canBox T.k.G hy v.linear_J.gen (fun _ => Obj.flat _) (fun _ => Obj.flat _)).isBox
  exact ⟨⟨_, x.isLinear_left (p.boxOK X.E) hy, Generic.acyclic h x, Generic.rack h x,
    fun _ _ {_} _ => rfl, Generic.packet x, Generic.reads h x⟩⟩

end

/-! ## Pricing -/

def speed : Width →ₗ[ℝ] ℝ :=
  (H v D h B w ⟨1, fun _ => zero_lt_one⟩).score

section
variable (a : Tooth X d)

omit [BagAPI] in
include h in
theorem old_rank :
    (Spine.slot D B w a).rank = a.vol * B.m :=
  ((h.mask a.degree).pre.slot_rank B w).trans
    (congrArg (· * B.m) (h.rho_diag a.pos))

theorem rank_tooth_zero :
    ((H v D h B w a).eval 0).rank = a.vol * B.m :=
  (v.rank_eval_zero _ _ _ _ (toothSlot D h B w a.val).good).trans
    (old_rank D h B w a)

theorem score_tooth_axis :
    (H v D h B w a).score (lam X).sq = B.band.avg := by
  have hp : 0 < (Spine.slot D B w a).rank := by
    rw [old_rank D h]
    exact mul_pos (widthProd_pos a.pos) B.m_pos
  apply mul_left_cancel₀ hp.ne'
  rw [← BLex.pair_self_axis]
  calc
    _ = (D.pkt.R (.diag a.val)).rho * (B.profile G).comass :=
      v.pair_self _ _ _ _ (toothSlot D h B w a.val).good hp
    _ = _ := by
      rw [h.rho_diag a.pos, Box.comass_profile, ← B.m_mul_avg, old_rank D h, mul_assoc]
      rfl

theorem speed_eq : speed v D h B w (lam X).sq = B.band.avg :=
  score_tooth_axis ..

theorem tooth_score : (H v D h B w a).score = speed v D h B w := by
  unfold speed
  ext U
  rw [BLex.score_singleton _ U, score_tooth_axis,
    BLex.score_singleton _ U, score_tooth_axis]

variable [RFUnique] [SlotAPI]

theorem mass_tooth_zero :
    ((H v D h B w a).eval 0).mass =
      (S.goodEnv X.E).tariff (.slot B w) * a.vol := by
  refine (v.mass_eval_zero _ _ _ _ (toothSlot D h B w a.val).good).trans ?_
  exact ((D.pkt.W a.degree).rfFull.mass_tariff (.slot B w)).trans
    (congrArg (_ * ·) (h.rho_diag a.pos))

theorem mass_tooth [BLex.ScoreAPI] {U} (hu : GoodWidthIn {lam X} U) :
    ((H v D h B w a).eval U).mass =
      ((S.goodEnv X.E).tariff (.slot B w) + B.m * speed v D h B w U) * a.vol := by
  have he := H_exact v D h B w a
  have h0 := he.mass_eval .zero
  rw [map_zero, mul_zero, add_zero] at h0
  rw [he.mass_eval hu, ← he.rank_eval 0, rank_tooth_zero, tooth_score, ← h0,
    mass_tooth_zero, add_mul, mul_assoc, mul_comm a.vol]

end

section
variable [RFUnique] [SlotAPI] [BLex.ScoreAPI]

variable {v D h B w}
variable {F : BLex (combChart X d) T.A}
  {r : Rack F.gen (fun a => (H v D h B w a).gen)}

theorem diag_prices (hs : r.Sound F (H v D h B w)) {c} (hc : (vSplit X d).Positive c) :
    (F.eval ((vSplit X d).diag c)).rank = B.m * (vSplit X d).vol c ∧
    ∀ {U}, GoodWidthIn (vSplit X d).u U →
      (F.eval ((vSplit X d).diag c + U)).mass =
        ((S.goodEnv X.E).tariff (.slot B w) + B.m * speed v D h B w U) * (vSplit X d).vol c := by
  obtain ⟨a,ha,hv⟩ := Tooth.exists_split_diag c hc
  rw [← ha, ← hv]
  constructor
  · have p : Notch a 0 a.wt := ⟨.zero, (add_zero _).symm⟩
    rw [(hs.iso p).rank_eq, rank_tooth_zero, mul_comm]
  · rw [vSplit_u]
    intro U hu
    exact (hs.iso (a.atWidth hu)).mass_eq.trans (mass_tooth _ _ _ _ _ _ hu)

theorem is_weighed (hs : r.Sound F (H v D h B w)) :
    Weighed (vSplit X d) F (speed v D h B w) := by
  have hp := diag_prices hs (vSplit X d).positive_one
  rw [Split.vol_one, mul_one] at hp
  have hm := hp.2 .zero
  rw [add_zero, map_zero, mul_zero, add_zero, mul_one] at hm
  exact {
    good := hs.good
    rank_diag hc := by rw [hp.1]; exact (diag_prices hs hc).1
    mass_diag hc hu := by rw [hm, hp.1]; exact (diag_prices hs hc).2 hu }

end

/-! ## Upgrade and output -/

variable [VerticalAPI]

public structure Platform extends Mount (H v D h B w)
    (Spine.slot (D.reborn h v.renew) B w)
    (pin v D h B w) (Spine.act (D.reborn h v.renew) h' B w) where
  linear : toMount.F.IsLinear T.k
  speed : Width →ₗ[ℝ] ℝ
  weighed : Weighed (vSplit X d) toMount.F speed
  speed_le : speed (lam X).sq ≤ B.band.upper
  packet (i : Fin d) (g : Dyad) (t : ℝ) : toMount.F.RCut
  reads (a : Tooth X d) (i : Fin d) (g : Dyad) (t : ℝ) :
    (toMount.diag a).fiber.hom.dmap
      ((D.reborn h v.renew).pkt.Y a.degree B w (.axis i) g t) =
        toDual ((packet i g t).eval (vWidth X a.val 0))

variable {v D h B w} in
theorem packet_rational [LexLength] [SplitRank]
    (m : Mount (H v D h B w) _ (pin v D h B w) (Spine.act _ h' B w))
    (i : Fin d) (g : Dyad) (t : ℝ) (q : m.F.gen.Cut)
    (hq : ∀ a : Tooth X d, (m.diag a).fiber.hom.dmap
      ((D.reborn h v.renew).pkt.Y a.degree B w (.axis i) g t) =
        toDual (q.eval (vWidth X a.val 0))) :
    m.F.Rational q := by
  have hb := m.F.gen.blind_of_good (vSplit X d) (fun _ hp => (m.sound.good hp).gen)
  apply m.F.rational_of_diag hb 0
  intro c hc
  rw [sub_zero] at hc
  obtain ⟨a,ha,-⟩ := Tooth.exists_split_diag c hc
  rw [← ha, a.wt_eq]
  change (m.F.eval _).DGood (toDual (q.eval _))
  rw [← hq a]
  exact (h'.pkt.good _ _ _ _ _ _).dmap (m.diag a).hom

variable [RFUnique] [SlotAPI] [BLex.ScoreAPI]
variable [stage.GradeAPI] [EncodeAPI] [MarkAPI] [MarkRR]

variable {v D h B w} in
omit [RFUnique] [SlotAPI] [BLex.ScoreAPI] in
theorem GenericBuild.sq (hd : 0 < d)
    (x : GenericBuild v D h B w) (a b : Tooth X d)
    {s} (hs : s ∈ marks X.E (b.wt - a.wt)) :
    Sq (pin v D h B w a).fiber.hom (pin v D h B w b).fiber.hom
      ((x.rack.bar a b hs).eval 0) (Spine.act _ h' B w a b s).fiber := by
  rw [x.bar_eq]
  exact bar_pin v D h h' B w hd a b hs

variable {v D h B w} in
def GenericBuild.upgrade (hd : 0 < d) (x : GenericBuild v D h B w) :
    x.rack.Upgrade (H v D h B w) where
  exact := H_exact v D h B w
  lines := v.hasLines
  acyclic := x.acyclic
  proportional _ hu := ⟨_, fun a => mass_tooth v D h B w a hu⟩
  spine := Spine.modl (D.reborn h v.renew) B w
  spineAcyclic a := (Spine.good _ h' B w a).isAcyclic
  e a := (pin v D h B w a).trans (Spine.knot _ h' B w a).symm
  rooted a b s hs := by
    have q : Sq (Spine.knot _ h' B w a).fiber.hom (Spine.knot _ h' B w b).fiber.hom
        ((Spine.modl (D.reborn h v.renew) B w).gen.act _ _ s) (Spine.act _ h' B w a b s).fiber :=
      ⟨congrArg AC.Bundle.Hom.fiber (Spine.knot_act _ h' B w a b s)⟩
    exact (x.sq h' hd a b hs).vert q.vinv

public theorem exists_platform
    [DecorGridAPI] [stage.PDDAPI] [LexSiteAPI]
    [LexMod.XPStageAPI] [LexMod.XPAPI] [LexCutXP] [VerticalPacketAPI]
    [LexLength] [SplitRank]
    (hd : 0 < d) (tr : Rack.Transfer X T.A) :
    Nonempty (Platform v D h h' B w) := by
  obtain ⟨x⟩ := exists_generic v D h B w
  obtain ⟨f,hf⟩ := (x.upgrade h' hd).exists_sound tr
  let m : Mount (H v D h B w) _ (pin v D h B w) (Spine.act _ h' B w) :=
    ⟨f.toBLex, x.rack, hf, x.sq h' hd⟩
  exact ⟨{
    toMount := m
    linear := BLex.IsLinear.of_gen x.linear
    speed := speed v D h B w
    weighed := is_weighed hf
    speed_le := (speed_eq ..).le.trans B.band.avg_le_upper
    packet i g t := ⟨x.packet i g t, packet_rational h' m i g t _ (fun a => x.reads a i g t)⟩
    reads := x.reads }⟩

end OAI.NumberTheory.BSD.C13.Joint
