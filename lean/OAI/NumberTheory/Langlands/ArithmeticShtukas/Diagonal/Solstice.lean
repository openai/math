module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Predawn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.API
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpAPI

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Score.BackLight

/-!
# Assembling the Δ Winter API
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

open FundamentalCurve Transverse

/-! To mask the reference weather, it suffices to mask another calibrated weather:
the desired cut inclusion is a zero gap, hence an equality of two costs. -/

namespace Orchestra
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S} {σ : SpoolData K}

private def row (O : Orchestra σ G H) {X} (p q : Sb (G.F X)) :
    O.motif.Word (bip X X) X :=
  O.motif.add
    (O.motif.seq (O.motif.map bip.fst) (O.col p))
    (O.motif.seq (O.motif.map bip.snd) (O.col q))

private lemma row_range {C D : Ac.{0}} [Abel D] (F : AF C D)
    {X : C} (f g : Mor (F X) (F X)) :
    (F.map bip.fst ≫ₐ f + F.map bip.snd ≫ₐ g).range = f.range ⊔ g.range := by
  rw [← bip.range_desc, ← (F.bipIso X X).hom_epic.range_seq, bip.desc, Mor.seq_add,
    F.bipIso_hom_fst_seq, F.bipIso_hom_snd_seq]

private lemma Sings.cut_le [Wires.ExtensionKit.{0,0}] {O : Orchestra σ G H}
    {E : Cloud} {F : TFun K E.N} {w : Weather G H E F} {v : O.motif.Voice E F}
    (hv : O.Sings w v) (d : ℝ) {X} (p q : Sb (G.F X)) :
    w.cut d p ≤ w.cut d q ↔
      O.motif.cost (O.row p q) d = O.motif.cost (O.col q) d := by
  have h : (E.W.coeff (v.play (O.row p q)) d).range = w.cut d p ⊔ w.cut d q := by
    rw [← hv.col, ← hv.col, row, v.add, v.seq, v.seq, v.map, v.map, Wires.coeff_add,
      Wires.coeff_seq, Wires.coeff_seq, Wires.coeff_wire, Wires.coeff_wire]
    exact row_range (F.toAF.seq (E.W.eval d)) _ _
  rw [← gap_eq_zero, gap_eq, sub_eq_zero, ← h, ← hv.col, ← v.cost, ← v.cost]
  rfl

end Orchestra

section
variable [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
    {B : Base} [B.R.NeutralTensor]
    {T : Tower B} [T.ProductLaws]
    {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
    {G H : Stock B.R.N.op (Slots.store κ)}
    {L : T.Lock} {J J' : Type} [Finite J] [Finite J']
    {g : Console M.op (L.prod (Option J)).op G}
    {h : Console M.op (L.prod J').op H}
    {σ : SpoolData B.R.N.op} (wt : UnitWeight σ)
    {A : T.Atlas}
    {x : Option J} {y : J} {i : J' ↪ Option J}
    {r : (L.prod (Option J)).Spec (L.prod J')}


variable {E : Cloud} {F : TFun B.R.N.op E.N} {w : Weather G H E F}
    {O : Orchestra σ G H}

omit [GenericKit] [Serre.Available] [Brew] [Wires.ExtensionKit] in
include wt in
private theorem weight (L : T.Lock) (J : Type) [Finite J] (X) :
    σ.mass X = (L.prod J).mass X.unop :=
  (wt X).trans (((L.prodSub J).incl.mass_eq X.unop).trans (Tower.ProductLaws.mass ..)).symm

section
variable [BreezeKit] [G.Sound] [H.Sound] [Evaluators T.K]
    (south : South A x y i r g h w) (arr : O.Arranged (g.tie h r.op (L.reindex i).op) w)
    {s : Stage σ (Slots.store κ)}
    {p : s.Score O.motif} {k : Sky s G H}
    (hc : p.Covered (g.tie h r.op (L.reindex i).op) k)

include south arr

include hc in
private theorem ffv : k.FFV g wt A x y := by
  intro I U z hz
  choose w' hw using fun i => BreezeKit.boost g h (south.reads (hz i))
  choose v sings using fun i => arr.any (w' i) (hw i).laws (south.pair (hz i) (hw i))
  obtain ⟨e,he⟩ := hc.rays w' v sings
  exact Stage.Score.back_light (weight wt L (Option J)) hw he

private theorem masked (song : Audio L) (hs : song.Good A) (l : Lantern M song.V) :
    Masked A x (some y) g w := by
  obtain ⟨I,U,z,hz,mask⟩ := south.masked hs l
  obtain ⟨w',hw⟩ := BreezeKit.boost g h (south.reads hz)
  obtain ⟨v,hv⟩ := arr.any w' hw.laws (south.pair hz hw)
  obtain ⟨c,hc'⟩ := mask w' hw
  obtain ⟨v₀,hv₀,_⟩ := arr.strong
  refine ⟨c,?_⟩
  intro i j band age s hs inv r hr hN a b ha hb d hd small
  rw [hv₀.cut_le, ← hv.cut_le]
  exact hc' band age hs inv hr hN a b ha hb hd small

end

private theorem complete_winter
    [BaseStrongAPI] [BaseStrongOpAPI]
    [BreezeKit] [SouthKit] [AtmosphereKit] [HandleKit]
    [PredawnKit] [CompilerKit] [SkylineKit] [BlueHourKit]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K] [Evaluators T.K]
    [A.Valid] [A.Unit] [G.Sound] [H.Sound]
    {b : Breeze M (L.prod (Option J))}
    (hn : North x (some y) i r b) :
    ∃ (s : Stage σ (Slots.store κ)) (k : Sky s G H), Winter g h wt A x y i r k := by
  have fwd : Strong σ.mass := by
    rw [funext wt]
    exact BaseStrongOpAPI.strong B
  have bwd : Strong (fun X : B.R.N.op.op => σ.mass X.unop) := by
    rw [funext wt]
    exact BaseStrongAPI.strong B
  have size (X) : σ.mass X = G.rank X :=
    (weight wt L (Option J) X).trans <|
      ((L.prod _).mass_op X.unop).symm.trans <|
        (g.amp.base.mass_eq X).trans (G.port.mass_eq X)
  have tie : (g.tie h r.op (L.reindex i).op).Laws := by
    refine g.tie_laws h _ _ ?_
    intro X p
    obtain ⟨p,rfl⟩ := ((L.prod J').toOp X.unop).surjective p
    exact (congrArg r.op.sp ((L.reindex i).op_apply p)).trans <|
      (r.op_sp _).trans (congrArg _ (hn.hinge.back p))
  obtain ⟨w,hw⟩ := BreezeKit.boost g h hn.reads
  have tn : TrueNorth x (some y) g w :=
    fun hd t p a => tendsto_nhds_unique (hw.trace hd t p a) (hn.trace hd t p a)
  have south := SouthKit.meridian h A hn.hinge tn
  have clear : w.Clear (g.tie h r.op (L.reindex i).op) := by
    refine ⟨hw.laws,fun m => ⟨_,hw.move m⟩,?_,south.vouched⟩
    have hm : b.U.cls (fun i => (b.site i).lamp.hop.region ⊥) = (⊥ : b.field.S.Region) :=
      congrArg b.U.cls (funext fun i => (b.site i).lamp.hop.bot)
    rw [← hm]
    exact hw.supports ⊥
  obtain ⟨O,ho⟩ := AtmosphereKit.arrange size fwd bwd tie
    (HandleKit.handles g h _ _) clear
  obtain ⟨v,hv,strong⟩ := ho.strong
  obtain ⟨I,U,ci,dawn⟩ := PredawnKit.choose A hn.hinge tn clear
    (hw.long hn.long) wt ho.laws hv
  obtain ⟨s,⟨p⟩⟩ := CompilerKit.compile ho.laws.proper strong fwd.all_sizes U
  obtain ⟨k,hc⟩ := SkylineKit.cover tie clear (hw.long hn.long) ho.laws hv p.toScore
  refine ⟨s.stage,k,hn.hinge.residue,hn.hinge.back,hn.hinge.turn,tie,hc.laws,
    ffv wt south ho hc,⟨_,⟨p.toScore⟩⟩,?_⟩
  rintro song hs ⟨l⟩ d t hd ht
  obtain ⟨j,hj⟩ := dawn (masked south ho song hs l) hc d t hd ht
  exact BlueHourKit.morning ho.laws hc hd ht hj

end

theorem winter_api
    [BaseStrongAPI] [BaseStrongOpAPI]
    [NorthKit] [BreezeKit] [SouthKit] [AtmosphereKit] [HandleKit]
    [PredawnKit] [CompilerKit] [SkylineKit] [BlueHourKit] :
    API where
  winter := by
    intro _ _ _ _ B _ _ T _ _ _ _ κ M G H _ _ L J J' _ _ g h σ wt A _ _ x y hx i hi
    have small : M.Small (L.prod (Option J)).mass :=
      fun c => ((L.prod _).mass_op _).symm.trans (g.amp.small c)
    obtain ⟨r,b,hn⟩ := NorthKit.polar M L small x (some y) hx i hi
    exact ⟨r, complete_winter wt hn⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
