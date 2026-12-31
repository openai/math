module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sponsor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Externality of unrestricted generic coefficients

Generic arrows lift jointly on a new source after taking one graph. Amplify
the port until all objects are neutral (not the arrows!). Use fresh specialization.
Present both sides of the fresh port with neutral-based kernels, pass via GoodModel.
Compare generic and specialized port readings via limits on lifted integral coefficients.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Law
open Filter Topology

section Port

variable {A B : Ac.{0}}

/-- It suffices to recover split inclusions over source denominators. -/
theorem _root_.OAI.NumberTheory.Langlands.AF.portSurj_of_recover {F : AF A B} (he : F.EssSurj)
    (hr : ∀ {Y : A} {X : B} (f : Mor X (F Y)) (g : Mor (F Y) X), f ≫ₐ g = aid X →
      ∃ (Z : A) (i : IsoA (F Z) X) (h : Mor Z Y), F.map h = i.hom ≫ₐ f) :
    F.PortSurj := by
  refine AF.portSurj_of_roof he fun {X Y} f => ?_
  let e := F.bipIso X Y
  obtain ⟨Z,i,h,hh⟩ := hr (bip.lift (aid _) f ≫ₐ e.inv) (e.hom ≫ₐ bip.fst) (by simp)
  refine ⟨Z,i,h ≫ₐ bip.snd, ?_⟩
  rw [F.map_seq, hh]
  simp [e]

theorem _root_.OAI.NumberTheory.Langlands.AF.portSurj_of_sub [Abel A] [Abel B] {F : AF A B}
    (he : F.EssSurj) (hex : F.Exact)
    (hs : ∀ Y, Function.Surjective (F.sub (X := Y))) : F.PortSurj := by
  refine AF.portSurj_of_recover he fun {Y _} f g h => ?_
  obtain ⟨U,hU⟩ := hs Y f.range
  have hf : f.Monic := Mor.Monic.of_seq (g := g) (by rw [h]; exact (IsoA.refl _).hom_monic)
  refine ⟨_, (hex.map_monic U.incl_monic).iso hf hU, U.incl, ?_⟩
  exact (Mor.Monic.iso_hom ..).symm

end Port

private theorem rk_pre {A B : Ac.{0}} [Abel A] [Abel B] [Measured B]
    {F : AF A B} (he : F.Exact) {X Y : A} (f : Mor X Y) :
    ((reading B).pre F).rk f = len B (F f.range.obj) :=
  (len B).iso ((F.map f).range.incl_monic.iso (he.map_monic f.range.incl_monic)
    ((F.map f).range.range_incl.trans (he.sub_range f).symm))

variable {I : Type} {U : UFrame I} {R : I → Arith} {T L : Arith} {s : Map T L}
variable {ι : Type} [Fintype ι]

abbrev projG (i : I) : TFun (GSeq U R) (R i).G :=
  (U.seqSub _).preT (Ac.evalT _ i)

abbrev projC {d : GoodClosed U R} (i : I) : TFun (GoodSeq d) (R i).C :=
  d.sub.preT (Ac.evalT _ i)

abbrev projB {d : UIClosed U R} (i : I) : TFun (UISeq d) (R i).B :=
  d.sub.preT (Ac.evalT _ i)

namespace ALim

variable (l : ALim U R s)

theorem portSurj_g : l.g.toAF.PortSurj := by
  refine AF.portSurj_of_sub l.eso l.exact fun P X => ?_
  obtain ⟨Y,h⟩ := l.cuts P X
  exact ⟨U.seqCut P Y, h⟩

theorem tendsto_port_g (p : Fmt (GSeq U R) ι) :
    Tendsto (fun i => (reading (R i).G).port (p.map (projG i).toAF)
        (((projB i).toAF).seq (R i).gen)) U.f
      (𝓝 (((reading L.G).port (p.map l.g.toAF) (T.gen.seq s.g)).restrict l.b.toAF)) := by
  have ht : ((reading L.G).port (p.map l.g.toAF) (T.gen.seq s.g)).restrict l.b.toAF =
      ((reading L.G).pre l.g.toAF).port p l.closed.genT.toAF :=
    ((reading L.G).port_coeff _ l.fiber.toAI).trans
      ((reading L.G).port_map p l.g l.closed.genT.toAF)
  rw [ht]
  refine Tendsto.congr' (Eventually.of_forall fun i =>
    ((reading (R i).G).port_map p (projG i) l.closed.genT.toAF).symm) ?_
  refine Reading.tendsto_vals _ p (l.rank _) (l.rank _) fun _ _ f => ?_
  rw [rk_pre l.exact]
  refine (l.rank f.range.obj).congr' (Eventually.of_forall fun i => ?_)
  exact (rk_pre (F := (projG i).toAF)
    ((U.seqSub _).incl_exact.seq (Ac.eval_exact _ i)) f).symm

end ALim

namespace GoodModel

variable [GoodModelAPI]
variable {w : Passage U R T} (d : GoodModel w)

/-- Image-degree converges on torsion. -/
theorem tendsto_rk_tors {X Y : GoodSeq d.closed} (f : Mor X Y)
    (hX : ∀ i, IsTorsion (X.1 i)) (hY : ∀ i, IsTorsion (Y.1 i)) :
    Tendsto (fun i => ((R i).degReading.pre (projC i).toAF).rk f)
      U.f (𝓝 ((T.degReading.pre d.f.toAF).rk f)) := by
  have hs := GoodModelAPI.stable w
  let g := GoodSeq.coord f
  let K : GoodSeq d.closed := ⟨fun i => (g i).ker.obj,
    hs.tor_sub X.2 (Eventually.of_forall fun i =>
      ⟨IsTorsion.of_monic (g i).ker.incl_monic, _, (g i).ker.incl_monic⟩)⟩
  let Z : GoodSeq d.closed := ⟨fun i => (g i).range.obj,
    hs.tor_sub Y.2 (Eventually.of_forall fun i =>
      ⟨IsTorsion.of_monic (g i).range.incl_monic, _, (g i).range.incl_monic⟩)⟩
  let j := GoodSeq.mor K X fun i => (g i).ker.incl
  let a := GoodSeq.mor X Z fun i => (g i).factor
  let b := GoodSeq.mor Z Y fun i => (g i).range.incl
  have ea := d.ses (a := j) (b := a) (Eventually.of_forall fun i => (g i).short_factor)
  have mb := d.mono (a := b) (Eventually.of_forall fun i => (g i).range.incl_monic)
  have fac : d.f.map a ≫ₐ d.f.map b = d.f.map f :=
    (d.f.toAF.map_seq _ _).symm.trans (d.cong (Eventually.of_forall fun i => (g i).factor_incl))
  change Tendsto _ _ (𝓝 (T.deg (d.f.map f).range.obj))
  have ran : (d.f.map f).range = (d.f.map b).range := by
    rw [← fac, ea.epic.range_seq]
  rw [T.deg_iso ((d.f.map f).range.incl_monic.iso mb
    ((d.f.map f).range.range_incl.trans ran))]
  exact d.deg Z

theorem tendsto_port (q : Fmt (GoodSeq d.closed) ι)
    (hx : ∀ i, IsTorsion (q.src.1 i)) (hy : ∀ i, IsTorsion (q.tgt.1 i)) :
    Tendsto (fun i => (R i).degReading.port (q.map (projC i).toAF)
        ((projB i).toAF.seq (R i).obj)) U.f
      (𝓝 ((T.degReading.port (q.map d.f.toAF) T.obj).restrict w.bundleT.toAF)) := by
  let j := (d.closed.ofBundle w.closed).toAF
  have ht : (T.degReading.port (q.map d.f.toAF) T.obj).restrict w.bundleT.toAF =
      (T.degReading.pre d.f.toAF).port q j :=
    (T.degReading.port_coeff _ d.iso.toAI).trans (T.degReading.port_map q d.f j)
  rw [ht]
  refine Tendsto.congr' (Eventually.of_forall fun i =>
    ((R i).degReading.port_map q (projC i) j).symm) ?_
  refine Reading.tendsto_vals _ q (d.deg _) (d.deg _) fun a b f =>
    d.tendsto_rk_tors f (fun i => ?_) (fun i => ?_)
  · exact inferInstanceAs (IsTorsion (q.src.1 i ⊗ₒ (j a).1 i))
  · exact inferInstanceAs (IsTorsion (q.tgt.1 i ⊗ₒ (j b).1 i))

end GoodModel

/-- Compare ports at specialization, over all integral coefficients. -/
theorem ALim.port_specialize [GoodModelAPI] (l : ALim U R s) (d : GoodModel l.pass)
    (hb : l.b.toAF.PortSurj)
    (z : ∀ i, Sponsor (R i))
    (p : Fmt (GSeq U R) ι) (q : Fmt (GoodSeq d.closed) ι)
    (hq : ∀ i, q.map (projC i).toAF = (p.map (projG i).toAF).map (z i).δ) :
    (reading L.G).port (p.map l.g.toAF) (T.gen.seq s.g) =
      T.degReading.port (q.map d.f.toAF) T.obj := by
  refine Reading.vals_eq_of_surj hb ?_
  have hx (i : I) : IsTorsion ((q.map (projC i).toAF).src) := by
    rw [hq]; exact inferInstanceAs (IsTorsion ((z i).δ _))
  have hy (i : I) : IsTorsion ((q.map (projC i).toAF).tgt) := by
    rw [hq]; exact inferInstanceAs (IsTorsion ((z i).δ _))
  refine tendsto_nhds_unique (l.tendsto_port_g p)
    ((d.tendsto_port q hx hy).congr' (Eventually.of_forall fun i => ?_))
  rw [hq]
  let w := (projB (d := l.closed) i).toAF
  let j := w.seq (R i).obj
  refine (congrArg (fun v => PortVal.restrict v j)
    ((z i).port_δ (p.map (projG i).toAF))).trans ?_
  exact congrArg (fun v => PortVal.restrict v w)
    ((reading (R i).G).port_coeff (p.map (projG i).toAF) (R i).genericIso)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Law Filter Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {T L : Arith} {s : Map T L}

private theorem ui_W (z : ∀ i, Sponsor (R i)) : UI U (fun i => (z i).W) where
  rank := ⟨1, Eventually.of_forall fun i => (z i).rank_W.le⟩
  upper _ h := ⟨1, Eventually.of_forall fun i => (z i).tilt_W.trans
    (by exact_mod_cast h.le)⟩
  lower _ h := ⟨-1, Eventually.of_forall fun i => by
    rw [neg_neg, (z i).rank_W, (z i).deg_W, mul_one, add_neg_cancel, zero_add]
    exact (z i).tilt_W.trans (by exact_mod_cast h.le)⟩

namespace GoodModel

variable {w : Passage U R T} (d : GoodModel w)

theorem torsion (X : GoodSeq d.closed) (h : ∀ i, IsTorsion (X.1 i)) :
    IsTorsion (d.f X) := by
  exact ⟨T.rank_eq_zero.mp (tendsto_nhds_unique (d.rank X)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
      ((R i).rank_eq_zero.mpr (@IsTorsion.zero _ _ (h i))).symm)))⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Lift a componentwise presented torsion. -/
private theorem of_presentation (X : ∀ i, (R i).C) (A : NSeq U R) (B : UISeq w.closed)
    (ht : ∀ i, IsTorsion (X i))
    (h : ∀ i, ∃ (f : Mor ((R i).nObj (A.1 i)) (UISeq.bd B i).obj)
      (g : Mor (UISeq.bd B i).obj (X i)), ShortExactA f g) :
    ∃ hX : Good U X, PresentedAtN (d.f ⟨X, hX⟩) := by
  let V := NSeq.incl w.closed A
  have hX : Good U X := ⟨_,_,UISeq.ui V, UISeq.ui B, Eventually.of_forall h⟩
  let X' : GoodSeq d.closed := ⟨X,hX⟩
  let i := d.closed.ofBundle w.closed
  choose f g he using h
  have e := d.ses (a := GoodSeq.mor (i V) (i B) f)
    (b := GoodSeq.mor (i B) X' g) (Eventually.of_forall he)
  let j := (d.iso.app V).symm
  let k := (d.iso.app B).symm
  refine ⟨hX,d.torsion X' ht, w.neutralAF A, w.bundleT B,
    j.inv ≫ₐ d.f.map (GoodSeq.mor (i V) (i B) f) ≫ₐ k.hom,
    k.inv ≫ₐ d.f.map (GoodSeq.mor (i B) X' g),
    e.of_iso j k (.refl _) ?_ ?_⟩ <;> simp

theorem sponsor_presentation [∀ i, NeutralTensor (R i)] (z : ∀ i, Sponsor (R i))
    (X : GSeq U R)
    (hx : ∀ i, ∃ a : (R i).N, Nonempty (IsoA (X.1 i) ((R i).nGen a))) :
    ∃ hX : Good U (fun i => (z i).δ (X.1 i)),
      PresentedAtN (d.f ⟨fun i => (z i).δ (X.1 i), hX⟩) := by
  choose a e using hx
  let n : NSeq U R := ⟨a, by
    obtain ⟨c,b⟩ := X.2
    exact ⟨c,b.mono fun i hi => ((R i).rank_iso (e i).some).symm.trans_le hi⟩⟩
  let V : NSeq U R := ⟨fun i => (z i).V, 1, Eventually.of_forall fun i => (z i).len_V.le⟩
  let W := UISeq.of w.closed (ui_W z)
  exact d.of_presentation _ (V ⊗ₒ n) (W ⊗ₒ NSeq.incl w.closed n)
    (fun _ => inferInstance) (fun i => (z i).presentation_δ (e i).some)

end GoodModel

namespace ALim

open CategoryTheory.Langlands

variable [∀ i, NeutralTensor (R i)] [NeutralTensor T] [GoodModelAPI]

theorem admissible_of_neutral
    (l : ALim U R s) (hb : l.b.toAF.PortSurj)
    (z : ∀ i, Sponsor (R i)) (ht : Receptive T)
    {n} (p : Fmt (GSeq U R) (Fin n))
    (hx : ∀ i, ∃ a : (R i).N, Nonempty (IsoA (p.src.1 i) ((R i).nGen a)))
    (hy : ∀ i, ∃ a : (R i).N, Nonempty (IsoA (p.tgt.1 i) ((R i).nGen a))) :
    ((reading L.G).port (p.map l.g.toAF) (T.nGen.seq s.g)).Admissible := by
  obtain ⟨d⟩ := GoodModelAPI.model l.pass
  obtain ⟨hx',cx⟩ := d.sponsor_presentation z p.src hx
  obtain ⟨hy',cy⟩ := d.sponsor_presentation z p.tgt hy
  let q : Fmt (GoodSeq d.closed) (Fin n) := {
    src := ⟨_,hx'⟩
    tgt := ⟨_,hy'⟩
    arr j := GoodSeq.mor _ _ fun i => (z i).δ.map ((projG i).map (p.arr j))
  }
  change (((reading L.G).port (p.map _) (T.gen.seq s.g)).restrict T.nIncl).Admissible
  rw [l.port_specialize d hb z p q (fun i => rfl)]
  exact ht (q.map d.f.toAF) cx cy

omit [∀ i, NeutralTensor (R i)] [NeutralTensor T] [GoodModelAPI] in
private theorem port_amp {A C D : Ac} [Tensor C] [Tensor D]
    [Abel D] [Measured D] [TensorMeasured D]
    (F : TFun C D) (j : AF A D)
    {n} (p : Fmt C (Fin n)) (X : C) (hX : len _ (F X) = 1) :
    (reading D).port (p.map F.toAF) j =
      (reading D).port ((p.map (tLeft X)).map F.toAF) j := by
  let e : AI (F.toAF.seq (tLeft (F X))) ((tLeft X).seq F.toAF) :=
    ⟨fun Y => F.mul X Y,
      fun f => by simpa using! F.mul_nat (aid X) f⟩
  refine Eq.trans ?_ ((reading D).vals_iso _ (.ofAI p e))
  let S := (tensorBi D).pre (AF.id _) j
  change (p.map F.toAF).portVal S = ((p.map F.toAF).map (tLeft (F X))).portVal S
  rw [portVal_scales _ (T := S) (S := S) (tLeft_scales (F X))
    ⟨fun _ _ => tAssoc .., fun f g => tAssoc_nat (aid _) f (j.map g)⟩,
    hX, one_smul]

theorem external_of_sponsor [PortCriterion] (l : ALim U R s)
    (hb : l.b.toAF.PortSurj)
    (z : ∀ i, Sponsor (R i)) (ha : ∀ i, AmpNeutral (R i))
    (ht : Receptive T) :
    (T.nGenT.seq s.gT).External := by
  rw [TFun.external_iff, realizable_iff_portVal]
  intro n q
  obtain ⟨p,⟨e⟩⟩ := l.portSurj_g q
  rw [← Fmt.portVal_iso e]
  change ((reading L.G).port (p.map l.g.toAF) (T.nGen.seq s.g)).Admissible
  choose v a b hv ea eb using fun i => (ha i).two (p.src.1 i) (p.tgt.1 i)
  let P : GSeq U R := ⟨v, 1, Eventually.of_forall fun i => (hv i).le⟩
  have hP : L.rank (l.g P) = 1 :=
    tendsto_nhds_unique (l.rank P)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hv i).symm))
  rw [port_amp l.g _ p P hP]
  exact l.admissible_of_neutral hb z ht _
    (fun i => ⟨a i,ea i⟩) (fun i => ⟨b i,eb i⟩)

end ALim
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
