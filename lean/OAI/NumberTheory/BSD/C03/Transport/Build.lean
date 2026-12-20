module

public import OAI.NumberTheory.BSD.C03.Transport.LimitGap
public import OAI.NumberTheory.BSD.C03.Transport.Proto
public import OAI.NumberTheory.BSD.Cat.Env.Build
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C03.Transport.Prices
import OAI.NumberTheory.BSD.C03.Transport.UI
import OAI.NumberTheory.BSD.C03.Transport.RecoverTensor
import OAI.NumberTheory.BSD.C09.Relax.Weak
import OAI.NumberTheory.BSD.Cat.Form.PoleDefs
import OAI.NumberTheory.BSD.Cat.BundleSeed
import OAI.NumberTheory.BSD.C09.Chart.ProdXfer
import OAI.NumberTheory.BSD.Cat.Ultra.CutTens
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C03.TensPi
import OAI.NumberTheory.BSD.Cat.Ultra.Exists
import OAI.NumberTheory.BSD.Cat.Ultra.TensorDesc
import OAI.NumberTheory.BSD.C03.Transport.Enhance.Proof

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC.Transport.LimitConstruction

variable {ι : Type*}

/-- Fix a rank ultraproduct. A reindexing trick keeps symbols in Type 2:
we take source data indexed by a small copy of the index type. -/
structure Setup (ι : Type*) where
  u : Ultrafilter ι
  [ufree : UFree u]
  κ : Type 1
  e : ι ≃ κ
  a : κ → AC
  [tensor : ∀ i, (a i).Tensor]
  stable : UIStable u (fun i => a (e i))
  G : Stage
  [full : G.Full]
  [tensorG : G.Tensor]
  [flat : G.TensorFlat]
  [vol : G.TensorVol]
  P : Stage.Transport (fun i => (a (e i)).G) G
  [ex : P.Exact]
  [mon : P.Monoidal]
  ultra : P.Ultra u

namespace Setup

attribute [instance] ufree tensor full tensorG flat vol ex mon

variable (s : Setup ι)

abbrev A (i : ι) := s.a (s.e i)

theorem admG {X : ∀ i, (s.A i).G.Obj}
    (h : ∃ r, ∀ᶠ i in (s.u : Filter ι), (X i).vol ≤ r) : s.P.adm X :=
  s.ultra.adm (by simpa only [Pi.one_apply, one_mul] using h)

structure Symbol : Type 2 where
  fin : ∀ j, (s.a j).Bundle
  ui : UI s.u (fun i => fin (s.e i))
  obj : s.G.Obj
  link : s.P.Link (fun i => (fin (s.e i)).fiber) obj

def unit : s.Symbol :=
  ⟨fun j => (s.a j).unit, s.stable.unit, s.G.unit, s.P.unitLink⟩

namespace Symbol

variable {s} (x y z : s.Symbol)

abbrev src (i : ι) : (s.A i).Bundle := x.fin (s.e i)

@[implicit_reducible] def prod : s.Symbol :=
  ⟨fun j => x.fin j ×ᵦ y.fin j, s.stable.prod x.ui y.ui, x.obj ×ₒ y.obj,
    x.link.prod y.link⟩

@[implicit_reducible] def tens : s.Symbol :=
  ⟨fun j => x.fin j ⊗ᵦ y.fin j, s.stable.tens x.ui y.ui, x.obj ⊗ₒ y.obj,
    x.link.tens y.link⟩

def degree : Degree x.obj.Cut :=
  (x.link.rLim s.ultra).relax (fun i => (x.src i).D)

theorem relax : (x.link.rLim s.ultra).Relax (fun i => (x.src i).D) x.degree :=
  x.ui.relax _

theorem weakLim : Degree.WeakLim s.u 1 (fun i => (x.src i).D) x.degree x.link.cut :=
  x.relax.weakLim

/-- Extraction. -/
theorem lift {u : x.obj.Cut} (h : x.degree.reg u) :
    ∃ U, x.link.relCut U u ∧ BalancedCut s.u x.src U := by
  obtain ⟨U, rfl, r, g⟩ := x.relax.recover_all h
  obtain ⟨a, b⟩ := (recovers_iff_ui x.weakLim g).mp r
  exact ⟨U, rfl, g, a, b⟩

variable {U : ∀ i, (x.src i).Cut} {u : x.obj.Cut}

/-- And conversely putting balanced families in the limit computes the degree. -/
theorem recover (h : BalancedCut s.u x.src U) (r : x.link.relCut U u) :
    x.degree.reg u ∧ Tendsto (fun i => (x.src i).price (U i)) s.u (𝓝 (x.degree.d u)) := by
  have a := (recovers_iff_ui x.weakLim h.good).mpr ⟨h.ui_sub, h.ui_quot⟩
  rw [← r.eq]
  exact ⟨a.reg, by simpa only [Pi.one_apply, one_mul] using! a.tendsto⟩

theorem lower (r : x.link.relCut U u) (g : ∀ i, (x.src i).Good (U i))
    {a : ι → ℝ} {t : ℝ} (h : Tendsto a s.u (𝓝 t))
    (le : ∀ i, a i ≤ (x.src i).price (U i)) :
    (t : WithBot ℝ) ≤ x.degree.extd u := by
  rw [← r.eq]
  refine x.relax.upper (x := U) fun b hb => ?_
  filter_upwards [h.eventually (le_mem_nhds hb)] with i hi
  rw [Pi.one_apply, one_mul]
  exact ⟨g i, hi.trans (le i)⟩

theorem reg_map (f : ∀ i, x.src i ⟶ᵦ y.src i) {g : x.obj ⟶ₒ y.obj}
    (h : x.link.relHom y.link (fun i => (f i).fiber) g) (hu : x.degree.reg u) :
    y.degree.reg (g.map u) := by
  obtain ⟨U, r, b⟩ := x.lift hu
  have hc : Tendsto (fun i => (x.src i).call 0) s.u (𝓝 (x.degree.call 0)) := by
    simpa only [Pi.one_apply, one_mul] using! x.weakLim.call 0
  refine (y.degree.coe_le_extd.mp (y.lower (h.map r) (fun i => (b.good i).map (f i))
    ((x.recover b r).2.sub hc) (fun i => ?_))).1
  rw [sub_le_iff_le_add']
  refine ((f i).price_le _ (b.good i)).trans (add_le_add_left ?_ _)
  simpa only [zero_mul, sub_zero] using (x.src i).le_call ((b.good i).inf (f i).good_ker) 0

theorem le_iso (e : ∀ i, x.src i ≅ᵦ y.src i) {f : x.obj ≅ₒ y.obj}
    (h : x.link.relIso y.link (fun i => (e i).fiber) f) (u : x.obj.Cut) :
    x.degree.extd u ≤ y.degree.extd (f.cut u) := by
  by_cases g : x.degree.extd u = ⊥
  · rw [g]
    exact bot_le
  obtain ⟨U, r, b⟩ := x.lift (x.degree.extd_ne_bot.mp g)
  obtain ⟨hu, t⟩ := x.recover b r
  rw [x.degree.extd_eq hu]
  exact y.lower (h.hom.map r) (fun i => (b.good i).map (e i).hom) t
    (fun i => ((e i).price_map _).ge)

theorem via_iso (e : ∀ i, x.src i ≅ᵦ y.src i) {f : x.obj ≅ₒ y.obj}
    (h : x.link.relIso y.link (fun i => (e i).fiber) f) (u : x.obj.Cut) :
    y.degree.extd (f.cut u) = x.degree.extd u := by
  refine le_antisymm ?_ (x.le_iso y e h u)
  simpa only [Iso.symm_cut_cut] using y.le_iso x (fun i => (e i).symm) h.symm (f.cut u)

/-- Degree addition on rectangles. Regularity on a rectangle implies
both projections regular by the regular-image property for projections;
in that case we can simply pair two recovering families. -/
theorem extd_prod (u : x.obj.Cut) (v : y.obj.Cut) :
    (x.prod y).degree.extd (u.prod v) = x.degree.extd u + y.degree.extd v := by
  by_cases h : x.degree.extd u + y.degree.extd v = ⊥
  · rw [h]
    by_contra g
    apply (WithBot.add_ne_bot.mpr ?_) h
    have h₀ := (x.prod y).degree.extd_ne_bot.mp g
    constructor
    · rw [Degree.extd_ne_bot]
      simpa using (x.prod y).reg_map x (fun i => (x.src i).fst (y.src i))
        (x.link.rel_fst y.link) h₀
    · rw [Degree.extd_ne_bot]
      simpa using (x.prod y).reg_map y (fun i => (x.src i).snd (y.src i))
        (x.link.rel_snd y.link) h₀
  rw [← ne_eq, WithBot.add_ne_bot, Degree.extd_ne_bot, Degree.extd_ne_bot] at h
  obtain ⟨U, r, a⟩ := x.lift h.1
  obtain ⟨V, t, b⟩ := y.lift h.2
  obtain ⟨hp, k⟩ := (x.prod y).recover (a.prod s.stable b) (r.prod t)
  rw [Degree.extd_eq _ hp, Degree.extd_eq _ h.1, Degree.extd_eq _ h.2, ← WithBot.coe_add]
  refine congrArg _ (tendsto_nhds_unique k ?_)
  exact ((x.recover a r).2.add (y.recover b t).2).congr fun i =>
    ((x.src i).price_prod (y.src i) (a.good i) (b.good i)).symm

theorem extd_graph (f : ∀ i, x.src i ⟶ᵦ y.src i) {g : x.obj ⟶ₒ y.obj}
    (h : x.link.relHom y.link (fun i => (f i).fiber) g) :
    (x.prod y).degree.extd g.graph = x.degree.extd ⊤ := by
  have b := BalancedCut.graph s.stable x.ui y.ui f
  obtain ⟨hp, k⟩ := (x.prod y).recover b h.graph
  obtain ⟨ht, t⟩ := x.recover (.top s.stable x.ui) x.link.rel_top
  rw [Degree.extd_eq _ hp, Degree.extd_eq _ ht]
  refine congrArg _ (tendsto_nhds_unique k (t.congr fun i => ?_))
  have e := ((x.src i).integral_iff_graph (y.src i) _).mp (f i).integral
  rw [(b.good i).deg_eq, WithBot.coe_eq_coe] at e
  exact (x.src i).price_top.trans e.symm

end Symbol

@[implicit_reducible] def palette : Palette s.G where
  Expr := s.Symbol
  obj := Symbol.obj
  pair := Symbol.prod
  pairIso _ _ := Iso.refl _

def bSwap {A : AC} (X Y : A.Bundle) : X ×ᵦ Y ≅ᵦ Y ×ᵦ X where
  obj := prodComm _ _
  fiber := prodComm _ _
  comm := X.link.rel_prodComm Y.link

def bAssoc {A : AC} (X Y Z : A.Bundle) :
    (X ×ᵦ Y) ×ᵦ Z ≅ᵦ X ×ᵦ (Y ×ᵦ Z) where
  obj := prodAssoc ..
  fiber := prodAssoc ..
  comm := X.link.rel_prodAssoc Y.link Z.link

@[implicit_reducible] def chart : Chart s.palette where
  d := Symbol.degree
  add x y u v := by
    change (x.prod y).degree.extd ((Iso.refl _).symm.cut (u.prod v)) = _
    rw [Iso.symm_refl, Iso.cut_refl]
    exact x.extd_prod y u v
  diag x := by
    change (x.prod x).degree.extd ((Iso.refl _).symm.cut _) = _
    rw [Iso.symm_refl, Iso.cut_refl]
    exact x.extd_graph x (fun i => (x.src i).id) x.link.rel_id
  swap x y := by
    rw [Palette.swapIso, show (s.palette.pairIso y x).symm = Iso.refl _ by
      exact Iso.symm_refl _]
    exact (x.prod y).via_iso (y.prod x)
      (fun i => bSwap (x.src i) (y.src i))
      (x.link.rel_prodComm y.link)
  assoc x y z := by
    rw [Palette.assocIso, show (s.palette.pairIso y z).symm = Iso.refl _ by
      exact Iso.symm_refl _, show (s.palette.pairIso x _).symm = Iso.refl _ by
      exact Iso.symm_refl _]
    exact ((x.prod y).prod z).via_iso (x.prod (y.prod z))
      (fun i => bAssoc (x.src i) (y.src i) (z.src i))
      (x.link.rel_prodAssoc y.link z.link)

theorem closed : s.chart.Closed :=
  fun x => x.relax.closed

theorem integral (x y : s.Symbol) (f : ∀ i, x.src i ⟶ᵦ y.src i) {g : x.obj ⟶ₒ y.obj}
    (h : x.link.relHom y.link (fun i => (f i).fiber) g) : s.chart.Integral x y g := by
  change (x.prod y).degree.extd ((Iso.refl _).symm.cut g.graph) = _
  rw [Iso.symm_refl, Iso.cut_refl]
  exact x.extd_graph y f h

theorem isom (x y : s.Symbol) (e : ∀ i, x.src i ≅ᵦ y.src i) {f : x.obj ≅ₒ y.obj}
    (h : x.link.relIso y.link (fun i => (e i).fiber) f) : s.chart.Isom x y f :=
  ⟨s.integral x y (fun i => (e i).hom) h.hom, s.integral y x (fun i => (e i).symm.hom) h.symm.hom⟩

def root (X : ∀ j, (s.a j).Bundle)
    (h : UI s.u (fun i => X (s.e i))) : s.Symbol :=
  ⟨X, h, _, s.P.root (s.admG h.bdd_rank)⟩

theorem has (X : ∀ i, (s.A i).Bundle) (h : UI s.u X) :
    ∃ x : s.Symbol, x.src = X := by
  obtain ⟨Y, rfl⟩ := (Equiv.piCongrLeft' (fun j => (s.a j).Bundle) s.e.symm).surjective X
  exact ⟨s.root Y h, rfl⟩

theorem small : s.chart.EssSmall := by
  choose J W h using fun j => (s.a j).bundle_skeleton
  let K := {k : ∀ j, J j // UI s.u (fun i => W (s.e i) (k (s.e i)))}
  let z (k : K) := s.root (fun j => W j (k.val j)) k.property
  refine ⟨K, z, fun y => ?_⟩
  choose k hk using fun j => h j (y.fin j)
  let e (i) := (hk (s.e i)).some
  let i : K := ⟨k, s.stable.iso y.ui e⟩
  exact ⟨i, _, s.isom (z i) y (fun j => (e j).symm) ((z i).link.rel_mapIso y.link _)⟩

/-!
## Tensor grid

Apply the envelope theorem to the chart of symbols. For the input
grid rule, we can recover any regular cut on a symbol by a balanced
family. Tensor and cross preserve balance; thus their prices converge.
-/

@[implicit_reducible] def warp : s.palette.Warp s.palette s.palette where
  obj := Symbol.tens
  iso _ _ := Iso.refl _

@[implicit_reducible] def data : s.palette.TensorData where
  unit := s.unit
  unitIso := Iso.refl _
  mul := s.warp

theorem warp_iso (x y : s.Symbol) : s.data.mul.iso x y = Iso.refl _ := rfl
theorem pair_iso (x y : s.Symbol) : s.palette.pairIso x y = Iso.refl _ := rfl
theorem unit_iso : s.data.unitIso = Iso.refl _ := rfl

namespace Symbol

variable {s} (x y z : s.Symbol)

theorem tendsto_len {U : ∀ i, (x.src i).Cut} {u : x.obj.Cut}
    (h : x.link.relCut U u) : Tendsto (fun i => len (U i)) s.u (𝓝 (len u)) := by
  simpa only [Pi.one_apply, one_mul] using s.ultra.tendsto_len h

theorem grid : (x.obj.rect y.obj).Grid x.degree y.degree (x.tens y).degree where
  reg_box hu hv := by
    obtain ⟨_, r, a⟩ := x.lift hu
    obtain ⟨_, t, b⟩ := y.lift hv
    exact ((x.tens y).recover (a.tens s.stable b) (r.tens t)).1
  d_box hu hv := by
    obtain ⟨_, r, a⟩ := x.lift hu
    obtain ⟨_, t, b⟩ := y.lift hv
    refine tendsto_nhds_unique ((x.tens y).recover (a.tens s.stable b) (r.tens t)).2 ?_
    exact (((x.recover a r).2.mul (y.tendsto_len t)).add
      ((x.tendsto_len r).mul (y.recover b t).2)).congr fun i =>
        ((x.src i).price_tens (y.src i) (a.good i) (b.good i)).symm
  d_cross hu hv := by
    obtain ⟨_, r, a⟩ := x.lift hu
    obtain ⟨_, t, b⟩ := y.lift hv
    have l := ((x.tens y).recover (a.tens s.stable (.top s.stable y.ui))
      (r.tens y.link.rel_top)).2
    have m := ((x.tens y).recover (.tens s.stable (.top s.stable x.ui) b)
      (x.link.rel_top.tens t)).2
    have k := ((x.tens y).recover (a.tens s.stable b) (r.tens t)).2
    refine tendsto_nhds_unique ((x.tens y).recover (a.cross s.stable b) (r.cross t)).2 ?_
    exact ((l.add m).sub k).congr fun i =>
      ((x.src i).price_cross (y.src i) (a.good i) (b.good i)).symm

end Symbol

theorem coherent : s.data.Coherent s.chart where
  assoc x y z := by
    simp only [Palette.TensorData.assocIso, warp_iso, Iso.refl_tens_refl,
      Iso.refl_trans, Iso.symm_refl, Iso.trans_refl]
    refine s.isom _ _ (fun i => Bundle.assoc (x.src i) (y.src i) (z.src i)) ?_
    exact x.link.rel_assoc y.link z.link
  braid x y := by
    simp only [Palette.TensorData.braidIso, warp_iso, Iso.symm_refl, Iso.refl_trans]
    refine s.isom _ _ (fun i => Bundle.braid (x.src i) (y.src i)) ?_
    exact x.link.rel_braid y.link
  unitLeft x := by
    erw [Palette.TensorData.unitLeftIso, warp_iso, unit_iso,
      Iso.refl_trans, Iso.refl_tens_refl, Iso.refl_trans]
    refine s.isom _ _ (fun i => Bundle.unitLeft (x.src i)) ?_
    exact x.link.rel_unitLeft
  unitRight x := by
    erw [Palette.TensorData.unitRightIso, warp_iso, unit_iso,
      Iso.refl_trans, Iso.refl_tens_refl, Iso.refl_trans]
    refine s.isom _ _ (fun i => Bundle.unitRight (x.src i)) ?_
    exact x.link.rel_unitRight

theorem distL (x y z : s.Symbol) :
    s.data.mul.distL x y z = prodTens x.obj y.obj z.obj := by
  refine Iso.ext fun a => ?_
  rw [Palette.Warp.distL_apply]
  simp only [Palette.pack, Palette.Warp.map, warp_iso, pair_iso, Iso.symm_refl]
  rfl

theorem distR (x y z : s.Symbol) :
    s.data.mul.distR x y z = tensProd x.obj y.obj z.obj := by
  refine Iso.ext fun a => ?_
  rw [Palette.Warp.distR_apply]
  simp only [Palette.pack, Palette.Warp.map, warp_iso, pair_iso, Iso.symm_refl]
  rfl

theorem valid : s.data.Valid s.chart where
  toCoherent := s.coherent
  warp := {
    grid x y := by
      erw [Palette.Warp.rect, warp_iso, Palette.Warp.strict_rect_aux]
      exact x.grid y
    distL x y z := by
      rw [s.distL]
      refine ((x.prod y).tens z).via_iso ((x.tens z).prod (y.tens z))
        (fun i => Bundle.prodTens (x.src i) (y.src i) (z.src i)) ?_
      exact ((x.link.rel_fst y.link).tens z.link.rel_id).prod
        ((x.link.rel_snd y.link).tens z.link.rel_id)
    distR x y z := by
      rw [s.distR]
      refine (x.tens (y.prod z)).via_iso ((x.tens y).prod (x.tens z))
        (fun i => Bundle.tensProd (x.src i) (y.src i) (z.src i)) ?_
      exact (x.link.rel_id.tens (y.link.rel_fst z.link)).prod
        (x.link.rel_id.tens (y.link.rel_snd z.link))
  }

/-!
## Using the envelope

The envelope gives a realization in the resulting AC of the symbols.
Use this to get bundle-level prototype transport (Proto).
Upgrade to a transport by the enhancement theorem.

Every bundle in the envelope is an interval of a realization bundle.
So we can apply the `isLimit_of_generates` criterion (Prices).
That uses recovery on a linked bundle to lift any regular cut, getting
linked saturated intervals, hence the set of lifted bundles (which already
includes all realizations of symbols) is interval-closed up to isomorphism.
-/

structure Outcome where
  over : AC.Over s.G
  tens : over.Tensor
  R : Envelope.Realization over.toAC s.chart
  realize : letI := @TensorOver.toTensor over.toAC s.tensorG tens; R.Tensor s.data
  generates : R.Generates

namespace Outcome

variable {s} (r : Outcome s)

@[implicit_reducible] def B := r.over.toAC

instance : r.B.Tensor := @TensorOver.toTensor r.over.toAC s.tensorG r.tens

@[implicit_reducible] def bundle (x : s.Symbol) : r.B.Bundle :=
  r.R.bundle x

/-- The symbol bundles pass; so do isomorphic bundles. -/
inductive Pass :
    (X : ∀ i, (s.A i).Bundle) → (b : r.B.Bundle) →
    s.P.Link (fun i => (X i).fiber) b.fiber → Prop where
| mk (x : s.Symbol) (b : r.B.Bundle)
    (l : s.P.Link (fun i => (x.src i).fiber) b.fiber)
    (e : r.bundle x ≅ᵦ b)
    (h : x.link.relHom l (fun i => (x.src i).fiber.id) e.fiber.hom) :
    Pass x.src b l

theorem pass (x : s.Symbol) : r.Pass x.src (r.bundle x) x.link :=
  .mk x _ _ (.refl _) x.link.rel_id

theorem law (x : s.Symbol) : LawLim s.u x.src (r.bundle x) x.link.cut := by
  apply lawLim_of_weakLim
  have e : (r.bundle x).D = x.degree := Degree.extd_ext _ _ (r.R.deg x)
  rw [e]
  exact x.weakLim

def proto : Proto s.u s.A r.B where
  stable := s.stable
  G := s.P
  exactG := s.ex
  monoidalG := s.mon
  limit := s.ultra.toLimit
  admG := s.admG
  pass := r.Pass
  ui := by
    rintro _ _ _ ⟨x, _⟩
    exact x.ui
  has {X} h := by
    obtain ⟨x, rfl⟩ := s.has X h
    exact ⟨_, _, r.pass x⟩
  unit := by
    let : r.over.toAC.Tensor := inferInstanceAs r.B.Tensor
    let e : r.bundle s.unit ≅ᵦ r.B.unit := r.realize.unitIso
    exact .mk s.unit _ _ e s.P.unitLink.rel_id
  prod := by
    rintro _ _ _ _ _ _ ⟨x, _, _, e, h⟩ ⟨y, _, _, f, k⟩
    let i : r.bundle (x.prod y) ≅ᵦ r.bundle x ×ᵦ r.bundle y := r.R.pairIso x y
    exact .mk (x.prod y) _ _ (i.trans (e.prod f)) (h.prodMap k)
  tens := by
    rintro _ _ _ _ _ _ ⟨x, _, _, e, h⟩ ⟨y, _, _, f, k⟩
    let : r.over.toAC.Tensor := inferInstanceAs r.B.Tensor
    let i : r.bundle (x.tens y) ≅ᵦ r.bundle x ⊗ᵦ r.bundle y := r.realize.tensIso x y
    refine .mk (x.tens y) _ _ (i.trans (e.tens f)) ?_
    exact (h.tens k).congr (fun _ => id_tens_id _ _)
  penalized := by
    rintro _ b l ⟨x, _, _, e, h⟩
    refine (r.law x).iso e fun U => ?_
    exact (h.map (x.link.rel_cut U)).congr_eq (l.rel_cut U) (fun i => Hom.id_map _)

theorem done (h : r.proto.Enhancement) : h.transport.IsLimit :=
  h.transport.isLimit_of_generates s.ultra r.generates (fun x => ⟨_, ⟨h.link (r.pass x)⟩⟩)

end Outcome

theorem unit_injective (n : ℕ) : Injective ((n + 1) • s.G.unit.id) := by
  have h (k : ℕ) : s.P.unitLink.relHom s.P.unitLink
      (fun i => k • (s.A i).G.unit.id) (k • s.G.unit.id) := by
    induction k with
    | zero => simpa only [zero_smul] using s.P.unitLink.rel_zero s.P.unitLink
    | succ k ih => simpa only [succ_nsmul] using ih.add s.P.unitLink.rel_id
  exact (h (n + 1)).injective fun _ => Tensor.unit_injective n

theorem exists_transport [s.G.Bounded] [Envelope.BuildGap] :
    ∃ (B : AC) (_ : B.Tensor) (P : Transport s.u s.A B), P.IsLimit := by
  obtain ⟨a, R, g, t, v⟩ :=
    s.chart.realize_tensor s.small s.closed s.unit_injective s.valid
  let r : s.Outcome := ⟨a, t, R, v, g⟩
  obtain ⟨h⟩ := r.proto.enhance
  exact ⟨_, _, _, r.done h⟩

end Setup

/-!
## Existence
-/

theorem build [Envelope.BuildGap] [Small.{1} ι]
    (u : Ultrafilter ι) [UFree u]
    {κ : Type 1} (e : ι ≃ κ) (a : κ → AC)
    [∀ i, (a i).Tensor] [∀ i, (a i).Conv] :
    ∃ (B : AC) (_ : B.Tensor) (P : Transport u (fun i => a (e i)) B), P.IsLimit := by
  obtain ⟨G, hb, _, P, he, hu⟩ := Stage.Transport.exists_ultra (fun i => (a (e i)).G) u
  obtain ⟨t, ⟨m⟩, hv⟩ := hu.exists_tensor
  let s : Setup ι := {
    u, κ, e, a
    stable := uiStable _ _
    G
    full := hu.full
    flat := hu.presents.tensorFlat
    P
    ultra := hu
  }
  have : s.G.Bounded := hb
  exact s.exists_transport

public theorem upgrade : UpgradeAPI where
  upgrade := Proto.enhance
  isLimit_of_lift P _ h l := P.isLimit_of_surj h l

public theorem limit [Envelope.BuildGap] : LimitAPI where
  conv P := conv_of_onto P
  conv_one P := conv_of_onto P
  tilted P := tilted_of_onto P
  tilted_one P := tilted_of_onto P
  exists_limit u _ A _ _ := build u Equiv.ulift.symm (fun i => A i.down)
  exists_limit_one u _ A _ _ := build u (Equiv.refl _) A

end OAI.NumberTheory.BSD.AC.Transport.LimitConstruction
