module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Panel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.RepDay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GraphTools
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Stack


/-!
## Required rank laws for a panel

`Fuel` is a hypothesis; we'll prove it by the mean Euler formula
below.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Global
open P2 hiding Cell

variable {C : Context} {d d' : Type} [Fintype d] [LinearOrder d] [Fintype d'] [LinearOrder d']

namespace Panel

variable (p : Panel C d)

/-- Pull plain address back to the leg sheaf at leg zero. -/
abbrev here (x : Address d) : Local d :=
  seat d (LegTwist.plain x.D)

abbrev ambient (g : Glass C.R) (x : Address d) :=
  p.W.XG g (fun _ => x.w)

abbrev stalk (g : Glass C.R) (x : Address d) :=
  (Γ (p.ambient g x)).obj (here x)

/-- AQ observation of a plain address. -/
abbrev ticket (x : Address d) : Obj p.M :=
  (Obj.change p.dest).obj (p.stalk (Glass.rat _) x)

abbrev Shadows (x : Address d) (X : p.M) := RepBy (p.ticket x) X

variable {x : Address d}

lemma conc (hx : x.Room C.model.cost) (g : Glass C.R) :
    Concentrated (p.ambient g x) (here x) :=
  (p.W.frameG g (p.valid x.w) (here x).leg).toInertia.inZero (by
    apply (hx.wide.const _).mono
    refine le_trans (p.bound x.w (LegTwist.plain x.D)) ?_
    intro i j
    change (desk C Set.univ).tax _ _ _ ≤ _
    simp [Desk.tax, desk])

lemma stalk_rep (hx : x.Room C.model.cost) (g : Glass C.R) :
    (reps _).essImage (p.stalk g x) :=
  (p.W.isPMatG g (p.valid x.w)).repr (p.conc hx g)

lemma ticket_rep (hx : x.Room C.model.cost) : (reps _).essImage (p.ticket x) := by
  obtain ⟨_, ⟨r⟩⟩ := RepBy.exists_repBy (p.stalk_rep hx (Glass.rat _))
  exact (r.change p.dest).represented

abbrev image := MatP.prolong p.R.subtype

abbrev pair (q : Panel C d') (h : Disjoint p.B.s q.B.s) :=
  MatP.prod p.R.subtype q.R.subtype
    (fun x y => (Glass.rat C.R).live.commute h x.1 x.2 y.1 y.2)

end Panel

open Filter Topology

variable (C)

/-- Numerical law for panels, all axes. -/
structure Fuel (μ : MatP C.R.AQ → ℝ) where
  val {I : Type} [Fintype I] [LinearOrder I] : Address I → ℝ
  scale {I : Type} [Fintype I] [LinearOrder I] (x : Address I) (q : P3.Global.Cell I) :
    val (x.place C.R.b q) = q.vol * val x
  press {I : Type} [Fintype I] [LinearOrder I] {p : Pillow I} {x}
      (h : p.Fits C.R.b x.D) :
    Tendsto (fun t => val (p.press C.R.b x t)) (𝓝 0) (𝓝 (val x))
  measure {I : Type} [Fintype I] [LinearOrder I] (p : Panel C I)
    {x : Address I} (h : x.Room C.model.cost) {X : p.M} (r : p.Shadows x X) :
    μ (p.image.obj X) = val x
  product {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (p : Panel C I) (q : Panel C J) (h : Disjoint p.B.s q.B.s)
    {x : Address I} {y : Address J} (hx : x.Room C.model.cost) (hy : y.Room C.model.cost)
    {X : p.M} {Y : q.M} (r : p.Shadows x X) (s : q.Shadows y Y) :
    μ (p.pair q h X Y) = μ (p.image.obj X) * μ (q.image.obj Y)

end BSD.P4.Motion

end


@[expose] public noncomputable section

namespace BSD.P4.Motion
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Probe Log P3.Global
attribute [local instance] Abelian.hasFiniteBiproducts

structure Mark (R : Realization) where
  A : Finset ℝ
  U : R.sat.C
  test : P3.Mask.Test R A U

variable {R : Realization} {E : Type*} [Category* E] [Abelian E]

abbrev reduced (W : RObj R.AQ E) : RObj R.A E := W.res (Glass.rat R).map.f
abbrev Mark.nom (t : Mark R) : (R.Wmod 0).over t.U ⟶ (R.Wmod 0).over t.U :=
  t.test.nom
abbrev Mark.twirl (t : Mark R) :=
  (R.gaugeUnit t.U 0).hom ≫ t.nom ≫ (R.gaugeUnit t.U 0).inv

structure Drive (W : RObj R.AQ E) (t : Mark R) where
  a : Action.{1, 0} W.X
  slope : a.slope = t.test.band.slope.lo
  read : SliceR t.U ⥤ a.D
  [add : read.Additive]
  dial : R.gauge t.U 0 ⋙ read ≅ Raw.toMatP _ ⋙ (reduced W).evalP ⋙ a.F
  wind :
    read.map t.twirl ≫ dial.hom.app (Raw.unit _) ≫ a.F.map (reduced W).evalPUnit.hom =
      dial.hom.app (Raw.unit _) ≫ a.F.map (reduced W).evalPUnit.hom ≫ a.f

attribute [instance] Drive.add

/-- Realization interface for arithmetic motions. -/
structure Loom (C : Context) where
  E : Type 1
  [cat : SmallCategory E]
  [ab : Abelian E]
  [bip : HasFiniteBiproducts E]
  W : RObj C.R.AQ E
  r : Len E ℝ
  fuel : Fuel C (fun X => r (W.evalP.obj X))
  drive : ∀ t, Drive W t

attribute [instance] Loom.cat Loom.ab Loom.bip

variable {C : Context} (L : Loom C) {d : Type} [Fintype d] [LinearOrder d] (p : Panel C d)

abbrev masks {R : Realization} {W : RObj R.AQ E} (d : ∀ t, Drive W t) :
    Masks.{1, 0, 0} W.X where
  Test := Mark R
  band t := t.test.band
  active t i := i ∈ t.A
  a t := (d t).a
  slope t := (d t).slope

namespace Loom

abbrev M := masks L.drive

abbrev raw : RObj p.R L.E := L.W.res p.R.subtype

abbrev deck : Station (L.raw p) L.M L.r d := ⟨fun i => realAxis (p.B.k i)⟩

abbrev Move := (L.deck p).Move

end Loom

end BSD.P4.Motion

end

/-!
## Pricing mobile cuts

Establish `Fuel` at the global arithmetic length. Multiplicativity
across panels comes from **stacking** the two documents before
passing through the coefficient realization. Thus no separate
multiplicativity axiom on the live rings is needed (and in particular
no multiplicativity test on arbitrary, not necessarily geometric,
idempotents). Unconditionally here assuming a test function returning
the arithmetic rank on integral raw matrices.
-/

noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Log
open Filter Topology GM LegTwist

namespace PriceProof

variable {I : Type}

lemma tree (D : Plain I) (h : Sparse D.seam) :
    D.graph.IsAcyclic := by
  rcases h.shape with h|⟨i, j, _, h⟩
  · have e : D.graph = ⊥ := by
      ext
      simp [h]
    simp [e]
  · apply isAcyclic_of_star (i := i)
    intro u v huv
    by_contra! n
    classical
    simp [h, SeamTuple.pair_apply, n.1, n.2] at huv

variable {d d' : Type} [Fintype d] [LinearOrder d] [Fintype d'] [LinearOrder d']

def price (b : ℝ) (x : Address d) :=
  GM.val b (Letter.mean default) x.w (plain x.D)

omit [LinearOrder d] in
lemma place (b : ℝ) (x : Address d) (q : P3.Global.Cell d) :
    price b (x.place b q) = q.vol * price b x :=
  val_scale b _ _ _ q.side_pos _ (fun i => plant_width b q x.D i)
    (plant_seam b q x.D) (by simp)

lemma press {b} {p : Pillow d} {x : Address d} (h : p.Fits b x.D) :
    Tendsto (fun t => price b (p.press b x t)) (𝓝 0) (𝓝 (price b x)) := by
  let f := p.press b x
  have e : f 0 = x := Pillow.press_zero ..
  let A : ℝ → Matrix d d ℝ := fun t =>
    GM.mat (Letter.mean default) (f t).w (plain (f t).D)
  have hA : ContinuousAt A 0 := by
    refine continuousAt_pi.mpr (fun i => continuousAt_pi.mpr (fun j => ?_))
    obtain rfl | n := eq_or_ne i j
    · simp only [A, GM.diag]
      refine ((Pillow.continuous_width ..).continuousAt.add ?_).add continuousAt_const
      unfold ContinuousAt
      simp only [e]
      exact Pillow.offset_tends ..
    · simp only [A, GM.off _ _ _ n]
      simp [f, h.seam_radius, Seam.rrEnergy_eq]
      have := Pillow.continuous_radius x
      fun_prop
  have hdet : ContinuousAt (fun t => (A t).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp hA
  have hp : ContinuousAt (fun t => price b (f t)) 0 := by
    simp only [price, val_eq]
    exact (continuousAt_const (y := (Fintype.card x.w.ι : ℝ)) |>.mul hdet).div_const _
  simpa only [ContinuousAt, e] using hp

variable {C : Context}

abbrev Pass (μ : MatP C.R.AQ → ℝ) :=
  ∀ {X Y : MatP C.R.AQ}, (X ≅ Y) → μ X = μ Y

abbrev mark (C : Context) : Raw C.R.A ⥤ MatP C.R.AQ :=
  (Glass.rat C.R).push ⋙ Raw.toMatP _

abbrev Reads (μ : MatP C.R.AQ → ℝ) :=
  ∀ v, μ ((mark C).obj v) = C.R.rankA.raw (𝟙 v)

variable (p : Panel C d) (q : Panel C d') (h : Disjoint p.B.s q.B.s)

section

variable {p} {x : Address d} (hx : x.Room C.model.cost)

abbrev call (p : Panel C d) : p.W.vp ⥤ p.M :=
  (Glass.rat C.R).pushVP p.W ⋙ p.dest

lemma after_call :
    call p ⋙ p.image = VP.eval () ⋙ mark C := rfl

structure Slip (p : Panel C d) (x : Address d) where
  v : p.W.vp
  rep : RepBy (p.stalk (.clear _) x) v

include hx in
lemma getSlip : Nonempty (Slip p x) := by
  obtain ⟨_, ⟨r⟩⟩ := RepBy.exists_repBy (p.stalk_rep hx (.clear _))
  exact ⟨⟨_, r⟩⟩

variable (s : Slip p x)

abbrev Slip.base := (call p).obj s.v

lemma iso {X : p.M} (r : p.Shadows x X) :
    Nonempty (X ≅ s.base) := by
  refine ⟨r.cmp ?_⟩
  let g := Glass.rat C.R
  let r' : RepBy (p.stalk g x) ((g.pushVP p.W).obj s.v) :=
    ⟨((p.W.pushX g _).app (Panel.here x)).symm ≪≫ (s.rep.change _).iso⟩
  exact r'.change p.dest

lemma base_eq :
    p.image.obj s.base = (mark C).obj (s.v.raw ()) :=
  congrArg (fun g => g.obj s.v) after_call

include hx in
lemma rankA :
    C.R.rankA.raw (𝟙 (s.v.raw ())) = price C.R.b x :=
  WX.rank_formula (p.valid x.w) (p.conc hx _) () (tree _ hx.sparse)
    (s.rep.change (VP.eval ())) default

include hx in
lemma readout {μ : MatP C.R.AQ → ℝ} (π : Pass μ) (w : Reads μ) {X}
    (r : p.Shadows x X) : μ (p.image.obj X) = price C.R.b x := by
  obtain ⟨s⟩ := getSlip (p := p) hx
  rw [π (p.image.mapIso (iso s r).some), base_eq s, w]
  exact rankA hx s

end

include h

def keys : d ⊕ d' ↪ ℝ where
  toFun := Sum.elim p.B.k q.B.k
  inj' := by
    rintro (i | j) (i' | j') e
    · exact congrArg _ (p.B.k.injective e)
    · change p.B.k i = q.B.k j' at e
      exact False.elim (Set.disjoint_left.mp h (p.B.mem i) (e.symm ▸ q.B.mem j'))
    · change q.B.k j = p.B.k i' at e
      exact False.elim (Set.disjoint_left.mp h (p.B.mem i') (e ▸ q.B.mem j))
    · exact congrArg _ (q.B.k.injective e)

@[instance_reducible] def peak : WX C where
  α := Unit
  I := d ⊕ d'
  ord := LinearOrder.lift' (keys p q h) (keys p q h).injective
  b := budget
  B _ := ⟨keys p q h, Set.univ, fun _ => trivial⟩
  allows _ := ⟨by
    rintro (i | j)
    · exact p.allowed.mem i
    · exact q.allowed.mem j,
    fun _ => Set.subset_univ _⟩

abbrev left : (peak p q h).Limb :=
  ⟨d, p.W.B, p.W.allows, .inl, fun _ => ⟨Set.subset_univ _, fun _ => rfl⟩⟩

abbrev right : (peak p q h).Limb :=
  ⟨d', q.W.B, q.W.allows, .inr, fun _ => ⟨Set.subset_univ _, fun _ => rfl⟩⟩

lemma apart : (left p q h).Apart (right p q h) := fun _ => h

variable {p q} {x : Address d} {y : Address d'}
variable (s : Slip p x) (t : Slip q y)

open Panel

abbrev twin : (peak p q h).vp := (apart p q h).tensor.obj s.v t.v

lemma twin_rank (hx : x.Room C.model.cost) (hy : y.Room C.model.cost) :
    C.R.rankA.raw (𝟙 ((twin h s t).raw ())) = price C.R.b x * price C.R.b y := by
  let W := peak p q h
  let L := left p q h
  let M := right p q h
  let D := L.joinMap M (here x) (here y)
  have e : D.eval () = sumTwist C.R.ref (plain x.D) (plain y.D) := by
    unfold D
    rw [WX.Limb.joinMap_apply, eval_boxplus, WX.Step.tm_eval, WX.Step.tm_eval]
    rfl
  have hd : (D.eval ()).twist.graph.IsAcyclic := by
    rw [e]
    exact acyclic_sum _ (tree _ hx.sparse) (tree _ hy.sparse)
  let w := L.joinWord M (fun _ => x.w) (fun _ => y.w)
  have hw : W.Valid w := L.valid M (p.valid _) (q.valid _)
  let a := (apart p q h).chart (p.valid x.w) (q.valid y.w) rfl
  have hc : Concentrated (W.XG (.clear _) w) D :=
    a.conc (p.conc hx _) (q.conc hy _)
  let r : RepBy ((Γ (W.XG (.clear _) w)).obj D) (twin h s t) :=
    ⟨(a.app _ _).symm ≪≫ (s.rep.day t.rep _).iso⟩
  refine (WX.rank_formula hw hc () hd (r.change (VP.eval ())) default).trans ?_
  rw [e]
  exact val_sum ..

lemma twin_stamp :
    (mark C).obj ((twin h s t).raw ()) = p.pair q h s.base t.base := by
  refine Idempotents.Karoubi.ext rfl ?_
  refine (Category.comp_id _).trans
    (Eq.trans ?_ (Category.id_comp (p.pair q h s.base t.base).p).symm)
  refine Mat.hom_ext (Matrix.ext (fun i j => ?_))
  exact map_mul (Glass.rat C.R).f ((s.v.raw ()).proj i.1 j.1) ((t.v.raw ()).proj i.2 j.2)

lemma product (hx : x.Room C.model.cost) (hy : y.Room C.model.cost)
    {μ : MatP C.R.AQ → ℝ} (π : Pass μ) (w : Reads μ) {X Y}
    (r : p.Shadows x X) (z : q.Shadows y Y) :
    μ (p.pair q h X Y) = μ (p.image.obj X) * μ (q.image.obj Y) := by
  obtain ⟨s⟩ := getSlip (p := p) hx
  obtain ⟨t⟩ := getSlip (p := q) hy
  let i : p.pair q h X Y ≅ p.pair q h s.base t.base :=
    (MatP.uncurry p.R.subtype q.R.subtype
      (fun x y => (Glass.rat C.R).live.commute h x.1 x.2 y.1 y.2)).mapIso
      (Iso.prod (iso s r).some (iso t z).some)
  rw [π i, ← twin_stamp, w, twin_rank _ _ _ hx hy,
    readout hx π w r, readout hy π w z]

end PriceProof

open PriceProof

public theorem fuel {C : Context} (μ : MatP C.R.AQ → ℝ)
    (π : ∀ {X Y}, (X ≅ Y) → μ X = μ Y)
    (w : ∀ v, μ ((Raw.toMatP _).obj ((Glass.rat C.R).push.obj v)) =
      C.R.rankA.raw (𝟙 v)) :
    Nonempty (Fuel C μ) :=
  ⟨{ val := price C.R.b
     scale := place C.R.b
     press := press
     measure := fun _ _ hx _ r => readout hx π w r
     product := fun _ _ h _ _ hx hy _ _ r s => product h hx hy π w r s }⟩

end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
