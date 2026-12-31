module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Surf

/-!
# Horizon: step of horizontal stock, on a double spool

Two indexing levels: a new row, and the (fixed) angle.
Thus a passive wire projects for **each** row to an actual stage wire.
The active system is an ultralimit over both levels.

Index frames mentioned in this file are not Years. In applications
we are constructing a transfer out of a *single year* living in
the horizon. That year is to be replaced by a family indexed by
`i`, and `line i` indicates which row to project to. The member
at `i` lives in the stage, with a supplied width.
See `Outlook.gust`; the canonical projection works regardless
of width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open CategoryTheory.Langlands

open Filter WireSys Diagonal
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  (s : Stage σ S) {G : Stock K S} (H : Stock K S)
  {M : Type} (A : UFrame M)

abbrev interval := (_ : M) × s.I

abbrev extent : UFrame (interval s (M := M)) := A.bind fun _ => s.U
abbrev stall := (extent s A).store (fun _ => S)

abbrev thickness : SpoolData s.D.N := s.U.spoolMass fun _ => σ

/-- The double spool. -/
abbrev deck := A.spool fun _ => thickness s
abbrev look (m : M) : TFun (deck s A) s.D.N := A.spoolEval _ m

/-- Projection all the way to horizontal wires, kept tensor-strict. -/
@[instance_reducible]
def readFace (a : interval s (M := M)) : TFun (deck s A) K where
  toAF := (look s A a.1).toAF.seq (s.atAngle a.2).toAF
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

/-- Constant double-spool wires. -/
@[instance_reducible]
def yacht : TFun K (deck s A) where
  obj X := ⟨Ac.piObj fun _ => s.root X, (thickness s).mass (s.root X), .of_forall fun _ => le_rfl⟩
  map f := A.spoolMor _ _ _ fun _ => s.root.map f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

abbrev shoreline (a) := (roof H).pull (readFace s A a)

/-- The surface data of the horizon that we need in order to
project out of it. -/
structure Outlook where
  deckCab : Cabin (deck s A) (stall s A).Region
  cards : UL (extent s A) (fun a => (shoreline s H A a).sys) deckCab.sys

namespace Outlook

variable {s A H}
  (e : Outlook s H A) {I : Type} (U : UFrame I)
  [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  (g : Sky s G H) (line : I → M) {w : I → ℝ} (hw : ∀ i, 0 < w i)

abbrev card (X) := ∀ a, (shoreline s H A a).sys.pred X

@[instance_reducible]
def row {X} (x : card (s := s) (H := H) (A := A) X) (m) :
    ∀ j, (plate s H j).sys.pred (look s A m X) :=
  fun j => x ⟨m,j⟩


abbrev side (i : I) := (radio s.D (hw i)).pull (look s A (line i))

def outflow : e.deckCab.sys.Junction (fun i => (side line hw i).sys) where
  rel p q := ∃ x, e.cards.cls x = p ∧ ∀ i, Surf g (hw i) (row x (line i)) (q i)

/-- Projection out of the horizon to vertical years. -/
@[instance_reducible]
def gust : Gust e.deckCab (side line hw) :=
  ⟨(e.outflow g line hw).saturate U⟩

variable {U g line hw}
  {X : deck s A} (x : card (H := H) X)

theorem gust_rel {q}
    (h : ∀ i, Surf g (hw i) (row x (line i)) (q i)) :
    (e.gust U g line hw).rel (e.cards.cls x) q :=
  Junction.saturate_rel (g := e.outflow ..) ⟨_,rfl,h⟩

theorem gust_rank (hl : Tendsto line U.f A.f) {q : ∀ i, (side line hw i).sys.pred X}
    (h : ∀ i, Surf g (hw i) (row x (line i)) (q i)) :
    Tendsto (fun i => rk (q i)) U.f (𝓝 (rk (e.cards.cls x))) := by
  apply tendsto_nhds.mpr
  intro s' ho hm
  obtain ⟨v,hv,hv',hv''⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hm)
  have ha := A.eventually_bind.mp ((e.cards.tendsto_rk x).eventually hv)
  change ∀ᶠ i in U.f, rk (q i) ∈ s'
  filter_upwards [hl.eventually ha] with i hi
  exact hv'' (hv'.mem_of_tendsto (h i).rank hi)

theorem gust_valid [H.Sound] {t : Tie G H} (hg : g.Laws t)
    (hl : Tendsto line U.f A.f) :
    (e.gust U g line hw).Valid U := by
  apply Junction.Raw.saturate
  exact {
    lifts := by
      intro X p
      obtain ⟨x,rfl⟩ := e.cards.surj p
      choose q h using fun i => exists_surf (hw i) hg (row x (line i))
      exact ⟨q,x,rfl,h⟩
    top := ⟨_,e.cards.cls_top,fun _ => Surf.top⟩
    bot := ⟨_,e.cards.cls_bot,fun _ => Surf.bot⟩
    sup := by
      rintro _ _ _ _ _ ⟨x,rfl,h⟩ ⟨y,rfl,k⟩
      exact ⟨_,e.cards.cls_sup x y,fun i => Surf.sup (h i) (k i)⟩
    inf := by
      rintro _ _ _ _ _ ⟨x,rfl,h⟩ ⟨y,rfl,k⟩
      exact ⟨_,e.cards.cls_inf x y,fun i => Surf.inf (h i) (k i)⟩
    map := by
      rintro _ _ f _ _ ⟨x,rfl,h⟩
      exact ⟨_,e.cards.cls_map f x,fun i => Surf.map (h i) ((look s A _).map f)⟩
    pre := by
      rintro _ _ f _ _ ⟨x,rfl,h⟩
      exact ⟨_,e.cards.cls_pre f x,fun i => Surf.pre (h i) ((look s A _).map f)⟩
    cyl := by
      rintro Y X _ q ⟨x,rfl,h⟩
      refine ⟨_,e.cards.cls_cyl Y x,fun i => ?_⟩
      change Surf _ _ _ ((radio _ _).sys.map (aid _) _)
      rw [(radio _ _).sys.map_aid]
      exact Surf.cyl (h i) (look s A _ Y)
    rank := by
      rintro _ _ _ ⟨x,rfl,h⟩
      exact e.gust_rank x hl h
  }

/-- Representability with support through all-component fixed banks.
(The eventual form would be equivalent by changing outside a large set.) -/
def Buffered : Prop :=
  ∀ {X} (p : e.deckCab.sys.pred X) (r) (_ : S.Bank r),
    e.deckCab.Holds ((extent s A).cls fun _ => r) p →
    ∃ x, e.cards.cls x = p ∧ ∀ a, (shoreline s H A a).Holds r (x a)

theorem gust_guards [H.Sound] {t : Tie G H} (hg : g.Laws t) (ht : t.Laws)
    (he : e.Buffered) (r) (hr : S.Bank r) :
    (e.gust U g line hw).Guards U
      ((extent s A).cls fun _ => r) (fun _ => s.U.cls fun _ => r) := by
  intro X p h
  obtain ⟨x,rfl,hx⟩ := he p r hr h
  choose q hq using fun i => exists_surf (hw i) hg (row x (line i))
  exact ⟨q,e.gust_rel x hq,.of_forall fun i =>
    Surf.support (hw i) hg (hq i) ht (.of_forall fun _ => hx _)⟩

end Outlook

namespace Outlook

variable {s A H} (e : Outlook s H A)

def sample : Gust e.deckCab (shoreline s H A) :=
  ⟨Junction.into e.cards (.id _)⟩

theorem sample_rel {X} (p : e.deckCab.sys.pred X) (x) :
    e.sample.rel p x ↔ e.cards.cls x = p := .rfl

theorem sample_valid : e.sample.Valid (extent s A) :=
  Junction.valid_into ..

theorem sample_guards (he : e.Buffered) (r) (hr : S.Bank r) :
    e.sample.Guards (extent s A)
      ((extent s A).cls fun _ => r) (fun _ => r) := by
  intro X p h
  obtain ⟨x,hx,hs⟩ := he p r hr h
  exact ⟨x,hx,.of_forall hs⟩

@[instance_reducible]
def deckRoot := e.deckCab.pull (yacht s A)

def anchor : (roof H).sys.Emb e.deckRoot.sys where
  app {X} p := e.cards.cls (X := yacht s A X) (fun _ => p)
  app_top := e.cards.cls_top
  app_bot := e.cards.cls_bot
  app_sup {X} p q := e.cards.cls_sup (X := yacht s A X) (fun _ => p) (fun _ => q)
  app_inf {X} p q := e.cards.cls_inf (X := yacht s A X) (fun _ => p) (fun _ => q)
  app_map f p := e.cards.cls_map ((yacht s A).map f) _
  app_pre f p := e.cards.cls_pre ((yacht s A).map f) _
  app_cyl Y X p := by
    change _ = e.deckCab.sys.map (aid _) _
    rw [e.deckCab.sys.map_aid, ← e.cards.cls_cyl]
    refine congrArg e.cards.cls (funext fun _ => ?_)
    exact ((roof H).sys.map_aid ((roof H).sys.ten.cyl Y p)).symm
  rk_app p := by
    exact tendsto_nhds_unique (e.cards.tendsto_rk _) tendsto_const_nhds


theorem anchor_sample {X} (p : (roof H).sys.pred X) :
    e.sample.rel (X := yacht s A X) (e.anchor p) (fun _ => p) :=
  rfl

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  {g : Sky s G H} {t : Tie G H}

theorem anchor_gust (hg : g.Laws t)
    {I : Type} (U : UFrame I) (line : I → M) {w : I → ℝ} (hw : ∀ i, 0 < w i)
    {X} (p : (roof H).sys.pred X) :
    (e.gust U g line hw).rel (X := yacht s A X) (e.anchor p)
      (fun i => (g.w.hor (hw i)).sb p) := by
  refine e.gust_rel (X := yacht s A X) (fun _ => p) (fun i => ?_)
  rw [surf_iff]
  change g.exp.ex.Echoes (X := s.root X) ((g.w.hor (hw i)).sb p)
    (fun _ => (g.w.hor (hw i)).sb p)
  exact (show ∀ q : Sb (s.D.W.eval (w i) (s.root X)), q = g.w.cut (w i) (t.inc.sb p) →
    g.exp.ex.Echoes q (fun _ => q) from by
      rintro _ rfl
      exact (hg.expand_cut (w i) (t.inc.sb p)).symm)
    _ (hg.weather.horizontal (hw i) p)

end Outlook
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
