module
public import OAI.NumberTheory.BSD.C10.Studio.Spec
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
import OAI.NumberTheory.BSD.C10.Outer.Merge
import OAI.NumberTheory.BSD.C10.Stage.SlotVol
import OAI.NumberTheory.BSD.Cat.NVol
import OAI.NumberTheory.BSD.MRP.Approx
import OAI.NumberTheory.BSD.C08.Slot.Canonical
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.C10.Outer.Cylinder
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C10.Outer.Picture

noncomputable section
set_option autoImplicit false

/-!
## Studio preliminaries

* Slots used to weight the sites.
* `Cutout`: abstract test grammar sufficient to represent admissible cuts.
* `stencil_eq`: rewrite the pair formulas at a merged context as combinations
  of single-site tests and a fixed edge.
-/

namespace OAI.NumberTheory.BSD.C10.Studio.Wiring
open ShaFiniteness ShaFiniteness.Stage Slot

variable {C : Stage} [C.Tensor]
variable {I : Type} [Finite I]
variable {A H : I → C.Obj} {S : C.Obj}

/-- Slot combining a family of sections with their `S` slots and weights,
and passing through the exterior `E`. -/
def frame (p : ∀ i, Slot (A i ⊗ₒ S) (H i)) (E : C.Obj) :
    Slot (Obj.tensor A ⊗ₒ Obj.tensor (fun _ : I => S) ⊗ₒ E)
         (Obj.tensor H ⊗ₒ E) :=
  (((tensor p).comp (iso (Obj.tensorTens A _).symm)).tens (.id E)).comp
    (iso (Obj.assoc _ _ _).symm)

/-- Similar slot combining exactly two sections. -/
def duo {a h : Bool → C.Obj} (p : ∀ j, Slot (a j ⊗ₒ S) (h j)) :
    Slot (Obj.tensor a ⊗ₒ S ⊗ₒ S) (h false ⊗ₒ h true) :=
  ((p false).tens (p true)).comp <|
    (iso (Obj.interchange _ _ _ _)).comp <|
      (iso (Obj.tensorBool a)).tens (.id _)

variable [Core C]

section frame
variable (p : ∀ i, Slot (A i ⊗ₒ S) (H i)) (E : C.Obj)

theorem frame_S (i : I) :
    (frame p E).comp ((right _ _).comp ((left _ _).comp
        (single (fun _ => S) i))) =
      (left _ _).comp ((single H i).comp ((p i).comp (right _ _))) := by
  simp [frame]

theorem frame_A (i : I) :
    (frame p E).comp ((left _ _).comp (single A i)) =
      (left _ _).comp ((single H i).comp ((p i).comp (left _ _))) := by
  simp [frame]

theorem frame_single (i : I) :
    (frame p E).comp ((single A i).tens ((left _ _).comp (single (fun _ => S) i))) =
      ((left _ _).comp (single H i)).comp (p i) := by
  apply ext_lr <;> simp [frame_A, frame_S]

theorem frame_ext :
    (frame p E).comp ((right _ _).comp (right _ _)) = right _ _ := by
  simp [frame]

end frame

section duo
variable {a h : Bool → C.Obj} (p : ∀ j, Slot (a j ⊗ₒ S) (h j))

theorem duo_false :
    (duo p).comp ((single a false).tens (left _ _)) =
      (left _ _).comp (p false) := by
  apply ext_lr <;> simp [duo]

theorem duo_true :
    (duo p).comp ((single a true).tens (right _ _)) =
      (right _ _).comp (p true) := by
  apply ext_lr <;> simp [duo]

theorem duo_ext :
    (duo p).comp (right _ _) =
      ((p false).comp (right _ _)).tens ((p true).comp (right _ _)) := by
  apply ext_lr <;> simp [duo]

end duo

theorem frame_duo (p : ∀ i, Slot (A i ⊗ₒ S) (H i)) (E : C.Obj)
    (u : Bool ↪ I)
    (m : Slot (S ⊗ₒ S) (Obj.tensor (fun _ : I => S) ⊗ₒ E))
    (q : Slot (H (u false) ⊗ₒ H (u true)) (Obj.tensor H ⊗ₒ E))
    (m₀ : m.comp (left _ _) = (left _ _).comp (single (fun _ => S) (u false)))
    (m₁ : m.comp (right _ _) = (left _ _).comp (single (fun _ => S) (u true)))
    (q₀ : q.comp (left _ _) = (left _ _).comp (single H (u false)))
    (q₁ : q.comp (right _ _) = (left _ _).comp (single H (u true))) :
    (frame p E).comp ((inject A u).tens m) =
      q.comp (duo (fun j => p (u j))) := by
  have k₀ {X} (r : Slot X _) : q.comp ((left _ _).comp r) = _ :=
    (comp_assoc ..).symm.trans (congrArg (fun z => Slot.comp z r) q₀)
  have k₁ {X} (r : Slot X _) : q.comp ((right _ _).comp r) = _ :=
    (comp_assoc ..).symm.trans (congrArg (fun z => Slot.comp z r) q₁)
  apply ext_lr
  · apply ext_single
    rintro (_|_) <;> simp [duo, k₀, k₁, frame_A]
  · apply ext_lr <;> simp [duo_ext, m₀, m₁, k₀, k₁, frame_S]

variable [C.Strict] [C.TensorVol]
variable (p : ∀ i, Slot (A i ⊗ₒ S) (H i)) {E F : C.Obj}
local notation "aid" => Obj.id (Obj.tensor A)
local notation "sid" => Obj.id (Obj.tensor (fun _ : I => S))
local notation "hid" => Obj.id (Obj.tensor H)

theorem frame_map (f : E ⟶ₒ F) (U) :
    (frame p F).cut ((aid ⊗ₕ sid ⊗ₕ f).map U) =
      (hid ⊗ₕ f).map ((frame p E).cut U) := by
  rw [frame, frame, comp_cut, comp_cut, iso_cut, iso_cut,
    (Obj.assoc_sq aid sid f).vinv.w_map, Obj.id_tens_id, cut_tens_map]

theorem frame_comap [C.TensorFlat] (f : E ⟶ₒ F) (U) :
    (frame p E).cut ((aid ⊗ₕ sid ⊗ₕ f).comap U) =
      (hid ⊗ₕ f).comap ((frame p F).cut U) := by
  rw [frame, frame, comp_cut, comp_cut, iso_cut, iso_cut,
    (Obj.assoc_sq aid sid f).vinv.w_map_comap, Obj.id_tens_id, cut_tens_comap]

end OAI.NumberTheory.BSD.C10.Studio.Wiring

namespace OAI.NumberTheory.BSD.C10.Studio

open ShaFiniteness Stage Slot

/-- A presentation of sites by single-site slots and tests and a fixed edge. -/
structure Cutout (C : Stage) [C.Tensor] where
  noise : Noise
  H : Θ → C.Obj
  S : C.Obj
  tab (x : Θ) : Slot S (H x)
  test : Option Bool → ∀ (x : Θ), (H x).Cut
  edge : (S ⊗ₒ S).Cut

namespace Cutout
variable {C : Stage} [C.Tensor] (w : Cutout C)

def t (x y : Θ) : (w.H x ⊗ₒ w.H y).Cut :=
  (left _ _).cut (w.test (some false) x) ⊓
  (right _ _).cut (w.test (some true) y) ⊓
  ((w.tab x).tens (w.tab y)).cut w.edge

def k (x y : Θ) : (w.H x ⊗ₒ w.H y).Cut :=
  w.t x y ⊓ ((left _ _).cut (w.test none x) ⊔ (right _ _).cut (w.test none y))

abbrev sites : Sites C := ⟨w.noise, w.H, w.k, w.t⟩

theorem k_le_t (x y : Θ) : w.sites.k x y ≤ w.sites.t x y :=
  inf_le_left

abbrev mat (I : Type) [Finite I] (E : C.Obj) :=
  Obj.tensor (fun _ : I => w.S) ⊗ₒ E

abbrev token (I : Type) [Finite I] (E : C.Obj) (i : I) : Slot w.S (w.mat I E) :=
  (left _ _).comp (single (fun _ => w.S) i)

/-- Predicate on ambient families. Closed under basic operations and
including the generating tests (each at an individual site). Importantly
it allows placing any fixed cut on the material: at each θ this material
sits as a layer aligned with the per-site S tabs and exterior slots. -/
structure Palette (I : Type) [Finite I] where
  has {E} (U : w.sites.Family I E) : Prop
  layer (θ : I → Θ) (E) : Slot (w.mat I E) (w.sites.ambient θ E)
  inside (θ) (E) (i) :
    (layer θ E).comp (w.token I E i) = (w.sites.slot θ E i).comp (w.tab (θ i))
  outside (θ) (E) :
    (layer θ E).comp (right _ _) = w.sites.outside θ E
  fixed (E) (U : (w.mat I E).Cut) : has (fun θ => (layer θ E).cut U)
  test (E) (i) (b) : has (fun θ => (w.sites.slot θ E i).cut (w.test b (θ i)))
  bot (E) : has (⊥ : w.sites.Family I E)
  top (E) : has (⊤ : w.sites.Family I E)
  inf {E} {U V : w.sites.Family I E} : has U → has V → has (U ⊓ V)
  sup {E} {U V : w.sites.Family I E} : has U → has V → has (U ⊔ V)
  map {E D} (f : E ⟶ₒ D) {U : w.sites.Family I E} :
    has U → has (fun θ => ((w.sites.host θ).id ⊗ₕ f).map (U θ))
  comap {E D} (f : D ⟶ₒ E) {U : w.sites.Family I E} :
    has U → has (fun θ => ((w.sites.host θ).id ⊗ₕ f).comap (U θ))

namespace Palette
variable {w} {I : Type} [Finite I] (p : w.Palette I) {E : C.Obj}

/-- The given slot family and material slot align, and permit all tests. -/
structure Focus (x : (I → Θ) → Θ)
    (s : ∀ θ, Slot (w.H (x θ)) (w.sites.ambient θ E))
    (a : Slot w.S (w.mat I E)) : Prop where
  align (θ) : (p.layer θ E).comp a = (s θ).comp (w.tab (x θ))
  test (b) : p.has (fun θ => (s θ).cut (w.test b (x θ)))

theorem focus_single (E : C.Obj) (i : I) :
    Focus p (fun θ => θ i) (fun θ => w.sites.slot θ E i) (w.token I E i) :=
  ⟨fun θ => p.inside θ E i, p.test E i⟩

variable [Core C] [C.Strict] [C.TensorVol]

theorem focus_frozen (x : Θ) (s : Slot (w.H x) E) :
    Focus p (fun _ => x) (fun θ => (w.sites.outside θ E).comp s)
      ((right _ _).comp (s.comp (w.tab x))) := by
  refine ⟨fun θ => by rw [← comp_assoc, outside, comp_assoc], fun b => ?_⟩
  refine Eq.mp (congrArg p.has ?_) (p.fixed E (((right _ _).comp s).cut (w.test b x)))
  funext θ
  rw [← comp_cut, ← comp_assoc, outside]

variable [C.TensorFlat]

/-- The predicate holds at a pair of focused sites, assuming the slots
are apart (both ambient and material). -/
theorem pair_has (b : Bool) {x y : (I → Θ) → Θ}
    {s : ∀ θ, Slot (w.H (x θ)) (w.sites.ambient θ E)}
    {r : ∀ θ, Slot (w.H (y θ)) (w.sites.ambient θ E)}
    {a c : Slot w.S (w.mat I E)}
    (hs : Focus p x s a) (hr : Focus p y r c)
    (hsr : ∀ θ, (s θ).Apart (r θ)) (hac : a.Apart c) :
    p.has (fun θ => w.sites.pairCut b (s θ) (r θ)) := by
  let q θ := (s θ).pair (r θ) (hsr θ)
  have ht : p.has (fun θ => (q θ).cut (w.t (x θ) (y θ))) := by
    refine Eq.mp (congrArg p.has ?_) (p.inf
      (p.inf (hs.test (some false)) (hr.test (some true)))
      (p.fixed E ((a.pair c hac).cut w.edge)))
    funext θ
    have hg : (q θ).comp ((w.tab (x θ)).tens (w.tab (y θ))) =
        (p.layer θ E).comp (a.pair c hac) := by
      apply ext_lr <;> simp [q, hs.align, hr.align]
    simp only [t, Pi.inf_apply, cut_inf, ← comp_cut, hg]
    simp only [q, pair_comp_left, pair_comp_right]
  rw [show (fun θ => w.sites.pairCut b (s θ) (r θ)) =
    fun θ => (q θ).cut (w.sites.endpoint b (x θ) (y θ))
    from funext fun θ => w.sites.pairCut_of_apart b (hsr θ)]
  cases b
  · refine Eq.mp (congrArg p.has ?_) (p.inf ht (p.sup (hs.test none) (hr.test none)))
    funext θ
    change _ = (q θ).cut (w.k _ _)
    simp only [k, q, Pi.inf_apply, Pi.sup_apply, cut_inf, cut_sup, ← comp_cut,
      pair_comp_left, pair_comp_right]
  · exact ht

theorem covers {U : w.sites.Family I E} (h : w.sites.Adm U) : p.has U := by
  induction h with
  | bot => exact p.bot _
  | top => exact p.top _
  | inf _ _ ih ig => exact p.inf ih ig
  | sup _ _ ih ig => exact p.sup ih ig
  | map _ f ih => exact p.map f ih
  | comap _ f ih => exact p.comap f ih
  | @pair b D i j hij =>
    exact pair_has p b (focus_single p D i) (focus_single p D j)
      (fun _ => ((joint_single _).apart hij).post _)
      (((joint_single _).apart hij).post _)
  | left b i q =>
    exact pair_has p b (focus_single p _ i) (focus_frozen p _ q)
      (fun _ => apart_left_right_comp _ _) (apart_left_right_comp _ _)
  | right b j q =>
    exact pair_has p b (focus_frozen p _ q) (focus_single p _ j)
      (fun _ => (apart_left_right_comp _ _).symm) (apart_left_right_comp _ _).symm

end Palette
end Cutout
end OAI.NumberTheory.BSD.C10.Studio

namespace OAI.NumberTheory.BSD.C10.PairSeed

open ShaFiniteness Stage Slot Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {e : Engine} (d : PairSeed e)

/-- Single-site formula for each test. -/
def test : Option Bool → Formula e d.root.cfg d.S
  | some false => d.left.tr d.emb.hom
  | some true => d.right.tr d.emb.hom
  | none => .kernel e _ _ d.η

/-- A test at one site. -/
def brush (I : Idx) (E : e.External) (i : I)
    (p : Slot d.S.lim E.lim) (b : Option Bool) :
    Formula e (d.root.pow I).cfg E :=
  ((d.test b).tr (d.root.cfg.single I i)).growLim p

local notation "J" => Idx.of Bool
local notation "SS" => d.S ⊗ₓ d.S

def stencilTop : Formula e (d.root.pow J).cfg (SS) :=
  d.brush J (SS) false (.left _ _) (some false) ⊓
    d.brush J (SS) true (.right _ _) (some true) ⊓
    Formula.const e _ d.edge

def stencilKer : Formula e (d.root.pow J).cfg (SS) :=
  d.brush J (SS) false (.left _ _) none ⊔ d.brush J (SS) true (.right _ _) none

def stencil (b : Bool) : Formula e (d.root.pow J).cfg (SS) :=
  if b then d.stencilTop else d.stencilTop ⊓ d.stencilKer

theorem stencilTop_eq {C : Cfg} (g : (d.root.pow J).cfg.Hom C) :
    ((d.top d.pair).eval g).lim = (d.stencilTop.eval g).lim := by
  rw [top, pair, stencilTop, brush, brush]
  simp only [Formula.eval_tr, Formula.eval_inf, Formula.eval_cyl, Formula.eval_map,
    Formula.eval_const, Formula.lim_eval_growLim, extproj, test]
  rw [map_incR, cut_id_tens_left]
  rfl

/-- A Boolean cover gives exactly a binary block. -/
theorem partitionBool {A : Bool → Type} {D : Type}
    {f : ∀ b, A b ↪ D} (h : Decomp f) : Partition (f false) (f true) where
  disjoint _ _ e := by cases h.apart e
  cover x := by
    obtain ⟨(_|_), y, hy⟩ := h.cover x
    · exact .inl ⟨y, hy⟩
    · exact .inr ⟨y, hy⟩

def blockBool {C : Bool → Cfg} {D : Cfg}
    {f : ∀ b, (C b).Hom D} (h : Config.Cover f) :
    Block (C false) D (C true) where
  toHom := f false
  rest := f true
  auxPartition := partitionBool h.aux
  ordPartition := partitionBool h.ord
  ancPartition := partitionBool h.anc

open PConfig

variable {X : Bool → QHerm d.root.A} (m : ∀ j, d.root.p.Model (X j))
local notation "g" => View.hom (Model.view (Model.merge J m))
local notation "one" => d.root.cfg.single J

variable [e.Coherent]

theorem kernel_split :
    e.kernel g d.η =
      e.kernel ((one false).trans g) d.η ⊔ e.kernel ((one true).trans g) d.η :=
  e.kernel_block
    (blockBool (d.root.cfg.cover_single J))
    g
    (blockBool (Config.cover_inc J (fun i => (m i).q.cfg)))
    (m false).view.hom (m true).view.hom
    (Model.single_merge_view J m false).symm
    (Model.single_merge_view J m true).symm
    d.η

variable [FormulaLaws]

theorem stencilKer_eq :
    ((d.ker J (SS)).eval g).lim = (d.stencilKer.eval g).lim := by
  rw [ker, Formula.eval_kernel, d.kernel_split m]
  simp only [stencilKer, brush, Formula.eval_sup, extproj, Formula.lim_eval_growLim,
    Formula.eval_tr, test, Formula.eval_kernel, tens_cut, id_cut, cut_top, Obj.Cut.sup_tens]

/-- At a merge the pair endpoint is the stencil: most notably the
kernel-test formula splits. -/
theorem stencil_eq (b : Bool) :
    ((d.rim b).eval g).lim = ((d.stencil b).eval g).lim := by
  cases b
  · change ((d.top d.pair ⊓ d.ker J (SS)).eval g).lim =
      ((d.stencilTop ⊓ d.stencilKer).eval g).lim
    simp only [Formula.eval_inf, extproj, d.stencilTop_eq g, d.stencilKer_eq m]
  · exact d.stencilTop_eq g

end OAI.NumberTheory.BSD.C10.PairSeed

/-!
## Disjoint-site formula painting

We work here with single-site models already chosen. Rank, existence
and other numeric properties are checked separately.
-/

namespace OAI.NumberTheory.BSD.C10.Studio
open HeckeWeil.AR ShaFiniteness Stage Slot Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {e : Engine}

/-- Chosen site models. -/
structure Gallery (d : PairSeed e) where
  model (x : Θ) : d.root.p.Model (d.root.X x)

namespace Gallery
variable {d : PairSeed e} (g : Gallery d)

abbrev cfg (x : Θ) := (g.model x).q.cfg

abbrev sec (x : Θ) := (e.sec (g.cfg x)).lim

def ballast (x : Θ) := (e.weight (g.sec x).vol⁻¹).lim

abbrev H (x : Θ) := (g.sec x ⊗ₒ d.S.lim) ⊗ₒ g.ballast x

abbrev tab (x : Θ) : Slot (g.sec x ⊗ₒ d.S.lim) (g.H x) := left _ _

/-- Sites by evaluating unary tests. -/
abbrev cw : Cutout e.L where
  noise := d.noise
  H := g.H
  S := d.S.lim
  tab x := (g.tab x).comp (right _ _)
  test b x := (g.tab x).cut ((d.test b).eval (g.model x).view.hom).lim
  edge := d.edge.lim

abbrev s : Sites e.L := g.cw.sites

abbrev merge (I : Idx) (θ : I → Θ) :
    (d.root.pow I).cfg.Hom (Config.sigma I (fun i => g.cfg (θ i))) :=
  (PConfig.Model.merge I (fun i => g.model (θ i))).view.hom

abbrev board (I : Idx) (θ : I → Θ) :=
  Obj.tensor (fun i => g.sec (θ i))

section
variable (I : Idx) (θ : I → Θ) {E : e.External} {A : e.L.Obj}
variable (r : Slot (g.board I θ ⊗ₒ E.lim) A)

/-- Generic slot (so this works also for `duo` on pairs). -/
def roll (t : Formula e (d.root.pow I).cfg E) : A.Cut :=
  r.cut (t.paint (g.merge I θ)).lim

theorem roll_inf (t u : Formula e (d.root.pow I).cfg E) :
    g.roll I θ r (t ⊓ u) = g.roll I θ r t ⊓ g.roll I θ r u := by
  simp only [roll, Formula.paint_inf, extproj, cut_inf]

theorem roll_sup (t u : Formula e (d.root.pow I).cfg E) :
    g.roll I θ r (t ⊔ u) = g.roll I θ r t ⊔ g.roll I θ r u := by
  simp only [roll, Formula.paint_sup, extproj, cut_sup]

theorem roll_const (U : E.Cut) :
    g.roll I θ r (.const e _ U) = (r.comp (right _ _)).cut U.lim := by
  rw [roll, Formula.paint_const, comp_cut, right_cut]
  rfl

theorem roll_brush [FormulaLaws] [e.Coherent] (i : I) (p : Slot d.S.lim E.lim)
    (q : Slot (g.H (θ i)) A)
    (hp : r.comp ((single (fun i => g.sec (θ i)) i).tens p) =
      q.comp (g.tab (θ i)))
    (b : Option Bool) :
    g.roll I θ r (d.brush I E i p b) = q.cut (g.cw.test b (θ i)) := by
  rw [roll, PairSeed.brush, Formula.lim_paint_growLim,
    Formula.lim_paint_tr_single (I := I) (fun j => g.model (θ j)) i]
  dsimp only [Engine.canvas, extproj]
  rw [← comp_cut _ ((single _ _).tens _),
    ← tens_comp, id_comp, comp_id, ← comp_cut, hp, comp_cut]

end

variable {I : Idx} {E : e.L.Obj}

abbrev frame (I : Idx) (θ : I → Θ) (E : e.L.Obj) :
    Slot (g.board I θ ⊗ₒ d.material I E) (g.s.ambient θ E) :=
  Wiring.frame (fun i => g.tab (θ i)) E

def paint (t : d.dye I E) : g.s.Family I E :=
  fun θ => g.roll I θ (g.frame I θ E) t

theorem paint_bot (I : Idx) (E : e.L.Obj) : g.paint (⊥ : d.dye I E) = ⊥ := by
  funext θ
  simp only [paint, roll, Formula.paint_bot, extproj, cut_bot, Pi.bot_apply]

theorem paint_top (I : Idx) (E : e.L.Obj) : g.paint (⊤ : d.dye I E) = ⊤ := by
  funext θ
  simp only [paint, roll, Formula.paint_top, extproj, cut_top, Pi.top_apply]

theorem paint_inf (t u : d.dye I E) :
    g.paint (t ⊓ u) = g.paint t ⊓ g.paint u :=
  funext fun θ => g.roll_inf I θ _ t u

theorem paint_sup (t u : d.dye I E) :
    g.paint (t ⊔ u) = g.paint t ⊔ g.paint u :=
  funext fun θ => g.roll_sup I θ _ t u

theorem paint_map {F} (f : E ⟶ₒ F) (t : d.dye I E) :
    g.paint (t.mapLim ((d.cloth I).id ⊗ₕ f) : d.dye I F) =
      fun θ => ((g.s.host θ).id ⊗ₕ f).map (g.paint t θ) := by
  funext θ
  rw [paint, roll, Formula.lim_paint_mapLim]
  exact Wiring.frame_map _ _ _

theorem paint_comap {F} (f : E ⟶ₒ F) (t : d.dye I F) :
    g.paint (t.comapLim ((d.cloth I).id ⊗ₕ f) : d.dye I E) =
      fun θ => ((g.s.host θ).id ⊗ₕ f).comap (g.paint t θ) := by
  funext θ
  rw [paint, roll, Formula.lim_paint_comapLim]
  exact Wiring.frame_comap _ _ _

variable [FormulaLaws] [e.Coherent]

def palette (I : Idx) : g.cw.Palette I where
  has {E} U := ∃ t : d.dye I E, g.paint t = U
  layer θ E := (g.frame I θ E).comp (right _ _)
  inside θ E i := by
    rw [comp_assoc]
    exact (Wiring.frame_S _ _ i).trans (comp_assoc ..).symm
  outside θ E := (comp_assoc ..).trans (Wiring.frame_ext _ E)
  fixed E U := ⟨.const e _ (.ofLim e.ultra U), funext (fun θ => g.roll_const I θ _ _)⟩
  test E i b := ⟨d.brush I _ i (d.materialSlot I E i) b, funext fun θ =>
    g.roll_brush I θ (E := d.pigment I E) (g.frame I θ E) i (d.materialSlot I E i)
      (g.s.slot θ E i) (Wiring.frame_single (fun i => g.tab (θ i)) E i) b⟩
  bot E := ⟨_, g.paint_bot I E⟩
  top E := ⟨_, g.paint_top I E⟩
  inf := by rintro _ _ _ ⟨t, rfl⟩ ⟨u, rfl⟩; exact ⟨_, g.paint_inf t u⟩
  sup := by rintro _ _ _ ⟨t, rfl⟩ ⟨u, rfl⟩; exact ⟨_, g.paint_sup t u⟩
  map := by rintro _ _ f _ ⟨t, rfl⟩; exact ⟨_, g.paint_map f t⟩
  comap := by rintro _ _ f _ ⟨t, rfl⟩; exact ⟨_, g.paint_comap f t⟩

theorem total (I : Idx) {E} {U : g.s.Family I E} (hu : g.s.Adm U) :
    ∃ t : d.dye I E, U = g.paint t := by
  obtain ⟨t, ht⟩ := (g.palette I).covers hu
  exact ⟨t, ht.symm⟩

local notation "B" => Idx.of Bool
local notation "SS" => d.S ⊗ₓ d.S

abbrev duo (z : Bool → Θ) :
    Slot (g.board B z ⊗ₒ (SS).lim) (g.H (z false) ⊗ₒ g.H (z true)) :=
  Wiring.duo (fun j => g.tab (z j))

theorem roll_stencil (z : Bool → Θ) (b : Bool) :
    g.roll B z (g.duo z) (d.stencil b) = g.s.endpoint b (z false) (z true) := by
  have l := g.roll_brush B z (E := SS) (g.duo z) false
    (left _ _) (left _ _) (Wiring.duo_false _)
  have r := g.roll_brush B z (E := SS) (g.duo z) true
    (right _ _) (right _ _) (Wiring.duo_true _)
  have top : g.roll B z (g.duo z) d.stencilTop = g.cw.t (z false) (z true) := by
    rw [PairSeed.stencilTop, roll_inf, roll_inf, l, r, roll_const]
    dsimp only [duo, extproj]
    rw [Wiring.duo_ext]
    rfl
  cases b
  · change g.roll _ _ _ (_ ⊓ d.stencilKer) = _
    rw [roll_inf, top, PairSeed.stencilKer, roll_sup, l, r]
    rfl
  · exact top

/-- Endpoint evaluation on a pair of sites. -/
theorem roll_rim (z : Bool → Θ) (b : Bool) :
    g.roll B z (g.duo z) (d.rim b) = g.s.endpoint b (z false) (z true) := by
  rw [← g.roll_stencil z]
  simp only [roll, Formula.paint, extproj]
  rw [d.stencil_eq (fun j => g.model (z j)) b]

theorem paint_dyePair (b : Bool) (I : Idx) (E : e.L.Obj) (u : Bool ↪ I)
    (p : Slot (d.S.lim ⊗ₒ d.S.lim) (d.material I E))
    (pl : p.comp (left _ _) = d.materialSlot I E (u false))
    (pr : p.comp (right _ _) = d.materialSlot I E (u true)) :
    g.paint (d.dyePair b I E u p) = g.s.pair b E (u false) (u true) := by
  funext θ
  have ha : (g.s.slot θ E (u false)).Apart (g.s.slot θ E (u true)) :=
    ((joint_single _).apart (u.injective.ne (by decide))).post _
  let q := (g.s.slot θ E (u false)).pair (g.s.slot θ E (u true)) ha
  let z j := θ (u j)
  have hf : (g.frame I θ E).comp ((inject (fun i => g.sec (θ i)) u).tens p) =
      q.comp (g.duo z) :=
    Wiring.frame_duo (fun i => g.tab (θ i)) E u p q pl pr
      (pair_comp_left ..) (pair_comp_right ..)
  rw [Sites.pair, Sites.pairCut_of_apart _ _ ha, ← g.roll_rim z,
    paint, PairSeed.dyePair, roll, roll, Formula.lim_paint_growLim,
    Formula.lim_paint_tr_inj (I := I) (J := B) (fun j => g.model (θ j)) u]
  dsimp only [Engine.canvas, extproj]
  rw [← comp_cut _ ((inject _ u).tens (.id _)), ← tens_comp, id_comp, comp_id,
    ← comp_cut, hf, comp_cut]

end Gallery
end OAI.NumberTheory.BSD.C10.Studio

/-!
## Length formula and closure
-/

namespace OAI.NumberTheory.BSD.C10.Studio
open HeckeWeil.AR ShaFiniteness Stage Slot Transport
open scoped ShaFiniteness.Stage.Transport.External

namespace Cutout
variable {C : Stage} [C.Tensor] [C.Full] [C.TensorVol] [C.TensorFlat]
variable (w : Cutout C)
variable (h : MRP.Approximable (fun _ : Unit => w.S) (fun _ : Unit => w.S) (fun _ _ => w.edge))
include h

theorem approx_t : MRP.Approximable w.H w.H w.t := by
  unfold t
  simp only [left_cut, right_cut]
  exact .inf (.inf (.tens _ _) (.tens _ _))
    ((h.reindex (fun _ => ()) (fun _ => ())).slot w.tab w.tab)

theorem approx_k : MRP.Approximable w.H w.H w.k := by
  unfold k
  simp only [left_cut, right_cut]
  exact .inf (w.approx_t h) (.cross _ _)

end Cutout

namespace Gallery
variable [DSL]
variable {e : Engine} [e.Good] [e.N.CenterBasic] [e.N.SpreadBase] {d : PairSeed e}
variable (g : Gallery d)

/-- Paint evaluated in a slot whose target volume matches the coefficient:
length agrees with rank. Applies both to pairs and to site words. -/
theorem len_roll {I : Idx} {E : e.External}
    {θ : I → Θ} {A : e.L.Obj}
    (r : Slot (g.board I θ ⊗ₒ E.lim) A)
    (h : A.vol = E.lim.vol)
    (t : Formula e (d.root.pow I).cfg E) :
    len (g.roll I θ r t) = (d.root.pow I).p.rank ((d.root.pow I).X θ) t := by
  let m : (d.root.pow I).p.Model ((d.root.pow I).X θ) :=
    PConfig.Model.merge I fun i => g.model (θ i)
  let v := (e.sec m.q.cfg).lim.vol
  have hp : v ≠ 0 := (e.sec_pos m.q).ne'
  have hv : v = (g.board I θ).vol :=
    (e.canvasIso I (fun i => g.cfg (θ i))).lim.vol_eq
  have hv' : A.vol = (g.board I θ ⊗ₒ E.lim).vol * v⁻¹ := by
    rw [h, TensorVol.vol_tens, ← hv, mul_comm v, mul_assoc, mul_inv_cancel₀ hp, mul_one]
  rw [roll, r.len_cut_of_vol hv', Formula.len_lim_paint, ← div_eq_mul_inv]
  exact (((d.root.pow I).p.rank_cov m.view t).symm.trans (by rw [m.cov]))

theorem rank_cts {I : Idx} {E : e.External}
    (t : Formula e (d.root.pow I).cfg E) :
    Continuous (fun θ => (d.root.pow I).p.rank ((d.root.pow I).X θ) t) :=
  ((d.root.pow I).p.rank_locallyLipschitzOn t).continuousOn.comp_continuous
    (d.root.pow I).cont (d.root.pow I).ok

variable (h : d.Core)
include h

omit [e.N.SpreadBase] in
theorem vol_H (x : Θ) : (g.H x).vol = 1 := by
  have hp : 0 < (g.sec x).vol := e.sec_pos (g.model x).q
  rw [H, ballast, TensorVol.vol_tens, TensorVol.vol_tens, h.vol_S,
    e.weight_lim_vol_of_nonneg (inv_pos.mpr hp).le, mul_one, mul_inv_cancel₀ hp.ne']

theorem len_paint {I : Idx} {E : e.L.Obj} (t : d.dye I E) (θ : I → Θ) :
    len (g.paint t θ) = (d.root.pow I).p.rank ((d.root.pow I).X θ) t :=
  g.len_roll _ (by
    change ((Obj.tensor fun i => g.H (θ i)) ⊗ₒ E).vol = (d.material I E).vol
    simp [PairSeed.material, PairSeed.cloth, TensorVol.vol_tens, g.vol_H h, h.vol_S]) _

local notation "J" => Idx.of Bool

theorem len_endpoint (b : Bool) (z : Bool → Θ) :
    len (g.s.endpoint b (z false) (z true)) =
      (d.root.pow J).p.rank ((d.root.pow J).X z) (d.rim b) := by
  rw [← g.roll_rim z]
  apply len_roll
  simp [TensorVol.vol_tens, extproj, g.vol_H h, h.vol_S]

theorem cts_endpoint (b : Bool) :
    Continuous (fun z : Θ × Θ => len (g.s.endpoint b z.1 z.2)) := by
  let mk (z : Θ × Θ) : Bool → Θ := fun t => if t then z.2 else z.1
  have hc : Continuous mk := continuous_pi (by rintro (_|_); exact continuous_fst; exact continuous_snd)
  exact ((rank_cts (d.rim b)).comp hc).congr (fun z => (g.len_endpoint h b (mk z)).symm)

theorem success (z : Bool → Θ) :
    g.s.success (z false) (z true) = d.massAt d.pair 0 z := by
  change len (g.s.endpoint true _ _) - len (g.s.endpoint false _ _) = _
  rw [g.len_endpoint h true z, g.len_endpoint h false z, PairSeed.massAt, XStage.varX_zero]
  rfl

theorem avg : g.s.avg = d.noise.E (d.massAt d.pair 0) := by
  simp only [Sites.avg, g.success h]

theorem good : g.s.Good where
  vol_H := g.vol_H h
  k_le_t := g.cw.k_le_t
  success_pos x y := by
    let z : Bool → Θ := fun t => if t then y else x
    exact (g.success h z).symm ▸ h.massAt_pos z
  approx_k := g.cw.approx_k h.edge_approx
  approx_t := g.cw.approx_t h.edge_approx
  continuous_len := by
    intro I _ E U hu
    classical
    cases nonempty_fintype I
    obtain ⟨t, rfl⟩ := g.total (.of I) hu
    simp only [g.len_paint h]
    exact rank_cts t
  continuous_k := g.cts_endpoint h false
  continuous_t := g.cts_endpoint h true

end Gallery

public theorem api [DSL] : StudioAPI where
  studio {e} _ _ _ {d} h := by
    let g : Gallery d := ⟨fun x => (d.root.ok x).model.some⟩
    exact ⟨g.s, g.good h, rfl, g.avg h, ⟨{
      paint := g.paint
      len_paint := g.len_paint h
      paint_bot := g.paint_bot
      paint_top := g.paint_top
      paint_inf := g.paint_inf
      paint_sup := g.paint_sup
      paint_mapLim := g.paint_map
      paint_comapLim := g.paint_comap
      paint_dyePair := g.paint_dyePair
      total := g.total
    }⟩⟩

end OAI.NumberTheory.BSD.C10.Studio
