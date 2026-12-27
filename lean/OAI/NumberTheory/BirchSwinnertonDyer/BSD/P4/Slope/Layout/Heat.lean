module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Layout.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Metal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Forge.Sound

/-!

# Stencils

Use section systems built from `Forge`, i.e. primary with a
stack of minus twists. These systems give the panoramas needed for
the two-mu argument. We define and study the cut and mu maps.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope.Layout
open SharedCat Rect P3.Stars Log Category Snake

variable {n : ℕ} {C : Context} {p : Site} {D : Layout C p.cfg n} {Y : Primary}

variable (D)

abbrev wa (X : Notes) (s : D.Q.Part) := (D.ribbon X s).wide C

/-- Pointwise arrows compatible with all linked restrictions and fitting fee 1. -/
structure Heat (X T : Notes) where
  app s : D.wa X s ⟶ D.wa T s
  fits s : (app s).Fits 1
  over s : (app s).Over (C.inBlock ↑s.val)
  comm {s t} :
    Ribbon.Link C (D.ribbon X s) (D.ribbon X t) →
    Ribbon.Link C (D.ribbon T s) (D.ribbon T t) →
    Ribbon.res C _ _ ≫ app t = app s ≫ Ribbon.res C _ _

variable {D} {X T T' : Notes} {A : Staff p.cfg} {i : Zig n}

namespace Heat

variable (f : D.Heat X T)

abbrev hot (x : D.Rich X A) (t : D.Rich T A) (s : D.Q.Part) :=
  (f.app s).onE (x.high s) (t.high s) ((f.fits s).refl _)

abbrev send (x : D.Rich X A) (t : D.Rich T A) (s : D.Q.Part) :
    x.purse s ⟶ t.purse s :=
  RawOver.liftHom (f.hot x t s) ((f.over s).onE _ _ _)

variable (W : D.Traveler)

abbrev fire (x : D.Rich X A) (t : D.Rich T A) (s : D.K.Look i) :=
  (booth W s).map (f.send x t (D.patch s))

lemma trans (g : D.Heat T T') (h : D.Heat X T') (x : D.Rich X A)
    (t : D.Rich T A) (t' : D.Rich T' A) (eq : ∀ s, f.app s ≫ g.app s = h.app s)
    (s : D.K.Look i) :
    f.fire W x t s ≫ g.fire W t t' s = h.fire W x t' s := by
  rw [fire, fire, fire, ← Functor.map_comp]
  apply (booth W s).congr_map
  apply Proj.Hom.raw_ext
  change f.hot x t _ ≫ g.hot t t' _ = h.hot x t' _
  unfold hot
  rw [Wide.Hom.onE_onE, Wide.Hom.congr_onE (eq _)]

variable (H : D.Bill X (account A)) (G : D.Bill T (account A))

@[instance_reducible]
def map : H.Map G where
  clip := f.send H.rich G.rich
  natural u := by
    change H.composition.score.map u ≫ f.hot H.rich G.rich _ =
      f.hot H.rich G.rich _ ≫ G.composition.score.map u
    unfold hot
    rw [Tempo.Composition.score_map, Tempo.Composition.score_map, Wide.Hom.onE_onE,
      Wide.Hom.onE_onE, Wide.Hom.congr_onE
      (f.comm (H.composition.link u.le) (G.composition.link u.le))]

abbrev pan : H.pan W ⟶ G.pan W := (f.map H G).pan W

lemma pan_app (s : D.K.Look i) :
    (f.pan W H G).app s = f.fire W H.rich G.rich s := rfl

end Heat

/-- A Forge recipe at each possible root. -/
structure Stencil where
  mold : ℝ → Forge
  power : ℕ
  enough z : (mold z).height ≤ power

variable (D)
abbrev blank (s : D.Q.Part) := D.ribbon (fun _ => 1) s

variable {l u c d : Line}

namespace Stencil

abbrev simple (Y : Primary) : Stencil where
  mold _ := .plain Y
  power := Y.height
  enough _ := le_rfl

variable (F : Stencil)

abbrev pour (c : Line) : Notes := fun z => (F.mold z).word (c z)

abbrev less (l u : Line) : Stencil where
  mold z := (F.mold z).minus (l z) (u z) F.power
  power := F.power
  enough z := F.enough z

lemma pours (s : D.Q.Part) :
    D.ribbon (F.pour c) s = (F.mold (faceTop s)).on (D.blank s) (c (faceTop s)) := rfl

lemma link (h : c ≤ d) (s : D.Q.Part) :
    Ribbon.Link C (D.ribbon (F.pour c) s) (D.ribbon (F.pour d) s) :=
  (F.mold (faceTop s)).link (D.valid (fun _ => 1) s) (h (faceTop s))

@[instance_reducible]
def cut (h : c ≤ d) : D.Heat (F.pour c) (F.pour d) where
  app _ := Ribbon.res C _ _
  fits s := (F.mold (faceTop s)).fits (D.valid (fun _ => 1) s) (h (faceTop s))
  over s := by
    simpa only [ribbon, Tempo.ribbon_axes] using!
      Ribbon.rise_over (D.valid (fun _ => 1) s) ((F.mold (faceTop s)).rises (h (faceTop s)))
  comm a b := a.comm (F.link D h _) (F.link D h _) b

@[instance_reducible]
def mu (h : l ≤ u) (c : Line) : D.Heat ((F.less l u).pour c) (F.pour c) where
  app s := (D.ribbon (F.pour c) s).mu C (l (faceTop s)) (u (faceTop s)) F.power
  fits s := Ribbon.mu_fits (D.valid _ s) (h (faceTop s)) F.power
  over s := by
    simpa only [ribbon, Tempo.ribbon_axes] using!
      Ribbon.mu_over (D.valid (F.pour c) s) (h (faceTop s)) F.power
  comm a b := (Ribbon.mu_link (n := F.power) (h _) (h _) b a).symm

variable {D} (W : D.Traveler)

variable (D) in
abbrev Solid (F : Stencil) (c : Line) (A : Staff p.cfg) :=
  D.Rich (F.pour c) A

variable (s : D.K.Look i)

/-! ### Rational coefficients and shelf, from `Forge.Metal`

At a face we use `stall` to evaluate the supported rational diagram.
Strict agreement with `fire` (evaluate integral diagram then change
coefficients).
-/

lemma shop_le :
    Forge.shop C (D.blank (D.patch s)) ≤ shard C.supply D.s i := by
  rw [Forge.shop, blank, ribbon, Tempo.ribbon_axes]
  exact D.covers s

abbrev stall : RawOver (Forge.shop C (D.blank (D.patch s))) ⥤ Seats.{0} :=
  RawOver.enlarge (shop_le s) ⋙ W.give i

lemma valid : (D.blank (D.patch s)).Valid C := D.valid ..

abbrev pot := F.mold (faceTop s)

lemma high (x : F.Solid D c A) :
    (F.pot s).High C (D.blank (D.patch s)) (c (faceTop s)) (account A (faceTop s)) :=
  x.high (D.patch s)

lemma mono (h : c ≤ d) (x : F.Solid D c A) (y : F.Solid D d A) :
    Mono ((F.cut D h).fire W x y s) := by
  change Mono ((stall W s).map ((F.pot s).alphaOver (valid s) (h _) (F.high s x) (F.high s y)))
  have := ((F.pot s).metal (valid s)).alpha_split (h _) (F.high s x) (F.high s y)
  infer_instance

private lemma castShelf {B : Type*} [Category* B] [Preadditive B]
    (L : B ⥤ Seats.{0}) [L.Additive] {P Q R S T : B}
    {a₁ : P ⟶ Q} {a₂ : Q ⟶ R} {b : S ⟶ T} {m : S ⟶ Q} {e : T ⟶ R}
    (fac : ∃ f, f ≫ a₁ = m) (mv : SplitMV m b a₂ e) :
    Shelf (L.map a₁) (L.map a₂) (L.map b) (L.map e) := by
  obtain ⟨f, rfl⟩ := fac
  exact ⟨_, ⟨L.map f, (L.map_comp _ _).symm⟩, mv.map L⟩

lemma stall_alpha (h : l ≤ u) (x : F.Solid D l A) (y : F.Solid D u A) :
    (F.cut D h).fire W x y s =
      (stall W s).map ((F.pot s).alphaOver (valid s) (h _) (F.high s x) (F.high s y)) := rfl

lemma stall_mu (h : l ≤ u) (x : (F.less l u).Solid D c A) (y : F.Solid D c A) :
    (F.mu D h c).fire W x y s =
      (stall W s).map ((F.pot s).muOver (valid s) F.power (h (faceTop s))
        ((F.less l u).high s x) (F.high s y)) := rfl

lemma shelf (h : l ≤ u) (k : u ≤ c)
    (b : (F.less l u).Solid D u A) (t : (F.less l u).Solid D c A)
    (x : F.Solid D l A) (y : F.Solid D u A) (z : F.Solid D c A) :
    Shelf ((F.cut D h).fire W x y s)
      ((F.cut D k).fire W y z s)
      (((F.less l u).cut D k).fire W b t s)
      ((F.mu D h c).fire W t z s) := by
  have m := (F.pot s).metal (valid s)
  have fac := m.factors (F.enough _) (h (faceTop s))
    ((F.less l u).high s b) (F.high s x) (F.high s y)
  have pf := castShelf (stall W s) fac
    (m.mv F.power (h (faceTop s)) (k (faceTop s)) ((F.less l u).high s b) ((F.less l u).high s t)
      (F.high s y) (F.high s z))
  rw [stall_alpha, stall_alpha, stall_alpha, stall_mu]
  exact pf

lemma cuts (h : l ≤ u) (k : u ≤ c)
    (x : F.Solid D l A) (y : F.Solid D u A) (z : F.Solid D c A) :
    (F.cut D h).fire W x y s ≫ (F.cut D k).fire W y z s =
      (F.cut D (h.trans k)).fire W x z s :=
  Heat.trans _ W _ _ _ _ _ (fun t => (F.link D h t).comp (F.link D k t)) s

end Stencil

/-! ## Paying for repeated twists -/

variable {D}

lemma Poised.mul (f : D.Poised X) (g : D.Poised T) :
    D.Poised fun z => X z * T z where
  switch a b h := .mul (f.switch a b h) (g.switch a b h)
  free a b h v m := by
    rw [Spoke.charge_mul, Finsupp.add_apply, f.free a b h v m, g.free a b h v m, add_zero]

lemma poised_pair (sl : D.Up l) (su : D.Down u) :
    D.Poised fun z => Leg.tpair () (u z) (l z) := by
  unfold Leg.tpair
  exact Poised.mul
    { switch := fun a b h => .ins (su ⟨_, a⟩ ⟨_, b⟩ h)
      free := fun _ _ _ => D.miss (Entry.tate _) _ _ }
    { switch := fun a b h => .ins (sl ⟨_, a⟩ ⟨_, b⟩ h)
      free := fun _ _ _ => D.miss (Entry.tate _) _ _ }

lemma poised_plate (sl : D.Up l) (su : D.Down u) (m : ℕ) :
    D.Poised fun z => Leg.plate () (l z) (u z) m := by
  induction m with
  | zero => exact ⟨fun _ _ _ => .base _, fun _ _ _ _ _ => rfl⟩
  | succ m ih => exact ih.mul (poised_pair sl su)

variable (D)

/-- Fundable stencil. -/
def Solvent (F : Stencil) : Prop :=
  ∀ c, D.Up c → D.Poised (F.pour c)

lemma simple (y : p.Admits Y) : D.Solvent (.simple Y) :=
  fun _ h => h.plain y

variable {D}

lemma Solvent.less {F} (h : D.Solvent F) (sl : D.Up l) (su : D.Down u) :
    D.Solvent (F.less l u) :=
  fun c k => (h c k).mul (poised_plate sl su _)

end BSD.P4.Slope.Layout

end OAI.NumberTheory.BirchSwinnertonDyer
