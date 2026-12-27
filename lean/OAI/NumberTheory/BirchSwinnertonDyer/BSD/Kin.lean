module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ActAt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Needle

/-!
# Equivariance of removal zigzag

`Theta.Kin` expresses equivariance at section-space level,
on arrows not necessarily coming from satellites, under the
motion given at nominal twists. It holds on increases and
restrictions whenever the motion is natural.
Crucially, we can infer Kin for f if we know it after a monic
test satisfying Kin: indeed monicity is preserved under exact
base change to Δ.

`Covers.Kin` says this about arrows of integral sections,
read in the ink. It holds on pure restriction-increases when
cuts and twists come from nominal ones. Again we have the
cancellation criterion (before going to Δ, base change to ink
is exact).
Thus any zigzag of pure such arrows solved unambiguously by
monic tests gives a Kin arrow; in particular, the fired needle,
that is, the removal zigzag, provided the needle itself comes
from nominal cuts.

`Kin.act` gives the consequence for representatives.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log


namespace CategoryTheoryAux
variable {C : Type*} [Category* C]
variable {x y z x' y' z' : C}

def twistBy (i : x ≅ x') (j : y ≅ y') (f : x ⟶ y) :=
  i.inv ≫ f ≫ j.hom

namespace twistBy

variable (i : x ≅ x') (j : y ≅ y') (k : z ≅ z')

lemma eq_iff (f : x ⟶ y) (g : x' ⟶ y') :
    twistBy i j f = g ↔ f ≫ j.hom = i.hom ≫ g := Iso.inv_comp_eq ..

lemma eqn (f : x ⟶ y) : f ≫ j.hom = i.hom ≫ twistBy i j f :=
  (eq_iff ..).mp rfl

lemma comp (f : x ⟶ y) (g : y ⟶ z) :
    twistBy i k (f ≫ g) = twistBy i j f ≫ twistBy j k g := by simp [twistBy]

instance mono (f : x ⟶ y) [Mono f] : Mono (twistBy i j f) := by unfold twistBy; infer_instance

end twistBy
end CategoryTheoryAux
open CategoryTheoryAux

namespace P2.Theta

universe h
variable {I : Type*} [Finite I] [LinearOrder I]
variable {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {P : Type*} [Category.{h} P] [Preadditive P] {B : Bimod.{h} P}
variable {X Y Z : Sh I U (Obj P)} {t u v : T} {x y z : U}
variable {a : TMap T U}
variable (θ : Theta B (a.functor ⋙ X)) (φ : Theta B (a.functor ⋙ Y))


local notation "F" => Obj.change B.inc

def Like (f : (Γ (a.functor ⋙ X)).obj t ⟶ (Γ (a.functor ⋙ Y)).obj u) : Prop :=
  let g := twistBy ((Txn.push F (a.functor ⋙ X)).app t)
    ((Txn.push F (a.functor ⋙ Y)).app u) ((F).map f)
  (Γmap θ.hom).app (TMap.id T t) ≫ g = g ≫ (Γmap φ.hom).app (TMap.id T u)

def Kin (e : a t = x) (e' : a u = y) (f : (Γ X).obj x ⟶ (Γ Y).obj y) : Prop :=
  θ.Like φ (t := t) (u := u) (by subst x y; exact f)

lemma kin_le (e : a t = x) (e' : a u = y) (h : t ≤ u) (l : x ≤ y) :
    θ.Kin θ e e' ((Γ X).map (homOfLE l)) := by
  subst x y
  change θ.Like θ ((Γ (a.functor ⋙ X)).map (homOfLE h))
  simp only [Like]
  rw [(twistBy.eq_iff ..).mpr ((Txn.push F _).naturality h)]
  exact ((Γmap θ.hom).naturality (homOfLE h)).symm

variable {θ φ}

lemma Natural.kin {f : X ⟶ Y} (h : θ.Natural φ (Functor.whiskerLeft _ f))
    (e : a t = x) :
    θ.Kin φ e e ((Γmap f).app x) := by
  subst x
  change θ.Like φ (t := t) (u := t) ((Γmap (Functor.whiskerLeft _ f)).app t)
  simp only [Like]

  rw [(twistBy.eq_iff ..).mpr (Txn.natRel_push F (Functor.whiskerLeft a.functor f) t)]
  simpa using congrArg (fun g => (Γmap g).app t) h

variable {ψ : Theta B (a.functor ⋙ Z)}

local notation "gX" => Γ (a.functor ⋙ X)
local notation "gY" => Γ (a.functor ⋙ Y)
local notation "gZ" => Γ (a.functor ⋙ Z)

lemma Like.comp {f : (gX).obj t ⟶ (gY).obj u} {g : (gY).obj u ⟶ (gZ).obj v}
    (hf : θ.Like φ f) (hg : φ.Like ψ g) : θ.Like ψ (f ≫ g) := by
  simp only [Like] at *
  rw [Functor.map_comp, twistBy.comp _ ((Txn.push F (a.functor ⋙ Y)).app u),
    ← Category.assoc, hf, Category.assoc, hg, Category.assoc]

lemma Like.lift {f : (gX).obj t ⟶ (gY).obj u} {g : (gY).obj u ⟶ (gZ).obj v} [inst : Mono g]
    (hg : φ.Like ψ g) (hf : θ.Like ψ (f ≫ g)) : θ.Like φ f := by
  simp only [Like] at *
  rw [Functor.map_comp, twistBy.comp _ ((Txn.push F (a.functor ⋙ Y)).app u),
    Category.assoc, ← hg, ← Category.assoc, ← Category.assoc, cancel_mono] at hf
  exact hf

lemma Like.act {f : (gX).obj t ⟶ (gY).obj u} (hf : θ.Like φ f)
    {p q} (r : RepAt (a.functor ⋙ X) t p) (s : RepAt (a.functor ⋙ Y) u q) :
    B.Equivar (r.send s f) (θ.act r) (φ.act s) := by
  rw [Bimod.Equivar,B.square_iff,← Txn.viaTxn_send (Txn.push F _) (Txn.push F _) r s
    (twistBy.eqn ..),← θ.send, ← φ.send]

  erw [← RepBy.send_comp, ← RepBy.send_comp]
  exact congrArg _ hf

variable {e : a t = x} {e' : a u = y} {e'' : a v = z}
variable {f : (Γ X).obj x ⟶ (Γ Y).obj y} {g : (Γ Y).obj y ⟶ (Γ Z).obj z}

lemma Kin.comp (hf : θ.Kin φ e e' f) (hg : φ.Kin ψ e' e'' g) :
    θ.Kin ψ e e'' (f ≫ g) := by
  cases e; cases e'; cases e''
  exact Like.comp hf hg

lemma Kin.lift [Mono g] (hg : φ.Kin ψ e' e'' g) (hf : θ.Kin ψ e e'' (f ≫ g)) :
    θ.Kin φ e e' f := by
  cases e; cases e'; cases e''
  refine Like.lift (g := g) (inst := ?_) hg hf
  exact ‹Mono g›

lemma Kin.act (hf : θ.Kin φ e e' f) {p q} (r : RepAt X x p) (s : RepAt Y y q) :
    B.Equivar (r.send s f) (θ.actAt e r) (φ.actAt e' s) := by
  cases e; cases e'
  exact Like.act hf r s

end P2.Theta


namespace P4.WX.Paint

variable {C : Context} {W : WX C} {P : Type*} [Category.{0} P] [Preadditive P]
variable (p : W.Paint P) {x y z : W.Box}

abbrev body (x : W.Box) := (Γ (p.slot x.w x.ps)).obj x.d

abbrev casing (x : W.Box) : p.obs.obj x.sec ≅ p.body x :=
  (p.txn x.w x.ps).app x.d

def metal (f : x.sec ⟶ y.sec) : p.body x ⟶ p.body y :=
  twistBy (p.casing x) (p.casing y) (p.obs.map f)

lemma metal_eqn (f : x.sec ⟶ y.sec) :
    p.obs.map f ≫ (p.casing y).hom = (p.casing x).hom ≫ p.metal f :=
  twistBy.eqn ..

lemma metal_comp (f : x.sec ⟶ y.sec) (g : y.sec ⟶ z.sec) :
    p.metal (f ≫ g) = p.metal f ≫ p.metal g := by
  unfold metal
  rw [Functor.map_comp]
  exact twistBy.comp ..

instance metal_mono (f : x.sec ⟶ y.sec) [Mono f] : Mono (p.metal f) := by
  unfold metal; infer_instance

lemma metal_fills (a : x.Fills y) :
    p.metal a.hom =
      (Γmap ((p.da x.w x.ps).map (p.da y.w y.ps) a.feeds.π)).app x.d ≫
        (Γ _).map (homOfLE a.le) := by
  apply (twistBy.eq_iff ..).mpr
  rw [Box.Fills.hom,a.feeds.hom_eq, Functor.map_comp, Category.assoc]
  have inc := (p.txn y.w y.ps).naturality a.le
  erw [inc, ← Category.assoc, (p.da x.w x.ps).natRel _ a.feeds.π x.d]
  exact Category.assoc ..

end P4.WX.Paint

namespace P4.Context.Covers
open P6 Motion

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s : Finset ℝ} {I : Type} {u : I → ℝ}
variable (h : C.Covers G s)
variable {x y z : (h.wx u).Box} {d e v : NT u s}

lemma theta_feeds {t w : (h.wx u).Tray}
    (ct : h.CutsOK t.ps) (cw : h.CutsOK w.ps) (a : t.Feeds w) :
    (h.theta u t.w t.ps).Natural (h.theta u w.w w.ps) (h.onMap
      (((h.ink u).da t.w t.ps).map ((h.ink u).da w.w w.ps) a.π)) := by
  obtain ⟨b,ps⟩ := w
  have eq : t.w = b := a.w
  subst b
  erw [WX.Tray.Feeds.π_mk, WX.Paint.da, Dab.map_res]
  exact h.theta_res _ ct cw _

def Kin (r : h.tm u d = x.d) (r' : h.tm u e = y.d) (f : x.sec ⟶ y.sec) : Prop :=
  (h.theta u x.w x.ps).Kin (h.theta u y.w y.ps) r r' ((h.ink u).metal f)

lemma kin_fills (a : x.Fills y) (cx : h.CutsOK x.ps) (cy : h.CutsOK y.ps)
    (r : h.tm u d = x.d) (r' : h.tm u e = y.d) (l : d ≤ e) :
    h.Kin r r' a.hom := by
  rw [Kin, WX.Paint.metal_fills]
  exact ((h.theta_feeds cx cy a.feeds).kin r).comp ((h.theta ..).kin_le r r' l _)


section
variable {h} {r : h.tm u d = x.d} {r' : h.tm u e = y.d} {r'' : h.tm u v = z.d}
variable {f : x.sec ⟶ y.sec} {g : y.sec ⟶ z.sec}

lemma Kin.comp (hf : h.Kin r r' f) (hg : h.Kin r' r'' g) :
    h.Kin r r'' (f ≫ g) := by
  rw [Kin, WX.Paint.metal_comp]
  exact Theta.Kin.comp hf hg

lemma Kin.lift [Mono g] (hg : h.Kin r' r'' g) (hf : h.Kin r r'' (f ≫ g)) :
    h.Kin r r' f := by
  rw [Kin, WX.Paint.metal_comp] at hf
  exact Theta.Kin.lift hg hf

lemma Kin.act (hf : h.Kin r r' f) {p q}
    (a : RepAt ((h.ink u).slot x.w x.ps) x.d p) (b : RepAt ((h.ink u).slot y.w y.ps) y.d q) :
    (h.edge u).Equivar (a.send b ((h.ink u).metal f))
      ((h.theta u x.w x.ps).actAt r a) ((h.theta u y.w y.ps).actAt r' b) :=
  Theta.Kin.act hf a b

lemma CutsOK.cons {ps : List (Cut (h.wx u).T)} (hp : h.CutsOK ps)
    {q} (hq : h.CutOK q) : h.CutsOK (q :: ps) := by
  intro p k
  rcases List.mem_cons.mp k with rfl|k
  · exact hq
  exact hp _ k

end

structure NeedleOK (n : (h.wx u).Needle) : Prop where
  F : h.CutOK n.F
  P : h.CutOK n.P
  Z : h.CutOK n.Z


lemma kin_fired {n : (h.wx u).Needle} (ok : h.NeedleOK n)
    (cx : h.CutsOK x.ps) (cy : h.CutsOK y.ps)
    (r : h.tm u d = x.d) (r' : h.tm u e = y.d) (l : d ≤ e)
    (a : n.Fired x y) : h.Kin r r' a.hom := by
  obtain ⟨p,hp⟩ := ok.P
  have hz := congrArg Subtype.val hp
  have m : h.tm u (d+p.val) = (n.mid x y).d :=
    (TMap.add ..).trans (congrArg₂ _ r hz)
  have k : h.tm u (e+p.val) = (n.lock y).d :=
    (TMap.add ..).trans (congrArg₂ _ r' hz)
  have cg := cy.cons ok.F
  have ck := cy.cons ok.Z
  obtain ⟨f,enter,check⟩ := a.through
  have hf : h.Kin r m f := by
    have : Mono a.midGate.hom := a.monic
    refine (h.kin_fills a.midGate cy cg m m le_rfl).lift ?_
    erw [enter]
    exact h.kin_fills a.toGate cx cg r m (le_add_of_nonneg_right p.property)
  have : Mono a.toLock.hom := a.mono
  refine (h.kin_fills a.toLock cy ck r' k (le_add_of_nonneg_right p.property)).lift ?_
  erw [← check]
  exact hf.comp (h.kin_fills a.midLock cy ck m k (add_le_add_left l _))

end P4.Context.Covers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
