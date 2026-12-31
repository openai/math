module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Clip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Labels
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Tower.PearlFrame
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Quay.Plant

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-!
The recovery interpretation on a bounded span. Alignments restrict
bijectively; realization of an alignment by a Y map is detected on
the bounded matches.
-/

section

open Function

variable {k l l' : Type} [CommRing k] [CommRing l] [CommRing l']
variable {e : Retag k l} {e' : Retag k l'}
variable {D : Display k} {E : Display l} {E' : Display l'}
variable {G H : Type} [Group G] [Group H]
variable {S : Deck E G} {T : Deck E' H}
variable {F : View e D S.quot} {F' : View e' D T.quot} {s : Size}

private lemma ext (a b : Deck.Alignment F F') (m : ∀ g, a.motion g = b.motion g)
    (d : ∀ X x, a.dial X x = b.dial X x) : a = b := by
  have : a.motion = b.motion := MulEquiv.ext m
  have : a.dial = b.dial := funext₂ d
  cases a; cases b; congr

variable [IsPrest D] [IsPrest E] [IsPrest E']
variable [IsDenseView F] [IsDenseView F'] [Refines s S.quot]

theorem clip_bijective (u : S.UniversalDiscrete) (u' : T.UniversalDiscrete) :
    Bijective (clip (F := F) (F' := F') s) := by
  constructor
  · intro a b h
    obtain ⟨c,⟨m,d⟩,_⟩ := Deck.alignment_unique u a b
    obtain rfl : c = 1 := (clip_unique u (clip s a) (clip s b)).unique
      ⟨m,fun X => d (val X)⟩ (by rw [h];simp)
    exact (ext _ _ (by simpa using m) (by simpa using d)).symm
  · intro b
    obtain ⟨a⟩ := Deck.hasAlignment F F' u u'
    obtain ⟨c,⟨m,d⟩,_⟩ := clip_unique u (clip s a) b
    exact ⟨a.left c⁻¹, (ext b (clip s (a.left c⁻¹))
      (fun g => by rw [m]; change _ = c⁻¹ * _ * c⁻¹⁻¹;rw [inv_inv];rfl)
      (fun X x => by rw [d]; change _ = _ * c⁻¹⁻¹;rw [inv_inv];rfl)).symm⟩
end

open Ambient Opposite

variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {G H : Type} [Group G] [Group H] {F : Frame k G} {F' : Frame l H}
variable [Quay F] [Quay F']
variable {p : F.site.Sh ⥤ C} {q : F'.site.Sh ⥤ C}
variable {S : Ambient.Tower p} {T : Ambient.Tower q}
variable {e : Retag k l} {σ : S.aff ≅ e.functor ⋙ T.aff}
variable {u : Unison σ (Quay.plant F) (Quay.plant F')}
variable {s : Size}

private lemma detected {D : Display k} {E : Display l}
    [IsPrest D] [IsPrest E] (I : View e D E) [IsDenseView I]
    (hit : ∀ X : E.Test, ∃ Y, Nonempty (X ⟶ Y) ∧ s.ok Y.base)
    {P : E.Psh} (hp : Presheaf.IsSheaf E.J P) (a b : P.sections)
    (h : ∀ X : D.Test, s.ok X.base → a.1 (op (I.obj X)) = b.1 (op (I.obj X))) :
    a = b := by
  let clip := (send s E).functor.op.sectionsPrecomp (P := P)
  have : clip a = clip b := (sections s I _
      ((send s E).functor.op_comp_isSheaf_of_isSheaf _ _ _ hp)).1
      (Subtype.ext (funext fun X => h (val X.unop) X.unop.data.property))
  apply Subtype.ext; funext X
  obtain ⟨Y,⟨f⟩,h⟩ := hit X.unop
  rw [← a.2 f.op, ← b.2 f.op]
  exact congrArg (fun z => P.map f.op (z.1 (op (cut Y h)))) this

variable {W : C}

private abbrev beads (S : Ambient.Tower p) (W : C) : (Quay.unarySite F).Psh :=
  Ambient.Tower.up.functor.op ⋙ S.test W

private def beadSection (S : Ambient.Tower p) (f : leg p false ⟶ W) : (beads S W).sections :=
  ⟨fun X => S.bead ((Quay.deck F).incl.obj X.unop) ≫ f,by
    intro Y X a
    change S.map (Ambient.Tower.up.map a.unop) ≫ S.bead ((Quay.deck F).incl.obj Y.unop) ≫ f = _
    erw [← Category.assoc,S.natural_up]
    rfl⟩

private lemma matching_ext (h : Steady s F) (A : Deck.Alignment u.L u.R)
    {f g : leg p false ⟶ W}
    (same : ∀ (X : u.W.Test) a b, s.ok X.base →
      (∀ x, A.dial X x * A.motion a = b) →
        S.pearl.atIndex (u.L.obj X) a ≫ f = S.pearl.atIndex (u.L.obj X) a ≫ g) :
    f = g := by
  suffices beadSection S f = beadSection S g from
    S.pearl.collect.ext (fun X => congrArg (fun v => v.1 (op X)) this)
  apply detected (s := s) A.source.route
  · intro X
    obtain ⟨M⟩ := h.start (Ambient.Tower.up.obj X)
    exact ⟨M.dst,⟨M.a⟩,M.ok⟩
  · exact Ambient.Tower.up.isSheaf (S.sheaf _)
  intro X hx
  let Y := (Quay.deck F).incl.obj (A.source.obj X)
  let Z := u.L.obj (A.slates.proj.obj X)
  have e : S.bead Y = S.map ((Quay.plant F).map (A.source.adj X)) ≫
      S.pearl.atIndex Z (A.source.index X) := by
    change _ = _ ≫ S.bead Z ≫ action p _ _
    erw [← Category.assoc,S.natural,A.source.adj_tag,Category.assoc]
    change _ = S.bead Y ≫ (action p false _ * action p false _)
    rw [← map_mul,inv_mul_cancel,map_one,End.one_def,Category.comp_id]
  change S.bead Y ≫ f = S.bead Y ≫ g
  rw [e,Category.assoc,Category.assoc]
  exact congrArg _ (same _ _ _ hx (A.slates.label X).agree)

/-- Realization of a bounded-span deck alignment: respecting matched
labels, local to bounded matches. -/
def Plays (a : SmallAlignment s u.L u.R) (y : leg p false ≅ leg q false) : Prop :=
  ∀ X g h, (∀ x, a.dial X x * a.motion g = h) →
    S.pearl.atIndex (u.L.obj (val X)) g ≫ y.hom =
      (u.twin (val X)).hom ≫ T.pearl.atIndex (u.R.obj (val X)) h

theorem plays_iff (h : Steady s F) (A : Deck.Alignment u.L u.R)
    (y : leg p false ≅ leg q false) :
    Plays (clip s A) y ↔ Pearl.Plays S.pearl T.pearl A y := by
  refine ⟨fun hy => ?_,fun h X => h (val X)⟩
  obtain ⟨w,hw,_⟩ := Pearl.plays_iso S.pearl T.pearl A
  have e : y = w := Iso.ext (matching_ext h A
    (fun X _ _ hx g => (hy (cut X hx) _ _ g).trans (hw X _ _ g).symm))
  exact e ▸ hw

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-!
More explicitly, the torsor-groupoid classification using standard
objects (=pushout formula), in the bounded case. Also some helpers
on working in presentations after restriction.
-/

open TopologicalSpace Opposite

variable {k : Type} [CommRing k] {D : Display k} [IsSite D]
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable (s : Size)

def snipTorsor (P : Sites.Torsor D H) : Sites.Torsor (small s D) H where
  presheaf := (send s D).functor.op ⋙ P.presheaf
  isSheaf := (send s D).functor.op_comp_isSheaf_of_isSheaf _ _ _ P.isSheaf
  act {X} := P.act (X := val X)
  act_one {X} := P.act_one (X := val X)
  act_mul {X} := P.act_mul (X := val X)
  natural f := P.natural (valMap f)
  regular {X} := P.regular (X := val X)
  inhabit X := locally_small (P.inhabit (val X))

def snipHom {P Q : Sites.Torsor D H} (a : P.Hom Q) :
    (snipTorsor s P).Hom (snipTorsor s Q) where
  app {X} := a.app (X := val X)
  natural f := a.natural (valMap f)
  eqvt {X} := a.eqvt (X := val X)

variable {G : Type} [Group G] [TopologicalSpace G] (T : TransLaw D G)

abbrev standard (φ : G →ₜ* H) := snipTorsor s (T.standard φ)

def frame (φ : G →ₜ* H) :
    (standard s T φ).Frame ((T.pull (send s D)).push φ) where
  val X := (T.push φ).frame.val (val X)
  natural f := (T.push φ).frame.natural (valMap f)

variable {φ ψ : G →ₜ* H}

/-- Reading the restriction of a conjugator arrow yields that conjugator. -/
lemma read_arrow (c : H) (h : ∀ g, c * φ g = ψ g * c) (X : (small s D).Test) (x) :
    ((frame s T φ).read (frame s T ψ) (snipHom s (T.arrow c h))).val X x = c := by
  let P := standard s T ψ
  let v := (frame s T ψ).val X
  let y := (snipHom s (T.arrow c h)).app ((frame s T φ).val X)
  change P.coord v y x = c
  suffices P.coord v y = ContinuousMap.const _ c from congrArg (· x) this
  symm; apply (P.act_eq_iff ..).mp
  refine ULift.ext _ _ ?_
  change 1 * (ContinuousMap.const _ c) = (ContinuousMap.const _ c) * 1
  apply ContinuousMap.ext; intro z; change 1 * c = c * 1; simp

variable [MetrizableSpace H]

theorem arrows (u : Universal (T.pull (send s D)))
    (a : (standard s T φ).Hom (standard s T ψ)) :
    ∃! c, ∃ h, snipHom s (T.arrow c h) = a := by
  let r := (frame s T φ).read (frame s T ψ)
  obtain ⟨c,⟨h,w⟩,q⟩ := u.conjugator (r a)
  refine ⟨c,⟨h,r.injective ?_⟩,?_⟩
  · exact TransLaw.Hom.ext (funext fun X => ContinuousMap.ext fun x =>
      (read_arrow ..).trans (w X x).symm)
  · rintro d ⟨h',e⟩
    exact q _ ⟨h',by rw [← e];exact read_arrow s T d h'⟩

theorem essSurj (u : Universal (T.pull (send s D))) (P : Sites.Torsor (small s D) H) :
    ∃ φ, ∃ a : (standard s T φ).Hom P, ∃ b : P.Hom (standard s T φ),
      (∀ {X} (v : (standard s T φ).obj X), b.app (a.app v) = v) ∧
      (∀ {X} (v : P.obj X), a.app (b.app v) = v) := by
  obtain ⟨φ,⟨p⟩⟩ := u.versal P
  exact ⟨φ,(frame s T φ).send p,p.send (frame s T φ),
    fun _ => Torsor.Frame.send_send ..,fun _ => Torsor.Frame.send_send ..⟩

theorem snipSheafification {P Q : D.Psh} (f : P ⟶ Q)
    (h : Presheaf.IsSheaf D.J Q ∧ IsIso ((presheafToSheaf D.J _).map f)) :
    Presheaf.IsSheaf (small s D).J ((send s D).functor.op ⋙ Q) ∧
      IsIso ((presheafToSheaf (small s D).J _).map
        (Functor.whiskerLeft (send s D).functor.op f)) := by
  refine ⟨(send s D).functor.op_comp_isSheaf_of_isSheaf _ _ _ h.1, ?_⟩
  have := h.2
  let c := (send s D).functor.pushforwardContinuousSheafificationCompatibility
    (Type 1) (small s D).J D.J
  have eq := c.hom.naturality f
  have : IsIso ((presheafToSheaf D.J _ ⋙ restrict s D).map f) :=
    (restrict s D).map_isIso ((presheafToSheaf D.J _).map f)
  have := IsIso.of_isIso_fac_right eq
  exact this

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

variable {k : Type} [CommRing k] {D : Display k} {s : Size}
variable {X Y : (small s D).Test}

theorem iso_iff (f : X ⟶ Y) : IsIso f ↔ IsIso (valMap f) :=
  ⟨fun _ => (send s D).functor.map_isIso f,fun h =>
    @isIso_of_reflects_iso _ _ _ _ _ _ f (send s D).functor h _⟩

theorem bounded_fibered [IsPrest D] :
    (∀ {X Y : (small s D).Test} (f : X ⟶ Y), Cartesian f) ∧
    ∀ Y : (small s D).Test, ∀ (A : Aff k) (_ : s.ok A) (p : A ⟶ Y.base),
      ∃ (x : (small s D).Obj A) (f : Display.Test.mk _ x ⟶ Y), baseMap f = p := by
  refine ⟨fun f => all_cartesian f, ?_⟩
  intro Y A h p
  obtain ⟨x,f,_,e⟩ := IsPrest.hasLift (val Y) p
  exact ⟨⟨x,h⟩,f,e⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
