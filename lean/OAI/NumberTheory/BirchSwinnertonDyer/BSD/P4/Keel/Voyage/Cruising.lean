module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel.Dock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Solo

/-!
# Laurent recurrence with evaluation

`helm`: integral raw Laurent recurrence (exact on lattice coefficients).

`send`: evaluation from homogeneous cochains, natural on all local lattices.
Used in particular for the unit lift for local probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Keel.Voyage
open Common P3.Raw SharedCat Reverb

variable {C : Context} (V : Voyage C)
variable (v : Place ℚ) {p : Nat.Primes}

lemma loc_inj : Function.Injective v.loc := (Ref.canon ℚ).loc_injective v

abbrev std := Dial.std _ (loc_inj v)

abbrev coastal := (V.localDock v).course (std v)

variable (p) in
/-- Integral Laurent recurrence on local lattice coefficients. -/
abbrev helm := (V.localDock v).cruise p (std v)

variable (u : Spread p V.D.W) (M : LRep p (GalAbs v.Completion))

abbrev sails := (V.localDock v).cone (std v) M

abbrev rig (n : ℕ) := (V.localDock v).rig (std v) (reduced M.obj n)

abbrev visit (n : ℕ) := play V.D V.e _ ≫ (V.rig v M n).axis.hom

abbrev source := (u.U.mapHomologicalComplex _).obj (M.obj.ambient v.loc)

theorem reaches :
    ∃ b : V.source v u M ⟶ (V.helm v p).obj M,
      Reaches b (∃ q : FPlace ℚ, v = Place.finite q ∧ q.p ≠ p) ∧
      Point u M.obj v.loc (V.sails v M) b (V.visit v M) :=
  Solo.laurent (M := M.obj) (r := std v) (Y := (levels p (V.coastal v)).obj M)
    (c := V.sails v M) V.live v u
    ⟨fun n => (V.rig v M n).axis,
      fun {_ _} t => (V.localDock v).square (std v) (descend M.obj t)⟩
    ((V.localDock v).converges (std v) M)

/-- Integral evaluation, characterized by point formula. -/
def send : V.source v u M ⟶ (V.helm v p).obj M := (V.reaches v u M).choose

theorem reaches_send :
    Reaches (V.send v u M) (∃ q : FPlace ℚ, v = Place.finite q ∧ q.p ≠ p) :=
  (V.reaches v u M).choose_spec.1

lemma point_send : Point u M.obj v.loc (V.sails v M) (V.send v u M) (V.visit v M) :=
  (V.reaches v u M).choose_spec.2

variable {M}

theorem naturality_send {N} (f : M ⟶ N) :
    (u.U.mapHomologicalComplex _).map (f.hom.ambient v.loc) ≫ V.send v u N =
      V.send v u M ≫ (V.helm v p).map f :=
  Point.natural (V.point_send v u M) (V.point_send v u N)
    (limit.isLimit _) f.hom _
    (fun n => (V.coastal v).map (reducedMap f.hom n))
    (naturality_leg p (V.coastal v) f)
    (fun n => play_square V.D V.e
      ((V.localDock v).here.coeff (std v) (reducedMap f.hom n))
      ((V.localDock v).square (std v) (reducedMap f.hom n)))


/-! ## Changing lane choices or dials -/

variable {T : Type} [Group T] [TopologicalSpace T]

/-- Arbitrary residual lanes for a Laurent precision tower; the transition
maps are still the induced ones. -/
structure Decking (r : Dial v.loc T) (N : LRep p T) where
  lane (n : ℕ) : ((V.localDock v).ship r (reduced N.obj n)).Weave
  step {i j} (f : op i ⟶ op j) : (lane i).complex ⟶ (lane j).complex
  induced {i j} (f : op i ⟶ op j) :
    step f = (lane i).hawser (lane j)
      ((V.localDock v).here.coeff r (descend N.obj f))
  reid i : step (𝟙 (op i)) = 𝟙 _
  trans {i j k} (f : op i ⟶ op j) (g : op j ⟶ op k) :
    step (f ≫ g) = step f ≫ step g

namespace Decking

variable {V v} {r : Dial v.loc T} {N : LRep p T}
  (x : Decking V v r N)

abbrev course : ℕᵒᵖ ⥤ CochainComplex (Curr C) ℤ where
  obj n := (x.lane n.unop).complex
  map f := x.step f
  map_id n := x.reid n.unop
  map_comp f g := x.trans f g

abbrev pop (_x : Decking V v r N) (n : ℕ) : Route
    ((V.localDock v).ship r (reduced N.obj n)).here
    ((V.localDock v).ship (std v) (reduced (N.res r.hom).obj n)).here :=
  (V.localDock v).here.toStd r (loc_inj v) _

abbrev over (n : ℕ) :=
  (x.lane n).iso (V.rig v (N.res r.hom) n) (x.pop n)
    ((V.localDock v).here.ofStd r (loc_inj v) (reduced N.obj n)) rfl rfl

/-- At all precisions, identification with helm's tower by the route to
the standard dial. -/
abbrev tack : x.course ≅ (levels p (V.coastal v)).obj (N.res r.hom) :=
  NatIso.ofComponents (fun n => x.over n.unop)
    (by
      rintro ⟨i⟩ ⟨j⟩ f
      change x.step f ≫ _ = _
      rw [induced]
      exact (x.lane i).hawser_square (x.lane j) (V.rig v (N.res r.hom) i)
        (V.rig v (N.res r.hom) j) ((V.localDock v).here.coeff r (descend N.obj f)) (x.pop j) (x.pop i)
        ((V.localDock v).here.coeff (std v) (descend (N.res r.hom).obj f)) rfl)

variable {x} {t : Cone x.course}

/-- The induced identification at the limit. -/
def turn (h : IsLimit t) : t.pt ≅ (V.helm v p).obj (N.res r.hom) :=
  h.conePointsIsoOfNatIso (limit.isLimit _) x.tack

lemma turn_comp (h : IsLimit t) (n : ℕ) :
    (turn h).hom ≫ (V.sails v (N.res r.hom)).π.app (op n) =
      t.π.app (op n) ≫ (x.over n).hom :=
  h.conePointsIsoOfNatIso_hom_comp (limit.isLimit _) x.tack (op n)

variable {u}

lemma compare (h : IsLimit t)
    {b : V.source v u (N.res r.hom) ⟶ t.pt}
    (hb : Point u (N.res r.hom).obj v.loc t b (fun n => (x.lane n).showMap)) :
    b ≫ (turn h).hom = V.send v u (N.res r.hom) := by
  refine (hb.natural (V.point_send v u (N.res r.hom)) (limit.isLimit _)
    (𝟙 _) _ (fun n => (x.over n).hom) (turn_comp h)
    (fun n => ?_)).symm.trans ?_
  · rw [CRep.modPow_id]
    exact play_square V.D V.e (x.pop n)
      ((x.lane n).square (V.rig v (N.res r.hom) n) (x.pop n))
  · have e : (𝟙 (N.res r.hom).obj : _ ⟶ _).ambient v.loc = 𝟙 _ :=
      (CRep.ambientFunctor _ v.loc).map_id _
    erw [e, (u.U.mapHomologicalComplex _).map_id, Category.id_comp]

end Decking
end BSD.P4.Keel.Voyage

end OAI.NumberTheory.BirchSwinnertonDyer
