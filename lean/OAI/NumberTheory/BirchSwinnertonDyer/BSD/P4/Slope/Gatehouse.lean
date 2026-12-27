module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Lease
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Kit

/-!
# Lease for the clipped arithmetic palette

For each vertex we use the isomorphism `enter` of a retained vertex
with its clipping, evaluated at the local member module.
To verify the edge squares:

* Along endpoint arrows, this is naturality in the module on a
  fixed clipping.
* Along internal arrows, this is the *same* module restricted,
  so use strict compatibility of `charge` with restriction and
  the trim formula relating larger and smaller clipping.

We stage the various definitional identifications (clipping to
hinge, walk moves and inks, internal score evaluation to abstract
lease) for efficiency.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open SharedCat Rect P3.Stars

variable {n : ℕ} {K : Ridge n} {p : Cfg} {C : Type*} [Category* C] [Abelian C]
variable {r : Rate p}

open Log P3.Global Category Canvas
attribute [local instance] Abelian.hasFiniteBiproducts

variable {M : Type}

namespace Gatehouse

variable {R : Type*} [Ring R] {X : Inks p M (Log.Raw R)}
    {s : Subring R} {u : Set ℝ} (o : X.OverOn (onAxes u) s) (N : RObj s C)

abbrev pane := (boarded o).post N.evalP

def entry {v} (h : onAxes u v) :
    (charge N).obj (RawOver.lift _ (o.obj h)) ≅ (pane o N).obj v :=
  (charge N).mapIso (o.enter h)

lemma nav {v w} (f : v ⟶ w) (h k) :
    (charge N).map (o.lifted f h k) ≫ (entry o N k).hom =
      (entry o N h).hom ≫ (pane o N).map f :=
  ((charge N).map_comp _ (o.enter k).hom).symm.trans
    (((charge N).congr_map (o.enter_nat f h k)).trans ((charge N).map_comp ..))

variable {N}

lemma turn {N' : RObj s C} (f : N ⟶ N') {v} (h : onAxes u v) :
    (chargeMap f).app _ ≫ (entry o N' h).hom =
      (entry o N h).hom ≫ ((boarded o).whisker (RObj.evalPMap f)).app v :=
  ((chargeMap f).naturality (o.enter h).hom).symm

variable {t : Subring R} {z : Set ℝ} (d : X.OverOn (onAxes z) t)
    (e : t ≤ s) (l : z ⊆ u) (N)

lemma turn_in {v} (k : onAxes z v) :
    (chargeMap (𝟙 (N.res (Subring.inclusion e)))).app _ ≫ (entry d _ k).hom =
      (entry o N (onAxes_w l _ k)).hom ≫ ((stair d o e l).post N.evalP).app v := by
  rw [chargeMap_id, id_comp]
  let w := onAxes_w (p := p) (M := M) l
  have eq : ((o.fewer w).enter k).hom =
      (o.enter (w _ k)).hom ≫ o.trim w v := by
    rw [o.trim_eq w k, Iso.hom_inv_id_assoc]
  exact ((charge N).congr_map eq).trans ((charge N).map_comp ..)

def Square (N' : RObj t C) (f : N.res (Subring.inclusion e) ⟶ N')
    (g : pane o N ⟶ pane d N') : Prop :=
  ∀ v (h : onAxes u v) (k : onAxes z v),
    (chargeMap f).app _ ≫ (entry d N' k).hom =
      (entry o N h).hom ≫ g.app v

lemma square_in :
    Square o N d e _ (𝟙 _) ((stair d o e l).post N.evalP) :=
  fun _ _ k => turn_in o N d e l k

variable {N}

lemma square {N' : RObj s C} (f : N ⟶ N') :
    Square o N o le_rfl N' f ((boarded o).whisker (RObj.evalPMap f)) :=
  fun _ h _ => turn o f h

end Gatehouse

section

universe a

variable {I : Type} {R : Type a} [Ring R] {σ : Supports I R} {ν : Block I → Set ℝ}
    (T : Atlas p M ν σ) {s : PathShape I n} (W : Walk σ s)

private lemma slide
    (P : ∀ A D : Block I, ∀ h : D.s ⊆ A.s, ∀ U : σ.Mod A.s, ∀ V : σ.Mod D.s,
      (σ.res U h ⟶ V) → ((T.office A U).ink ⟶ (T.office D V).ink) → Prop)
    (tilt : ∀ A D h U, P A D h U (σ.res U h) (𝟙 _) ((T.hinge h).edge.post U.evalP))
    (shunt : ∀ A U V (f : U ⟶ V), P A A (Set.Subset.refl _) U V f
      ((T.door A).panel.ink.whisker (RObj.evalPMap f)))
    {i j} (a : i ⟶ j) :
    P (zone s i) (zone s j) (zone_le s a) (W.member i) (W.member j) (W.pass a) (W.move T a) := by
  have eq := tilt _ _ (zone_le s a) (W.member i)
  cases a with
  | back | next => exact eq
  | f i => exact shunt _ _ _ (W.link i).f
  | g i => exact shunt _ _ _ (W.link i).g

end

section

universe a

variable {I : Type} {R : Type a} [Ring R] {σ : Supports I R} {s : PathShape I n}
    (W : Walk σ s) {X : Inks p M (Log.Raw R)} {u : Zig n → Set ℝ}

open Gatehouse

variable (o : ∀ i, X.OverOn (onAxes (u i)) (shard σ s i))

abbrev keyRow (i) := pane (o i) (W.member i)

variable (g : ∀ {i j}, (i ⟶ j) → (keyRow W o i ⟶ keyRow W o j))

private def depot
    (sq : ∀ {i j} (a : i ⟶ j),
      Square (o i) (W.member i) (o j) (σ.mono (zone_le s a)) (W.member j) (W.pass a) (g a)) :
    Lease W X ⟨keyRow W o, g⟩ (fun i => onAxes (u i)) where
  over := o
  entry i _ h := entry (o i) (W.member i) h
  nav i _ _ f h k := nav (o i) (W.member i) f h k
  turn a v h k := sq a v h k

end

variable {B : Basin} (T : Palette B p M)
    {s : PathShape B.toContext.Supply n} (W : Walk B.toContext.supply s)

local notation "nom" => Backdrop.nominal_standard_basin B

private abbrev lock (i) := T.overGate (zone s i)

private lemma bolt {i j} (a : i ⟶ j) :
    Gatehouse.Square (lock T (s := s) i) (W.member i) (lock T (s := s) j)
      (B.toContext.supply.mono (zone_le s a)) (W.member j) (W.pass a) (W.move T.atlas a) :=
  slide T.atlas W
    (fun A D h U => Gatehouse.Square (T.overGate A) U (T.overGate D) (B.toContext.supply.mono h))
    (fun A D h U => Gatehouse.square_in (T.overGate A) U (T.overGate D)
      (B.toContext.supply.mono h) (B.toContext.area_mono h))
    (fun A _ _ f => Gatehouse.square (T.overGate A) f)
    a

private def latch : (W.roster T.atlas).Key W (T.ink nom) :=
  depot W (lock T) (W.move T.atlas) (bolt T W)

private lemma attend
    (k : ∀ i, (K.list i : Set ℝ) ⊆ B.toContext.area (zone s i)) :
    (W.roster T.atlas).Drill K (T.rate (.nominal _)) where
  sub := k
  ready i := Ready.wash (X := (T.door (zone s i)).panel.ink)
    (T.ready nom (fits_nominal _)) (Wash.free (W.member i).evalP)

/-- Reduce testing the palette system on a ridge to the frames
leased from its nominal main pigment. -/
theorem road [Finite M] {s : PathShape B.toContext.Supply 5} {K : Ridge 5}
    {m : ℤ} (hm : 0 ≤ m) (k : K.Long m)
    (l : ∀ i, (K.list i : Set ℝ) ⊆ B.toContext.area (zone s i))
    (h : ∀ (W : Walk B.toContext.supply s)
      (P : Parade K Seats (T.rate (.nominal _))),
      P.Key W ((T.ink nom).pigment .main) → Snow 5 m P.V) :
    T.system.Vanishes m s :=
  vanishes T.atlas m fun W => Roster.via hm k (latch T W) (attend T W l) (h W)

end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
