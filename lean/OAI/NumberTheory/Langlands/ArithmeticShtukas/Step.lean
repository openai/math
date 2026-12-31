module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sail
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Push
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneRetake
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Solvent
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Twins
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Mirror
public import OAI.NumberTheory.Langlands.Duct
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.CrateTransfer
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Polish

/-!
# A direct step

When a proposing map of seed graphs agrees yearwise along the bridge,
it launches a direct motion of scenes once we have a fair trip. We
accommodate a right leg on exactly the left seed graph (using the
proposal). This is useful when the target station admits more tokens
than the source.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open _root_.CategoryTheory DG
open LatticeModifications PIT Probe Lab
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J D ι : Type} [AddCommGroup D]
variable {M : Machine I} {N : Machine J}
variable {B : Bridge M N} {L : Lab ι}
variable {P : Playbill M D ι} {Q : Playbill N D ι}

namespace Bridge

variable {G : Grove M} {K : Grove N}

/-- Proposal, before yaws. -/
structure Foothold (B : Bridge M N) (g : G.graph.Map K.graph) : Prop where
  width (x) : (G.grain x).width = (K.grain (g.obj x)).width
  wrapped (x) : B.Wrapped (G.grain x).box (K.grain (g.obj x)).box
  identity (x) :
    B.Matched (Shoot.id _ (G.grain x)).mx (Shoot.id _ (K.grain (g.obj x))).mx
  matched {x y} (e : G.edge x y) : B.Matched e.shoot.mx (g.map e).shoot.mx

/-- Year matching for a proposal, after yaws. -/
structure Step (B : Bridge M N) {eff eff' : D → Prop}
    (f : (G.seeds eff).Map (K.seeds eff')) : Prop where
  seed (x) : B.Pair (G.sheet x) (K.sheet (f.obj x))
  matched {x y} (e : (G.seeds eff).edge x y) : B.Matched (G.mx _ e) (K.mx _ (f.map e))

lemma Foothold.step {g : G.graph.Map K.graph} (h : B.Foothold g) (eff : D → Prop) :
    B.Step (g.box (.id (relief eff))) where
  seed x := ⟨h.wrapped x.1, h.width x.1, rfl⟩
  matched {_ _} e := by
    cases e with
    | horizontal f _ => exact h.matched f
    | vertical x _ => exact h.identity x

end Bridge


variable {σ : Type} [Fintype σ] {d : σ → ℕ}
variable {c : Abacus M D (Line ℚ d)} {u : Allow M D}
variable {c' : Abacus N D (Line ℚ d)} {u' : Allow N D}
variable {f : P.seeds.Map Q.seeds}

abbrev Tandem
    (B : Bridge M N) (c : Abacus M D (Line ℚ d)) (u : Allow M D)
    (c' : Abacus N D (Line ℚ d)) (u' : Allow N D)
    (f : P.seeds.Map Q.seeds) :=
  Trip (P := P) (Q := Q) B f.obj ⟨.id _,c,u⟩ ⟨.id _,c',u'⟩

abbrev TandemOn
    (B : Bridge M N) (c : Abacus M D (Line ℚ d)) (u : Allow M D)
    (c' : Abacus N D (Line ℚ d)) (u' : Allow N D)
    (f : P.seeds.Map Q.seeds) :=
  Trip (P := P) (Q := Q) (G := P.seeds) B id ⟨.id _,c,u⟩ ⟨f,c',u'⟩

variable [SailLaw]

def Tandem.ride
    {t : Tandem B c u c' u' f} (s : B.Step f) (h : t.Fair L)
    (a : Away (P.scene L) (Q.scene L))
    (i : (gens (P.scene L)).post a.h ≅ (gens (Q.scene L)).pre f) :
    t.rein.Route (gens (P.scene L)) (gens (Q.scene L)) (probeHigh d) a.h :=
  Trip.route h (t.solves_strict (p := f) (fun e => s.matched e)) a i

lemma Tandem.routed
    {t : Tandem B c u c' u' f} (s : B.Step f) (h : t.Fair L)
    {a : Away (P.scene L) (Q.scene L)} (p : Direct (P.scene L) (Q.scene L) f a) :
    Nonempty (t.rein.Route (gens (P.scene L)) (gens (Q.scene L)) (probeHigh d) a.h) :=
  p.gen.elim fun i => ⟨Tandem.ride s h a i⟩

variable [SealLaw] [CastLaw] [CanvasLaw]

lemma TandemOn.direct
    {t : TandemOn B c u c' u' f} (s : B.Step f) (h : t.Fair L) :
    ∃ a, Direct (P.scene L) (Q.scene L) f a := by
  obtain ⟨_,pol⟩ := h.1
  have a := Scene.dense_id pol.valid.ready Seal.Mode.direct
  obtain ⟨g,p,j⟩ := (SailLaw.sail _ h).2 a _
    (t.solves_strict (p := .id _) (fun e => s.matched e))
  exact ⟨g,p,j⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

end
end

/-!
# Year agreement of steps

Deck growth, height drain, reindexing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open _root_.CategoryTheory DG
open LatticeModifications PIT Probe Lab
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J D ι : Type} [AddCommGroup D]
variable {M : Machine I} {N : Machine J}
variable {B : Bridge M N} {L : Lab ι}
variable {P : Playbill M D ι} {Q : Playbill N D ι}

namespace Bridge
open Filter Supply

section deck
variable {R : M.Revision} {H : Hedge M} {K : Hedge (M.revise R)}
variable (m : ∀ i, M.Mask i)

def double (R : M.Revision) (H : Hedge M) : Bridge M (M.revise R) where
  Ω := I
  f := H.st.U.f
  l := id
  col _ := Unit
  r i _ := i
  maskL := m
  maskR i _ := m i
  enamel i := twins _ _ (H.st.K i).tokens

private lemma housed {a} (g : H.Grown a) :
    ∀ᶠ i in H.st.U.f, (a.box i).Housed (H.st.K i).tokens :=
  g.usage.valid.mono fun _ h _ => Housed.deg h

private lemma double_shoot (s : H.Includes K)
    {a b} (x : H.Grown a) (y : H.Grown b)
    {f : Shoot M a b} {g : Shoot (M.revise R) a b}
    (h : ∀ᶠ i in H.st.U.f, (f.val i).Twin (g.val i)) :
    (double m R H).Matched f.mx g.mx :=
  (((s.covers.and (housed x)).and (housed y)).and h).mono fun _ t =>
    (twins.matched_iff t.1.1.1 t.1.1.2 t.1.2).mpr (fun _ _ => t.2)

lemma foothold_double (s : H.Includes K) :
    (double m R H).Foothold s.graph where
  width _ := rfl
  wrapped _ := .of_forall fun _ => twins.wrapped ..
  matched {x y} e := double_shoot m s x.property y.property (s.twin x.property y.property e.shoot)
  identity x := double_shoot m s x.property x.property
    (s.covers.mono fun _ c => Car.Twin.ofEq _ c rfl _)

end deck


variable {H : Hedge M} {π : J → I} {K : Hedge (M.retake π)}

def repeatAt (π : J → I) (m : ∀ j, M.Mask (π j)) (V : UFrame J) :
    Bridge M (M.retake π) where
  Ω := J
  f := V.f
  l := π
  col _ := Unit
  r i _ := i
  maskL := m
  maskR i _ := m i
  enamel _ := mirror _

lemma foothold_repeatAt (s : H.Reprise π K) (m : ∀ j, M.Mask (π j)) (V : UFrame J) :
    (repeatAt π m V).Foothold s.graph where
  width _ := rfl
  wrapped _ := .of_forall fun _ => mirror.wrapped _ _
  identity _ := .of_forall fun _ => mirror.matched_iff.mpr rfl
  matched _ := .of_forall fun _ => mirror.matched_iff.mpr rfl

lemma foothold_widen {G : Guard M} (s : G.Narrower H.guard H.st.U)
    (m : ∀ i, M.Mask i) (U : UFrame I) :
    (repeatAt id m U).Foothold (H.widen s) where
  width _ := rfl
  wrapped _ := .of_forall fun _ => mirror.wrapped _ _
  identity _ := .of_forall fun _ => mirror.matched_iff.mpr rfl
  matched _ := .of_forall fun _ => mirror.matched_iff.mpr rfl

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

end
end

/-!
# Recore via the yearly courier

A yearwise courier is the heart of a duct; it carries both legality
and bridge enamel. To preserve the support requirement we use
the region-carrying property of the embedding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications PIT Coat Cart

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}]

namespace Courier
variable (q : Courier)

lemma rank_img (X : q.N) :
    q.D'.B.rank (q.img X) = q.D.B.rank X :=
  q.emb.rank_on X

lemma send_supports {r s} (h : q.emb.Carries r s)
    {X Y : q.N} {f : q.D.B.Arr X Y}
    (a : q.D.B.s.Supports r f) :
    q.D'.B.s.Supports s (q.send f) :=
  h.supports_mat a

lemma car_supports {r s} (h : q.emb.Carries r s)
    {g X Y} {f : q.C g X Y}
    (a : q.D.B.s.Supports r f.arr) :
    q.D'.B.s.Supports s (q.car f).arr :=
  (q.send_supports h a).seq (q.D'.B.s.supports_passive _ _)

end Courier

namespace Corral

variable {I : Type} (q : I → Courier)

abbrev src : Machine I where
  bench i := (q i).D.B
  R i := (q i).R
  Mask _ := Unit

abbrev dst : Machine I where
  bench i := (q i).D'.B
  R i := (q i).R'
  Mask _ := Unit

def duct : Duct (src q) (dst q) (fun i => (q i).img) where
  car i := (q i).car

def bridge (U : UFrame I) : Bridge (src q) (dst q) where
  Ω := I
  f := U.f
  l := id
  col _ := Unit
  r i _ := i
  maskL _ := ()
  maskR _ _ := ()
  enamel i := (q i).enamel

lemma foothold (U : UFrame I)
    {h : Hedge (src q)} {k : Hedge (dst q)} (s : (duct q).Clear h k) :
    (bridge q U).Foothold s.graph where
  width _ := rfl
  wrapped _ := .of_forall fun i => (q i).wrapped _
  identity x := .of_forall fun i =>
    let p := (q i).pair (x.val.box i)
    Enamel.Matched.mk (p := p) (q := p)
      (fun _ _ => Enamel.EntMate.id ((q i).atom _))
  matched _ := .of_forall fun i => (q i).matched _

lemma same (U : UFrame I) {a b} (f : Shoot (src q) a b)
    (g : Shoot (dst q) (a.duct (fun i => (q i).img)) (b.duct (fun i => (q i).img)))
    (h : (bridge q U).Matched f.mx g.mx) :
    Shoot.Same U ((duct q).shoot f) g :=
  Filter.Eventually.mono h fun i h =>
    let e := ((q i).matched_iff ..).mp h
    congrFun (congrFun e ()) ()

end Corral
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
