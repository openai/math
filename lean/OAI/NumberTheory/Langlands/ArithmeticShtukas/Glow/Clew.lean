module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Mast
import OAI.NumberTheory.Langlands.LatticeModifications.Test.High

/-!
# Clews and seams

Packet-calibrated constructions on test functors. We'll be lifting
a packet diagram to an enhanced-weight diagram over a cube. Here
we only deal with the individual test functors and arrows between them.

We can work throughout with ordinary calibrations `Clew` (packet comparison
isos) rather than tracking how transformations are induced via the dg
localization. This is because we have strict negative-Ext vanishing on
all packets in the relevant tests. The method lets us stay agnostic about
how the relief action itself, etc., has been lifted to enhanced arrows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications Cube Collapse

variable {ι κ γ : Type} {V : Test ι} {U : Test κ} {T : Test γ}

def Still (U : Test κ) :=
  ∀ x y, U.T.NoNeg (U.gen.obj x) (U.gen.obj y)

structure Clew (F : Enh V.T U.T) (f : V.Packet ⥤ U.Packet) where
  app x : F.ob (V.gen.obj x) ≅ U.gen.obj (f.obj x)
  naturality {x y} (u : x ⟶ y) :
    F.h.map (V.gen.map u) ≫ (app y).hom = (app x).hom ≫ U.gen.map (f.map u)

namespace Clew

variable {F G H : Enh V.T U.T} {f g h : V.Packet ⥤ U.Packet}
    (a : Clew F f) (b : Clew G g)

def Sew (α : F ⟶ G) (u : f ⟶ g) :=
  ∀ x, atV α (V.gen.obj x) ≫ (b.app x).hom = (a.app x).hom ≫ U.gen.map (u.app x)

def iso : V.gen ⋙ F.h ≅ f ⋙ U.gen :=
  NatIso.ofComponents a.app (fun x => a.naturality x)

lemma unit : a.Sew a (𝟙 _) (𝟙 _) := by
  intro x
  rw [atV_id,Category.id_comp,NatTrans.id_app,U.gen.map_id,Category.comp_id]

@[instance_reducible] def ofIso (i : V.gen ⋙ F.h ≅ f ⋙ U.gen) : Clew F f :=
  ⟨i.app, fun u => i.hom.naturality u⟩

def up [Test.PushLaw] (u : V.Up U) : Clew u.lift u.f :=
  ofIso u.lift_gen.some

def one (V : Test ι) : Clew V.T.eta (𝟭 V.Packet) :=
  ofIso (eqToIso (by rw [DGCat.eta_h]; rfl))

variable {a b} {c : Clew H h} {α : F ⟶ G} {u : f ⟶ g}

lemma Sew.comp (s : a.Sew b α u)
    {β : G ⟶ H} {v} (t : b.Sew c β v) : a.Sew c (α ≫ β) (u ≫ v) := by
  intro x
  rw [atV_comp,Category.assoc,t x,← Category.assoc,s x,
    Category.assoc,NatTrans.comp_app,U.gen.map_comp]

section

variable (a b)
include a b

private lemma quiet (z : Still U) (x y) : U.T.NoNeg (F.ob (V.gen.obj x)) (G.ob (V.gen.obj y)) :=
  (z _ _).of_iso (a.app x).symm (b.app y).symm

variable [MoritaLaw]

theorem silent (z : Still U) : (V.T ⇉ U.T).NoNeg F G :=
  (V.presented U.T).noNeg (quiet a b z)


theorem lift (z : Still U) (u : f ⟶ g) : ∃ α, a.Sew b α u := by
  obtain ⟨α,e⟩ := (V.presented U.T).toControl.lift (quiet a b z)
    (a.iso.hom ≫ Functor.whiskerRight u U.gen ≫ b.iso.inv)
  refine ⟨α,fun x => ?_⟩
  erw [e,NatTrans.comp_app,NatTrans.comp_app,Category.assoc,Category.assoc]
  change _ ≫ _ ≫ (b.app x).inv ≫ _ = _
  rw [(b.app x).inv_hom_id,Category.comp_id]
  rfl

theorem lift_iso (z : Still U) (i : f ≅ g) : ∃ e : F ≅ G, a.Sew b e.hom i.hom := by
  obtain ⟨α,h⟩ := a.lift b z i.hom
  have : IsIso α := (V.presented U.T).reflects _ (fun x => by
    have : IsIso (atV α _ ≫ (b.app x).hom) := by rw [h x]; infer_instance
    exact IsIso.of_isIso_comp_right _ (b.app x).hom)
  exact ⟨asIso α,h⟩

variable {a b}

theorem Sew.eq (s : a.Sew b α u) (z : Still U) {β} (t : a.Sew b β u) : α = β :=
  (V.presented U.T).toControl.ext (quiet a b z) fun x =>
    (cancel_mono (b.app x).hom).mp ((s x).trans (t x).symm)

lemma Sew.identify (s : a.Sew b α u) (z : Still U) {β v} (t : a.Sew b β v)
    (e : ∀ x, u.app x = v.app x) : α = β := by
  have : u = v := NatTrans.ext (funext e)
  exact s.eq z (this.symm ▸ t)

end

/-- Adjust the enhanced side. -/
def via (a : Clew F f) (i : G ≅ F) : Clew G f where
  app x := isoV i _ ≪≫ a.app x
  naturality {x y} u := by
    have sq :
        G.h.map (V.gen.map u) ≫ atV i.hom _ = atV i.hom _ ≫ F.h.map (V.gen.map u) :=
      (natH i.hom).naturality _
    change _ ≫ atV i.hom _ ≫ _ = (atV i.hom _ ≫ _) ≫ _
    rw [← Category.assoc,sq,Category.assoc,a.naturality,Category.assoc]

lemma Sew.via (s : a.Sew b α u)
    {F' G' : Enh V.T U.T} {i : F' ≅ F} {j : G' ≅ G} {α'}
    (sq : α' ≫ j.hom = i.hom ≫ α) :
    (a.via i).Sew (b.via j) α' u := by
  intro x
  change _ ≫ atV j.hom _ ≫ _ = (atV i.hom _ ≫ _) ≫ _
  rw [← Category.assoc,← atV_comp,sq,atV_comp,Category.assoc,s x,Category.assoc]

section

variable {L : Enh U.T T.T} {l : U.Packet ⥤ T.Packet}

private lemma post {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D)
    {x y z w : C} {x' y' : D}
    {a : x ⟶ y} {b : z ⟶ w} {c : x' ⟶ y'}
    {i : x ⟶ z} {j : y ⟶ w} {k : F.obj z ⟶ x'} {l : F.obj w ⟶ y'}
    (h : a ≫ j = i ≫ b) (g : F.map b ≫ l = k ≫ c) :
    F.map a ≫ F.map j ≫ l = (F.map i ≫ k) ≫ c := by
  rw [← Category.assoc,← F.map_comp,h,F.map_comp,Category.assoc,g,Category.assoc]

def pair (a : Clew F f) (b : Clew L l) : Clew (L.comp F) (f ⋙ l) where
  app x := L.h.mapIso (a.app x) ≪≫ b.app _
  naturality u := by
    rw [DGCat.Obj.comp_h_map]
    exact post L.h (a.naturality u) (b.naturality _)

lemma Sew.post (s : a.Sew b α u) (d : Clew L l) :
    (a.pair d).Sew (b.pair d) (postMap L α) (Functor.whiskerRight u l) := by
  intro x
  rw [atV_postMap]
  exact Clew.post L.h (s x) (d.naturality (u.app x))

end

private lemma pre {C : Type} [SmallCategory C]
    {x y z w a b : C} {f : x ⟶ y} {g : z ⟶ w} {h : a ⟶ b}
    {i : x ⟶ z} {j : y ⟶ w} {k : z ⟶ a} {l : w ⟶ b}
    (p : i ≫ g = f ≫ j) (q : g ≫ l = k ≫ h) :
    f ≫ j ≫ l = (i ≫ k) ≫ h := by
  rw [← Category.assoc,← p,Category.assoc,q,Category.assoc]

lemma Sew.pre (s : a.Sew b α u)
    {L : Enh T.T V.T} {l : T.Packet ⥤ V.Packet} (d : Clew L l) :
    (d.pair a).Sew (d.pair b) (preMap L α) (Functor.whiskerLeft l u) := by
  intro x
  rw [atV_preMap]
  exact Clew.pre ((natH α).naturality (d.app x).hom) (s _)

variable [Test.PushLaw]

def core (m : V.Push) : Clew m.core.T m.move.f :=
  ofIso m.core_on.choose

lemma core_at (m : V.Push) (x) :
    m.core.arrow (V.gen.obj x) ≫ ((core m).app x).hom = V.gen.map (m.s.app x) :=
  m.core_on.choose_spec x


variable (a)

lemma before (m : V.Push) :
    a.Sew ((core m).pair a) (m.core.before F) (Functor.whiskerRight m.s f) := by
  intro x
  rw [Mark.atV_before]
  change _ ≫ F.h.map _ ≫ _ = _
  rw [← Category.assoc,← F.h.map_comp,core_at]
  exact a.naturality _

lemma on (m : U.Push) :
    a.Sew (a.pair (core m)) (m.core.on F) (Functor.whiskerLeft f m.s) := by
  intro x
  rw [Mark.atV_on]
  change _ ≫ m.core.h.map _ ≫ _ = _
  rw [← m.core.naturality_assoc]
  erw [core_at m (f.obj x)]
  rfl

variable [MoritaLaw]

include a in
lemma swap (z : Still U) (m : V.Push) (n : U.Push)
    (i : m.move.f ⋙ f ≅ f ⋙ n.move.f)
    (h : ∀ x, f.map (m.s.app x) ≫ i.hom.app x = n.s.app (f.obj x)) :
    ∃ j : F.comp m.core.T ≅ n.core.T.comp F,
      m.core.before F ≫ j.hom = n.core.on F := by
  obtain ⟨j,s⟩ := lift_iso ((core m).pair a) (a.pair (core n)) z i
  exact ⟨j,((a.before m).comp s).identify z (a.on n) h⟩

end Clew
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

