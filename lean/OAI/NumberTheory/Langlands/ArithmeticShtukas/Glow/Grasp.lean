module

public import OAI.NumberTheory.Langlands.DG.Discrete
public import OAI.NumberTheory.Langlands.Price.Scripts
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Toe
public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import OAI.NumberTheory.Langlands.DG.SeqUP
public import OAI.NumberTheory.Langlands.DG.Presented
import OAI.NumberTheory.Langlands.DG.SeqBind

/-!
# Zooming out

A germ with two unbounded parameters. Objects which approach phase zero in this germ
have no negative Ext between them; their morphisms are detected after any display.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG Filter

@[instance_reducible] def horizon : Filter (ℝ × ℝ) :=
  atTop.curry atTop

theorem horizon_iff {p : ℝ × ℝ → Prop} :
    (∀ᶠ t in horizon, p t) ↔ ∀ᶠ u in atTop, ∀ᶠ x in atTop, p (u,x) := Iff.rfl

instance : horizon.NeBot where
  ne' e := by
    have h : ∀ᶠ _ in horizon, False := by rw [e]; exact eventually_bot
    obtain ⟨_,w⟩ := (horizon_iff.mp h).exists
    exact w.exists.choose_spec

abbrev Zoom (C : DGCat.{0}) [Stable C] :=
  ℝ × ℝ → Price C.triCat

namespace Zoom

open LatticeModifications

variable {C D E : DGCat.{0}} [Stable C] [Stable D] [Stable E]
    {P : Zoom C} {Q : Zoom D} {R : Zoom E}
    {X Y : C.Obj} {F : C.Obj ⥤ D.Obj}

def Ready (P : Zoom C) := ∀ᶠ t in horizon, (P t).DirectComplete

def Tiny (P : Zoom C) (X : C.Obj) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in horizon, (P t).Ge (-ε) X ∧ (P t).Low ε X

lemma Tiny.iso (x : P.Tiny X) (e : X ≅ Y) : P.Tiny Y :=
  fun ε h => (x ε h).mono fun t a => ⟨fun _ h => (P t).high_iso (a.1 h) e, (P t).low_iso a.2 e⟩

lemma Tiny.short (x : P.Tiny X) :
    ∀ᶠ t in horizon, (P t).High (-0.5) X ∧ (P t).Low (-0.5+1) X :=
  (x 0.3 (by norm_num)).mono fun t h => ⟨h.1 (by norm_num), (P t).low_mono h.2 (by norm_num)⟩

lemma Tiny.noNeg (x : P.Tiny X) (y : P.Tiny Y) : C.NoNeg X Y := by
  obtain ⟨_ ,a,b⟩ := (x.short.and y.short).exists
  exact Shuttle.noNeg_low a.1 b.2

def Shows (P : Zoom C) (Q : Zoom D) (F : C.Obj ⥤ D.Obj) :=
  ∀ᶠ t in horizon, (P t).Display (Q t) F

theorem Shows.detect [F.Additive] (d : P.Shows Q F) (x : P.Tiny X) (y : P.Tiny Y) :
    Function.Injective (F.map (X := X) (Y := Y)) := by
  intro f g h
  obtain ⟨_,a,b,c⟩ := (d.and (x.short.and y.short)).exists
  exact sub_eq_zero.mp (a.short_zero b.1 c.2 (by rw [F.map_sub,h,sub_self]))

structure Mild (P : Zoom C) (Q : Zoom D) (F : C.Obj ⥤ D.Obj) : Prop where
  bounds : ∀ᶠ t in horizon, (P t).MapBounded (Q t) F
  sends (ε : ℝ) : 0 < ε → ∀ᶠ t in horizon, (P t).Sends (Q t) F ε

theorem Shows.mild (d : P.Shows Q F) : P.Mild Q F where
  bounds := d.mono fun _ h => h.mapBounded
  sends _ h := d.mono fun _ s => s.sends.mono h.le

theorem Mild.tiny (m : P.Mild Q F) (x : P.Tiny X) : Q.Tiny (F.obj X) := by
  intro ε h
  filter_upwards [m.sends (ε/2) (by positivity), x (ε/2) (by positivity)] with t a b
  exact ⟨by convert a.ge b.1; ring, by convert a.low b.2; ring⟩

theorem Mild.iso (m : P.Mild Q F) {G} (i : F ≅ G) : P.Mild Q G where
  bounds := m.bounds.mono fun _ b => b.of_iso i
  sends ε h := (m.sends ε h).mono fun _ b => b.of_iso i

theorem Mild.trans (m : P.Mild Q F) {G} (n : Q.Mild R G) : P.Mild R (F ⋙ G) where
  bounds := (m.bounds.and n.bounds).mono fun _ h => h.1.trans h.2
  sends ε h := by
    filter_upwards [m.sends (ε/2) (by positivity),n.sends (ε/2) (by positivity)] with _ a b
    exact (a.trans b).mono (by linarith)

theorem Mild.after {G : Enh C D} {H : Enh D E}
    (m : P.Mild Q G.h) (n : Q.Mild R H.h) :
    P.Mild R (H.comp G).h := by
  rw [DGCat.Obj.comp_h]
  exact m.trans n

theorem Mild.refl (P : Zoom C) : P.Mild P (𝟭 _) :=
  Shows.mild (Eventually.of_forall fun _ => Price.Display.refl _)

end Zoom

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# Control by raw operations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG Filter

variable {G : Graph} {C D E : DGCat.{0}}

/-- A control test for a pair of enhancements. -/
structure Grip (g : G.Rep C.Obj) (f h : Enh C D) : Prop where
  noNeg : (C ⇉ D).NoNeg f h
  ext {a b : f ⟶ h} : (∀ i, atV a (g.obj i) = atV b (g.obj i)) → a = b
  lift (a : ∀ i, f.ob (g.obj i) ⟶ h.ob (g.obj i))
    (nat : ∀ {i j} (e : G.edge i j), f.h.map (g.map e) ≫ a j = a i ≫ h.h.map (g.map e)) :
    ∃ b : f ⟶ h, ∀ i, atV b (g.obj i) = a i

namespace Zoom

variable [Stable C] [Stable D] {P : Zoom C} {Q : Zoom D}
    {g : G.Rep C.Obj} {f h : Enh C D}

/-- Control for all mild enhancements out. -/
structure Cast (P : Zoom C) (g : G.Rep C.Obj) : Prop where
  tiny (i) : P.Tiny (g.obj i)
  grip {D : DGCat.{0}} [Stable D] {Q : Zoom D} {f h : Enh C D} :
    Q.Ready → P.Mild Q f.h → P.Mild Q h.h → Grip g f h

lemma Cast.upgrade (c : P.Cast g) (r : Q.Ready)
    (w : P.Mild Q f.h) (v : P.Mild Q h.h)
    (a : ∀ i, f.ob (g.obj i) ≅ h.ob (g.obj i))
    (nat : ∀ {i j} (e : G.edge i j), f.h.map (g.map e) ≫ (a j).hom = (a i).hom ≫ h.h.map (g.map e)) :
    ∃ b : f ≅ h, ∀ i, atV b.hom (g.obj i) = (a i).hom := by
  obtain ⟨u,x⟩ := (c.grip r w v).lift _ nat
  obtain ⟨k,y⟩ := (c.grip r v w).lift (fun i => (a i).inv) (fun {i j} e => by
    rw [← cancel_epi (a i).hom,Iso.hom_inv_id_assoc,← Category.assoc,← nat,
      Category.assoc,Iso.hom_inv_id,Category.comp_id])
  refine ⟨⟨u,k,(c.grip r w w).ext ?_,(c.grip r v v).ext ?_⟩,x⟩
  · intro i; rw [atV_comp,x,y,Iso.hom_inv_id,atV_id]
  · intro i; rw [atV_comp,y,x,Iso.inv_hom_id,atV_id]

/-- Generating edges: hit every nonzero arrow. -/
structure Span (A : Type) [SmallCategory A] [Preadditive A] where
  edge : A → A → Type
  map {a b} : edge a b → (a ⟶ b)
  hits {a b} (f : a ⟶ b) : f = 0 ∨ ∃ e, map e = f

namespace Span

variable {A : Type} [SmallCategory A] [Preadditive A]
    (s : Span A)

@[instance_reducible]
def graph : Graph := ⟨A,s.edge⟩

omit [Stable C] in
@[instance_reducible]
def send (g : A ⥤ C.Obj) : s.graph.Rep C.Obj :=
  ⟨g.obj,fun e => g.map (s.map e)⟩

omit [Stable C] [Stable D] in
private lemma grip {g : A ⥤ C.Obj} [g.Additive] (w : Ties g f h) :
    Grip (s.send g) f h where
  noNeg := w.noNeg
  ext := w.ext
  lift a nat := w.lift ⟨a,fun _ _ u => by
    rcases s.hits u with rfl|⟨e,rfl⟩
    · simp
    · exact nat e⟩

theorem cast [RoofLaw] [Linear ℚ A] (i : Enh (cpx A) C) (p : P.Ready)
    (gen : ∀ᶠ z in horizon, seq.Presents ((P z).Pres i) i)
    (x : ∀ a, P.Tiny (i.ob ((cpx.ι A).obj a))) :
    P.Cast (s.send (cpx.ι A ⋙ i.h)) where
  tiny := x
  grip {D _ Q f h} q w v := by
    obtain ⟨_,g,c,d,b,k⟩ := (gen.and (p.and (q.and (w.bounds.and v.bounds)))).exists
    exact s.grip ((g.up D).ties (b.realizes_pres c d) (k.realizes_pres c d)
      (cpx.control D) (fun a b => (w.tiny (x a)).noNeg (v.tiny (x b))))

end Span
end Zoom
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# Lifting a raw motion

A cubic motion on raw seeds realized vertexwise by mild enhancements can
be realized as a whole. All transition laws can be inferred after showing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG Filter

variable {G : Graph} {C D E : DGCat.{0}}

variable {K : Type} [SmallCategory K]

/-- A putative motion of raw seeds. -/
structure Move (K : Type) [SmallCategory K] (G : Graph) (D : DGCat.{0}) where
  act : K → G.Rep D.Obj
  run {s t : K} (f : s ⟶ t) (i : G.Obj) : (act s).obj i ⟶ (act t).obj i

namespace Move

variable (m : Move K G D)

structure Reflect (u : D.Obj ⥤ E.Obj) (g : G.Rep C.Obj) (F : K ⥤ Enh C E) where
  iso s i : u.obj ((m.act s).obj i) ≅ (F.obj s).ob (g.obj i)
  natural s {i j} (a : G.edge i j) :
    u.map ((m.act s).map a) ≫ (iso s j).hom =
      (iso s i).hom ≫ (F.obj s).h.map (g.map a)
  step {s t} (l : s ⟶ t) i :
    u.map (m.run l i) ≫ (iso t i).hom =
      (iso s i).hom ≫ atV (F.map l) (g.obj i)

structure Good : Prop where
  nat {s t} (l : s ⟶ t) {i j} (a : G.edge i j) :
    (m.act s).map a ≫ m.run l j =
      m.run l i ≫ (m.act t).map a
  id s i : m.run (𝟙 s) i = 𝟙 _

  comp {s t z} (l : s ⟶ t) (k : t ⟶ z) i :
    m.run (l ≫ k) i = m.run l i ≫ m.run k i

/-- Seeing the movement on seeds (no display needed). -/
structure Seen (g : G.Rep C.Obj) (F : K ⥤ Enh C D) where
  iso s i : (m.act s).obj i ≅ (F.obj s).ob (g.obj i)
  natural s {i j} (a : G.edge i j) :
    (m.act s).map a ≫ (iso s j).hom =
      (iso s i).hom ≫ (F.obj s).h.map (g.map a)
  step {s t} (l : s ⟶ t) i :
    m.run l i ≫ (iso t i).hom =
      (iso s i).hom ≫ atV (F.map l) (g.obj i)

variable {m} {g : G.Rep C.Obj} [Stable D] {Q : Zoom D}

theorem Reflect.good [Stable E] {R : Zoom E} {u : D.Obj ⥤ E.Obj} [u.Additive]
    {F : K ⥤ Enh C E} (r : m.Reflect u g F)
    (t : ∀ s i, Q.Tiny ((m.act s).obj i)) (d : Q.Shows R u) :
    m.Good where
  nat {s z} l {i j} a := d.detect (t s i) (t z j) (by
    rw [u.map_comp,u.map_comp,← cancel_mono (r.iso z j).hom,
      Category.assoc,r.step,← Category.assoc,r.natural,
      Category.assoc, Category.assoc, r.natural, ← Category.assoc (u.map _),r.step, Category.assoc]
    exact congrArg (_ ≫ ·) (((underlying C E).map (F.map l)).naturality (g.map a)))

  id s i := d.detect (t s i) (t s i) (by
    rw [← cancel_mono (r.iso s i).hom,r.step,F.map_id,atV_id,u.map_id,Category.comp_id,
      Category.id_comp])
  comp {s t' z} l k i := d.detect (t s i) (t z i) (by
    rw [← cancel_mono (r.iso z i).hom,r.step,F.map_comp,atV_comp,u.map_comp,
      Category.assoc,r.step,← Category.assoc (u.map _),r.step,Category.assoc])

variable [Stable C] {P : Zoom C}

omit [Stable C] [Stable D] in
private theorem extend {S : K → Enh C D}
    (b : ∀ s i, (m.act s).obj i ≅ (S s).ob (g.obj i))
    (nat : ∀ s {i j} (a : G.edge i j),
      (m.act s).map a ≫ (b s j).hom = (b s i).hom ≫ (S s).h.map (g.map a))
    (grip : ∀ s t, Grip g (S s) (S t)) (h : m.Good)
    {s t} (l : s ⟶ t) :
    ∃ f : S s ⟶ S t, ∀ i,
      m.run l i ≫ (b t i).hom = (b s i).hom ≫ atV f (g.obj i) := by
  obtain ⟨f,e⟩ := (grip s t).lift (fun i => (b s i).inv ≫ m.run l i ≫ (b t i).hom) (by
    intro i j a
    rw [← cancel_epi (b s i).hom, Category.assoc _ (_ ≫ _), Iso.hom_inv_id_assoc,
      ← Category.assoc,← nat, Category.assoc,Iso.hom_inv_id_assoc,
      ← Category.assoc,h.nat,Category.assoc,nat,Category.assoc])
  exact ⟨f,fun i => by rw [e,Iso.hom_inv_id_assoc]⟩

theorem realize (c : P.Cast g) (r : Q.Ready) (h : m.Good)
    (ok : K → Enh C D → Prop)
    (fit : ∀ s, ∃ F, ok s F ∧ P.Mild Q F.h ∧ Nonempty (m.act s ≅ g.post F.h)) :
    ∃ F : K ⥤ Enh C D, (∀ s, ok s (F.obj s)) ∧ (∀ s, P.Mild Q (F.obj s).h) ∧
      Nonempty (m.Seen g F) := by
  choose S w v ix using fit
  let b s := (ix s).some
  let e s := Graph.Rep.isoAt (b s)
  have grip s t := c.grip r (v s) (v t)
  choose f p using fun {s t} (l : s ⟶ t) => extend e (fun s _ _ => (b s).hom.naturality) grip h l
  refine ⟨⟨S,f,?_,?_⟩,w,v,⟨⟨e,fun s _ _ => (b s).hom.naturality,p⟩⟩⟩
  · exact fun s => (grip s s).ext fun i => by
      rw [← cancel_epi (e s i).hom,← p,h.id,atV_id,Category.id_comp]
      exact (Category.comp_id _).symm
  · exact fun {s t z} l k => (grip s z).ext fun i => by
      rw [← cancel_epi (e s i).hom,← p,h.comp,atV_comp,Category.assoc,p,
        ← Category.assoc,p,Category.assoc]

end Move
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end
