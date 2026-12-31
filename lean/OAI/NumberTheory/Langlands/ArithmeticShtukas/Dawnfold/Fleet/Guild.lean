module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Secure
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fleets
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Tatted

/-!
# Remote fleet at regular years
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open _root_.Filter _root_.Topology LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type} {U : UFrame I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
variable [GenericKit.{0}] {B : Backdrop} {X : WireSys B.N}
variable {c : County g K I}
open Orchard Supply
open scoped Ac
variable {good : ∀ o : Outpost B, g.setup.Scope o.p → Prop}
    {t : Tuner} {T : Tree g K B X} {W : WireSys B.N}

structure Fleet (T : Tree g K B X) (W : WireSys B.N) where
  tie : W.Spec X
  slip (d : Orchard.Index g K) : Slip W (T.o d)

namespace Fleet

variable [VelocityKit.{0}]
variable (good) (S : Fleet T W)

/-- An alliance on *all* swinging visits, using one CM chamber (highs active). -/
def Guild (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (a : Alliance g U S.tie x.shape t) : Prop :=
  ∀ {v : LongVisit g K I} (h : v.Swing U x),
    Secure good a (g.maple g.d.hi Unit)
      (T.turn ⟨v.d,h.good⟩) (S.slip ⟨v.d,h.good⟩)
      (v.hover x (T.scope ⟨v.d,h.good⟩))

def Band (p : AbsPlan g K) (J : g.d.Leg → Bool)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (a : Alliance g U S.tie x.shape t) : Prop :=
  ∀ {v : Visit g K}, v ∈ p.visits → ∀ h : v.d.p ∉ g.S₀,
    Secure good a (g.maple J Unit)
      (T.turn ⟨v.d,h⟩) (S.slip ⟨v.d,h⟩)
      (v.hover x (T.scope ⟨v.d,h⟩) J)

/-- Geometry of this fleet, in every regular era. -/
structure Prepared (t : Tuner) : Prop where
  located : T.Located
  repeats : ∀ {Y Z} {x : W.pred (Y ⊗ₒ Z)}, Slot.Swatch x → Slot.Tatted (S.tie.sp x)
  edge {I : Type} (U : UFrame I) : g.EdgeLaw g.S₀ U.f
  duet {I : Type} {U : UFrame I} {x} {v v' : LongVisit g K I}
      (hv : v.Swing U x) (hv' : v'.Swing U x) :
    v.Duet v' U →
    (g.maple g.d.hi Unit).Shares g.S₀ U.f
      (g.drive (T.scope ⟨v.d,hv.good⟩) Unit v.k)
      (g.drive (T.scope ⟨v'.d,hv'.good⟩) Unit v'.k)
  guild {I : Type} {U : UFrame I} {x} {v : LongVisit g K I} :
    v.Swing U x →
    ∃ a : Alliance g U S.tie x.shape t, S.Guild good x a
  band {I : Type} {U : UFrame I} {x} {p : AbsPlan g K} {J} :
    (County.absolute p).Mild U x →
    g.d.Ready J →
    (∀ v ∈ p.visits, g.Shield J v.l v.r) →
    ∃ a : Alliance g U S.tie x.shape t, S.Band good p J x a


variable {good S}

def voyage (S : Fleet T W) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (v : LongVisit g K I) (h : v.d.p ∉ g.S₀) :=
  (S.slip ⟨v.d,h⟩).brig (v.hover x (T.scope ⟨v.d,h⟩))

open Tender
variable {a : Alliance g U S.tie x.shape t}

lemma Guild.common (ha : S.Guild good x a) (prep : S.Prepared good t)
    (guide : Camp.Guide _ _ good)
    {v : LongVisit g K I} (hv : v.Swing U x)
    {A z} (r : Rate U x.shape A z) :
    ∃ b, ∀ (w : LongVisit g K I) (hw : w.Swing U x), v.Duet w U →
      Pass (hike (S.voyage x w hw.good).far) U A z b := by
  obtain ⟨b,hb⟩ := (ha hv).rich guide A z r
  refine ⟨b,fun w hw d => ?_⟩
  exact (ha hv).shares (ha hw) guide
    (prep.duet hv hw d) (prep.duet hw hv d.symm) A z r b hb

lemma Prepared.fertile (prep : S.Prepared good t) (guide : Camp.Guide _ _ good)
    (h : c.Mild U x) : T.Fertile U c x := by
  intro A z r
  cases c with
  | long p =>
    have hp : p.Taut U := h.stable
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ hp.ne
    obtain ⟨a,ha⟩ := prep.guild (h.swing hv)
    obtain ⟨b,bh⟩ := ha.common prep guide (h.swing hv) r
    refine ⟨fun i => S.tie.sp (b i),?_⟩
    rintro (_ | ⟨w,hw⟩) e
    rw [← T.hike_moored]
    exact (ha (h.swing hw)).pulls r (bh w (h.swing hw) (hp.duet hv hw))
  | absolute p =>
    have hp : p.OK := h.stable
    obtain ⟨J,j,s⟩ := hp.shield
    obtain ⟨a,ha⟩ := prep.band h j s
    have seed := ha (v := p.vista.visit) (List.mem_cons_self ..) hp.vista.good
    obtain ⟨b,bh⟩ := seed.rich guide A z r
    refine ⟨fun i => S.tie.sp (b i),?_⟩
    rintro (⟨w,hw⟩ | _) e
    rw [← T.hike_moored]
    apply (ha hw e).pulls r
    exact seed.shares (ha hw e) guide
      ((prep.edge U).absolute _ _ J _ _ _ _ Unit)
      ((prep.edge U).absolute _ _ J _ _ _ _ Unit) A z r b bh


lemma Guild.fuel (ha : S.Guild good x a)
    {v : LongVisit g K I} (hv : v.Swing U x)
    (L : ℤ) (h : ∀ᶠ i in U.f, ∀ y, L ≤ v.k i y) :
    let p := (T.o ⟨v.d,hv.good⟩).p
    (S.voyage x v hv.good).Raises U (p.val ^ L * Cyc.v (Cyc.base p 0)) := by
  have secure := ha hv
  refine secure.hot.raises _ secure.glides (secure.glides.fuel _ ?_)
  filter_upwards [h] with i hi
  rintro (y|y) e
  · contradiction
  · exact hi y

lemma Guild.raises (ha : S.Guild good x a)
    {v : LongVisit g K I} (hv : v.Swing U x) :
    (S.voyage x v hv.good).Raises U (Cyc.v (Cyc.base (T.o ⟨v.d,hv.good⟩).p 0)) := by
  simpa using ha.fuel hv 0 hv.nonneg

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
