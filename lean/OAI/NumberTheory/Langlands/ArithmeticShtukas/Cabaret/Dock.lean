module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Show
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Joint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Rule
import OAI.NumberTheory.Langlands.ObsBasic

/-!
Pair of regular anchors: near and far era redemption through the pontoon.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open _root_.Filter _root_.Topology LatticeModifications Supply Anchor Almanac Stereo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {I J : Type} {W : I → WireSys B.N} {U : UFrame I}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {D : Daylight S} {good : Customs S B} {b : Pins} {p q : Program S W J b}
    {E : U.Epoch} {f g : Face}
    {τ : Tuner} {φ : ∀ i, Broadcast S B (W i) g τ}
open Dawnfold

variable {X : I → WireSys B.N}

/-- The near run of the far program. -/
abbrev Program.Shore (p : Program S W J b) (X : I → WireSys B.N) :=
  Mission.Run X p.o p.l p.y

abbrev Program.land (p : Program S W J b) (v : p.Shore X) : Program S X J b :=
  ⟨p.o,p.l,p.rig,p.ready,p.root,p.speed,v⟩

abbrev Rope (W X : I → WireSys B.N) :=
  ∀ i, (W i).Spec (X i)

structure Dock (p : Program S W J b) (v : p.Shore X) (rope : Rope W X)
    (E : U.Epoch) (g : Face) : Prop where
  rule : SlotRule p.o
  fair : ∀ᶠ i in U.f, ∃ t, ((p.land v).camp t).Fair (E.inn i) g
  tackle : ∃ c : Pontoon (W := W) (o := p.o) (l := p.l) (a := p.nest.shape),
    ∃ dc > 0, p.run = c.far ∧ c.Raises U dc ∧
      (∀ᶠ i in U.f, c.Floats i) ∧ (∀ᶠ i in U.f, c.Docked rope v i)

variable {v : p.Shore X} {rope : Rope W X}
    {s : I → Shipment} {z : I → Badge → ℕ} {l : I → ℝ} {μ : ℝ}

lemma Dock.works (d : Dock p v rope E g) : v.Works U := by
  obtain ⟨_,_,_,_,_,_,h⟩ := d.tackle
  exact h.mono fun _ x => x.valid

omit [Serre.Available] in
private lemma yield_iff (r : p.Shore X)
    (u : I → ℝ)
    (h : ∀ᶠ i in U.f, ∀ j,
      ((r i).terrain j).unit B.gears (s i).w = u i)
    (k : ℝ) :
    YieldRate U ((p.land r).journal s) l k ↔
      Tendsto (fun i => l i / u i) U.f (𝓝 k) := by
  constructor
  · intro a F m
    have b : ∀ᶠ i in U.f, ∀ᶠ j in (r i).U.f,
        l i / ((r i).terrain j).unit B.gears (s i).w ∈ F := a m
    exact (b.and h).mono fun _ ⟨t,e⟩ => by
      obtain ⟨j,hj⟩ := t.exists
      rw [e] at hj
      exact hj
  · intro a F m
    exact (h.and (a.eventually m)).mono fun i ⟨e,t⟩ =>
      Eventually.of_forall fun j => by
        change l i / ((r i).terrain j).unit B.gears (s i).w ∈ F
        rw [e]; exact t

lemma Dock.unit (d : Dock p v rope E g) (k : ℝ) :
    YieldRate U (p.journal s) l k ↔ YieldRate U ((p.land v).journal s) l k := by
  obtain ⟨c,_,_,far,rise,_,h⟩ := d.tackle
  obtain ⟨_,_,_,_,t⟩ := rise
  classical
  let u i := (c.base i).unit B.gears (s i).w
  refine (yield_iff p.run u ?_ k).trans (yield_iff v u ?_ k).symm
  · rw [far]
    filter_upwards [t] with i hi j
    unfold u Terrain.unit
    rw [(hi (V := B.wire S (s i).w) ⊥).sched]
  · filter_upwards [h] with i hi j
    rw [hi.site]

lemma Dock.tied_of (d : Dock p v rope E g) (c : Lineup good p E g) (sub : f ⊆ g)
    (fee : Fee D p s f E z l μ) (pay : Fee D (p.land v) s f E z l μ)
    (x : Dispatch S W s) :
    ((p.land v).journal s).Tied U (fun i => (rope i).sp (x i)) (p.journal s) U x := by
  obtain ⟨_,_,pos,far,rise,floats,docks⟩ := d.tackle
  refine d.rule _ _ _ c.ordinary fee.crown.native far rise pos floats docks ?_ x
  obtain ⟨_,_,pl⟩ := look fee sub
  obtain ⟨_,_,pr⟩ := look pay sub
  apply Across.of (e := E.inn) (L := U)
  · exact E.eventually_iff
  filter_upwards [d.fair,c.repeats,pl,pr] with i h h' u u'
  obtain ⟨t,fair⟩ := h
  obtain ⟨t',w⟩ := h'
  obtain ⟨r,o,e⟩ := u' t fair.climate fair.fits
  obtain ⟨r',o',e'⟩ := u t' w.climate w.fits
  obtain rfl := o.unique o'
  exact ⟨inn_ci (p := p.land v) (s := s) e,r,t,t',e.toRegistered,e'.toRegistered⟩

lemma Dock.both_of (d : Dock p v rope E g) (c : Lineup good p E g)
    (pos : ∀ᶠ i in U.f, 0 < l i)
    (fee : Fee D p s f E z l μ) (pay : Fee D (p.land v) s f E z l μ) :
    ∃ k, ((p.land v).journal s).Good U l k μ ∧ (p.journal s).Good U l k μ := by
  obtain ⟨k,h⟩ := valid_fee fee c.works pos
  exact ⟨k,⟨⟨d.works,h.calib.pos,pos,(d.unit k).mp h.calib.rate⟩,pay.crown.redeemed⟩,h⟩

lemma Dock.tied (d : Dock p v rope E g) (c : Concert good p q E f g)
    (fee : Fee D p s f E z l μ) (pay : Fee D (p.land v) s f E z l μ)
    (x : Dispatch S W s) :
    ((p.land v).journal s).Tied U (fun i => (rope i).sp (x i)) (p.journal s) U x := by
  exact d.tied_of c.lineup c.sub fee pay x

lemma Dock.both (d : Dock p v rope E g) (c : Concert good p q E f g)
    (pos : ∀ᶠ i in U.f, 0 < l i)
    (fee : Fee D p s f E z l μ) (pay : Fee D (p.land v) s f E z l μ) :
    ∃ k, ((p.land v).journal s).Good U l k μ ∧ (p.journal s).Good U l k μ := by
  exact d.both_of c.lineup pos fee pay

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma dye_stable (h : ∀ᶠ i in U.f, (s i).Sound) :
    Stable U (dye S W s) := by
  filter_upwards [h] with i hi
  refine ⟨Slot.Tatted.swatch (Shipment.swatch_bot _ _ hi), ?_⟩
  dsimp only [dye]
  simp_rw [Shipment.unload_eq _ _ hi]
  intro x y hx hy
  rw [OrderIso.map_sup]
  exact Slot.Tatted.sup hx hy

def Heya (rope : Rope W X) :=
  ∀ (i) {Y Z} {x : (W i).pred (Y ⊗ₒ Z)}, Slot.Swatch x → Slot.Tatted ((rope i).sp x)

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma Heya.dye (h : Heya rope) (i : I)
    (sound : (s i).Sound) {x} (hx : swatch S W s i x) :
    dye S X s i ((rope i).sp x) := by
  have he : (s i).unload S (X i) ((rope i).sp x) =
      (rope i).sp ((s i).unload S (W i) x) := by
    unfold Shipment.unload
    rw [Shipment.mul_eq _ _ _ sound, SpMap.sp_pre_iso]
  dsimp only [Cabaret.dye]; rw [he]; exact h i hx

variable [∀ i, (W i).Attained] [∀ i, (W i).Independent]
    {v' : q.Shore X}

omit [∀ i, (W i).Attained] [∀ i, (W i).Independent] in
lemma Ensemble.onshore [U.CI] (k : Club D good)
    (c : Ensemble D good p q E f g)
    (d : Dock p v rope E g) (d' : Dock q v' rope E g)
    (pos : ∀ᶠ i in U.f, 0 < l i) {ν : ℝ}
    (fee : Fee D p s f E z l μ) (pay : Fee D (p.land v) s f E z l μ)
    (fee' : Fee D q s f E z l ν) (pay' : Fee D (q.land v') s f E z l ν) :
    Heya rope →
    Share U (dye S X s) ((p.land v).journal s) ((q.land v').journal s) := by
  have hour := c.share k pos fee fee'
  intro ht
  have sound : ∀ᶠ i in U.f, (s i).Sound := by
    have h : ∀ᶠ i in U.f, ∀ᶠ _ in (p.run i).U.f, (s i).Sound := fee.crown.sound
    exact h.mono fun i hi => hi.exists.choose_spec
  obtain ⟨_,hn,hf⟩ := d.both_of c.left pos fee pay
  obtain ⟨_,kn,kf⟩ := d'.both_of c.right pos fee' pay'
  refine share_of_tied (dye_stable sound) hn kn hf kf hour ?_
  intro Ω y hy read read'
  obtain ⟨z,t,h⟩ := hf.rank read
  obtain ⟨z',t',h'⟩ := kf.rank read'
  obtain rfl := tendsto_nhds_unique t t'
  exact ⟨fun i => (rope i).sp (y i),(sound.and hy).mono fun i ⟨a,b⟩ => ht.dye i a b,
    d.tied_of c.left c.sub fee pay y,d'.tied_of c.right c.sub fee' pay' y,z,
    t.congr (fun i => by rw [(rope i).rk_sp]),h,h'⟩

lemma Concert.onshore [U.CI] (k : Club D good)
    (c : Concert good p q E f g)
    (d : Dock p v rope E g) (d' : Dock q v' rope E g)
    (pos : ∀ᶠ i in U.f, 0 < l i) {ν : ℝ}
    (fee : Fee D p s f E z l μ) (pay : Fee D (p.land v) s f E z l μ)
    (fee' : Fee D q s f E z l ν) (pay' : Fee D (q.land v') s f E z l ν) :
    Heya rope →
    Share U (dye S X s) ((p.land v).journal s) ((q.land v').journal s) := by
  exact (c.ensemble k).onshore k d d' pos fee pay fee' pay'

variable {Fdy : Foundry B S} {shop : Fdy.Shop}
    {K : Career shop U X} {wide : PIT.Qty → Prop} {price price' : PIT.Qty → ℝ}

omit [∀ i, (W i).Attained] [∀ i, (W i).Independent] in
theorem Ensemble.land (k : Club D good)
    (h : K.Runs)
    (c : Ensemble D good p q E K.f g)
    (d : Dock p v rope E g) (d' : Dock q v' rope E g)
    (near : K.Funded (p.land v).meeting D E p.n wide price)
    (near' : K.Funded (q.land v').meeting D E q.n wide price')
    (far : K.Funded p.meeting D E p.n wide price)
    (far' : K.Funded q.meeting D E q.n wide price') :
    Heya rope →
    Joint K (p.land v).meeting (q.land v').meeting wide price price' := by
  intro ht
  have := h.ci
  apply joint (audited h d.works near) (audited h d'.works near')
  intro t w
  exact c.onshore (p := p) (q := q) k d d' (stipend_pos h t w) (far t w) (near t w) (far' t w) (near' t w) ht

theorem Concert.land (k : Club D good)
    (h : K.Runs)
    (c : Concert good p q E K.f g)
    (d : Dock p v rope E g) (d' : Dock q v' rope E g)
    (near : K.Funded (p.land v).meeting D E p.n wide price)
    (near' : K.Funded (q.land v').meeting D E q.n wide price')
    (far : K.Funded p.meeting D E p.n wide price)
    (far' : K.Funded q.meeting D E q.n wide price') :
    Heya rope →
    Joint K (p.land v).meeting (q.land v').meeting wide price price' := by
  exact (c.ensemble k).land k h d d' near near' far far'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
