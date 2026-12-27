module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HodgeMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Recall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.UnderStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.BandFormula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HardUnpin


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P2 LegTwist Rect Bead

variable {C : Context} {W : WX C}

local notation "Q" => Glass.rat C.R
local notation "D₀" => Backdrop.nominal C

/-! ## Settings -/

structure Device (W : WX C) where
  light : W.b.Light
  one : Nat.card W.I = 1
  x : W.I
  s : Spec
  k : W.Depth

structure Airwave (W : WX C) extends Device W where
  a : W.Cap
  nonneg : 0 ≤ a
  sky : W.north.get a = 0

structure Transmitter (W : WX C) extends Airwave W where
  Y : Primary
  q : W.α → ℝ
  lin : Lin W.b.u q
  under : ∀ i, s.hi ≤ q i

structure BandTag (W : WX C) where
  val : W.α → Wrd Unit
  ctrl : WrdCtrl W.b.u val

instance : One (BandTag W) := ⟨1, .const ..⟩

abbrev Transmitter.tag (t : W.Transmitter) : BandTag W :=
  ⟨fun i => plus t.Y (t.q i), .ins _ _ t.lin⟩

namespace Device

variable (t : W.Device)

abbrev B := W.beadAt t.x t.s
abbrev scene (i) := (t.B i).scene
abbrev ribbon (i) := (D₀).ribbon (t.scene i)
abbrev p : W.Pose := ⟨t.x, [], by simp⟩

lemma lays : t.p.Lays t.ribbon := by
  have e (i) : (t.ribbon i).leaves = ∅ := by
    simp [ribbon,Ribbon.leaves,scene,Bead.scene,P3.Stars.Aster.single]
  refine ⟨.make ⟨?_,?_,.const ..,.const _ 1,.const _ (1⁻¹)⟩
    (fun i => (D₀).ribbon_valid (t.B i).here) (.inl t.light) (fun i => ?_), fun _ => rfl,
      fun i => (e i).symm⟩
  · exact .const ..
  · exact (Spoke.Ctrl.zero _).congr
      (fun _ => (Ribbon.edge_of_notMem _ (by simp [e])).symm)
  · rw [ribbon,Backdrop.ribbon_axes,(t.B i).slab_support]
    exact Set.singleton_subset_iff.mpr (W.beadAt_mem ..)

lemma valid (i) : (t.ribbon i).Valid C :=
  (D₀).ribbon_valid (t.B i).here

abbrev bare (W : WX C) := W.north.single (-0)

abbrev floor : W.Airwave where
  toDevice := t
  a := bare W
  nonneg := by simp [bare]
  sky := by simp [bare]

abbrev pole := base W.ref + W.pole t.x (bare W)

abbrev span := t.k - 0
abbrev sun := W.span t.span
abbrev ps := [W.pin t.x W.north t.span]

lemma cuts : (Gate.arch t.x t.sun).cuts W.dial = t.ps :=
  W.span_cuts ..

variable (g : BandTag W)

abbrev shape (i) := (t.ribbon i).tag (g.val i)
abbrev wide (i) := ((t.shape g i).wire C).wide
abbrev word (i) := (g.val i).reaxis fun _ => t.x

lemma laysTag : t.p.Lays (t.shape g) :=
  t.lays.tag g.ctrl (.inl t.light)

abbrev capBand := (t.laysTag g).records.capturesB W.north 0 t.k

abbrev cell := W.station.slot (t.word g) t.ps

abbrev band := (t.capBand g).vp

abbrev gauge : RepBy ((Γ (t.cell g)).obj t.pole) (t.band g) :=
  (t.capBand g).rep

abbrev topGem : W.Gem t.ps (t.word g) t.pole (((Q).pushVP W).obj (t.band g)) :=
  mount (t.gauge g)

abbrev pin := t.band 1

end Device

/-! ## Bead microphone -/

lemma bead_finite_rise (x : W.I) (s : Spec) (τ : ℕ) (light : W.b.Light)
    (p : Cut W.P)
    (hp : ∀ i, (p.val i).IsPin)
    (ha : ∀ i, apart (p.val i) Pole.H)
    {d e : W.T} (le : d ≤ e) (fee : d + (pinCut x p).val = e)
    (v : Wrd Unit) :
    IsIso ((Γ (W.slat [W.beadCut light x s τ] (W.foilWord x v))).map (homOfLE le)) := by
  have u : QSlot.UnitCut (W.slat [W.beadCut light x s τ] (W.foilWord x v)) (pinCut x p) :=
    (W.unpinned_finite (W.beadFibre light s τ) _ hp ha).pin W.loose_rat
      (W.beadTray_valid light x s v τ) x
  exact (u.map _).map_iso _ fee

namespace Device

variable (t : W.Device) (τ : ℕ)

abbrev strip := [W.beadCut t.light t.x t.s τ]
abbrev low (w) := W.foilWord t.x w
abbrev slot (w) := W.slat (t.strip τ) (t.low w)
abbrev input (w) := W.beadVP t.light t.x t.s w Q τ
abbrev baseMic (w) : W.Gem (t.strip τ) (t.low w) (base W.ref) (t.input τ w) :=
  W.beadBoxRep t.light t.x t.s w τ W.loose_rat

end Device

namespace Airwave
variable (t : W.Airwave)

abbrev d := base W.ref + W.pole t.x t.a

lemma le : base W.ref ≤ t.d :=
  le_add_of_nonneg_right (map_nonneg _ t.nonneg)

lemma finite_width (τ : ℕ) :
    ∀ v : Wrd Unit,
    IsIso ((Γ (W.slat [W.beadCut t.light t.x t.s τ]
      (W.foilWord t.x v))).map (homOfLE t.le)) := by
  let p : SharedCat.Cut W.P := ⟨Ctrl.uniform t.a, fun i => by
    simpa using Pole.uniform_le.mpr (t.nonneg i)⟩
  refine bead_finite_rise _ _ _ _ p (fun _ => Pole.isPin_uniform _)
    (fun i => Pole.apart_uniform_H ?_) t.le rfl
  exact congrArg (fun f : W.Depth => f i) t.sky

lemma enough : Device.bare W ≤ t.a := by
  simpa [Device.bare] using t.nonneg

lemma pole_le : t.pole ≤ t.d :=
  t.lays.wireBox.level_mono t.enough

variable (τ : ℕ) (w : Wrd Unit)

abbrev mic : W.Gem (t.strip τ) (t.low w) t.d (t.input τ w) :=
  Holds.lift (t.baseMic τ w) (t.finite_width τ w)

lemma holds : Holds t.le (t.baseMic τ w) (t.mic τ w) :=
  Holds.holds_lift ..

lemma widen : Holds t.pole_le (t.floor.mic τ w) (t.mic τ w) :=
  (t.floor.holds τ w).tail (t.holds τ w)

end Airwave

/-! ## Voucher at variable precision -/

namespace Device

variable (t : W.Device) {N : W.α → ℝ}

abbrev player (τ : ℕ) := W.RayHom (((Q).pushVP W).obj t.pin) (t.input τ 1)

/-- An evaluation realizing the restriction of hard slots:
on sections the approximation error decays (next files). -/
structure Voucher (N : W.α → ℝ) (τ : ℕ) (v : t.player τ) : Prop where
  cut : W.Chisel N t.ps (t.strip τ)
  shine : Shine N (t.topGem 1) (t.floor.mic τ 1) (cut.edge W.valid_paper) v

lemma available (r : W.Radiant N) (long : ∀ i, t.s.beamCost C * N i ≤ t.k i) (τ) :
    ∃ v, t.Voucher N τ v := by
  have c : W.Chisel N t.ps (t.strip τ) := by
    rw [← t.cuts]
    refine r.bead_chisel t.x t.s τ (List.mem_singleton_self _) _ (fun i => ?_)
    change _ ≤ max (t.k i - 0) 0
    rw [sub_zero]
    exact (long i).trans (le_max_left ..)
  exact (Gleam.exists_real _ _ _).imp fun _ h => ⟨c, h⟩

end Device

/-! ## Feeding the pin from a high page -/

namespace Airwave
variable (t : W.Airwave) {g : BandTag W}

abbrev Tall (g) := ∀ i, (t.wide g i).High (t.a i)
abbrev poleWire (g) := (t.laysTag g).wireBox

variable (h : t.Tall g)

include h in
lemma raised : (t.poleWire g).High t.a :=
  ((t.laysTag g).records.high _).mpr h

lemma start : W.north.get t.a = -0 :=
  t.sky.trans neg_zero.symm

lemma front : 0 ≤ -W.north.get t.a := by rw [t.sky,neg_zero]

abbrev capture := (t.laysTag g).records.capturesE t.a (t.raised h)
abbrev leaf := (t.capture h).vp

abbrev podium := ((Q).pushVP W).obj (t.leaf h)

lemma concrete : (t.podium h).IsConcrete :=
  (Q).map.isConcrete (fun _ => (Q).mem_live _)
    (((t.laysTag g).strict t.light).strictE t.a (t.raised h))

abbrev gem : W.Gem [] (t.word g) t.d (t.podium h) :=
  mount (t.capture h).rep

abbrev feed : t.leaf h ⟶ t.band g :=
  (t.laysTag g).records.read W.north t.k (t.raised h) t.front

abbrev toBand (g) :
    (Γ (t.cell g)).obj t.d ≅ (Γ (t.cell g)).obj t.pole :=
  (t.laysTag g).records.valid.toBand _ _ _ _ t.start

abbrev tuneGem (g) :
    W.Gem t.ps (t.word g) t.d (((Q).pushVP W).obj (t.band g)) :=
  mount ((t.gauge g).pre (t.toBand g))

section

lemma pre_rel {P : Type*} [Category* P] [Preadditive P]
    {A Z B : P2.Obj P} {x y : P}
    {r : RepBy A x} {s : RepBy B y} {f : A ⟶ B} {g : x ⟶ y}
    (e : Z ≅ B) (h : r.Rel s f g) {p : A ⟶ Z} (k : f = p ≫ e.hom) :
    r.Rel (s.pre e) p g := by
  rw [RepBy.Rel, RepBy.pre_iso,Iso.trans_hom, ← Category.assoc, ← k]
  exact h.hom

attribute [local irreducible] Γ Γmap

lemma tune (g) : Holds t.pole_le (t.topGem g) (t.tuneGem g) := by
  let v := (t.laysTag g).records.valid
  have z : (Γ (t.cell g)).go t.pole_le ≫ (t.toBand g).hom = 𝟙 _ :=
    (v.coreUp_band W.north t.k (W.north.get_single (-0)) t.start t.enough).trans
      (v.toBand_single W.north 0 t.k)
  refine holds_mount ?_
  exact pre_rel _ (RepBy.Rel.id _) z.symm

lemma shine_feed (N) :
    Shine N (t.gem h) (t.tuneGem g) (W.plaque N t.ps _) (mill (t.feed h)) := by
  let r := (t.laysTag g).records
  let f := (Γmap (QSlot.π (W.XG (.clear _) (t.word g)) t.ps)).app t.d
  have z : r.valid.read W.north t.k t.front = f ≫ (t.toBand g).hom := by
    rw [r.valid.read_eq _ _ _ le_rfl t.start, WireBox.refinesER_hom]
    rfl
  rw [← toolπ]
  refine shine_mount N _ ?_
  exact pre_rel _ (r.lifts_read _ _ (t.raised h) t.front).rel z

end

/-! ## Peeling: to the leg at nominal width -/

variable {τ : ℕ} {w : Wrd Unit}
variable (f : W.slat [] (t.word g) ⟶ t.slot τ w)

def reply :
    (Γ (W.slat [] (t.word g))).obj t.d ⟶ (Γ (t.slot τ w)).obj (base W.ref) :=
  have _iso : IsIso ((Γ (t.slot τ w)).go t.le) := t.finite_width τ w
  (Γmap f).app t.d ≫ inv ((Γ (t.slot τ w)).go t.le)

lemma reply_eq :
    t.reply f ≫ (Γ (t.slot τ w)).go t.le = (Γmap f).app t.d := by
  have _iso : IsIso ((Γ (t.slot τ w)).go t.le) := t.finite_width τ w
  simp [reply]

abbrev answer : t.podium h ⟶ t.input τ w :=
  (t.gem h).send (t.baseMic τ w) (t.reply f)

lemma shine_answer (N) :
    Shine N (t.gem h) (t.mic τ w) ((W.shPrec N).map f) (W.toReal.map (t.answer h f)) := by
  have z := ((t.gem h).rel_send _ (t.reply f)).comp (t.holds τ w).rel
  rw [Category.comp_id, reply_eq] at z
  exact Gleam.pushed N f z

end Airwave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
