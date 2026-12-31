module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Mounted
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Wind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Scene.Attain
import OAI.NumberTheory.Langlands.Porthole.TagMetric

/-!
# Tuning from film acoustics

One-axis Wind lifts give exactly The Duo. In the thin regime that one
axis is also cheap enough at *arbitrary* readings, not just ends.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open CategoryTheory.Langlands
open scoped Ac
open FundamentalCurve LatticeModifications Filter _root_.Topology Display Showroom WireSys Low Diagonal

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {k : Fieldkit B} {p : Nat.Primes}
variable {d : Place.Actual k.bg p} {t : Timbral d}
variable {F N : WireSys B.R.N} {c : Tuner L p F d.R d.emb}
variable (f : Film p N d.cast) {good : ∀ {X}, N.pred X → Prop}
variable (h : t.Valid)
variable (w : f.Wind d.R d.emb t.pod t.slots good)
variable {X : B.R.N}

def flutter (x : N.pred X) (z : Cyc.Pt p) : (Drum d.R d.emb).pred X :=
  f.genCut z.1 x

section
variable (a : Band (chart p)) (C : Cabin)
local notation "Scene" => t.scene a C

theorem flutter_spin (v : ℝ) (x : N.pred X) :
    genRed v (box Scene d.emb (flutter (d := d) f x ∘ Prod.snd)) =
      f.spinD d.R d.emb Scene v x := by
  unfold box
  rw [(t.scene a C).double.genRed_genStitch]
  rfl

include w in
theorem flutter_spot (x : N.pred X) :
    Spot Scene d.emb ((h.valid a).holds _)
      (box Scene d.emb (flutter (d := d) f x ∘ Prod.snd)) (flutter (d := d) f x) where
  mem v hv := by
    change (t.scene a C).act.door.On hv
      (genRed v (box Scene d.emb (flutter (d := d) f x ∘ Prod.snd)))
    rw [flutter_spin]
    exact (w.lift _ ((h.valid a).holds _) hv x).1
  read hv z := by
    unfold strike
    rw [flutter_spin]
    exact (w.lift _ ((h.valid a).holds _) hv x).2.2 z
end

variable (on : ∀ {Y} (x : L.unary.pred Y),
  ∃ y, good y ∧ c.swing x = flutter (d := d) f y)
include w on in
theorem mounted_flutter : Mounted c h :=
  fun a C => {
    closed := (t.scene a C).gen_attainClosed c.full
    spot x := by
      obtain ⟨y,_,e⟩ := on x
      rw [e]
      exact flutter_spot f h w a C y
  }

variable [L.CanFold] {J : Type} [Finite J]
variable {h} (m : Mounted c h) (y : J)
variable {I : Type} (U : UFrame I) (n : I → Mark p) (ls : I → J → ℤ)

private theorem whisper_slot (n : Mark p) (C : Cabin) {K} (s : Shot t.slots n.a C.V K)
    (u : (Eye ((t.slide n.a).rig C.V) d.emb n.w.property).pred X)
    (ε : ℝ)
    (hw : let R := (t.slide n.a).rig C.V
          dist ((R.slot s).sp (X := t.Demb n.a C X) u)
            ((R.slot s).sp (R.static.sub ((R.ep s.z).sp u))) ≤ ε * n.w * s.scale) :
    let H := (h.valid n.a).holds C.V
    let tap := (Arm.slot s).tap H n.w.property d.emb
    dist (tap.sp u)
      (tap.sp (pipe _ d.emb n.w.property ((aim H d.emb n.w.property s.z).sp u))) ≤ ε := by
  let R := (t.slide n.a).rig C.V
  have hp := mul_pos n.w.property s.pos
  refine ((Rig.slotPort s n.w.property).dist_tag
    (X := t.Demb n.a C X) ((R.slot s).sp u)
    ((R.slot s).sp (R.static.sub ((R.ep s.z).sp u)))).trans_le ?_
  exact (div_le_iff₀ hp).mpr (hw.trans_eq (mul_assoc ..))

include w on in
theorem muffled_flutter (rot : Rotates c) (fee : Mark.Hushed U n) : m.Muffled y U n ls := by
  intro b X x
  obtain ⟨p,hp,e⟩ := on x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,pr,wh⟩ := w.whisper
    (h.valid (n U.nonempty.some).a).slots.toRegular p hp (half_pos hε)
  filter_upwards [fee r pr] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  by_cases hep : (b i).End
  · rw [m.chime_loud _ _ _ _ hep x (fun z hz => rot _ z hz x), dist_self]
    exact hε
  generalize b i = l at hep ⊢
  rcases l with ⟨C, arm, ok⟩
  cases arm with
  | ep z => exact (hep ⟨_,rfl⟩).elim
  | slot s =>
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    let H := (h.valid (n i).a).holds C.V
    let hd := (n i).w.property
    let R := (t.slide (n i).a).rig C.V
    let u := ((m (n i).a C).call y (ls i) hd).sp (L.axis (some y) x)
    let tap := (Arm.slot s).tap H hd d.emb
    change dist (tap.sp u) (tap.sp (R.plug hd d.emb _)) ≤ _
    rw [plug_pipe]
    have hu := ((m _ C).aim_loud y (ls i) hd x s.z).trans
      ((samples _ _ _).cls_congr
        (ok.orbit.mono (fun j hz => congrArg (c.ring hd).sp (rot _ (s.z j) hz x))))
    rw [← hu]
    apply whisper_slot (h := h) _ _ _ u
    unfold u
    rw [Tuner.Ready.call_sp, Tuner.Ready.cart_loud, e, strike, flutter_spin]
    exact wh _ _ H s ((ok.cap hep).mono fun j hj =>
      ⟨hj.trans_lt hi.1,
       (mul_le_mul_of_nonneg_left hj (n i).a.pos.le).trans_lt hi.2⟩)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
