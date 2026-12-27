module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Ferry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SingleCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.Plain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RectanglePt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Division
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trace

/-!
# Repeating a width

Using the scalar frame, Archimedean wash for single-shape
words, and width shifts by disjoint poles.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
open P2 Log _root_.CategoryTheory CategoryTheory

variable {α : Type} {b : Budget α} {N : Net b} {R : Realization} [R.World]
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {A : Walls α Unit} {m : α × ℕ → ℕ}



namespace Token
open SharedCat

variable (hm : Many.Fits b.bump m)

/-- A piece of the unit. -/
@[expose] public def Coin (X : Obj (House R b.bump A)) : Prop :=
  (reps _).essImage X ∧
  Nonempty ((House.tensor (base A)).day.obj ((reps _).obj (Many.basis R basement hm)) X
    ≅ vunit _)

lemma coin_reps {x : House R b.bump A}
    (e : (House.tensor (base A)).obj (Many.basis R basement hm) x ≅ vunit _) :
    Coin hm ((reps _).obj x) :=
  ⟨⟨_,⟨.refl _⟩⟩, ⟨(House.tensor (base A)).dayReps.app _ _ ≪≫ (reps _).mapIso e⟩⟩

variable {hm}

lemma Coin.via {X Y : Obj (House R b.bump A)} (e : X ≅ Y) (h : Coin hm Y) :
    Coin hm X :=
  ⟨(let ⟨x,⟨f⟩⟩ := h.1; ⟨x,⟨f ≪≫ e.symm⟩⟩),
    ⟨(House.tensor (base A)).day.iso (.refl _) e ≪≫ h.2.some⟩⟩

abbrev axes (A : Walls α Unit) i := ((A i).map phy).ord

omit [R.World] in
lemma box_single (i) (d : Unit → Ctrl b.bump.u Pole) :
    R.frectBox b.bump (axes A) d i =
      Box.single ((axes A i).k ()) (d () i) := by
  change Box.window _ _ _ = _
  have h : (fun j => d j i) = solo (d () i) := by funext j; simp
  rw [h]
  exact solo_win R.ref ((axes A i).k ()) (d () i)


variable (R A hm)

lemma box_divides (q : α × ℕ → Pole) {D}
    (fits : Box.Fits b.bump (fun i => (axes A i).s) D)
    (single : ∀ i, D i = (Box.single ((axes A i).k ()) (q i) : Box ℝ R.ref))
    (eq : ∀ i, mass R.ref = (m i : ℝ) * mass (q i)) :
    Coin hm (A:=A) ((reps _).obj (R.cert.obj fits)) := by
  replace single := funext single
  subst D
  apply coin_reps
  exact without_expected_type R.cert.divideUnit (fun i => R.live.cross (base A i))
    (fun i => (axes A i).mem _) fits hm eq

attribute [local instance 2000] Preorder.smallCategory

lemma deck (d : Unit → Ctrl b.bump.u Pole)
    (eq : ∀ i, mass R.ref = (m i : ℝ) * mass (d () i)) :
    Coin hm (A:=A) ((reps _).obj ((R.frectDeck b.bump (axes A)).obj d)) :=
  box_divides R A hm _ (R.frectFits b.bump (axes A) d) (fun i => box_single i d) eq

lemma unary (x : OTb b.bump Unit) : ∃ q, x = Twist.unary () q := by
  exact ⟨x.pole (), Twist.ext (by funext ⟨⟩; simp) (by ext1; funext ⟨⟩ ⟨⟩; simp)⟩

public abbrev paper := Plain R b.bump A

lemma wire (x : OTb b.bump Unit) (eq : ∀ i, (m i : ℝ) * x.width () i = R.b) :
    Coin hm ((Γ (paper R A)).obj x) := by
  obtain ⟨q,rfl⟩ := unary x
  simp only [Twist.width_unary_eq] at eq
  have hw (i) := pos_of_mul_pos_right ((eq i).symm ▸ R.b_pos) (Nat.cast_nonneg _)
  have ok : 0 ≤ mass q := fun i => (hw i).le
  have e := R.frectIso b.bump (axes A) (solo q) (fun j => by simpa)
  refine Coin.via e (deck R A hm (solo q) (fun i => ?_))
  rw [solo_apply]
  exact R.mass_ref.trans (eq i).symm

public abbrev roll (ps) (x : OTb b.bump Unit) :=
  (Γ (QSlot (paper R A) ps)).obj x

lemma inert (z : Cut (Ctrl b.bump.u Pole)) {p q} (l : p ≤ q) (ha : apart z.val (q-p)) :
    Nonempty (roll R A [unaryCut () z] (Twist.unary () p) ≅
      roll R A [unaryCut () z] (Twist.unary () q)) :=
  ⟨@asIso _ _ _ _ _ ((Plain.frame R b.bump A).inert
    (Plain.isPMat ..).toIsSheaf z l ha)⟩

lemma critical (p) (z : Cut (OTb b.bump Unit))
    (hp : p.width () = z.val.width ())
    (eq : ∀ i, (m i : ℝ) * z.val.width () i = R.b) :
    Coin hm (roll R A [z] p) :=
  Coin.via (@asIso _ _ _ _ _ ((Plain.frame R b.bump A).critical
    (Plain.isPMat ..).toIsSheaf p z hp)).symm
    (wire R A hm p (by rw [hp]; exact eq))


lemma marker (x : OTb b.bump Unit) (z : Cut (Ctrl b.bump.u Pole))
    (eq : ∀ i, (m i : ℝ) * mass z.val i = R.b) :
    Coin hm (roll R A [unaryCut () z] x) := by
  obtain ⟨p,rfl⟩ := unary x
  let d := mass z.val - mass p
  obtain ⟨u,hu,h,mu⟩ := PoleSite.fresh z.2 (posPart_nonneg d)
  obtain ⟨v,hv,k,mv⟩ := PoleSite.fresh z.2 (negPart_nonneg d)
  apply Coin.via (inert R A z (le_add_of_nonneg_right hu) (by simpa)).some
  apply Coin.via (inert R A z (sub_le_self _ hv) (by simpa)).some.symm
  apply critical
  · change (Twist.unary _ _).width () = (Twist.unary _ _).width ()
    rw [Twist.width_unary_eq,Twist.width_unary_eq,map_sub,map_add,mu,mv,
      add_sub_assoc,posPart_sub_negPart]
    exact add_sub_cancel ..
  · change ∀ i, (m i : ℝ) * (Twist.unary () z.val : OTb b.bump Unit).width () i = _
    rw [Twist.width_unary_eq]
    exact eq

public lemma arch (x : OTb b.bump Unit) (t : Duration b.bump)
    (eq : ∀ i, (m i : ℝ) * t.val i = R.b) :
    Coin hm (roll R A [iarch () t] x) := by
  rw [iarch_eq,archMark_eq]
  apply marker
  simpa using eq


variable {R A hm}

lemma catalog {P : Panel b.bump Unit} {x : OTb b.bump Unit}
    (a : ∀ i, M.Allows (A i))
    (hp : (C.station b.bump A).Slot P.cuts (fun _ => 1))
    (coin : Coin hm (roll R A P.cuts x)) :
    Coin hm (hp.seatRig P x).rep :=
  Coin.via ((sections Unit _).mapIso
    ((QSlot.mapIso P.cuts (C.scalar b.bump a)).symm.app x)) coin

/-- Coin up to LIso at the rig level. -/
def Shine (hm : Many.Fits b.bump m) {x} (u : Rig (saw R b.bump A) x) : Prop :=
  ∃ e, (Rig.unit R b.bump A).LIso
    ((Many.rig R basement hm).times (base A) u) e

variable {x y} {u : Rig (saw R b.bump A) x} {v : Rig (saw R b.bump A) y}

lemma shine (c : Coin hm u.rep) : Shine hm u := by
  let l := Rig.unit R b.bump A
  let r := (Many.rig R basement hm).times (base A) u
  let i : l.rep ≅ r.rep := c.2.some.symm
  exact ⟨l.iso.symm ≪≫ (saw R b.bump A).mapIso i ≪≫ r.iso, .of_iso i rfl⟩

lemma Shine.trans (h : Shine hm u) {e} (he : u.LIso v e) :
    Shine hm v :=
  let ⟨_,h⟩ := h
  ⟨_, h.trans ((Many.rig R basement hm).lIso_refl.tensor _ he)⟩


variable {g : Seen.unit R b.bump A ≅
  (Seen.tensor (base A)).obj (Many.obj R basement hm) x}

lemma flash
    (h : (Rig.unit R b.bump A).LIso
      ((Many.rig R basement hm).times (base A) u) g)
    (r : u.Represented) (i : N.Pt) :
    Paint.unit.Bright
      ((Paint.pure (i.flockRig hm)).times ((base A).here i) (Paint.pure (i.rigStill u)))
      (i.still.mapIso g) := by
  have a := h.pull i.rr (.refl _)
  have k := Rig.lIso_tensor_pull (base A) i.rr (.refl _)
    (Many.represented R basement hm) r
  have l := Rig.lIso_unit_pull (b:=b.bump) (R:=R) (A:=A) i.rr (.refl _)
  have t : (Rig.unit R i.full (i.pre A)).LIso
      (i.spreadRig (base A) hm (i.rigStill u)) (i.still.mapIso g) := by
    exact a.replace l k
  refine ⟨_,t,?_⟩
  simp [Paint.unit,Paint.times,Paint.pure]


variable {w : N.Fabric Unit} {d : OTb b.bump Unit} {ps : N.Ps Unit}


def lightIso (hq : w.Quiet)
    (g : Seen.unit R b.bump A ≅
      (Seen.tensor (base A)).obj (Many.obj R basement hm) (w.base R A d ps)) :
    unit N R A ≅ (lamp hm).obj (w.fixed R A d ps) :=
  wrapIso (fun i => i.still.mapIso g) (fun e => by
    have k : unpack ((lamp hm).obj (w.fixed R A d ps)) e =
        𝟙 (e.tgt.still.obj ((Seen.tensor (base A)).obj
          (Many.obj R basement hm) (w.base R A d ps))) := by
      change (e.tgt.tensor (base A)).map (𝟙 (e.tgt.still.obj (Many.obj R basement hm))) (unpack (w.fixed R A d ps) e) = _
      rw [hq.unpack]
      exact (e.tgt.tensor (base A)).map_id
        (e.tgt.still.obj (Many.obj R basement hm)) (e.tgt.still.obj (w.base R A d ps))
    rw [k]
    exact (Category.comp_id ((e.tgt.still.mapIso g).hom)).trans (Category.id_comp _).symm)


lemma bright {u : Rig (saw R b.bump A) (w.base R A d ps)}
    (hq : w.Quiet)
    (r : u.Represented)
    (h : Shine hm u)
    {s : Audience N} {p : Mural s (w.fixed R A d ps)}
    (f : w.Frost (Paint.pure u) p) :
    ∃ e : unit N R A ≅ (lamp hm).obj (w.fixed R A d ps),
      Mural.unit.Bright (p.lamp hm) e := by
  obtain ⟨g,h⟩ := h
  have k : Mural.unit.Bright
      ((w.freeze (s:=s) (Paint.pure u)).lamp hm) (lightIso hq g) :=
    fun i _ => flash h r i
  exact ⟨_,k.trans ((Mural.flock hm).bright_refl.times (base A) f)⟩

end Token

open Token

public section

theorem Ferry.token
    (p : N.Ferry) (h : Germ.Boot C b.bump A p.word)
    (_light : b.Light) (hu : ∀ i, Unique (p.word i).ι) (hq : p.fabric.Quiet)
    (x : OTb b.bump Unit) (t : Duration b.bump)
    (hm : Many.Fits b.bump m)
    (eq : ∀ i, (m i : ℝ) * t.val i = R.b)
    (s : Audience N) :
    ∃ e : unit N R A ≅ (lamp hm).obj (p.Pin R A x t),
      Mural.unit.Bright ((p.pinMural h s x t).lamp hm) e := by
  let a := Germ.pinOpen R A t
  let one : α × ℕ → Wrd Unit := fun _ => 1
  let hp : (C.station b.bump A).Slot (Germ.pinPanel t).cuts one :=
    (Germ.safe t).slot C (.one _ h.ok.allows)
  have s := shine (catalog h.ok.allows hp (arch R A hm x t eq))
  let e (i) : WW.Weave (one i) (Germ.base p.word i) :=
    .base _ _ (show Unit ≃ (p.word i).ι from ⟨fun _ => (hu i).default,fun _ => (),fun _ => rfl, fun _ => (hu i).uniq _ |>.symm⟩)
  have s' := s.trans (C.lIso_weave a hp (h.hot x t).slot e x)
  exact bright hq (h.represented x t) (s'.trans (h.lIso x t).symm) (p.frost_pin h _ x t)

abbrev blank (N : Net b) : N.Fabric Unit :=
  Fabric.constant (.bare (fun _ => 1))

lemma blank_ready (N : Net b) (C : Catalog R M n) (h : ∀ i, M.Allows (A i)) :
    Ready C A N.blank :=
  ⟨⟨.one _ h⟩⟩


theorem blank_token
    (h : Ready C A N.blank)
    (x : OTb b.bump Unit)
    (hm : Many.Fits b.bump m)
    (eq : ∀ i, (m i : ℝ) * x.width () i = R.b)
    (s : Audience N) :
    let p := h.mural ((shelter_nil N).pure (s:=s)) (.fixed x)
    p.Full ∧ ∃ e : unit N R A ≅ (lamp hm).obj (N.blank.fixed R A x []),
      Mural.unit.Bright (p.lamp hm) e := by
  let g := shelter_nil (I:=Unit) N
  let r := h.tuned.rig g.home x
  have c : Coin hm r.rep :=
    catalog h.tuned.ok.allows (h.tuned.slot g.home) (wire R A hm x eq)
  have f := h.frost_pure (s:=s) g x
  refine ⟨?_, bright (Fabric.quiet_constant _) c.1 (shine c) f⟩
  intro i _
  have k : Many.Fits i.full (m ∘ i.rr) := hm.comp i.rr
  have q : ∀ j, (m (i.rr j) : ℝ) * (i.pin x).width () j = R.b := by
    rw [Pt.pin, Twist.width_reindex]
    exact fun j => eq (i.rr j)
  exact (catalog (h.here i).ok.allows ((h.here i).slot (g.away i))
    (wire R (i.pre A) k (i.pin x) q)).1

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
