module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Certificate

/-!
# Using certificates

Consequences on endpoints; differential, contractions, and reindexing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Germ
open P2 Log SharedCat Short ShelfSpot

variable {R : Realization} [R.World]
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit} {w : α → Wrd Unit}
variable {x y : OTb b Unit} {s m l t : Cut (Ctrl b.u ℝ)}

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {p : Boot C b B w}

namespace Baton

variable (d : Baton w)
variable {P Q : Panel b Unit}

@[reassoc]
lemma step (h : Step R B x P y Q) :
    h.arrow w ≫ d.arrow R B y Q = d.arrow R B x P ≫ h.arrow w :=
  (openOn_empty R B P).step ..

section
variable (R B)

@[reassoc]
lemma wire (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    read R B w x t ≫ d.onPin R B x t = d.onWire R B x ≫ read R B w x t :=
  d.step (ShelfSpot.step R B (rd () x t))

@[reassoc]
lemma pin (x : OTb b Unit) (h : s ≤ t) :
    snip R B w x h ≫ d.onPin R B x s = d.onPin R B x t ≫ snip R B w x h :=
  d.step (ShelfSpot.step R B (short () x h))

lemma square (sq : ∀ i, d.δ i * d.δ i = 0)
    (x : OTb b Unit) (P : Panel b Unit) :
    d.arrow R B x P ≫ d.arrow R B x P = 0 :=
  ((d.evidence R B x P).comp (d.evidence R B x P)).eq_zero
    (openOn_empty R B P).accurate fun _ _ _ => by
      rw [← Matrix.castInt_mul, sq, Matrix.castInt_zero]

end

lemma lift (p : Boot C b B w) (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    (p.rig x t).Lift (p.rig x t) (d.onPin R B x t) :=
  C.wash_uniform (pinOpen R B t) (p.hot x t).slot (p.hot x t).slot
    d.δ (wipe w) (wipe w) (fun _ => .base ..) d.box
    (fun i => (d.brush i).mono (Set.empty_subset _)) x
    (fun i _ _ => d.commute i ..)

end Baton

namespace Bare

variable (R B) (F : MatrixFamily w) (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ))

def brush : BrushAll {()} (base w) (base w) :=
  fun i => .uniform _ (F i) (.base ..)

def map : Pin R B (base w) x t ⟶ Pin R B (base w) x t :=
  (pinOpen R B t).arrow (brush F) x

lemma evidence :
    Evidence (ArchKeys {()}) (map R B F x t) (fun i _ _ => (F i).castInt _) :=
  (pinOpen R B t).evidence (brush F) x

lemma contract (K : MatrixFamily w) (e : ∀ i, F i * K i + K i * F i = 1) :
    map R B F x t ≫ map R B K x t + map R B K x t ≫ map R B F x t = 𝟙 _ :=
  let f := evidence R B F x t; let k := evidence R B K x t
  ((f.comp k).add (k.comp f)).eq_id (pinOpen R B t).accurate fun _ _ _ => by
    simp only [Pi.add_apply]
    rw [← Matrix.castInt_mul, ← Matrix.castInt_mul, ← Matrix.castInt_add, add_comm, e]
    simp

variable {R B}

lemma lift (p : Boot C b B w) (hb : BoxMat F) :
    (p.seatRig x t).Lift (p.seatRig x t) (map R B F x t) :=
  C.lift_uniform (pinOpen R B t) (p.hot x t).slot (p.hot x t).slot F
    (fun _ => .base ..) hb x

end Bare

@[reassoc]
lemma Baton.wipe (d : Baton w) (R : Realization) [R.World] (B)
    (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    d.onPin R B x t ≫ (wipeIso R B w x t).hom =
      (wipeIso R B w x t).hom ≫ Bare.map R B d.δ x t :=
  let e := (pinOpen R B t).evidence_hom (Germ.wipe w) x
  (((d.evidence R B x (pinPanel t)).arch_mono (Set.empty_subset _)).comp e).arch_eq
    (e.comp (Bare.evidence R B d.δ x t)) (pinOpen R B t)
    (fun i _ _ => d.commute i ..)

private lemma transfer {A D : Type*} [Category* A] [Category* D] [Preadditive D]
    {F : A ⥤ D} {X Y : D} {u : Rig F X} {v : Rig F Y}
    {i : X ⟶ Y} {r : Y ⟶ X} {f : X ⟶ X} {g : Y ⟶ Y}
    (hi : u.Lift v i) (hr : v.Lift u r)
    (ei : f ≫ i = i ≫ g) (er : r ≫ f = g ≫ r) (ir : i ≫ r = 𝟙 _)
    (hk : ∃ k, v.Lift v k ∧ g ≫ k + k ≫ g = 𝟙 _) :
    ∃ k, u.Lift u k ∧ f ≫ k + k ≫ f = 𝟙 _ := by
  obtain ⟨k,hk,ek⟩ := hk
  refine ⟨_,hi.comp (hk.comp hr),?_⟩
  simp [reassoc_of% ei, er, ← Preadditive.comp_add]

  rw [← Category.assoc g, ← Category.assoc k, ← Preadditive.add_comp, ek,
    Category.id_comp, ir]

lemma Baton.contract (d : Baton w) (p : Boot C b B w)
    (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ))
    (K : MatrixFamily w) (hb : BoxMat K)
    (e : ∀ i, d.δ i * K i + K i * d.δ i = 1) :
    ∃ k, (p.rig x t).Lift (p.rig x t) k ∧
      d.onPin R B x t ≫ k + k ≫ d.onPin R B x t = 𝟙 _ := by
  refine transfer (p.lIso x t).hom (p.lIso x t).inv (d.wipe ..) ?_
    (Iso.hom_inv_id _) ⟨_,Bare.lift K x t p hb,Bare.contract R B _ _ _ K e⟩
  rw [← cancel_mono (wipeIso R B w x t).hom]
  simp [d.wipe]

namespace Cert

variable {d : Baton w} (a : Cert p d x s m l)

lemma lift (h : t ≤ l) : a.rig.Lift (p.rig x t) (read R B w x t) :=
  (a.lift_long.comp (p.lse_snip x h).lift).congr (read_snip ..)

lemma lsm (hm : m ≤ t) (hl : t ≤ l) :
    a.rig.LSM (p.rig x t) (read R B w x t) :=
  ⟨a.lift hl, _, (p.lse_snip x hm).lift.comp a.lift_r, by simp [a.ret]⟩

@[reassoc]
lemma prefix_read (hs : t ≤ s) :
    a.r ≫ read R B w x t = snip R B w x (hs.trans a.sm) := by
  rw [← read_snip R B w x hs, short_assoc, snip_snip]

lemma lse (hs : t ≤ s) :
    a.rig.LSE (p.rig x t) (read R B w x t) := by
  have h := p.lse_snip x (hs.trans a.sm)
  rw [← a.prefix_read hs] at h
  exact h.of_comp a.lift_r (a.lift ((hs.trans a.sm).trans a.ml))

lemma lift_onWire : a.rig.Lift a.rig (d.onWire R B x) := by
  apply (a.lsm a.ml le_rfl).lift_of_comp
  rw [← d.wire R B]
  exact a.lift_long.comp (d.lift p x l)

lemma contract (K : MatrixFamily w) (hb : BoxMat K)
    (e : ∀ i, d.δ i * K i + K i * d.δ i = 1) :
    ∃ k, a.rig.Lift a.rig k ∧ d.onWire R B x ≫ k + k ≫ d.onWire R B x = 𝟙 _ :=
  transfer (a.lift a.ml) a.lift_r (d.wire ..).symm a.comm a.ret
    (d.contract p x m K hb e)

def weaken {s' m' l' : Cut (Ctrl b.u ℝ)}
    (hs : s' ≤ s) (hm : m ≤ m') (hl : l' ≤ l) (h : m' ≤ l') :
    Cert p d x s' m' l' where
  sm := (hs.trans a.sm).trans hm
  ml := h
  rig := a.rig
  represented := a.represented
  lift_long := a.lift hl
  r := snip R B w x hm ≫ a.r
  lift_r := (p.lse_snip x hm).lift.comp a.lift_r
  ret := by simp [a.ret]
  short := by simp [a.prefix_read hs]
  comm := by simp [a.comm,d.pin_assoc R B]

variable {β : Type} {c : Budget β}

def pull (r : β → α) (le : (b.comp r).LinLe c) :
    Cert (p.pull r le) (d.pull r) (x.reindex r le.lin)
      (durPull r le s) (durPull r le m) (durPull r le l) where
  sm i := a.sm (r i)
  ml i := a.ml (r i)
  rig := a.rig.pull r le.le
  represented := a.represented.pull r le.le
  lift_long := (a.lift_long.pull r le.le).replace ((a.rig.pull r le.le).lIso_refl) (p.lIso_pull r le x l)
  r := (Seen.pull c r).map a.r
  lift_r := (a.lift_r.pull r le.le).replace (p.lIso_pull r le x m) ((a.rig.pull r le.le).lIso_refl)
  ret := congrArg ((Seen.pull c r).map) a.ret
  short := congrArg ((Seen.pull c r).map) a.short
  comm := congrArg ((Seen.pull c r).map) a.comm

end Cert
end BSD.P4.Germ

end OAI.NumberTheory.BirchSwinnertonDyer
