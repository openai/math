module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Wink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Kin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Removal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BranchPose.Formula

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PadApi

/-!
# Removal equivariance

Equivariance of removal, hence (together with Wink) final
equivariant `Shiny` for covered rays.

* `glint_kin`: reading at a lit gate, for a gesture which
  doesn't come from a satellite but is witnessed by a `Kin`
  integral section arrow at the crown.
* `Unpin` bundles one removal. Its needle at the chamber
  layout scales from nominal (`ok`), by homogeneity of
  pad and pin.
* It is payable at all corners (`paid`) when override
  increases and depth decreases by `tax` (ceiling key).
* Thus removal is witnessed by Kin there, since the crest
  increases at each corner.
* Hence `inter` via lit gates.

Intertwining on the prefixes gives pro-equivariance. See `shiny_impl`
for how this completes the proof for covered rays.

-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log


namespace P6.Epoch
open P3.Stars Motion

variable {e : Epoch} {s : Finset ℝ} {R : Ray e.R.W.arch} {h : e.Covers R.G s}

namespace Portrait

abbrev wall (X : e.Portrait R h) (d t : Rise lamp) (m : Finset Bool) :
    (h.wx lamp).Box :=
  X.scene.wire.boxE (X.scene.cap (d.cab R.t) (t.cab R.t) m)

variable (X Y : e.Portrait R h) {d t d' t' : Rise lamp}

set_option maxHeartbeats 60000 in
lemma glint_kin
    (g : X.Lit d t) (g' : Y.Lit d' t')
    {G : X.scene.Gesture Y.scene}
    {f : (X.wall d t Finset.univ).sec ⟶ (Y.wall d' t' Finset.univ).sec}
    (j : G.Plays (d.cab R.t) (t.cab R.t) Finset.univ (d'.cab R.t) (t'.cab R.t) Finset.univ f)
    (l : G.Low (d.cab R.t) (d'.cab R.t))
    (kin : h.Kin (x := X.wall d t Finset.univ) (y := Y.wall d' t' Finset.univ)
      (X.tm_hat d t _) (Y.tm_hat d' t' _) f) :
    (h.edge lamp).Equivar (G.map.cut (d.cab R.t) (d'.cab R.t)) (X.glint g) (Y.glint g') := by
  have hm := Finset.univ_nonempty (α := Bool)
  have sq := j.badge_compat g g' hm hm ((h.ink lamp).metal_eqn f)
  apply (X.glint_pin g).cancel_left.mp
  let eq := (j.pin g g' l).trans (congrArg (· ≫ Y.scene.pin g') sq.symm)
  erw [eq]
  exact (kin.act (X.scene.badge g hm) (Y.scene.badge g' hm)).comp (Y.glint_pin g')

end Portrait

structure Unpin (e : Epoch) (R : Ray e.R.W.arch) (_h : e.Covers R.G s) where
  A : Short s
  B : Short s
  q : ℝ
  x : ℝ
  burst : e.Burst A B x

namespace Unpin
variable (D : e.Unpin R h)

abbrev X : e.Portrait R h := ⟨D.q,D.B⟩
abbrev Y : e.Portrait R h := ⟨D.q,D.A⟩

lemma mem : D.x ∈ s := D.B.face_subset D.burst.leaf.1

abbrev branch (i) := (R.stamp i).branch D.B D.x

@[instance_reducible] def pose :
    (h.wx lamp).BranchPose D.X.scene.lay D.Y.scene.lay D.branch where
  fits _ := (D.burst.applies _ _).fits
  ctrl := ((D.burst.full R.orb).ctrl D.X.scene.good).mono (h.wx lamp).b.v_lin
  leaf := ⟨D.x,D.mem⟩
  hook := D.X.scene.rx
  leaf_eq _ := rfl
  hook_eq _ := rfl


open scoped P4.Snake.Perf
open P4.Snake (stake)

lemma okF : h.CutOK (u := lamp) D.pose.needle.F := by
  refine ⟨⟨.pair D.pose.leaf D.pose.hook (Ctrl.const _ (D.X.spur D.x).seam),
    Twist.pair_nonneg _ _ (fun _ => (D.X.spur D.x).seam_nonneg)⟩,
    Subtype.ext ?_⟩
  erw [TMap.coe_cut,h.tm_pair,D.pose.F_val]
  exact congrArg _ (Ctrl.ext (funext fun i => (D.X.zoom D.x i).seam.symm))

lemma okP : h.CutOK (u := lamp) D.pose.needle.P := by
  refine ⟨⟨.pair D.pose.leaf D.pose.hook
      (Ctrl.const _ ((D.X.spur D.x).pad (e.gap D.B D.x))),
    Twist.pair_nonneg _ _ (fun _ => (D.X.spur D.x).pad_nonneg D.burst.pos.le)⟩,
    Subtype.ext ?_⟩
  erw [TMap.coe_cut,h.tm_pair,D.pose.P_val]
  refine congrArg _ (Ctrl.ext (funext fun i => ?_))
  erw [D.pose.pad_apply, Branch.pad, e.branch_gap _ _ _ D.mem]
  exact ((D.X.zoom D.x i).pad _).symm

lemma okZ : h.CutOK (u := lamp) D.pose.needle.Z := by
  let p : Caps lamp := Ctrl.const _ (Finsupp.single e.station.q e.R.b)
  refine ⟨⟨stake D.pose.leaf p,map_nonneg _ (fun _ => Finsupp.single_nonneg.mpr e.R.b_pos.le)⟩,
    Subtype.ext ?_⟩
  erw [TMap.coe_cut,h.tm_stake,D.pose.Z_val]
  refine congrArg _ (Ctrl.ext (funext fun i => ?_))
  erw [Places.single_apply, D.pose.duration_eq,e.width_ribbon _ _ _ _ D.mem,Scale.sc_apply]
  exact Finsupp.smul_single ..

lemma ok : h.NeedleOK (u := lamp) D.pose.needle := ⟨D.okF,D.okP,D.okZ⟩

abbrev tax := Rise.const lamp ⌈e.key none D.B D.x⌉₊

lemma le_tax (v : Rise lamp) : v ≤ v + D.tax := fun _ => Nat.le_add_right ..

def Paid (d t d' t' : Rise lamp) : Prop :=
  ∀ m, D.X.scene.cap (d.cab R.t) (t.cab R.t) m + D.pose.cost ≤
    D.Y.scene.cap (d'.cab R.t) (t'.cab R.t) m

lemma paid (d t : Rise lamp) : D.Paid (d + D.tax) t d (t + D.tax) := by
  intro m i v
  have k : D.pose.cost i =
      Finsupp.single e.station.q (e.key none D.B D.x * D.X.scene.scale i) := by
    erw [D.pose.cost_apply,Branch.costPole,D.burst.cost,e.key_plate]
    rfl
  change D.X.scene.cap _ _ _ i v + D.pose.cost i v ≤ D.Y.scene.cap _ _ _ i v
  classical
  rw [D.Y.scene.cap_same (Y := D.X.scene) D.burst.root,k,Finsupp.single_apply]
  split
  · subst v
    rw [Roster.cap_apply,Roster.cap_apply,square_apply,square_apply,Cable.Station.pole_q,
      Cable.Station.pole_q,mul_comm (e.key ..),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (D.X.scene.scale_pos i).le
    simp only [Rise.cab,Rise.pull_apply,Rise.add_apply,Nat.cast_add,tax]
    split <;> linarith [Nat.le_ceil (e.key none D.B D.x)]
  rw [add_zero]
  exact D.X.scene.cap_mono (Rise.cab_le _ (D.le_tax d))
    (Rise.cab_le _ (D.le_tax t)) le_rfl i v

def gesture : D.X.scene.Gesture D.Y.scene where
  run i := Ribbon.remove _ _ _ (D.branch i)
  lag := 0
  ready := D.Y.scene.good.unplug_ready D.X.scene.good h.zone (D.burst.full R.orb)

abbrev lift : D.X.home.y ⟶ D.Y.home.y :=
  D.Y.home.good.remove D.X.home.good h.zone (D.burst.full Bgt.orb_plasma)

variable {d t d' t' : Rise lamp}

local instance occ : Nonempty (h.wx lamp).α :=
  have := h.nonempty
  inferInstanceAs (Nonempty (ℕ × Cab R.t))

lemma plays (p : D.Paid d t d' t') (m) :
    D.gesture.Plays (d.cab R.t) (t.cab R.t) m (d'.cab R.t) (t'.cab R.t) m
      (D.pose.fired (p m)).hom :=
  D.pose.onE (p m)


lemma crest_le (hd : d' ≤ d) (ht : t ≤ t') (m) :
    D.X.crest d t m ≤ D.Y.crest d' t' m := by
  have eq : D.Y.scene.rx = D.X.scene.rx := Subtype.ext D.burst.root
  rw [Portrait.crest,Portrait.crest, eq]
  exact e.emblem_mono _ hd ht le_rfl

lemma kin (hd : d' ≤ d) (ht : t ≤ t') (p : D.Paid d t d' t') (m) :
    h.Kin (x := D.X.wall d t m) (y := D.Y.wall d' t' m)
      (D.X.tm_hat d t m) (D.Y.tm_hat d' t' m) (D.pose.fired (p m)).hom :=
  h.kin_fired (x := D.X.wall d t m) (y := D.Y.wall d' t' m) D.ok
    D.X.trayOK.cuts D.Y.trayOK.cuts _ _ (D.crest_le hd ht m) _


lemma seat : D.X.seat D.Y D.lift = D.gesture.map := rfl

lemma inter : D.X.pulse.Inter D.Y.pulse D.lift := by
  apply D.X.inter D.Y
  intro v
  let d' := v ⊔ (D.X.thresh ⊔ D.Y.thresh)
  let d := d' + D.tax
  let t := D.X.high d ⊔ D.Y.high d'
  have hd := D.le_tax d'
  have ht := D.le_tax t
  have g : D.X.Lit d t := D.X.lit ((le_sup_left.trans le_sup_right).trans hd) le_sup_left
  have g' : D.Y.Lit d' (t + D.tax) :=
    D.Y.lit (le_sup_right.trans le_sup_right) (le_sup_right.trans ht)
  have p := D.paid d' t
  refine ⟨_,_,_,_,g,g',le_sup_left.trans hd,le_sup_left,
    D.X.peek_static D.Y D.lift g g' (by rw [D.seat]; exact D.gesture.static) ?_⟩
  rw [D.seat]
  exact D.X.glint_kin D.Y g g' (D.plays p _) (D.plays p ∅).low (D.kin hd ht p _)

end Unpin

open Gear

variable (e) (hs : e.Zone s)

lemma pal_removals (q : ℝ → ℝ) {J : Finset ℝ}
    {E : Insertion (short s) J} (p : e.Sweet E)
    {x : ℝ} {r t : Subsets J} (d : AddsFr x r t) :
    e.pal hs q (bud E t) (bud E r) ((e.removals hs Bgt.orb_plasma q p).r d) := by
  intro R h
  let D : e.Unpin R h :=
    ⟨_,_,q E.base.root,x,bud_burst E d (p x d.mem_base)⟩
  exact D.inter

theorem shiny_impl (q : ℝ → ℝ) :
    Shiny (e.plasma hs q) (e.pal hs q) horizon (fun _ => e.R.b) where
  map := e.pal_map hs q
  flash _ _ hx _ _ _ ad pos :=
    ⟨_,e.pal_wink hs q hx _ _ _,e.wink_del ..,e.wink_trim_spec _ _ q hx ad pos⟩
  undo _ p :=
    ⟨_, fun _ _ _ d => ⟨e.pal_removals hs q (sweet_of_large p) d,e.removals_del ..⟩⟩

theorem shiny_spark_impl (k q) :
    Shiny (e.spark hs k q) (fun _ _ _ => True) horizon (fun _ => e.R.b) where
  map _ := trivial
  flash _ _ hx _ _ _ ad pos :=
    ⟨_,trivial,e.wink_del hs (Bgt.orb_const _ k) q hx ..,e.wink_trim_spec _ _ q hx ad pos⟩
  undo _ p :=
    ⟨_, fun _ _ _ d => ⟨trivial,e.removals_del hs (Bgt.orb_const _ k) q (sweet_of_large p) d⟩⟩

end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
