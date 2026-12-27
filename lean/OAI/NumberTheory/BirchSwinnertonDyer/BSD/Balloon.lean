module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Landing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula

/-!
# Rising high enough

After switch, testing at degree high enough to clear the fee.
There the formula only involves restriction and the carrier on the
spoke (plus the action of increasing the degree). Thus also meaningful
after jet rows over a finite glass.

Here we identify the local fee/payload with a courier in
constant packets, and promote agreement to finite glass.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX.Pose.Lays
open _root_.CategoryTheory CategoryTheory Rect P2 SharedCat P3.Stars

variable {C : Context} {W : WX C} {A : Primary} {X Y : Ribbon} {c d : ℝ} {p q : W.Pose}
variable (x : p.Lays (fun _ => X.prim A c)) (y : q.Lays (fun _ => Y.prim A d))
variable (i : W.α) (st : X.star ≤ Y.star)

include x y i st in
theorem via (light : W.b.Light) (can : X.star.CanSwitch Y.star c d) :
    W.Courier p.root q.root c d (X.star.connector Y.star) := by
  have e : X.star.root = Y.star.root ↔ p.root = q.root := x.root_eq_root i y.toFits
  have g := (y.edge p).valid i
  rw [x.edge_eq_connector i st] at g
  refine ⟨light,g,fun h => ⟨Aster.connector_same (e.mpr h),can.same (e.mpr h)⟩,fun n => ?_⟩
  rw [Aster.connector_move (e.not.mpr n)]
  exact can.spoke (e.not.mpr n)


variable (f : W.Courier p.root q.root c d (X.star.connector Y.star))
include st

theorem via_fee :
    x.charge y = f.fee A :=
  congrArg (W.pole q.root)
    (Ctrl.ext (funext fun j => x.ticket_eq_charge j y st))

include x in
theorem via_payload :
    p.go q (fun _ => X.prim A c) (fun _ => Y.prim A d) = f.payload A := by
  funext j
  rw [Pose.go, x.edge_eq_connector j st]
  rfl

include x in
theorem via_gate : y.gate p = f.gate :=
  have e : p.edge (fun _ => Y.prim A d) = (fun _ => X.star.connector Y.star) :=
    funext fun j => x.edge_eq_connector j st
  have g (a b : W.α → Spoke) (h : a = b) (u : Spoke.Ctrl W.b.u a) (v : Spoke.Ctrl W.b.u b) :
      u.gate p.root q.root = v.gate p.root q.root := by cases h; rfl
  g _ _ e (y.edge p) f.ctrl


include i x in
theorem via_gate_restr : W.station.Restr f.cuts y.box.ps := by
  rw [Courier.cuts, ← x.via_gate y st]
  exact W.station.restr (x.gate_cuts_sub i y st)

theorem via_restr : W.station.Restr x.box.ps y.box.ps :=
  x.spokes_restr_probe y (fun _ => st)

omit st in
theorem sequenced {U : W.α → Ribbon} (z : p.Lays U) : W.Orderly z.box.ps :=
  fun _ h => z.spokes h

abbrev viaSat (g : Glass C.R) :=
  f.ship A g y.sequenced (x.via_restr y st)


theorem via_sail [Nonempty W.α]
    (sw : (X.prim A c).Switch (Y.prim A d)) :
    x.Sail y (fun _ => .switch (X.prim A c) (Y.prim A d))
      (fun _ => Ribbon.res C (X.prim A c) (Y.prim A d)) (x.viaSat y st f (.clear _)) := by
  unfold viaSat Courier.ship Courier.carry
  erw [evalG_clear, ← x.via_payload st, ← x.via_fee y st]
  exact x.sail_go y (fun _ => sw)



end BSD.P4.WX.Pose.Lays

namespace BSD.P4.WX
open _root_.CategoryTheory CategoryTheory Rect P2 SharedCat

variable {C : Context} {W : WX C}

namespace Tray
variable (x y z : W.Tray) (g : Glass C.R) (k : g.Over) {d e : W.T}

theorem castSat_pre (a : x.slotG g ⟶ y.slotG g) (f : Sat (y.slotG g) (z.slotG g) d) :
    x.castSat z g k (f.prepend a) =
      (y.castSat z g k f).prepend (x.castHom y g k a) := by
  rw [castSat_dab,castSat_dab,castHom_dab]
  exact Dab.sat_prepend ..

theorem castSat_agrees
    {a : Sat (x.slotG g) (y.slotG g) d} {b : Sat (x.slotG g) (y.slotG g) e}
    (h : a.Agrees b) :
    (x.castSat y g k a).Agrees (x.castSat y g k b) := by
  intro u v s t
  have p : d ≤ v-u := le_sub_iff_add_le'.mpr s
  have q : e ≤ v-u := le_sub_iff_add_le'.mpr t
  have eq : a.relax p = b.relax q := Sat.ext fun _ _ _ => h _ _ _ _
  have m := congrArg (x.castSat y g k) eq
  rw [castSat_relax,castSat_relax] at m
  exact congrArg (·.app u v (by simp)) m

end Tray


theorem Courier.cast_ship
    {x y : W.I} {c d : ℝ} {w : Spoke}
    {ps qs : List (Cut W.T)}
    (f : W.Courier x y c d w) (Y : Primary) (g : Glass C.R) (k : g.Over)
    (h : W.Orderly qs) (r : W.station.Restr ps qs) :
    castEval g k (f.ship Y g h r) = f.ship Y (g.trans k) h r := by
  unfold ship carry
  refine (Tray.castSat_pre _ (W.shelf qs (W.voice Y x c)) _ _ _ _ _).trans ?_
  exact congrArg₂ (fun g a => Sat.prepend g a) (cast_evalG g k) (castMap_res g k _)


namespace Pose.Lays

-- General casting OnE
variable {U V : W.α → Ribbon} {p q : W.Pose}
variable (x : p.Lays U) (y : q.Lays V)


theorem viaSee (g : Glass C.R) {i : W.α}
    (a : W.Cap) (ha : ((U i).wide C).High (a i)) :
    (x.box.toTray.box (x.top a)).SeesG g i (((U i).wire C).dressE (a i)) :=
  (x.records.seesE a i ha).more g


theorem viaSend (g : Glass C.R)
    {i : W.α} {d : W.T} {a b : W.Cap} {m : Moves U V}
    {s : Sat x.sys y.sys d} {t : x.top a + d ≤ y.top b}
    (o : x.OnE y a b m (s.Γ.app _ _ t))
    (ha : ((U i).wide C).High (a i)) (hb : ((V i).wide C).High (b i)) :
    g.push.map ((m i).onE ha hb (o.allows i)) =
      (x.viaSee g a ha).send (y.viaSee g b hb)
        ((x.box.toTray.castSat y.box.toTray (.clear _) g s).Γ.app _ _ t) :=
  (congrArg g.push.map (o.sees i ha hb).symm).trans
    (Box.SeesG.send_rel (g := .clear _) g _ _ (Tray.rel_castSat ..) t)



end Pose.Lays
namespace Pose.Lays

variable {A : Primary} {X Y : Ribbon} {c d : ℝ} {p q : W.Pose}
variable (x : p.Lays (fun _ => X.prim A c)) (y : q.Lays (fun _ => Y.prim A d))

/-- Formula under a switch. After pushing from integral to glass,
the nominal Sat `viaSat` *agrees* with one reaching the actual fee paid,
whose map on sections induces exactly the global ribbon operation.
Agreement survives the glass change because it means equality after any
common relaxation. -/
theorem viaRes (g : Glass C.R) (f : W.Courier p.root q.root c d (X.star.connector Y.star))
    (sw : (X.prim A c).Switch (Y.prim A d))
    (a b : W.Cap) (pay : ∀ i, (X.prim A c).Pays (Y.prim A d) (a i) (b i))
    {i : W.α} (ha : ((X.prim A c).wide C).High (a i)) (hb : ((Y.prim A d).wide C).High (b i))
    (al : (Ribbon.res C (X.prim A c) (Y.prim A d)).Allows (a i) (b i)) :
    ∃ j : Sat _ _ (x.gain y a b), j.Agrees (x.viaSat y sw.star f g) ∧
      g.push.map ((Ribbon.res C (X.prim A c) (Y.prim A d)).onE ha hb al) =
        (x.viaSee g a ha).send (y.viaSee g b hb)
          (j.Γ.app _ _ (x.gain_exact y a b)) := by
  have : Nonempty W.α := ⟨i⟩
  have sail := x.via_sail y sw.star f sw
  refine ⟨_,?_,x.viaSend y g (sail.onE pay) ha hb⟩
  have eq : x.box.toTray.castSat y.box.toTray (.clear _) g (x.viaSat y sw.star f (.clear _)) =
      x.viaSat y sw.star f g := f.cast_ship A (.clear _) g y.sequenced (x.via_restr y sw.star)
  rw [← eq]
  exact Tray.castSat_agrees x.box.toTray y.box.toTray (.clear _) g
    ((sail.paid pay).agrees _)


variable {B : Primary}
variable (z : p.Lays (fun _ => X.prim B c)) (light : W.b.Light)


variable (f : A ⟶ B)
include light

theorem hasAmp :
    W.station.Has x.box.ps 0 (W.amplitude p.root c f) :=
  have j := Wrd.UnaryCtrl.primary f.hom (Bound.Lin.const W.b.u c)
  (j.works light p.root).has.qslot (x.spokes (W.voice_ok _ _ _ light))
    (x.spokes (W.voice_ok _ _ _ light))


theorem viaAmp (g : Glass C.R) (a : W.Cap)
    {i : W.α} (ha : ((X.prim A c).wide C).High (a i)) (hb : ((X.prim B c).wide C).High (a i))
    (al : (Ribbon.arrow C (X.prim A c) (X.prim B c) f.hom.matrix).Allows (a i) (a i)) :
    g.push.map ((Ribbon.arrow C (X.prim A c) (X.prim B c) f.hom.matrix).onE ha hb al) =
      (x.viaSee g a ha).send (z.viaSee g a hb)
        ((Γmap (W.amp g x.box.ps p.root c f)).app (x.top a)) := by
  have : Nonempty W.α := ⟨i⟩
  have j := Wrd.UnaryCtrl.primary f.hom (Bound.Lin.const W.b.u c)
  exact x.viaSend z g ((x.sail_arrow z light j (fun _ => f.hom.isEquivariant)).onE_of_le
    (le_refl a) (x.unary_top z le_rfl)) ha hb

end Pose.Lays
end BSD.P4.WX


namespace BSD.P2
open _root_.CategoryTheory CategoryTheory SharedCat

variable {I T C : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C]
variable {X Y Z : Sh I T C} {a b c d d' : T}

@[reassoc] theorem sat_Gspan' (f : Sat X Y d) (f' : Sat X Y d') (u : f'.Agrees f)
    (g : Y ⟶ Z) (j : X ⟶ Z) (hn : 0 ≤ d)
    (e : f.append g = (Sat.ofNat j).relax hn)
    (h : a + d' ≤ b) (k : b ≤ c) (p : a + d ≤ c)
    (t : a ≤ c) :
    f'.Γ.app a b h ≫ Gspan g k = Gspan j t := by
  have v : f'.Γ.Agrees f.Γ := u.map _
  rw [← sat_Gspan f g j hn e p le_rfl t,Gspan_same,Gspan,
    ← NatTrans.naturality,← Category.assoc, Sat.post, v a c _ p]

end BSD.P2

namespace BSD.P4.WX.Pose.Lays

open _root_.CategoryTheory CategoryTheory Rect P2 SharedCat
open scoped ObjLinear

variable {C : Context} {W : WX C} {A : Primary} {X Y : Ribbon} {c d : ℝ} {p q : W.Pose}
variable (x : p.Lays (fun _ => X.prim A c)) (y : q.Lays (fun _ => Y.prim A d))
variable (l : Nat.Primes) {i : W.α}
variable {rs : List (Cut W.T)} {Z : Dress C} {s : W.T}

local notation "g" => Glass.towerPlus C.R l

variable (z : ((W.shelf rs 1).box s).SeesG (Glass.towerPlus C.R l) i Z)

/-- Local route from sections to an endpoint slot scalar. Restrict
to the slot, which is warded at our original axis; there end by the
jet row. -/
def viaEnd (hx : W.Ward rs p.root c) (r : W.station.Restr x.box.ps rs)
    (a : W.Cap) (ha : ((X.prim A c).wide C).High (a i))
    (e : x.top a ≤ s) (u) :=
  (x.viaSee g a ha).send z (Gspan (hx.endRow A l r u) e)


/-- Comparing routes across switch. Both readings take place on a
single slot. After paying sufficiently on that slot, `Agrees` lets us
replace the Sat moving between ribbons with one at nominal fee,
for which we computed the action on jet rows in `Landing`. -/
theorem res_viaEnd [Subsingleton W.α]
    (f : W.Courier p.root q.root c d (X.star.connector Y.star))
    (sw : (X.prim A c).Switch (Y.prim A d))
    (hx : W.Ward rs p.root c) (hy : W.Ward rs q.root d)
    (r : W.station.Restr y.box.ps rs)
    (a b : W.Cap) (pay : ∀ i, (X.prim A c).Pays (Y.prim A d) (a i) (b i))
    (ha : ((X.prim A c).wide C).High (a i)) (hb : ((Y.prim A d).wide C).High (b i))
    (al : (Ribbon.res C (X.prim A c) (Y.prim A d)).Allows (a i) (b i))
    (fee : x.top a + f.fee A ≤ s) (e : x.top a ≤ s) (e' : y.top b ≤ s)
    (u) :
    (g).push.map ((Ribbon.res C (X.prim A c) (Y.prim A d)).onE ha hb al) ≫
        y.viaEnd l z hy r b hb e' u =
      x.viaEnd l z hx ((x.via_restr y sw.star).trans r) a ha e u := by
  obtain ⟨j,v,eq⟩ := x.viaRes y g f sw a b pay ha hb al
  rw [eq,viaEnd,← Box.SeesG.send_comp]
  exact congrArg _ (sat_Gspan' _ j v _ _ (f.nonneg A)
    (f.ship_end A l hx hy _ _ r (x.via_gate_restr y i sw.star f) u)
    _ e' fee e)


theorem amp_viaEnd (light : W.b.Light)
    {B : Primary} (x' : p.Lays (fun _ => X.prim B c))
    (f : A ⟶ B)
    (hx : W.Ward rs p.root c) (r : W.station.Restr x.box.ps rs)
    (a : W.Cap)
    (ha : ((X.prim A c).wide C).High (a i)) (hb : ((X.prim B c).wide C).High (a i))
    (al : (Ribbon.arrow C (X.prim A c) (X.prim B c) f.hom.matrix).Allows (a i) (a i))
    (e : x.top a ≤ s) (u) :
    (g).push.map ((Ribbon.arrow C (X.prim A c) (X.prim B c) f.hom.matrix).onE ha hb al) ≫
        x'.viaEnd l z hx r a hb e u =
      x.viaEnd l z hx r a ha e (u.comp (Primary.dRMap l f)) := by
  rw [x.viaAmp x' light,viaEnd,← Box.SeesG.send_comp]
  erw [before_Gspan, hx.amp_end l f u r (x.hasAmp light f)]
  rfl

open Limits

theorem viaEnd_zero (hx : W.Ward rs p.root c) (r : W.station.Restr x.box.ps rs)
    (a : W.Cap) (ha : ((X.prim A c).wide C).High (a i))
    (e : x.top a ≤ s) :
    x.viaEnd l z hx r a ha e 0 = 0 := by
  erw [viaEnd,Gspan,Ward.endRow,(hx.jet A l).row_zero,comp_zero,Γmap_zero,
    NatTrans.app_zero,zero_comp,Box.SeesG.send_zero]

end BSD.P4.WX.Pose.Lays

end OAI.NumberTheory.BirchSwinnertonDyer
