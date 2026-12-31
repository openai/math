module

public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Round
public import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows
public import OAI.NumberTheory.Langlands.Porthole.Relocation
public import OAI.NumberTheory.Langlands.DoorCenter
import OAI.NumberTheory.Langlands.SpreeWhisk

/-!
# The ink depot for a through endpoint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Air
open Filter
open scoped Topology Ac
open LatticeModifications Lander Mirror
variable [Wires.ExtensionKit.{0,0}]

/-- Endpoint sighting over actual cloud wires. -/
structure Radar (A B : Cloud) where
  F : TFun A.N B.N
  s : A.Spree B F.toAF
  scale : s.scale = 1
  whisk (Z) : s.Whisk Z (F Z) (fun X => F.mul X Z)

abbrev SpanW := {x : ℝ // 0 < x}

variable (A : Cloud) [QLinear A.C] (d : SpanW)

abbrev base := A.armor.socket d

abbrev incl := A.armorInner.incl

/-- Skin chart for a socket: work in the wide aperture. -/
@[instance_reducible] def skin : (base A d).Exhibit where
  C := A.C
  ev := (A.wideSocket d).eye.eval
  port := (A.wideSocket d).port
  showCut := (A.widen d).symm (A.widen_surjective d)

theorem take {X : A.armor.B.N} (p : (base A d).palet.Cut X) :
    (skin A d).take p = (A.widen d).sb p := by
  exact (congrArg (skin A d).take ((A.widen d).symm_sb (A.widen_surjective d) p).symm).trans
    ((skin A d).take_sb _)


lemma free {X : A.N} {p : (base A d).palet.Cut (incl A X)}
    (h : (skin A d).sal p) :
    A.R.SupportsSb (X := X) (d := d) ⊥ ((A.widen d).sb p) :=
  (A.center_supports (X := incl A X) _ _).mp ((A.widen_supports _ _ _).mpr h.2)

lemma cyl (Y : A.N) {X : A.N} (p : Sb (A.W.eval d X)) :
    ((skin A d).port.pull (incl A)).cyl (X := X) Y p = A.R.cyl Y p :=
  (Mor.aid_push ((skin A d).port.cyl (incl A Y) (X := incl A X) p)).trans
    (A.center_cyl (X := incl A X) p (incl A Y))

namespace Radar

variable {A} {B : Cloud} (r : Radar A B)

-- argument order d r via section! explicit
abbrev ambient (r : Radar A B) (d : SpanW) := (B.R.port d.property).pull r.F

def pick (r : Radar A B) (d : SpanW) :
    ((skin A d).port.pull (incl A)).Spec (r.ambient d) where
  sp := r.s.sp
  sp_bot := r.s.sp_bot _ _
  sp_top := r.s.sp_top _ _
  inc := r.s.inc
  rk_sp {X} p := congrArg (· / d.1) (by
    simpa only [r.scale, one_mul] using! r.s.len_sp (X := X) (d := d) p)
  sp_cyl Y {X} p :=
    (congrArg r.s.sp (cyl A d Y (X := X) p)).trans (r.whisk Y p)


def ink (r : Radar A B) (d : SpanW) : WideA A.armor.B.N where
  allows {X Y} f :=
    r.s.Print (X := A.decenter X) (Y := A.decenter Y) d ((skin A d).ev.map f)
  zero X Y := r.s.rel_zero (X := A.decenter X) (Y := A.decenter Y) d |>.print
  neg := by rintro _ _ _ ⟨_,h⟩; exact h.neg.print
  add := by rintro _ _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact (h.add k).print
  id X := (r.s.rel_aid d (A.decenter X)).print
  seq := by rintro _ _ _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact (h.seq k).print
  fst X Y := (r.s.rel_map d
    (bip.fst : Mor (bip (A.decenter X) (A.decenter Y)) (A.decenter X))).print
  snd X Y := (r.s.rel_map d
    (bip.snd : Mor (bip (A.decenter X) (A.decenter Y)) (A.decenter Y))).print
  inl X Y := (r.s.rel_map d
    (bip.inl : Mor (A.decenter X) (bip (A.decenter X) (A.decenter Y)))).print
  inr X Y := (r.s.rel_map d
    (bip.inr : Mor (A.decenter Y) (bip (A.decenter X) (A.decenter Y)))).print

lemma allows_incl {X Y : A.N} (f : Mor X Y) :
    (r.ink d).allows ((incl A).map f) :=
  (r.s.rel_map d f).print


lemma allows_wr {X Y : A.armor.B.N} {f : Mor X Y} (h : (r.ink d).allows f)
    (Z : A.armor.B.N) :
    (r.ink d).allows (f ▷ₐ Z) := by
  let T := A.decenter Z
  let e : AI (r.F.toAF.seq (tRight (r.F T))) ((tRight T).seq r.F.toAF) :=
    ⟨fun X => r.F.mul X T, fun g => r.F.mul_nat_right g T⟩
  change r.s.Print (X := A.decenter X) (Y := A.decenter Y) d ((skin A d).ev.map f) at h
  have w := h.wr (e := e) (r.whisk T)
  change r.s.Print (X := A.decenter X ⊗ₒ T) (Y := A.decenter Y ⊗ₒ T) d
    ((A.R.centerW.eval d).map (f ▷ₐ Z))
  erw [← (A.R.centerAt d).wr_passive f Z]
  exact w

lemma allows_braid (X Y : A.armor.B.N) :
    (r.ink d).allows (tBraid X Y).hom :=
  r.allows_incl d (tBraid (A.decenter X) (A.decenter Y)).hom

lemma allows_wl {X Y : A.armor.B.N} {f : Mor X Y} (h : (r.ink d).allows f)
    (Z : A.armor.B.N) :
    (r.ink d).allows (Z ◁ₐ f) := by
  rw [← Mor.seq_aid (Z ◁ₐ f), ← tSymmetry, ← Mor.seq_assoc, tBraid_nat]
  exact (r.ink d).seq ((r.ink d).seq (r.allows_braid d _ _) (r.allows_wr d h _))
    (r.allows_braid d _ _)

lemma allows_iso {X Y : A.N} (i : IsoA X Y) :
    (r.ink d).allows ((incl A).map i.hom) ∧ (r.ink d).allows ((incl A).map i.inv) :=
  ⟨r.allows_incl d i.hom, r.allows_incl d i.inv⟩


instance : (r.ink d).TensorClosed where
  map := by
    intro _ _ _ _ _ _ h k
    rw [← wl_seq_wr]
    exact (r.ink d).seq (r.allows_wl d k _) (r.allows_wr d h _)
  assoc X Y Z := r.allows_iso d (tAssoc (A.decenter X) (A.decenter Y) (A.decenter Z))
  braid X Y := r.allows_iso d (tBraid (A.decenter X) (A.decenter Y))
  lunit X := r.allows_iso d (tLUnit (A.decenter X))
  runit X := r.allows_iso d (tRUnit (A.decenter X))

def depot (r : Radar A B) (d : SpanW) :
    Depot (base A d).palet where
  toShelf := (skin A d).shelf
  ink := r.ink d
  paid {X Y} g :=
    r.s.Covers (X := A.decenter ((r.ink d).incl X))
      (Y := A.decenter ((r.ink d).incl Y)) d
      ((skin A d).ev.map ((r.ink d).incl.map g))

lemma script : (r.depot d).Script (incl A) where
  arrow a := r.allows_incl d a
  mul _ _ := ⟨(r.ink d).id _, (r.ink d).id _⟩
  unit := ⟨(r.ink d).id _, (r.ink d).id _⟩


variable {r d}

abbrev BroadcastTo (r : Radar A B) (d : SpanW) {I : Type} (U : UFrame I)
    (M : I → Gear) (z : ∀ i, TFun A.N (M i).N) :=
  Broadcast U M z (r.ambient d)

variable {I : Type} {U : UFrame I} {M : I → Gear} {z : ∀ i, TFun A.N (M i).N}

def Receptive (c : r.BroadcastTo d U M z) : Prop :=
  ∀ {X : A.N} (p : Sb (A.W.eval d X)), A.R.SupportsSb ⊥ p →
    ∃ q, r.s.sp p = c.cls (X := X) q

def round {c : r.BroadcastTo d U M z} (h : Receptive c) :
    Round (r.depot d) (incl A) U M z where
  bij := A.armorInner.bij
  script := r.script d
  e := skin A d
  exhibits := id
  T := B.C
  F := _
  p := r.ambient d
  cast := c
  picked := r.pick d
  sal {X} a ha := by
    rw [take]
    exact h _ (free A d (X := X) ha)
  arrow {X Y} f hf := by
    change r.s.Print (X := X) (Y := Y) d ((skin A d).ev.map f) at hf
    obtain ⟨g,hg⟩ := hf
    refine ⟨g, hg, fun hc => ?_⟩
    rw [Mor.push_top, Mor.push_top]
    exact hg.covers_iff_range.mp hc

end Radar
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Air
