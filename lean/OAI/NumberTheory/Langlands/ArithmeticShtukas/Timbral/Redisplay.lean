module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Recast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel
import OAI.NumberTheory.Langlands.RawPP.Hom.HomFinset

/-!
# Rehousing prints

Synchronous positive and signed in-window kernel equations along literal recore.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)

open Supply

variable (h : t.Valid) (x : Host l y) {b : Cabin} (j : b.Reindex x.2)

theorem sound_recore {r : (t.script x).Record} (hr : r.Sound) :
    (t.recore h x j r).Sound :=
  ⟨hr.names, t.repost_on h x j hr.on_tray⟩

variable (g : Foundry B S) (r : (t.script x).Record)

lemma rehouse_raw (A : Badges) :
    (t.rehouse h x j).op (g.raw _ r A) = g.raw _ (t.recore h x j r) A :=
  (t.rehouse h x j).op.app_cyl ..

private lemma rehouse_nulls {ι : Type} [Fintype ι] (H) (A : ι → Badges) :
    (t.rehouse h x j).op (g.nulls _ r H A) = g.nulls _ (t.recore h x j r) H A := by
  unfold Foundry.nulls
  simp only [(t.rehouse h x j).op.app_finset_inf, (t.rehouse h x j).op.app_pre,
    (t.rehouse h x j).op.app_cyl, rehouse_raw]

lemma rehouse_ink (c : Dust.Cell Badge) :
    (t.rehouse h x j).op (g.ink _ r c) = g.ink _ (t.recore h x j r) c := by
  unfold Foundry.ink
  erw [(t.rehouse h x j).op.app_pre]
  exact congrArg
    ((t.sys (x.swap b)).op.pre ((g.mill r.tray).cell c).d)
    (rehouse_nulls ..)

variable [QLinear B.N] (v : Place.Size)

private abbrev posted {X : B.N.op} (p : (t.sys x).op.pred X) :=
  (t.here x).widen v (((t.issuer x).tailor.special v).sp p)

private lemma rehouse_posted {X : B.N.op} (p : (t.sys x).op.pred X) :
    (t.recast x j).sub (posted t x v p) = posted t (x.swap b) v ((t.rehouse h x j).op p) := by
  unfold posted
  let q : (t.sys x).pred X.unop := p
  erw [(t.issuer x).widen_special v q,
    (t.issuer (x.swap b)).widen_special v (t.rehouse h x j q)]
  exact ((t.recut x j).op_sub_op _).trans (congrArg Sb.op (t.rehouse_issue h x j v.property q))

variable {g r} {s : g.Shop}
variable (hc : m.toPodium.Charter s) (hr : r.Sound)
include hc hr

theorem rehouse_note {A : Badges} (ha : A ⊆ r.tray.badges) :
    (t.recast x j).sub ((t.issuer x).note s r A v) =
      (t.issuer (x.swap b)).note s (t.recore h x j r) A v := by
  rw [(t.issuer x).note_coin (t.charter _ hc) hr ha v.property,
    (t.issuer (x.swap b)).note_coin (t.charter _ hc) (t.sound_recore h x j hr) ha v.property]
  exact t.rehouse_coin h x j v.property g _ (r.plan _)

omit hc hr in
abbrev blip (v : Size) (s : g.Shop) (r : (t.script x).Record) (c : Dust.Cell Badge) :=
  (((t.here x).listen v).map (((t.costume s x).chart r).cob c)).ker

private theorem blip_eq {c} (ha : Dust.Cell.Fits c r.tray.badges) :
    t.blip x v s r c = posted t x v (g.ink _ r c) :=
  ((t.here x).widen_ker v _).symm.trans
    (congrArg _ (((t.charter x hc).key (t.issuer x)).mark v r c hr ha))

theorem rehouse_blip {c : Dust.Cell Badge} (ha : c.Fits r.tray.badges) :
    (t.recast x j).sub (t.blip x v s r c) = t.blip (x.swap b) v s (t.recore h x j r) c := by
  erw [blip_eq t x v hc hr ha,
    blip_eq t _ v hc (t.sound_recore h x j hr) ha, rehouse_posted t h x j v,
    rehouse_ink]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
