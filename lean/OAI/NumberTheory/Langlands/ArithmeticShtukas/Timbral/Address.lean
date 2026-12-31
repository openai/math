module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Imprint

/-!
# Addresses at a posting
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
open Showroom
variable (v : t.Valid) (a : Band (chart p)) (c : Cabin) (z : a.Ends c.J)

open scoped WindowOp
open Low
variable {w : ℝ}

abbrev lap := (t.scene a c).ep ((v.valid a).holds c.V) z

/-- Exact reading of a positive cut at the endpoint. -/
structure Address (hw : 0 < w) {X : (t.actor a c).N}
    (u : (t.scene a c).act.Cut w X) (us : Raw m.R (passT m.A c.V) w X) : Prop where
  on : (t.scene a c).act.door.On hw u
  eq : (t.lap v a c z).wash hw u = (t.scene a c).single.stitch us

namespace Address
variable {t v a c z}
variable {hw : 0 < w} {X Y : (t.actor a c).N} {u : (t.scene a c).act.Cut w X}
    {us : Raw m.R (passT m.A c.V) w X}

lemma transport (h : t.Address v a c z hw u us) {vs} (e : vs = us) :
    t.Address v a c z hw u vs :=
  e.symm ▸ h

lemma matches_op (h : t.Address v a c z hw u us) :
    (t.post v a c z).Matches hw (X := X.op) u.op (fun j => (us j).op) := by
  rw [post, Theater.Back.sight_id]
  exact ⟨((t.rootBack a c).on _ _).mpr h.on,
    (((t.back a).scene c.V).ep_op _ z h.on).trans ((congrArg Sb.op h.eq).trans
    (((t.back a).scene c.V).single.stitch us).symm)⟩


lemma push_iso (h : t.Address v a c z hw u us) (e : IsoA X Y) :
    t.Address v a c z hw (((eval (t.scene a c).act.F w).map e.hom).push u)
      (fun j => ((eval m.R.F w).map ((passT m.A c.V j).map e.hom)).push (us j)) := by
  have p := h.on.push e.hom
  refine ⟨p, ?_⟩
  rw [(t.scene a c).single.push, ← h.eq]
  apply le_antisymm _ ((t.lap v a c z).inc e.hom h.on p le_rfl)
  have i := (t.lap v a c z).inc e.inv p h.on (by
    rw [← Mor.seq_push, ← AF.map_seq, e.hom_inv, AF.map_aid, Mor.aid_push])
  change ((eval (t.scene a c).ends.F w).map e.inv).push _ ≤ _ at i
  have k := ((eval (t.scene a c).ends.F w).map e.hom).push_mono i
  rw [← Mor.seq_push, ← AF.map_seq, e.inv_hom, AF.map_aid, Mor.aid_push] at k
  exact k

lemma cyl (h : t.Address v a c z hw u us) (Y : (t.actor a c).N) :
    t.Address v a c z hw ((port (t.scene a c).act.F hw).cyl Y u)
      (fun j => (port m.R.F hw).cyl (passT m.A c.V j Y) (us j)) := by
  refine ⟨h.on.cyl Y, ?_⟩
  rw [(t.lap v a c z).cyl h.on, h.eq]
  have k := (t.scene a c).single.rectangle (Y := Y) hw us ⊤
  rw [(t.scene a c).single.top] at k
  change ((eval (t.scene a c).ends.F w).map (aid _)).push _ = _
  rw [AF.map_aid, Mor.aid_push]
  refine k.symm.trans (congrArg _ ?_)
  funext j
  change ((eval m.R.F w).map (aid _)).push _ = _
  rw [AF.map_aid, Mor.aid_push]
  rfl

end Address

omit [Serre.Available] [Brew] [Blend] [GenericKit] in
lemma pad_eq (d : Podium B) (hw : 0 < w) {X : B.N} (Y : B.N)
    (p : Sb (win w (d.cast X))) :
    d.pad Y p = ((eval d.R.F w).map (d.emb.mul X Y).hom).push
      ((port d.R.F hw).cyl (d.emb Y) p) := by
  change (((win w).map ((d.R.F.mul _ _).hom ≫ₐ d.R.F.map _)).push _) = _
  rw [AF.map_seq, Mor.seq_push]
  rfl

namespace Address
variable {t v a c z}
variable {hw : 0 < w}

lemma pad {X : B.N} {u us} (h : t.Address v a c z hw (X := t.Demb a c X) u us)
    (Y : B.N) :
    t.Address v a c z hw ((t.root a c).pad Y u) (fun j => m.pad Y (us j)) := by
  rw [pad_eq _ hw]
  refine (h.cyl (t.Demb a c Y)).push_iso ((t.Demb a c).mul X Y) |>.transport ?_
  funext j
  rw [pad_eq _ hw]
  change _ = ((eval m.R.F w).map (aid _ ≫ₐ (m.emb.mul X Y).hom)).push _
  rw [Mor.aid_seq]
  rfl

lemma stamp [QLinear B.N] {g : Foundry B S} (e : (t.root a c).Tuned g) (r : m.Tuned g)
    (x : Sigils) {u us}
    (h : t.Address v a c z hw (X := t.Demb a c (B.wire S x)) u us) :
    (t.post v a c z).Matches hw (X := (t.Demb a c).op (g.lib.v x))
      (((t.root a c).stamp (t.rootBack a c) e hw x).sp u)
      (fun j => (m.stamp (t.back a).raw r hw x).sp (us j)) := by
  simp only [Podium.sp_eq]
  exact (h.pad (g.ribbon.v x).unop).matches_op

end Address
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
