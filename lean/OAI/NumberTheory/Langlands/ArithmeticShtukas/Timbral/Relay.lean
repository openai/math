module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.CrateTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Afloat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Recast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Reproject

/-!
# Recore instantiation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable (t : Timbral m) (v : t.Valid) (s : g.Shop) (x : Host l y)
variable {b : Cabin} (j : b.Reindex x.2)

@[instance_reducible] def passage : Yard.Passage where
  A := m.A
  c := x.2
  c' := (x.swap b).2
  r := j
  src := t.derm x.1.a x.2
  dst := t.derm (x.swap b).1.a (x.swap b).2
  central := inferInstanceAs (t.actor x.1.a x.2).op.Central
  central' := inferInstanceAs (t.actor (x.swap b).1.a (x.swap b).2).op.Central
  passage := (t.recast x j).over
  clear := t.recast_clear v x j
  dye := t.dye v x.1.a x.2
  dye' := t.dye v (x.swap b).1.a (x.swap b).2
  ok _ := t.recore_ok v x.1.a x.2 b j
  pays _ := t.recore_pays v x.1.a x.2 b j

variable (g) in
@[instance_reducible] def station (T : Supply.Tray) : Yard.Station where
  toPassage := t.passage v x j
  K := B.N
  home := m.emb
  ambient := g.costumer.ambient T

lemma passage_carries :
    (t.passage v x j).emb.Carries (t.here x).seed (t.here (x.swap b)).seed :=
  t.recast_seed v x j

variable (a : (t.script x).Record)
variable (d : (t.costume s x).Jacket a a.tray)
variable (d' : (t.costume s (x.swap b)).Jacket (t.recore v x j a) a.tray)
variable [JacketKit] (hc : m.toPodium.Charter s) (hr : a.Sound)

@[instance_reducible] def folio : Folio where
  toStation := t.station g v x j a.tray
  dress := dress d.coat
  dress' := dress d'.coat

open Supply

include hc hr in
lemma relay_correspond (k : PIT.Grade) :
    (t.reframe v x j).map (d.coat.blazon k).proj = (d'.coat.blazon k).proj ∧
    (t.reframe v x j).map (d.coat.signet k).proj = (d'.coat.signet k).proj := by
  by_cases hk : IsDeg a.tray.kit.tokens k
  case neg =>
    have n := JacketKit.cols hr.names (hc.ready.on.mill hr.names).valid
    have z := ((t.costume s (x.swap b)).wire).map_isZero ((Book.grade_spec n).1 k hk)
    exact ⟨(z.eq_from _).trans (z.eq_from _).symm, (z.eq_from _).trans (z.eq_from _).symm⟩
  obtain ⟨A,hA,rfl⟩ := hk
  have f := hr.names.fits hA
  let F := (t.reframe v x j).toAF
  have c := t.reframe_col_proj v x j hc hr f.sub
  have z := t.reframe_signed_proj v x j hc hr f
  have u := d.π_deg hA
  have u' := d'.π_deg hA
  have p := d.σ_deg hA
  have p' := d'.σ_deg hA
  constructor
  · exact (((u.seq p).map F).trans ((ArrowEq.ofEq c).trans (u'.seq p').symm)).eq
  · have b := ((u.seq (d.ρ_deg hA)).seq ((d.i_deg hA).seq p)).map F
    have b' := (u'.seq (d'.ρ_deg hA)).seq ((d'.i_deg hA).seq p')
    exact (b.trans ((ArrowEq.ofEq z).trans b'.symm)).eq

@[instance_reducible] def courier : Courier where
  toFolio := t.folio v s x j a d d'
  pigment_proj k := (t.relay_correspond v s x j a d d' hc hr k).1
  gear_proj k := (t.relay_correspond v s x j a d d' hc hr k).2

omit [Serre.Available] [Brew] [Blend] [GenericKit] [JacketKit] in
private lemma send_pair (q : Passage) {X Y Y' : q.N} (e : Y = Y')
    {f : q.D.B.Arr X Y} {f' : q.D.B.Arr X Y'} (s : ArrowEq f f') :
    ArrowEq (q.send f) (q.send f') := by
  subst Y'
  rw [s.eq]
  exact .rfl

lemma courier_car_twin
    (a₁ : (t.script x).Record)
    (d₁ : (t.costume s x).Jacket a₁ a₁.tray)
    (d₁' : (t.costume s (x.swap b)).Jacket (t.recore v x j a₁) a₁.tray)
    (hr₁ : a₁.Sound) {X Y k}
    {f : (t.courier v s x j a d d' hc hr).C k X Y}
    {f' : (t.courier v s x j a₁ d₁ d₁' hc hr₁).C k X Y}
    (p : d.coat.Same d₁.coat k) (p' : d'.coat.Same d₁'.coat k)
    (w : f.Twin f') :
    ((t.courier v s x j a d d' hc hr).car f).Twin
      ((t.courier v s x j a₁ d₁ d₁' hc hr₁).car f') := by
  let q := t.courier v s x j a d d' hc hr
  let q' := t.courier v s x j a₁ d₁ d₁' hc hr₁
  have e : ArrowEq (q.gear k).hom (q'.gear k).hom :=
    ((p.i.seq p.σ).map q.F.toAF).seq (p'.π.seq p'.ρ)
  have h := send_pair q.toPassage (congrArg (fun X => Y ⊗ₒ X) w.obj) w.arr
  exact ⟨p'.i.src, h.seq ((e.wl rfl).map q.through')⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
