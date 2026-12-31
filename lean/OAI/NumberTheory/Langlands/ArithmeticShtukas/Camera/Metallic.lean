module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Facsimile
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Print
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Still

/-!
# Pay at an edition from metallic paper
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
open LatticeModifications Emission PIT Supply Probe Galley
open Laureate Cuisine Anchor UV UV.Origin
open _root_.CategoryTheory DG _root_.Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store} {I : Type} {U : UFrame I}
    [Serre.Available.{0}] {x : Brine K S U}
    {T : Theme I} {p : Port x T} {m : T.Records} {E F : Face} {L : Layout S}
    {N : Type} [Field N] [NumberField N] {H : FieldSetup N} {ν : Nat.Primes}
    {l : H.Scope ν} {α : H.QuakeShape} {o : Origin l α} {Ω : Plaque H}
    {rx ry : Fleet l U (p.bow m).v.lamp} {t : Recipe U (p.bow m).v.lamp (Plaque H)}
    {lx ly : Qty → Prop}

local notation "b" => (p.dock m F L Seal.Mode.direct)
local notation "z" => (p.bow m)

/-- A drum printed within the label permissions of one face. -/
def Printed (F : Face) (ly : Qty → Prop) {Y} (e : Drum z Y) : Prop :=
  Woven p m F e.width e.a ∧ ly e.width

/-- A fleet issuing right sensors. Tested at the same labels. -/
def Metallic (p : Port x T) (m : T.Records) (F : Face) (L : Layout S)
    (ly : Qty → Prop) (o : Origin l α) (ry : Fleet l U (p.bow m).v.lamp) : Prop :=
  ∀ f, o.Valid f → ∀ v,
    ∃ dst, ∃ right : ((p.dock m F L .direct).gen.obj v ⟶ dst),
      ∀ q : (p.bill m F L).test.Packet,
      let w := v.1.1.width + q.val.tag.width
      ly w → MarkedAt q v (fun _ : Set Unit => right) (fun _ =>
        (cut ry w ((p.bill m F L).plate v q.val).box f).proj)

open Galley.Cup.Good
variable [Db.Law] [RoofLaw]
    {G : Sweep.Grid} {σ : Type} [Fintype σ] {s : Lab.Stencil σ F} {d : σ → ℕ}
    {a : Cup p m F s d} {g : a.Good L} {l' : Bearing p m F L .direct}

section
variable (g)
    (snp : Snapshot G (p.dock m F L .direct) a.aperture)
    (A : Batch (p.bow m).M.N) (short : x.Short ((p.bow m).M.value A))

def leftDrum (w : Qty) : Drum (p.bow m) (reelbox A short) :=
  ⟨w,A,packInk short⟩

def rightDrum (u : Pixel G) (opened : a.aperture.Opens (p.dock m F L .direct))
    (live : a.aperture.Sees snp.y (snp.pixel u)) : Drum (p.bow m) (snp.page u) :=
  ⟨meterWidth g snp u,meterBox snp u,pageInk opened _ _ live⟩

end

set_option backward.isDefEq.lazyProjDelta false
section
variable (mint : x.mint.Good 1) (fc : g.Focus l')
    {snp : Snapshot G (p.dock m F L .direct) a.aperture}
    {A : Batch (p.bow m).M.N} {short : x.Short ((p.bow m).M.value A)}
    {dst : (p.dock m F L .direct).D.Obj}
    {cash : Plaque H → (snp.source (tUnit _ ⊗ₒ reelbox A short) ⟶ dst)}

include mint fc

lemma edition_charges [S.Pulls] [Rollout.Tools] {w} (u : Pixel G)
    (live : a.aperture.Sees snp.y (snp.pixel u))
    (valid : L.Valid) (inked : a.aperture.Inked b 1)
    (roy : Royalty g snp A short cash u t Ω w)
    (mult) :
    (edition snp A short cash).Charges t Ω u
      ((leftDrum A short w).mul (rightDrum g snp u inked.opens live) mult) := by
  obtain ⟨_,j,sq⟩ := roy x.mint mint l'
  intro Z ζ
  let row := collect Ω (t.k (w + meterWidth g snp u) (A.mul (meterBox snp u)))
  refine shot_cash snp fc u live valid inked short mult cash row.β j (fun i => ?_) ζ
  erw [← x.mint.up.map_comp]
  exact sq i

lemma Metallic.silver (h : Metallic p m F L ly o ry)
    (wide : ∀ u, ly (meterWidth g snp u))
    (live : ∀ u : Pixel G, a.aperture.Sees snp.y (snp.pixel u))
    (opened : a.aperture.Opens b) :
    (edition snp A short cash).Silver o ry
      (fun u => rightDrum g snp u opened (live u)) := by
  intro f ok
  obtain ⟨_,right,marked⟩ := h f ok ((z).name F L ⟨snp.y,tUnit _⟩)
  refine ⟨⟨_,right⟩,fun u => ?_⟩
  let k := cut ry (meterWidth g snp u) (meterBox snp u) f
  obtain ⟨_,j,sq⟩ := marked _ (wide u) x.mint mint l'
  have r := fun {Z} => shot_reads snp fc u (live u) opened right k.proj k.proj_epic j
    (sq ∅) (Z := Z)
  erw [Sb.ker_proj k] at r
  exact fun Z => r

end

variable [BrewLaw] [InkLaw] [U.CI] [Rollout.Tools] [SealLaw] [PrismLaw] [PricingAPI]
    [S.Pulls] [x.Ws.Sound] [LengthComplete x.Ws.C]

/-- Raw printing criterion. -/
theorem metallic_press {q : ℕ → Finpartition Ω}
    (collar : Plaid.Collar Ω q)
    (valid : L.Valid) (age : p.Ripe m F L)
    (white : ∀ w, ly w → F.White w)
    (silver : Metallic p m F L ly o ry)
    (ripeX : ∀ {X} {d : Drum z X}, Printed E lx d → d.Ripe o rx)
    (ripeY : ∀ {Y} {e : Drum z Y}, Printed F ly e → e.Ripe o ry)
    (both : ∀ {X Y} {d : Drum z X} {e : Drum z Y},
      Printed E lx d → Printed F ly e →
      ∃ mult : d.Mult e, Promo o rx ry t d.width e.width d.a e.a ∧
        (d.mul e mult).Assessed t Ω) :
    Press p m E F L lx ly t q := by
  constructor
  intro n tend G σ _ s dd a g snp w A short dst cash wash woven hx hy roy
  have opened := g.opens age wash .direct
  have mint := InkLaw.good x
  have inked := opened.inked_top mint
  obtain ⟨l'⟩ := (age.brewed .direct).sightline mint
  obtain ⟨fc⟩ := g.focus l' age wash
  have live (u : Pixel G) : a.aperture.Sees snp.y (snp.pixel u) := by
    have h := white _ (hy u)
    change F.White (snp.y.width + (a.ruler.tag (snp.pixel u)).width) at h
    rw [g.width] at h
    exact h
  have dx : Printed E lx (leftDrum A short w) := ⟨woven,hx⟩
  have dy (u) : Printed F ly (rightDrum g snp u opened (live u)) :=
    ⟨⟨L,(z).name F L ⟨snp.y,tUnit _⟩,g.tick (snp.pixel u),valid,rfl,rfl⟩,hy u⟩
  choose mult promo price using fun u => both dx (dy u)
  exact Receipt.paid _ collar tend (ripeX dx) (fun u => ripeY (dy u)) mult promo price
    (fun u => edition_charges mint fc u (live u) valid inked (roy u) (mult u))
    (silver.silver mint fc hy live opened)
