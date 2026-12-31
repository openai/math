module
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Backstage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Law.Prism

/-!
# Echo-and-scan for EP bursts
-/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false


namespace Alps.Rise

section
omit [Serre.Available] [Brew] [Blend] [QLinear B.N]
lemma Backstage.pre {x : Rise l y I} {e : Bool} {d : Deck U} {d' : Deck V} {u}
    (h : x.Backstage m f e d u) (r : V.Reindex U) (ag : Deck.Sync r d d') :
    (x.pre r).Backstage m f e d' (fun j => u (r j)) where
  toArea := h.toArea.pre r ag.toTune
  spans := r.tendsto.eventually h.spans
  tight := h.tight.pull r ag

end

open Lab Venue Tyrol

variable (x : Rise l y (Σ _ : I, J))

def foyerBranch (U : UFrame I) (V : UFrame J) :
    (x.burst (U.bindConst V)).Branch (U.bindConst (x.cabin.burst V)) where
  base := x.foyer U V
  over w := ⟨pure ⟨w.1.1,⟨w.1.2,w.2⟩⟩⟩
  back _ := rfl
  eventually_iff := .rfl

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
lemma foyer_bij (U : UFrame I) (V : UFrame J) : Function.Bijective (x.foyer U V) :=
  (show ((Σ _ : I, x.cabin.Rows J) ≃ x.Rows) from
    ⟨_,fun w => ⟨w.1.1,⟨w.1.2,w.2⟩⟩,fun _ => rfl,fun _ => rfl⟩).bijective

abbrev libretto (u : x.Disk m) (i : I) : (x.row i).Disk m :=
  fun j => u ⟨i,j⟩

abbrev gallery (hp : m.Polished) (s : g.Shop) (V : UFrame J)
    (f : Face) (u : x.Disk m) :=
  fun i => (x.row i).booth hp s V f (x.libretto u i)

abbrev rowEcho (hp : m.Polished) (s : g.Shop) (V : UFrame J)
    (f : Face) (u : x.Disk m) :=
  fun i => (x.row i).echo hp s V f (x.libretto u i)

abbrev mixEcho (hp : m.Polished) (s : g.Shop) (U : UFrame I) (V : UFrame J)
    (f : Face) (u : x.Disk m) :=
  mixMap U (x.gallery hp s V f u) (x.ushers hp s V f (x.leafPage u))
    (x.rowEcho hp s V f u)

abbrev diskScan (hp : m.Polished) (s : g.Shop) (U : UFrame I) (V : UFrame J)
    (f : Face) (u : x.Disk m) :
    (x.booth hp s (U.bindConst V) f u).C ⟶ (mix U (x.gallery hp s V f u)).C :=
  (depot B).scan (W := U) (Z := fun _ => V) (x.years hp s) (.id _) f u

variable {x} {d : Deck (U.bindConst V)} {di : I → Deck V} {e : Bool} {u : x.Disk m}


lemma diskChoir (ox : Oxygen t hp s l y f) (ci : U.CI)
    (h : x.Backstage m f e d u)
    (a : ∀ᶠ i in U.f, (x.row i).Backstage m f e (di i) (x.libretto u i)) :
    (x.years hp s).Choir (W := U) (Z := fun _ => V) (.id _) (x.buttons hp s)
      (fun _ => S.clock.totalDim) f u :=
  ⟨ci,Function.bijective_id,(h.age ox).grown,a.mono fun _ r => (r.age ox).grown⟩

lemma foyerChoir (ox : Oxygen t hp s l y f) (ci : U.CI)
    (h : x.Backstage m f e d u)
    (a : ∀ᶠ i in U.f, (x.row i).Backstage m f e (di i) (x.libretto u i)) :
    ((x.years hp s).pull (x.cabin.fstBurst (U.bindConst V))).Choir (x.foyer U V)
      ((x.buttons hp s).pull _) (fun _ => S.clock.totalDim) f (x.leafPage u) :=
  ⟨ci,x.foyer_bij U V,(h.echoed.age ox).grown,a.mono fun _ r => (r.echoed.age ox).grown⟩


section
omit [Wires.ExtensionKit] [Brew] [Blend] [GenericKit] [VelocityKit]

lemma foyer_factor [Price.InitialAPI] [BookLaw]
    {A : Ac.{0}} [Tensor A] {D : Depot A}
    (x : Rise l y (Σ _ : I, J))
    {R : Theme (Σ _ : I, J)} {z : Years A R} {p : z.Buttons} {s : ℕ → ℕ} {m : R.Records}
    (l : D.Law) :
    let θ := x.cabin.fstBurst (U.bindConst V)
    let φ := x.foyer U V
    let ρ := θ.comp φ
    z.Choir (W := U) (Z := fun _ => V) (.id _) p s f m →
    (z.pull θ).Choir φ (p.pull θ) s f (m.pull θ) →
    (z.pull ρ).Grown (U.bindConst (x.cabin.burst V)) (p.pull ρ) s f (m.pull ρ) →
    D.echo z θ f m ≫ D.scan (z.pull θ) φ f (m.pull θ) =
      D.scan (W := U) (Z := fun _ => V) z (.id _) f m ≫
        (D.crowd (W := U) (Z := fun _ => V) z (.id _) f m).bup.send
          (D.crowd (z.pull θ) φ f (m.pull θ)).bup id
          (fun i => D.echo (z.pull (rowIn J i)) (x.cabin.fstBurst V) f (m.pull (rowIn J i))) := by
  intro θ φ ρ b c g
  have e := l.echo_scan_factor (θ := θ) (φ := φ) b.full c g
  have e' := l.scanRules.spread (r := .id U) (f := fun _ => x.cabin.fstBurst V) b
    ⟨b.ci,Function.bijective_id,g,c.rows⟩
  exact e.trans e'.symm

end

lemma echo_burstScan [Price.InitialAPI] [BookLaw] [BareLaw]
    (ox : Oxygen t hp s l y f) (ci : U.CI)
    (h : x.Backstage m f e d u)
    (a : ∀ᶠ i in U.f, (x.row i).Backstage m f e (di i) (x.libretto u i)) :
    x.echo hp s (U.bindConst V) f u ≫ x.burstScan hp s U V f (x.leafPage u) =
      x.diskScan hp s U V f u ≫ x.mixEcho hp s U V f u := by

  have b := diskChoir ox ci h a
  have c := foyerChoir ox ci h a

  let φ := x.foyer U V
  have ag : Deck.Sync φ _ _ :=
    h.echoed.valid.sync_play (x.foyerBranch U V).playback
  have g := ((h.echoed.pre φ ag).age ox).grown
  have law : (depot B).Law := bareLaw ..
  exact foyer_factor x law b c g

end Alps.Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas

