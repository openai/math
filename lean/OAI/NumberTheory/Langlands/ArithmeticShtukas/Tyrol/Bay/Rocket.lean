module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Balcony
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Bay.Shuttle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Bay.Safe.Winding

/-!
# Staging a second sample

On a steady island, expand the terminal frame along a channel again,
to refine one *reader* slot count coming from a cabin refinement.
-/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps Alps.Rise Teller Wall Lab Venue

variable {M : Model t hp s l y} {T : Rail M f} {n : ℕ}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}

variable {μ : Mist l y t} {z : Island l y} {c : Cabin}
variable {Y : Bay M Q z} {β : Budget Q}

open Wedge Peak
namespace Bay


omit [QLinear B.N] in
lemma port_pre {d : Deck U} {d' : Deck V} {r}
    (k : (steady z c I).Port t f d r) (ρ : V.Reindex U) (sy : d.Sync ρ d') :
    (steady z c J).Port t f d' ((steady z c I).form r ρ) := by
  have s : (steady z c J).Snow f d' :=
    ⟨k.toArea.pre ρ sy.toTune,ρ.tendsto.eventually k.spans⟩
  exact s.port (k.tight.pull ρ sy)


open Travel Travel.Plot

abbrev Under (Y : Bay M Q z) (μ : Mist l y t) (β : Budget Q)
    (c : Cabin) (α α' : (stop z c).Reads) :=
  Y.Below μ β c (baseCamp f) (crown t f z c) α α'

namespace Royal

variable (h : Y.Royal μ T β)
variable [OfficeLaw] [BookLaw] [Price.InitialAPI] [SealLaw]
variable {α α' : (steady z c I).Reads}
variable {i k : (steady z c I).Camp U t}

include h

variable [Theme.GrowLaw]

lemma rides {H K}
    (a : (steady z c I).TallPort μ f {i.card f} i.data H)
    (b : (steady z c I).TallPort μ f {k.card f} k.data K)
    (le : i.tempo ≤ k.tempo) :
    Y.BelowAt β c {k.card f} k.data K α α' → Y.BelowAt β c {i.card f} i.data H α α' := by
  obtain ⟨W,roll⟩ := h.safe.wheel
  obtain ⟨ticket,through⟩ := h.safe.through_ride h.trip roll a b le
  apply Badge.PaysAcross.below (Y := Y.tabAt β c {k.card f} k.data K) _ one_pos
  exact Badge.across (h.capped_at b) ticket.pass
    (fun _ => shows (ticket.passport _)
      (h.trip.rail.bench a.toPort) (h.trip.rail.bench b.toPort) h.good.spot)
    (fun _ => W.collect (h.safe.cert a _) (h.safe.cert b _) (through _) h.good.eligible)

variable [BUP.Law]

lemma launch [V.CI] (mt : mainTempo.Valid) (b : frame.Branch V)
    {a a' : (stop z c).Reads} {q q' : (steady z c (StageIdx J)).Reads}
    (r : Policy.Replay (staged b).reindex a q)
    (r' : Policy.Replay (staged b).reindex a' q')
    (ae : ∀ᶠ j in V.f, Y.Under μ β c (q.pre (strand j)) (q'.pre (strand j))) :
    Y.Under μ β c a a' := by
  let x := steady z c (StageIdx J)
  have tv := tempo_valid mt
  have k := (h.safe.crown_peak mt c).toPort
  let w : x.Camp (stage V) t :=
    ⟨tempo.roll (staged b),0,(stop z c).form (crown t f z c) (staged b).base⟩
  have sy : (baseCamp f).Sync (staged b).base {w.card f} :=
    Deck.sync_singleton ⟨tv.sync_roll (staged b),rfl,rfl⟩
  have u : Dock f w := port_pre k (staged b).reindex sy

  let g : x.Camp (stage V) t := (x.patch t).landing f (finalTempo V) 0
  have v := h.safe.climate c (stage V)
  have e : Dock f g :=
    v.dock ((h.safe.oxygen.fuel v).landing
      (band_steady h.safe.islet c (finalTempo_valid tv)) 0)

  have p : x.Choir t f {g.card f} (fun _ => baseCamp f) g.data :=
    ⟨inferInstance,e,
      .of_forall fun j => (Roof.single f tv 0).sync j,
      .of_forall fun _ => k⟩
  obtain ⟨_,start,lower⟩ :=
    Calm.match_pre h.safe.oxygen h.safe.calm k u
      (show (baseCamp f).Sync (staged b).reindex {w.card f} from sy)
  obtain ⟨_,upper,rows⟩ := Calm.match_sample h.safe.oxygen h.safe.calm p
  exact h.replay (ρ := (staged b).reindex) start lower sy r r'
    (h.rides (i := w) (k := g) (α := q) (α' := q') lower upper (staged_le tv tv)
      (h.scan (α := q) (α' := q') p upper rows ae))


end Royal

section
variable {ι : Type*} {G : Graph} {A : Ac.{0}}
omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
private lemma leap {k} {v : ι → Sight A} {b : ι → Badge G}
    (e : Exhibit k v b) {i l}
    (p : ∃ j, (v i).Weave (v j) ∧ (v j).Thin (fun _ : Unit => v l)) :
    Badge.Below k (b i) (b l) := by
  obtain ⟨j,w,t⟩ := p
  intro a s
  have eq : (b j).value a s = (b l).value a s :=
    e.thin (fun _ : Unit => l) t a s {_} isClosed_singleton (convex_singleton _)
      (fun _ => rfl)
  rw [← eq]
  exact e.weave w a s
end

variable [StripeLaw] [RoofLaw] [MarkerLaw] [OfficeLaw] [BookLaw]
variable [Price.InitialAPI] [SealLaw] [Theme.GrowLaw] [BUP.Law]

lemma Royal.rocket (h : Y.Royal μ T β) (mt : mainTempo.Valid) (c) (d : Ruler) :
    Y.Under μ β c (d.full (stop z c)) (d.thick (stop z c)) := by
  obtain ⟨_,_,ang,ex⟩ := h.shown (h.safe.crown_peak mt c).toPort
  let b : frame.Branch (Splice.outer c frame) :=
    (UFrame.Branch.left frame (fun _ => c.V)).trans (.left _ (fun _ => UFrame.omega))
  let x := stop z c
  let q := (d.full x).pre (Splice.proj c frame)
  let q' := Splice.native c (chart p) d.e (fun _ : Splice.Z c Index => d.span z) (fun w => w.1.2)
  have r : Policy.Replay (staged b).reindex (d.thick x) q' :=
    Splice.replay c frame (chart p) d.e (a := fun _ => d.span z)
  refine h.launch mt b (q := q) (.pre _) r (.of_forall fun j => ?_)
  exact leap ex (ang.weave d j.2)

end Bay
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
