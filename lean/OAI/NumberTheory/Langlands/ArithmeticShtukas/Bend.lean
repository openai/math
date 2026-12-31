module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Step
public import OAI.NumberTheory.Langlands.Setting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Relay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Paint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cornice
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Belay

/-!
# Bending the D platform

The exact re-core is yearwise via a courier. When charted, this gives
a particular duct; we derive once and for all the pointer to try.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Corral

open LatticeModifications PIT Coat

variable [Wires.ExtensionKit.{0,0}]
variable {I : Type} (q : I → Courier) (H : I → ℝ)

def paper : Paper (src q).R where
  coat i := (q i).left
  ink i := (q i).ink (Cloud.normalize (H i))

def paper' : Paper (dst q).R where
  coat i := (q i).right
  ink i := (q i).ink' (Cloud.normalize (H i))

lemma clear (h : Hedge (src q)) (k : Hedge (dst q))
    (s : h.st = k.st) (r : h.roles = k.roles)
    (c : ∀ i, (q i).emb.Carries (h.region i) (k.region i))
    (g : h.guard = (paper q H).guard) (g' : k.guard = (paper' q H).guard) :
    (duct q).Clear h k where
  station := s
  roles := r
  rank i := (q i).rank_img
  supports i _ _ _ _ := (q i).car_supports (c i)
  accepts i _ _ _ _ := by rw [g,g']; exact (q i).car_legal

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Corral

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open LatticeModifications Place Supply PIT Dust Cart Yard
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t}
variable [JacketKit] [ChartKit] {k : Cabin}

namespace Rise

structure Charted (x : Rise l y I) (s : g.Shop) (r : x.Forms t) : Prop where
  charter : m.toPodium.Charter s
  sound (i) : (r i).Sound

namespace RawD
variable (rd : x.RawD s r)
variable (v : t.Valid) (ρ : k.Reindex x.cabin)
variable (rd' : (x.recore k).RawD s (x.paint v ρ r)) (c : x.Charted s r)
variable (U : UFrame I) (f : Face) (H : I → ℝ)

@[instance_reducible]
def wrangler (i : I) : Courier :=
  t.courier v s (x.host i) ρ (r i) (rd.jD i) (rd'.jD i) c.charter (c.sound i)

@[instance_reducible]
def duct : Duct (x.engine s r) ((x.recore k).engine s (x.paint v ρ r))
    (fun i => (t.reframe v (x.host i) ρ).obj) :=
  Corral.duct (rd.wrangler v ρ rd' c)

omit [VelocityKit] [ChartKit] in
lemma clear : (rd.duct v ρ rd' c).Clear (rd.hedge v U f H) (rd'.hedge v U f H) := by
  exact Corral.clear (rd.wrangler v ρ rd' c) H (rd.hedge v U f H) (rd'.hedge v U f H)
    rfl rfl (fun i => t.passage_carries ..) rfl rfl

@[instance_reducible]
def bendPtr (α : x.Reads) (β : (x.recore k).Reads) :
    Pointer (rd.station v U f H α) (rd'.station v U f H β) where
  cond := x.Charted s r
  seed h := (rd.clear v ρ rd' h U f H).seeds _

abbrev bend (α : x.Reads) (β : (x.recore k).Reads) :=
  (rd.bendPtr v ρ rd' U f H α β).ray

end RawD
namespace RawD

variable (rd : x.RawD s r)
variable (ρ : k.Reindex x.cabin) {r' : (x.recore k).Forms t}
variable (rd' : (x.recore k).RawD s r')
variable (v : t.Valid) (U : UFrame I) (f : Face) (H : I → ℝ)
variable (α : x.Reads) (β : (x.recore k).Reads)

def spread {X : Type*} {P : X → Prop} (β : ∀ i, P i → Type*)
    (βne : ∀ i h, Nonempty (β i h)) {i : X} (b : ∀ h, β i h) (j : X) : ∀ h, β j h := by
  classical
  exact if e : i = j then e ▸ b else fun h => Classical.choice (βne j h)

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit]
  [JacketKit] [ChartKit] in
private lemma spread_diag {X : Type*} {P : X → Prop} (β : ∀ i, P i → Type*)
    (βne : ∀ i h, Nonempty (β i h)) {i : X} (b : ∀ h, β i h) (h) :
    spread β βne b i h = b h := by
  unfold spread
  rw [dite_eq_left rfl]

/-- Total arrow without any compatibility hypothesis on the target record.
On the literal recore, this returns the bend arrow. -/
def swirl : Away (rd.station v U f H α) (rd'.station v U f H β) :=
  spread (P := (x.recore k).RawD s) (i := x.paint v ρ r)
    (fun _ r => Away (rd.station v U f H α) (station r v U f H β))
    (fun _ _ => inferInstance) (fun r => rd.bend v ρ r U f H α β) r' rd'

omit [VelocityKit] [ChartKit] in
lemma swirl_exact (right : (x.recore k).RawD s (x.paint v ρ r)) :
    rd.swirl ρ right v U f H α β = rd.bend v ρ right U f H α β :=
  spread_diag ..

end RawD
end Rise

/-! ## Squares -/

namespace Rise.RawD

variable {v : t.Valid} {ρ : k.Reindex x.cabin}
variable {r₁ : x.Forms t}
variable {rd : x.RawD s r} {rd₁ : x.RawD s r₁}
variable {rd' : (x.recore k).RawD s (x.paint v ρ r)}
variable {rd₁' : (x.recore k).RawD s (x.paint v ρ r₁)}
variable {j : x.Charted s r} {j₁ : x.Charted s r₁}

variable {Flt : Fleet B.rates p} (day : t.DayRights s l y Flt)

include day in
lemma paired {d e : Deck U}
    (h : x.Status t f d r) (h₁ : x.Status t f e r₁)
    (sub : d ⊆ e) (agr : Theme.Agree d r r₁)
    (h' : (x.recore k).Status t f d (x.paint v ρ r))
    (h₁' : (x.recore k).Status t f e (x.paint v ρ r₁))
    (agr' : Theme.Agree d (x.paint v ρ r) (x.paint v ρ r₁)) :
    ∀ᶠ i in U.f, (rd.duct v ρ rd' j).Paired
      (M := x.engine s r) (N := (x.recore k).engine s (x.paint v ρ r))
      (R := (x.engine s r₁).R) (S := ((x.recore k).engine s (x.paint v ρ r₁)).R)
      (rd₁.duct v ρ rd₁' j₁) i (r.tray i).kit.tokens := by
  filter_upwards [rd.kin_deck day rd₁ h h₁ sub agr, rd'.kin_deck day rd₁' h' h₁' sub agr']
    with i p q
  intro g k _ _ _ _ twn
  exact t.courier_car_twin v s (x.host i) ρ (r i) (rd.jD i) (rd'.jD i)
    j.charter (j.sound i) (r₁ i) (rd₁.jD i) (rd₁'.jD i) (j₁.sound i)
    (p.same k) (q.same k) twn

variable {H K : I → ℝ} {u : x.Reads} {w : (x.recore k).Reads}
variable [SealLaw]

include day in
lemma climb_bend {d e : Deck U}
    (h : x.Status t f d r) (h₁ : x.Status t f e r₁)
    (sub : d ⊆ e) (agr : Theme.Agree d r r₁)
    (h' : (x.recore k).Status t f d (x.paint v ρ r))
    (h₁' : (x.recore k).Status t f e (x.paint v ρ r₁))
    (agr' : Theme.Agree d (x.paint v ρ r) (x.paint v ρ r₁))
    (a : (rd.climbPtr rd₁ v U f H u).Ray)
    (b : (rd₁.bendPtr v ρ rd₁' U f H u w).Ray)
    (c : (rd.bendPtr v ρ rd' U f H u w).Ray)
    (g : (rd'.climbPtr rd₁' v U f H w).Ray)
    (src : Trim (rd.station v U f H u))
    (tgt : Trim (rd₁'.station v U f H w))
    (plants : rd₁'.Cactus v U f H w) :
    rd.climb rd₁ v U f H u ≫ rd₁.bend v ρ rd₁' U f H u w =
      rd.bend v ρ rd' U f H u w ≫ rd'.climb rd₁' v U f H w := by
  refine a.square_pre b c g src tgt ?_
  exact ((rd.clear v ρ rd' c.ok U f H).bywater
    (M := x.engine s r) (N := (x.recore k).engine s (x.paint v ρ r))
    (R := (x.engine s r₁).R) (S := ((x.recore k).engine s (x.paint v ρ r₁)).R)
    (rd₁.clear v ρ rd₁' b.ok U f H) a.ok g.ok
    (paired (rd := rd) (rd' := rd') (rd₁ := rd₁) (rd₁' := rd₁')
      (j := c.ok) (j₁ := b.ok) day h h₁ sub agr h' h₁' agr')).box_square plants

omit [VelocityKit] [ChartKit] in
lemma bend_drain
    (a : (rd.bendPtr v ρ rd' U f H u w).Ray)
    (b : (rd'.drainPtr v U f H K w).Ray)
    (c : (rd.drainPtr v U f H K u).Ray)
    (d : (rd.bendPtr v ρ rd' U f K u w).Ray)
    (src : Trim (rd.station v U f H u))
    (tgt : Trim (rd'.station v U f K w)) :
    rd.bend v ρ rd' U f H u w ≫ rd'.drain v U f H K w =
      rd.drain v U f H K u ≫ rd.bend v ρ rd' U f K u w := by
  refine a.square b c d src tgt ?_
  exact Graph.Map.box_strip <|
    (rd.clear v ρ rd' d.ok U f K).widen
      (g := rd.guard v H) (j := rd'.guard v H)
      (rd.clear v ρ rd' a.ok U f H) c.ok b.ok

end Rise.RawD
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
