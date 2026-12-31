module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture.Moonbeam
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Sight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Boarding

/-!
# Comparing galley ink at full bay to the actual era studio

For any single studio sightline, obtain a *single* enhanced iso
between its corresponding lamp and the aperture light agreeing on
all live ticks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
open LatticeModifications Emission PIT Supply Probe _root_.CategoryTheory

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {T : Theme I}
  {p : Port x T} {m : T.Records} {F : Face} {L : Layout S}
  {σ : Type} [Fintype σ] {s : Lab.Stencil σ F} {d : σ → ℕ} {a : Cup p m F s d}

open DG
set_option backward.isDefEq.lazyProjDelta false

variable [Db.Law]
section
variable [Rollout.Tools] [SealLaw] [PrismLaw] [PricingAPI]
  {z : Bow x} {A : Aperture z F d} {b : Dock z F L}
  {j : Light b.D x.metal d}

private theorem compareJournal (r : b.scene.Ready) (f : x.metal.Good)
    (h : A.Inked b 1) (w : Light.Frame j (A.journal L) b.batch)
    (k : Light.Shines j F.cone A.stencil b.price 1) :
    ∃ i : A.lamp b 1 ≅ j.rep, ∀ (u : z.Cell F L) t e,
      A.ink b 1 u.y u.X t ≫
          atV (atV i.hom (b.batch.obj u)) (corner d t.level) =
        (A.card u t).mark ≫ (w.iso u t e).inv := by
  obtain ⟨p,g,q⟩ := Mirror.fromFrame (R := A.journal L) w
  let o := h.opens
  have v := g.adjust (R' := A.log 1 L) (fun _ _ e => e)
    (fun u t => (A.card u t).mark) (fun u t e => (o.clears u t e).iso) o.map o.stroke
  obtain ⟨i,m⟩ := h.mirror.align v f (Aperture.log_positive h.opens 1)
  obtain ⟨c,t⟩ := Course.exists_runs o.cover
  have n : b.Runs (c.price d f) 1 (DMap.mk (A.lamp b 1)) := by
    rw [Aperture.lamp, DMap.mk_rep]
    exact c.runs f t h.shines
  have n' : b.Runs (c.price d f) 1 (DMap.mk j.rep) := by
    rw [DMap.mk_rep]
    exact c.runs f t k
  obtain ⟨i',e⟩ := Dock.compare r (fun _ => c.complete f b.mode) n n' i
  refine ⟨i',fun u t' g => ?_⟩
  rw [e]
  exact (m u t' g).trans (congrArg (_ ≫ ·) (q u t' g))

end

namespace Cup.Good
variable [RoofLaw]

abbrev Bearing (p : Port x T) (m : T.Records) (F : Face) (L : Layout S) (c : Seal.Mode) :=
  (p.bill m F L).studio.Sightline F.cone c x.mint

variable (g : a.Good L) {c : Seal.Mode} (l : Bearing p m F L c)
local notation "b" => p.dock m F L c
local notation "J" => g.lamp c x.mint

/-- Live-tick iso from the era sightline. -/
abbrev point (u : (p.bow m).Cell F L) (t : Line ℚ d) (e : a.aperture.Sees u.y t) :
    (Light.trace (J) t).obj ((b).cell u.y u.X) ≅ (a.aperture.journal L).obj u t :=
  (g.peg c x.mint t).app _ ≪≫
    l.iso ((p.bow m).name F L u) (g.tick t) ((g.live _ t).mpr e)

/-- See all live ticks via the same enhanced comparison. -/
structure Focus where
  iso : a.aperture.lamp (b) 1 ≅ (J).rep
  observes (u : (p.bow m).Cell F L) (t) (e) :
    a.aperture.ink (b) 1 u.y u.X t ≫
        atV (atV iso.hom ((b).cell u.y u.X)) (corner d t.level) =
      (a.aperture.card u t).mark ≫ (g.point l u t e).inv

variable [BrewLaw] [InkLaw] [U.CI] [Rollout.Tools] [SealLaw] [PrismLaw] [PricingAPI]

theorem focusOfOpens (age : p.Ripe m F L) (o : a.aperture.Opens (b)) :
    Nonempty (g.Focus l) := by
  have y := InkLaw.good x
  let h := o.inked_top y
  let brew := age.brewed c
  let z := brew.steeped g x.mint
  obtain ⟨w,e⟩ := z.frame l
  obtain ⟨i,k⟩ := compareJournal brew.ready x.good h (w.fpre _) (z.shines y)
  refine ⟨⟨i,fun u t live => (k u t live).trans ?_⟩⟩
  exact congrArg (fun iso => _ ≫ Iso.inv iso) (e ((p.bow m).name F L u) t live)

theorem focus (age : p.Ripe m F L) (wash : Wash s) :
    Nonempty (g.Focus l) :=
  g.focusOfOpens l age (g.opens age wash c)

end Cup.Good

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
