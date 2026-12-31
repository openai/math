module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Flight.Dropped
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Fly
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Pack

/-!
# No pitch with launch permission
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open CategoryTheory UpperHalfPlane Filter Topology
open ArithmeticGeometry.Langlands.Slot LatticeModifications Replay Sweep Detect

variable {G W : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {C H : Bool → RatSlot}
  {p : License} {t : Climate G W} {l : G → ℝ}

variable [IsTopologicalGroup G] {P : Pitch p t l}
open Orbit


/-! ## Two-sweep program and last edge -/

section
lemma Regular.runs {R : Route} {i : ℕ} {E : Edge R.G (R.X (i+1)) (R.X i) i} {c δ}
    (h : Regular ⟨R.port _,R.carry _⟩ ⟨R.port _,R.carry _⟩ E c δ) :
    Runs R i E c δ :=
  ⟨h.exactS,h.exactL,h.glove,h.seed,h.carry,h.cost⟩

namespace Flight

variable (F : Flight P)

def slot : ℕ → RatSlot
  | 0 => P.C (F.side 0)
  | n+1 => P.H (F.side (n+1))

def fee : (n : ℕ) → Fare (F.slot n)
  | 0 => Fare.finish _
  | n+1 => P.fee _ (n+1)

def path : Route where
  G := P.B
  X := F.slot
  port i := (F.fee i).port
  carry i := (F.fee i).carry
  Addr := Office G
  live i g := g.val ∈ F.R i
  base := F.base
  base_low := by rcases F.floor with h|h <;> linarith
  base_high := by rcases F.floor with h|h <;> linarith

def fees (m : ℕ) : (n : ℕ) → Office G → (F.slot n).Act → ℝ
  | 0 => (F.y m).read (F.side 0)
  | n+1 => (F.y m).stage (F.side (n+1))

def series : Show F.path where
  n m := (F.y m).n
  φ m := (F.y m).φ
  read := F.fees

lemma signals : Signals F.series where
  tends := F.tends
  low m := (F.phase m).1
  high m := (F.phase m).2
  charge := by
    rintro m (_|i)
    · exact (F.y m).charge _
    · exact (F.y m).stage_charge _
  unit := by
    rintro m (_|i)
    · exact (F.y m).cap _
    · exact (F.y m).bound _
  start := by
    intro k Q ε hp
    filter_upwards [F.start ε hp] with m hm
    obtain ⟨V,h,mass,g⟩ := hm
    exact ⟨(1 : Office G),V,F.one _,h,mass.1,mass.2,g⟩

lemma program : Program F.series P.cost where
  large := P.large
  law := by
    rintro (_|i) _
    · exact P.lensLast _
    · exact P.lens _
  run := by
    rintro (_|i) h hi δ hp
    · omega
    obtain ⟨E,_,T,r,d,_⟩ := F.place (F.step (i+1)) hi Nat.zero_lt_one hp
    exact ⟨E, Regular.runs r, d.mono (fun m h => ⟨T _,h⟩)⟩
  prep := by
    intro i k hi hk δ hp
    have : 0 < i ∧ i < dawn F.path.G := by unfold dawn turn at *; omega
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨E,a,T,r,d,_,b,q⟩ := F.place (F.step (i+1)) this.2 hk hp
      exact ⟨a, E.S,
        ⟨r.exactS,r.glove,b.glove,b.cost,b.source,b.charge,Eventually.of_forall q⟩,
        d.mono (fun m h => ⟨T _,h⟩)⟩

lemma release_last
    {S : (P.H (F.side 1)).Act ⥤ (P.H (F.side 0)).Act}
    {T : Tags S} {δ : ℝ} {m : ℕ} (d : F.Drop 0 T δ m) :
    Released F.series 0 (postTags (P.α (F.side 0)) T) δ m := by
  intro V g hg
  obtain ⟨p,h,k,l,b⟩ := d V g hg
  let α := P.α (F.side 0)
  refine ⟨p.map (P.exact _), h, ?_, l, b⟩
  intro j
  exact (α.map_comp _ _).symm.trans (congrArg α.map (k j))

lemma finale : let e := P.last (F.side 0) F.anchor _ F.floor
    Finale F.series e.P e.colors e.cost P.cost := by
  intro e
  have c := P.color (F.side 0) F.anchor _ F.floor
  refine ⟨c.rectangle, c.display, e.pos,
    Eventually.of_forall (fun m => F.vertex m _ F.anchor _ _), fun δ hp => ?_⟩
  obtain ⟨E,_,T,r,d,k,_⟩ := F.place (n := 0) (F.step 0)
    (by unfold dawn; omega) Nat.zero_lt_one hp
  obtain ⟨O,L,h,re,cam⟩ := k F.anchor
  let α := P.α (F.side 0)
  refine ⟨post α E, O, L, fun m => postTags α (T (F.y m).n),
    Regular.runs (r.finish α (P.exact _) (P.gap _)), h,
    d.mono (fun m hm => F.release_last hm), re, ?_⟩
  intro B hb masks hm η heta
  obtain ⟨u,t⟩ := cam B hb masks hm η heta
  exact ⟨u,F.tends.eventually t⟩

end Flight

end

/-! ## No pitch with launch permission -/

section
open MeasureTheory

theorem winter [CompleteSpace W] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    (ob : Obstructs p)
    (L : Extract.Gauge μ l) (o : IsOpen (connectedComponent (1 : G)))
    (P : Pitch p t l) (get : CubesNear P.S P.w₀) : False := by
  obtain ⟨F⟩ := P.fly L o get
  exact ob _ _ _ _ _ _ (P.license ..) F.signals F.program F.finale

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
