module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Pier
public import OAI.NumberTheory.Langlands.Stock.Step.Fleet
public import OAI.NumberTheory.Langlands.Stock.Step.TightStep
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Constructing the pier for paper 5

A single step at the flattened frame (months × angles).
The twice-spooled wires have a mass convergence property; moreover,
they can accommodate arbitrary wire families of constant mass. This
makes the step tight. We prove existence, not fixing a global choice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter WireSys Diagonal Pier
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  (s : Stage σ S) (p : Pontoon K S)
  {M : Type} (A : UFrame M)

theorem mass_extent (X : deck s A) :
    Tendsto (fun a => σ.mass (readFace s A a X)) (extent s A).f
      (𝓝 ((Pier.mass s A).mass X)) := by
  have hm : Tendsto (fun m => (thickness s).mass (look s A m X)) A.f _ :=
    A.tendsto_spoolMass _ X
  apply tendsto_nhds.mpr
  intro t ht hx
  apply A.eventually_bind.mpr
  exact (hm.eventually (ht.mem_nhds hx)).mono fun m h =>
    (s.U.tendsto_spoolMass _ (look s A m X)).eventually (ht.mem_nhds h)

theorem rigging (X : interval s (M := M) → K) (c : ℝ) (h : ∀ a, σ.mass (X a) = c) :
    ∃ Y : deck s A, ∀ a, readFace s A a Y = X a := by
  let y (m : M) : s.D.N := ⟨Ac.piObj (fun i => X ⟨m,i⟩),
    c, .of_forall fun i => (h _).le⟩
  have w (m) : (thickness s).mass (y m) = c := tendsto_nhds_unique
    (s.U.tendsto_spoolMass _ (y m)) (tendsto_const_nhds.congr fun i => (h ⟨m,i⟩).symm)
  exact ⟨⟨Ac.piObj y, c, .of_forall fun m => (w _).le⟩, fun _ => rfl⟩

namespace Shipyard

/-- Collect wires. -/
abbrev component (a) := (readFace s A a).seq p.t
abbrev float := (extent s A).ranked (fun _ => p.N)

variable (fit : ∀ X, len p.N (p.t X) = σ.mass X)

include fit in
theorem component_limit (X : deck s A) :
    Tendsto (fun a => len p.N (component s p A a X)) (extent s A).f
      (𝓝 ((mass s A).mass X)) :=
  (mass_extent s A X).congr fun _ => (fit _).symm

include fit in
theorem ok (X : deck s A) : (float s p A).ok (fun a => component s p A a X) :=
  ((extent s A).ranked_ok _ _).mpr <|
    let ⟨_,h⟩ := exists_gt ((mass s A).mass X)
    ⟨_,(component_limit s p A fit X).eventually (ge_mem_nhds h)⟩

variable [Serre.Available.{0}]

abbrev load := (float s p A).intoT (component s p A) (ok s p A fit)

abbrev assignment :=
  Stock.Step (extent s A) (fun _ => p.w) (fun _ => p.scales)

variable (e : assignment s p A)

@[instance_reducible]
def pontoon : Pontoon (deck s A) (stall s A) where
  N := (float s p A).cat
  w := e.stock
  scales := e.scales
  t := load s p A fit
  tight := by
    let := p.sound
    apply e.tight (fun _ => p.t) (fun _ => p.tight)
    intro Y r hY
    obtain ⟨X,hX⟩ := rigging s A Y r fun a =>
      (fit _).symm.trans ((p.rank_hull _).symm.trans (hY a))
    exact ⟨X,funext fun a => congrArg p.t (hX a)⟩

theorem gauge (X : deck s A) :
    (pontoon s p A fit e).hull.rank X = (mass s A).mass X :=
  (Pontoon.rank_hull _ _).trans (tendsto_nhds_unique
    ((extent s A).ranked_transfers _ (load s p A fit X)) (component_limit s p A fit X))

abbrev cards0 :=
  letI := p.sound
  e.fleet (component s p A) (ok s p A fit)

@[instance_reducible]
def pier : Pier s p A where
  up := pontoon s p A fit e
  cards := {
    toRankUL := (cards0 s p A fit e).toRankUL
    cls_cyl Y X q := by
      refine Eq.trans ?_ ((cards0 s p A fit e).cls_cyl Y q)
      refine congrArg (cards0 s p A fit e).cls (funext fun a => ?_)
      exact (Gauge.good_unpack (roof p.w) (readFace s A a) p.t).emb.app_cyl Y (q a) |>.symm
  }

theorem holds {X} (q : Outlook.card (s := s) (H := p.hull) (A := A) X) (r)
    (h : ∀ a, (shoreline s p.hull A a).Holds r (q a)) :
    (pier s p A fit e).up.raft.Holds ((extent s A).cls fun _ => r)
      ((pier s p A fit e).cards.cls q) :=
  e.holds_sub (load s p A fit X) _ q (.of_forall h)

theorem buffered : (pier s p A fit e).outlook.Buffered := by
  intro X q r hr h
  exact e.resolve_sub (load s p A fit X) _
    (((extent s A).store_bank ..).mpr (.of_forall fun _ => hr)) q h

theorem built : (pier s p A fit e).Built where
  gauge := gauge s p A fit e
  buffered := buffered s p A fit e
  holds := holds s p A fit e
  graphs {X Y} f := ⟨_,e.flotilla _ (ok s p A fit) (yacht s A).toAF X Y f⟩
  passive {X Y} f := by
    refine ⟨(float s p A).map (load s p A fit (yacht s A X))
      (load s p A fit (yacht s A Y)) (fun _ => f), ?_⟩
    change (pier s p A fit e).Listens _
      ((pier s p A fit e).lakeEval.graphSb (X := X) (Y := Y) (e.stock.F.map _))
    erw [e.map]
    exact e.flotilla _ (ok s p A fit) (yacht s A).toAF X Y (fun _ => p.w.F.map f)

end Shipyard

theorem build_pier [Serre.Available.{0}] [Stock.StepLaw]
    (fit : ∀ X, p.hull.rank X = σ.mass X) :
    ∃ v : Pier s p A, v.Built :=
  letI := p.sound
  let e := Stock.step (extent s A) (fun _ => p.w) (fun _ => p.scales)
  ⟨_,Shipyard.built s p A (fun X => (p.rank_hull X).symm.trans (fit X)) e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
