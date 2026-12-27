module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Harvest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Spice

/-!
# Instantiating the parallel estimate

The bin recipes succeed for each layer, except at
the endpoint where we also use a direct layer. Hence we get
the wash estimate and the analogous estimate at an endpoint.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open CategoryTheory P3.Stars P4

open Rack Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Recipe

variable {I : Type}
  {C : Type*} [Category* C] [Preadditive C]
  (s : Scene)

namespace Canopy
variable {s} (a : s.Canopy)

lemma y_ne (j) : s.aux j ≠ a.rack.center :=
  (Test.leaf_iff.mp (a.leaf (fun _ => a.full) j)).2

lemma y (j) : a.wide.wind (s.aux j) = a.knot.w :=
  a.sprig_new ..

lemma y_time {x} (hx : x ∈ a.wide.times) (j) :
    0 < a.knot.w (Rack.time a.rack (s.aux j) x) := by
  rw [← a.y j]
  exact hx _ (a.leaf ..)
end Canopy

/-! ### Probe -/

section

lemma ordinary (j) : s.roof.wide.wind (s.axis j) = s.g.shape.V :=
  s.roof.wide_broad.wind (s.g.market_leaf j.property)

lemma proper_hinge (r j) : probeHead.Proper s ((s.task r).top j) s.roof.wide where
  ne := s.g.ordinary_probe r
  old := subset_rfl
  field _ h := h
  cook u a b := by
    refine FineGuard.relax (s.roof.y j).ge ?_
    erw [s.ordinary r]
    exact s.g.shape.probe_head (le_trans (by dsimp [Recipe.field,range]; linarith) a)
      u.le (b.trans (by dsimp [Recipe.field,range]; linarith))

lemma proper_wing (j) : probeTail.Proper s (s.wing j) s.roof.wide where
  ne := s.roof.y_ne j
  old := Set.subset_univ _
  field h _ := s.g.shape.Y_spec (s.roof.y_time h j)
  cook u a b := by
    refine FineGuard.relax (s.ordinary j).ge ?_
    erw [s.roof.y j]
    exact s.g.shape.probe_tail a u.le b

end

section
variable {s : I → Scene}

def ready (m : Modest s) (r : ∀ i, (s i).Node) :
    Ready (fun i => (s i).task (r i)) :=
  ⟨m,wet_ctl s,probeHead,probeTail,
    fun _ _ _ => proper_hinge ..,fun _ _ _ => proper_wing ..⟩

variable [RankCat C] [Price C] [RankAdd C]

lemma Studio.wash (g : Studio I C) (r : ∀ i, (g.s i).Node) :
    g.Top (fun i => (g.b i).wash (r i)) :=
  harvest g.m ((ready g.m r).rain g.q (fun _ => Finset.univ)) (fun i => (g.b i).lift_rinse ..)

lemma Studio.resets (g : Studio I C) (r : ∀ i, (g.s i).Node)
    (L : ∀ i, Finset (g.s i).Node) :
    g.Top (fun i => nprod (L i) ((g.b i).reset (r i))) :=
  harvest g.m ((ready g.m r).move_all g.q L)
    fun i => Links.nprod (fun _ _ => (g.b i).lift_reset ..)

end

/-! ### Endpoint preparation -/

open Setting

section
variable (r : s.Node)

/-- Enlarge endpoint by a copy of the head window at each y-leaf. -/
@[instance_reducible]
def porch : s.Canopy where
  c := s.axis r
  bare := s.g.pinned _ r
  knot := s.g.head
  gate := .all
  fresh _ := s.g.lift_aux (a := s.g.P.cell 0 s.n r) rfl _
  broad := (s.g.W_gap .head).le
  style := .job .head
  stock := s.g.pinned_stock _ _

lemma leaf_iff (j : s.Node) : s.g.bud r j ↔ j ≠ r :=
  ⟨fun h => mt (congrArg Subtype.val) h.2,
    fun ne => ⟨j.property,Subtype.coe_injective.ne ne⟩⟩

def chore : (s.porch r).Work where
  r _ := r
  pool := Finset.univ.erase r
  ne m _ := (Finset.mem_erase.mp m).1.symm
  job m := s.g.head_ok rfl ((s.leaf_iff r _).mpr (Finset.mem_erase.mp m).1)
    (s.g.P.F_window _)

lemma chore_mem (j) : j ∈ (s.chore r).pool ↔ s.g.bud r j := by
  simp [chore,s.leaf_iff]

lemma porch_window {j : s.Node} (m : j ∈ (s.chore r).pool) :
    (s.porch r).wide.wind (s.axis j) = s.g.P.window 0 :=
  ((s.porch r).wide_broad.wind
    ((s.g.lift_leaf rfl _).mpr ((s.chore_mem r j).mp m))).trans
    (s.g.lift_wind (a := s.g.P.cell 0 s.n r) rfl _)

lemma proper_porch_hinge (j) :
    Straight s ((s.chore r).top j) (s.porch r).wide :=
  ⟨rfl,rfl,((s.porch r).y j).symm,bubbles s (s.g.shape.W_mass .head).ge⟩

lemma proper_porch_wing (j) (m : j ∈ (s.chore r).pool) :
    endTail.Proper s (s.wing j) (s.porch r).wide where
  ne := (s.porch r).y_ne j
  old := Set.subset_univ _
  field h _ := s.g.shape.head_spec ((s.porch r).y_time h j)
  cook u a b := by
    refine FineGuard.relax
      ((s.g.P.F_window _).trans (s.porch_window r m).ge) ?_
    erw [(s.porch r).y j]
    exact s.g.shape.end_tail a u.le b

variable {X : (s.porch r).fixed C}
  (l : X.Laws)

include l

lemma via_foil (j) :
    Links ((s.porch r).grow X) (see X (s.g.foil r j.val)) ((s.chore r).pass X j) := by
  by_cases h : s.g.bud r j
  · erw [see_foil r l h]
    exact Links.one.sub ((s.chore r).via l ((s.chore_mem r j).mpr h) _)
  · erw [see_foil_no r h, (s.chore r).pass_off X (mt (s.chore_mem r j).mp h)]
    exact .one

def shift (k : ℕ) := Finset.univ.filter (fun j : s.Node => j.val < k)

lemma via_foils (k : ℕ) (le : k ≤ s.n.toNat) :
    Links ((s.porch r).grow X) (see X (s.g.foils r k)) ((s.chore r).rain X (s.shift k)) := by
  induction k with
  | zero =>
      erw [foils,see_stay, show s.shift 0 = ∅ by simp [shift],
        Canopy.Work.rain,nprod_empty]
      exact .one
  | succ k ih =>
      let j : s.Node := ⟨k, by simpa [floor,Relay.initial] using le⟩
      have n : j ∉ s.shift k := by simp [shift,j]
      have eq : s.shift (k+1) = insert j (s.shift k) := by
        ext i
        simp [shift,le_iff_eq_or_lt,Subtype.ext_iff,j]
      erw [foils,see_comp,eq,(s.chore r).rain_insert l n]
      exact (s.via_foil r l j).mul (ih (by omega))

end

section

variable {s : I → Scene}

def readyPorch (m : Modest s) (r : ∀ i, (s i).Node) :
    Ready (fun i => (s i).chore (r i)) :=
  ⟨m,Gate.Control.all,none,endTail,
    fun _ _ _ => proper_porch_hinge ..,fun _ _ => proper_porch_wing _ _ _⟩

variable [RankCat C] [Price C] [RankAdd C]

lemma classy_foils (m : Modest s) (r : ∀ i, (s i).Node)
    {X : ∀ i, (s i).g.fixed ((s i).g.ordinary (r i)) C}
    (q : Rapid (timebase s) b₀ X) :
    Classy q (Base (a:=fun i => (s i).porch (r i)) X)
      (fun i => see (X i) ((s i).g.foils (r i) (s i).n.toNat)) :=
  harvest m ((readyPorch m r).rain q _) (fun i => (s i).via_foils _ (q.here.laws i) _ le_rfl)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
