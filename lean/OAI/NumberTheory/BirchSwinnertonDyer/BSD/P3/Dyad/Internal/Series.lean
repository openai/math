module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Proxy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Relative

/-!
# Torsion series on paired lanes

For a family/deviation admitting
* finite supports, and
* clean (acyclic) germ differentials on every test,

the relative germ torsion on sparse tests gives the class of the
real torsion values in the individual rows. In particular, one
can use a single standard test to prove all the structural laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open _root_.CategoryTheory CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

variable {J : Type*}

/-! ## Paired lanes -/

abbrev Lane (P : Probe.{u}) := Idx → Ban ℝ P
abbrev Stage (L : Lane P) (k) := (L (Idx.bar k)).prod (L k)

abbrev Boundary (L : Lane P) := Cell.Diff (Stage L)

def baseD (L : Lane P) : Boundary L := fun _ => Ban.snd _ _ ≫ Ban.inl _ _
def baseH (L : Lane P) : Boundary L := fun _ => Ban.fst _ _ ≫ Ban.inr _ _

abbrev Series (L : J → Lane P) := ∀ j, Boundary (L j)

variable {L : J → Lane P} {d : Series L}

abbrev layer (L : J → Lane P) (k : Idx) : Fam J P := fun j => L j k
abbrev stage (L : J → Lane P) (k : Idx) : Fam J P := fun j => Stage (L j) k

abbrev step (d : Series L) (k) : Ar (stage L k) (stage L k.bar) := fun j => d j k
abbrev anchor (L : J → Lane P) : Series L := fun j => baseD (L j)

abbrev error (d : Series L) (k) : Ar (stage L k) (stage L k.bar) :=
  fun j => d j k - baseD (L j) k

namespace Test

variable (s : Test J)

abbrev lane (L : J → Lane P) (k : Idx) := s.obj (layer L k)
abbrev steps (d : Series L) : RawOdd (Term (s.lane L)) := fun k => s.raw (step d k)
abbrev diff (d : Series L) : Odd (Term (s.lane L)) := fun k => (s.steps d k).germ
abbrev rel (d : Series L) : H s.grid := rT (s.diff d)

theorem anchor_direct (L : J → Lane P) (k) :
    Direct (s.steps (anchor L) k) (refD (s.lane L) k) := by
  have r := Direct.comp (direct_snd (X := s.lane L k.bar) (Y := s.lane L k))
    (direct_inl (Y := s.lane L k.bar))
  exact r

end Test

variable [P.Saturated]

theorem tight_step {k} (p : Tamed (error d k)) : Tight (step d k) := by
  have : Tight (step (anchor L) k) :=
    Tight.comp (Tight.contractive <| fun _ => Ban.ocost_snd)
      (Tight.contractive <| fun _ => Ban.ocost_inl)
  simpa only [step,error,anchor,sub_add_cancel] using p.tight.add this

structure Running (d : Series L) : Prop where
  tamed (k) : Tamed (error d k)
  clean (s : Test J) : Clean (s.diff d)

namespace Running
theorem tight (p : Running d) (k) : Tight (step d k) :=
  tight_step (p.tamed k)
theorem graph (p : Running d) (s : Test J) (k) :
    Graph (s.steps d k) (s.diff d k) := s.graph (p.tight k)
end Running

/-! ## Lane supports -/

omit [P.Saturated] in
theorem Test.thin {Y : Fam J P} (s : Test J) {A : Fence Y} (ha : A.Isometric) (t : ℕ) :
    Thin (s.inc A t) :=
  have h := (s.isometric ha t).strict
  ⟨s.subexp A t,_,h,h.direct⟩

instance : Finite Idx := .of_surjective (fun b : Bool => if b then 1 else 0) (by
  intro k; rcases k.cases with rfl|rfl; exact ⟨false,rfl⟩; exact ⟨true,rfl⟩)

abbrev Plan (L : J → Lane P) := ∀ k, Fence (layer L k)

namespace Plan

abbrev small (A : Plan L) (s : Test J) (t : ℕ) (k) := s.land (A k) t

abbrev map (A : Plan L) (s : Test J) (t : ℕ) :
    Even (Term (small A s t)) (Term (s.lane L)) :=
  termMap (fun k => s.inc (A k) t)

abbrev raw (A : Plan L) (s : Test J) (t : ℕ) :
    RawEven (Term (small A s t)) (Term (s.lane L)) :=
  fun k => (s.peg (A k.bar) t).prod (s.peg (A k) t)

variable {A : Plan L}

section

variable {k : Idx} {X : Fam J P}

structure Catches (A : Plan L) (f : Ar X (stage L k)) : Prop where
  fst : Catch (A k.bar) (fun j => f j ≫ Ban.fst _ _)
  snd : Catch (A k) (fun j => f j ≫ Ban.snd _ _)

theorem range {f : Ar X (stage L k)} (hf : Tight f) (h : Catches A f)
    (s : Test J) (t) (ξ) : s.germ f ξ ∈ Set.range (map A s t k) := by
  have p := h.fst.hits s t ξ
  have q := h.snd.hits s t ξ
  rw [s.comp hf (.contractive fun _ => Ban.ocost_fst)] at p
  rw [s.comp hf (.contractive fun _ => Ban.ocost_snd)] at q
  exact range_prod p q

end

abbrev large (L : J → Lane P) : Filter (Plan L) := Filter.pi (fun _ => Internal.large _)

omit [P.Saturated] in
theorem proj (L : J → Lane P) (k) :
    Tendsto (fun A : Plan L => A k) (large L) (Internal.large _) := tendsto_pi.mp tendsto_id k

theorem catches {k} {X : Fam J P} {f : Ar X (stage L k)} (hf : Tamed f) :
    ∀ᶠ A in large L, Catches A f := by
  have r₁ : Tamed (fun j => f j ≫ Ban.fst _ _) :=
    hf.comp_right (Tight.contractive (fun _ => Ban.ocost_fst))
  have r₂ : Tamed (fun j => f j ≫ Ban.snd _ _) :=
    hf.comp_right (Tight.contractive (fun _ => Ban.ocost_snd))
  filter_upwards [(proj L k.bar).eventually (eventually_catch r₁),
    (proj L k).eventually (eventually_catch r₂)] with A p q using ⟨p,q⟩

structure Valid (A : Plan L) (d : Series L) : Prop where
  iso (k) : (A k).Isometric
  catches (k) : Catches A (error d k)

theorem valid (p : Running d) : ∀ᶠ A in large L, Valid A d := by
  filter_upwards [eventually_all.mpr fun k => (proj L k).eventually (eventually_isometric _),
    eventually_all.mpr fun k => catches (p.tamed k)] with A p q using ⟨p,q⟩

theorem Valid.direct (v : Valid A d) (s : Test J) (t) (k) :
    Direct (raw A s t k) (map A s t k) :=
  (s.isometric (v.iso k.bar) t).strict.direct.prod (s.isometric (v.iso k) t).strict.direct

theorem Valid.window (v : Valid A d) (p : Running d) (s : Test J) (t) :
    Window (s.diff d) (refD (s.lane L)) (refH (s.lane L)) (map A s t) := by
  refine ref_window (fun k => s.thin (v.iso k) t) (fun k ξ => ?_)
  have g : Graph (s.raw (error d k)) (s.diff d k - refD (s.lane L) k) :=
    (p.graph s k).sub_direct (s.anchor_direct L k)
  rw [← sub_app,← g.germ]
  exact range (p.tamed k).tight (v.catches k) s t ξ

/-! ## Cell proxies -/

abbrev cut (A : Plan L) (j : J) (n : ℕ) : Lane P :=
  fun k => (A k).obj j n

abbrev vec (A : Plan L) (j : J) (n : ℕ) :
    Cell.Vec (Stage (cut A j n)) (Stage (L j)) :=
  fun k => Ban.prodMap ((A k.bar).arrow j n) ((A k).arrow j n)

def read (A : Plan L) (d : Series L) (j : J) (n : ℕ) :=
  Cell.read (vec A j n) (d j) (baseD (L j)) (dy n)

end Plan

/-! ## Real torsion -/

abbrev repeatLane (X : Lane P) (_ : Unit) := X

abbrev repeatD {X : Lane P} (d : Boundary X) : Series (repeatLane X) := fun _ => d

abbrev Snap := Grid.standard
abbrev shot : Test Unit := ⟨Snap,fun _ => ()⟩

def torsion {X : Lane P} (d : Boundary X) : ℝ :=
  unstd (shot.rel (repeatD d))

theorem Running.reads (p : Running d) {A : Plan L} (v : Plan.Valid A d) :
    Reads (Plan.read A d) (fun G x => (Test.mk G x).rel d) := by
  intro G x t
  let s : Test J := ⟨G,x⟩
  have h := relative_read (dy_one t)
    (v.direct s t) (p.graph s) (fun k => (s.anchor_direct L k).graph)
    (p.clean s).good (v.window p s t)
  refine h.trans (congrArg rep (funext fun i => ?_))
  rw [← dy_shift]
  rfl

theorem Running.sparse (p : Running d) (s : Test J) [s.grid.Sparse] :
    s.rel d = s.grid.seq fun r => torsion (d (s.row r)) := by
  obtain ⟨_,v⟩ := (Plan.valid p).exists
  exact (p.reads v).sparse s.grid s.row

theorem Running.bounded (p : Running d) : ∃ C, ∀ j, |torsion (d j)| ≤ C := by
  obtain ⟨_,v⟩ := (Plan.valid p).exists
  refine (p.reads v).bounded fun x => ?_
  exact moderate_relative (p.clean _).good (v.window p ⟨_,x⟩ 0)

namespace Snap

abbrev lane (X : Lane P) := shot.lane (repeatLane X)

abbrev gm {X : Lane P} (d : Boundary X) := shot.diff (repeatD d)

theorem rel_eq {X : Lane P} {d : Boundary X} (p : Running (repeatD d)) :
    std (torsion d) = rT (gm d) :=
  (p.sparse shot).symm

end Snap

/-! ## Real log -/

omit [P.Saturated] in
theorem Graph.pairing {X : Obj G P} {p : Raw X X} {f} (h : Graph p f) :
    Graph (Raw.p2.comp (p.comp Raw.i1))
      (snd ≫ f ≫ inl : Elt (X.prod X) ⟶ Elt (X.prod X)) where
  lift ξ := by
    obtain ⟨x,r,t⟩ := h.lift (snd ξ)
    obtain ⟨y,v⟩ := exists_rep (fst ξ)
    have w := v.pair r
    rw [pair_eta] at w
    refine ⟨_,w,?_⟩
    rw [Raw.comp_run,Raw.comp_run,Pre.p2_pair,comp_app,comp_app]
    exact direct_inl t
  rep := by
    intro x ξ r b
    rw [Raw.comp_run,Raw.comp_run] at b
    rw [Raw.comp_run,Raw.comp_run,comp_app,comp_app]
    exact direct_inl (h.rep (direct_snd r) ((Raw.strict_i1.bdd_iff _).mp b))

abbrev sameLane (A : Ban ℝ P) : Lane P := fun _ => A

open Classical in
def meter {A : Ban ℝ P} (f : A ⟶ A) : Boundary (sameLane A) :=
  fun k => Ban.snd _ _ ≫ (if k = 0 then 𝟙 A else f) ≫ Ban.inl _ _

def log {A : Ban ℝ P} (f : A ⟶ A) : ℝ := torsion (meter f)

abbrev meters {X : Fam J P} (f : Ar X X) :
    Series (fun j => sameLane (X j)) := fun j => meter (f j)

variable {X : Fam J P} {f : Ar X X}

theorem Test.diff_meters (s : Test J) (hf : Tight f) :
    s.diff (meters f) = tester (s.germ f) := by
  classical
  funext k
  change (s.steps (meters f) k).germ = _
  have p : Graph (s.raw (fun j => if k = 0 then 𝟙 (X j) else f j))
      (pulse (s.germ f) k) := by
    by_cases e : k = 0
    · simp only [pulse,_root_.ite_eq_left e]
      exact (Direct.id _).graph
    · simpa only [pulse,_root_.ite_eq_right e] using s.graph hf
  have w := p.pairing.germ
  exact w

theorem tight_of_tamed (hf : Tamed (fun j => f j - 𝟙 _)) : Tight f := by
  simpa using hf.tight.add (Tight.id X)

theorem running_meters [∀ j, IsIso (f j)] (hf : Tamed (fun j => f j - 𝟙 _))
    (hg : Tight (fun j => inv (f j))) : Running (meters f) where
  tamed k := by
    classical
    have r : Tamed (fun j => (if k = 0 then 𝟙 (X j) else f j) - 𝟙 _) := by
      by_cases e : k = 0
      · simpa [e] using hf.comp_right (Tight.zero (Y := X))
      · simpa only [_root_.ite_eq_right e] using hf
    have := (r.comp_right (Tight.contractive (fun j => Ban.ocost_inl (Y := X j)))).comp_left
      (Tight.contractive (fun j => Ban.ocost_snd (X := X j)))
    unfold error meters baseD meter
    simpa using this
  clean s := by
    rw [s.diff_meters (tight_of_tamed hf)]
    have := s.germ_iso (tight_of_tamed hf) hg
    exact tester_clean _

theorem Test.log_sparse (s : Test J) [s.grid.Sparse] [∀ j, IsIso (f j)]
    (hf : Tamed (fun j => f j - 𝟙 _)) (hg : Tight (fun j => inv (f j))) :
    s.grid.seq (fun r => log (f (s.row r))) = rlog (s.germ f) := by
  have w := (running_meters hf hg).sparse s
  rw [Test.rel,s.diff_meters (tight_of_tamed hf)] at w
  exact w.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
