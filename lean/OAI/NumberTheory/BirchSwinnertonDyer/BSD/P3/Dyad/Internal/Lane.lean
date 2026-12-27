module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Series
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Family

/-!
# Running series from tamed deviations and tight fillings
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

open Paired Paired.Blocks

abbrev RR (P : Probe.{u}) := ZMod 2 → Ban ℝ P
abbrev Duo (P : Probe.{u}) := Pair (Ban ℝ P) (ZMod 2)

abbrev lan (R : RR P) : Lane P := fun k => R k.i
abbrev bin (R : RR P) (k : Idx) := Ban.bin (R k.j) (R k.i)

def blockD {R : RR P} (x : Blocks R) : Boundary (lan R) :=
  fun k => x.block' k.bar.next rfl k.next (bin R k) (bin R k.bar)

abbrev edge (X : Duo P) := blockD X.blocks

theorem basicD (R : RR P) (k) :
    blockD (basic R) k = baseD (lan R) k := by
  change _ = (bin R k).snd ≫ (bin R k.bar).inl
  dsimp only [blockD,block']
  apply (bin R k).hom_ext' <;> simp

theorem edge_sq (X : Duo P) (k) :
    edge X k ≫ edge X k.bar = 0 := by
  rcases k.cases with rfl|rfl
  · exact differential_sq X 0
  · exact differential_sq X 1

variable {J : Type*} [P.Saturated]

/-- Convenience for both Tamed and cost convergence to zero. -/
structure Ideal (J : Type*) (P : Probe.{u}) [P.Saturated] where
  holds : ∀ {X Y : Fam J P}, Ar X Y → Prop
  add : ∀ {X Y : Fam J P} {f g : Ar X Y}, holds f → holds g → holds (fun j => f j + g j)
  pre : ∀ {X Y Z : Fam J P} {f : Ar X Y} {g : Ar Y Z}, (∀ j, ocost (f j) 0 = 0) → holds g →
    holds (fun j => f j ≫ g j)
  post : ∀ {X Y Z : Fam J P} {f : Ar X Y} {g : Ar Y Z}, holds f → (∀ j, ocost (g j) 0 = 0) →
    holds (fun j => f j ≫ g j)

abbrev tamedIdeal (J : Type*) (P : Probe.{u}) [P.Saturated] : Ideal J P where
  holds := Tamed
  add := Tamed.add
  pre h k := k.comp_left (Tight.contractive h)
  post h k := h.comp_right (Tight.contractive k)

namespace Ideal

variable (i : Ideal J P)
  {R : J → RR P} {x y : ∀ j, Blocks (R j)}

private theorem block (hx : ∀ t r, i.holds (fun j => (x j).get t r))
    {a b c : ZMod 2} (ab : a + 1 = b) (bc : b + 1 = c) :
    i.holds (fun j => (x j).block' ab rfl bc (Ban.bin _ _) (Ban.bin _ _)) := by
  subst c b
  simp only [block'_rfl,Blocks.block,BinSum.mat,BinSum.lift,BinSum.desc]
  exact i.add
    (i.post (i.add (i.pre (fun _ => Ban.ocost_bin_fst) (hx .a _))
      (i.pre (fun _ => Ban.ocost_bin_snd) (hx .p _))) (fun _ => Ban.ocost_bin_inl))
    (i.post (i.add (i.pre (fun _ => Ban.ocost_bin_fst) (hx .b _))
      (i.pre (fun _ => Ban.ocost_bin_snd) (hx .c _))) (fun _ => Ban.ocost_bin_inr))

theorem diff (h : ∀ t r, i.holds (fun j => (x j - y j).get t r)) (k) :
    i.holds (fun j => blockD (x j) k - blockD (y j) k) := by
  have q := i.block h k.bar.next k.next
  simp only [sub_block'] at q
  exact q

end Ideal

omit [P.Saturated] in
theorem Test.fills (s : Test J) {X Y Z : Fam J P} {f : Ar X Y} {g : Ar Y Z}
    (h : ∀ ε > 0, ∃ t, ∀ j, fill (f j) (g j) t ≤ ε) :
    (s.raw f).Fills (s.raw g) := by
  refine Region.tracks_const (fun r => fill (f (s.row r)) (g (s.row r)))
    (fun ε e => (h ε e).imp fun _ p _ => p _) fun i => ?_
  funext t
  change fill _ _ _ = Probe.h (((Y _).ball (Real.exp 0)) ⊓ _) _
  rw [Real.exp_zero]
  rfl

theorem running_of_fills {L : J → Lane P} {d : Series L} (r : ∀ k, Tamed (error d k))
    (z : ∀ j k, d j k ≫ d j k.bar = 0)
    (h : ∀ k, ∀ ε > 0, ∃ t, ∀ j, fill (d j k) (d j k.bar) t ≤ ε) :
    Running d where
  tamed := r
  clean s := by
    have g k : Graph (s.steps d k) (s.diff d k) := s.graph (tight_step (r k))
    have f k : (s.steps d k).Fills (s.steps d k.bar) := s.fills (h k)
    have m k : (s.steps d k).comp (s.steps d k.bar) = 0 := Raw.ext fun _ => z _ _
    intro k
    exact ⟨(g k).comp_zero (g _) (m k),fun _ _ b e =>
      (f k).lift (f _) (m _) (g k) (g _) e b⟩

abbrev stream (X : J → Duo P) : Series (fun j => lan (X j).R) := fun j => edge (X j)

theorem running {X : J → Duo P} (r : TamedPair X) (f : TightFill X) : Running (stream X) := by
  refine running_of_fills (fun k => ?_) (fun j => edge_sq (X j)) (fun k => ?_)
  · unfold error
    simp only [← basicD]
    exact (tamedIdeal J P).diff r k
  · rcases k.cases with rfl|rfl
    · exact f 0
    · exact f 1

theorem running_one {X : Duo P} (r : TrimPair X) (f : Acyclic X) :
    Running (repeatD (edge X)) :=
  running r.tamedPair f.tightFill

/-! ## Real determinant and torsion, totalized -/

open Classical in
def tors (X : Duo P) : ℝ :=
  if TrimPair X ∧ Acyclic X then torsion (edge X) else 0

open Classical in
def det {A : Ban ℝ P} (f : A ⟶ A) : ℝ :=
  if Trim (f - 𝟙 A) ∧ IsIso f then log f else 0

variable {X : J → Duo P}

abbrev plan (A : Net X) : Plan (fun j => lan (X j).R) :=
  fun k => A k.i

private theorem block_catch {A : J → ZMod 2 → Ban ℝ P} {z : ∀ j, Blocks (A j)}
    {K : ∀ k, Fence (fun j => A j k)}
    (h : ∀ (t : Tag) i, Catch (K (t.dst i)) (fun j => (z j).get t i))
    {a b c : ZMod 2} (ab : a + 1 = b) (bc : b + 1 = c) :
    Catch (K b) (fun j => ((z j).block' ab rfl bc (Ban.bin _ _) (Ban.bin _ _)) ≫ (Ban.bin _ _).fst) ∧
    Catch (K c) (fun j => ((z j).block' ab rfl bc (Ban.bin _ _) (Ban.bin _ _)) ≫ (Ban.bin _ _).snd) := by
  subst c b
  simp [block,BinSum.mat]
  have f : Tight (fun j => (Ban.bin (A j a) (A j (a+1))).fst) :=
    .contractive fun _ => Ban.ocost_bin_fst
  have g : Tight (fun j => (Ban.bin (A j a) (A j (a+1))).snd) :=
    .contractive fun _ => Ban.ocost_bin_snd
  exact ⟨((h .a a).pre f).add ((h .p (a+1)).pre g),
    ((h .b a).pre f).add ((h .c (a+1)).pre g)⟩

theorem valid_plan {A : Net X} (h : Net.Good A) (r : TamedPair X) :
    Plan.Valid (plan A) (stream X) where
  iso k := h.isometric k.i
  catches k := by
    have p := block_catch
      (fun t i => catch_of_holds (r t i).tight (h.isometric _) (h.holds t i))
      k.bar.next k.next
    simp only [sub_block'] at p
    unfold error
    simp only [← basicD]
    exact ⟨p.1,p.2⟩

omit [P.Saturated] in
theorem read_plan (A : Net X) (j n) :
    Plan.read (plan A) (stream X) j n = A.proxy n j := by
  rw [Plan.read,Cell.read]
  rw [← funext (basicD _)]
  rfl

/-! ## Standard test: singleton family

All structural laws need only one test on singleton families.
Here we have an additive functor.
-/

namespace Snap

variable {A B C D : Ban ℝ P}

abbrev family (A : Ban ℝ P) : Fam Unit P := fun _ => A
abbrev ar (f : A ⟶ B) : Ar (family A) (family B) := fun _ => f
abbrev obj (A : Ban ℝ P) : Obj Snap P := shot.obj (family A)
abbrev raw (f : A ⟶ B) : Raw (obj A) (obj B) := shot.raw (ar f)
abbrev germ (f : A ⟶ B) : Elt (obj A) ⟶ Elt (obj B) := shot.germ (ar f)

theorem direct (f : A ⟶ B) : Direct (raw f) (germ f) :=
  shot.direct (Tight.const f)

@[instance_reducible] def read : Ban ℝ P ⥤ Space Snap P where
  obj X := Elt (obj X)
  map := germ
  map_id _ := (direct _).congr (Direct.id _) (fun _ => rfl)
  map_comp _ _ := (direct _).congr ((direct _).comp (direct _)) (fun _ => rfl)

instance : (read (P := P)).Additive where
  map_add := (direct _).congr ((direct _).add (direct _)) (fun _ => rfl)

theorem read_fst : read.map (Ban.fst A B) =
    fst (X := obj A) (Y := obj B) :=
  (direct _).congr (direct_fst (X := obj A) (Y := obj B)) (fun _ => rfl)

theorem read_snd : read.map (Ban.snd A B) =
    snd (X := obj A) (Y := obj B) :=
  (direct _).congr (direct_snd (X := obj A) (Y := obj B)) (fun _ => rfl)

theorem read_inl : read.map (Ban.inl A B) =
    inl (X := obj A) (Y := obj B) :=
  (direct _).congr (direct_inl (X := obj A) (Y := obj B)) (fun _ => rfl)

theorem read_inr : read.map (Ban.inr A B) =
    inr (X := obj A) (Y := obj B) :=
  (direct _).congr (direct_inr (X := obj A) (Y := obj B)) (fun _ => rfl)

theorem read_prodMap (f : A ⟶ C) (g : B ⟶ D) :
    read.map (Ban.prodMap f g) = mapProd (read.map f) (read.map g) :=
  (direct _).congr ((direct f).prod (direct g)) (fun _ => rfl)

theorem read_subexp (hA : A.Finite) : SubexpRank (obj A) := .const hA

theorem log_eq {A : Ban ℝ P} {f : A ⟶ A} [IsIso f] (hf : Trim (f - 𝟙 A)) :
    std (log f) = rlog (read.map f) := by
  have m (j : Unit) : IsIso (ar f j) := inferInstanceAs (IsIso f)
  have h := shot.log_sparse (f := ar f) hf (Tight.const (inv f))
  exact h

theorem iso_strict (f : A ⟶ B) [IsIso f] : (raw f).Strict := by
  intro _ x
  refine ⟨fun h => ?_,fun h => (direct f).preserves h⟩
  have e : (raw f).comp (raw (inv f)) = Raw.id _ := Raw.ext fun _ => IsIso.hom_inv_id f
  simpa [← Raw.comp_run,e] using (direct (inv f)).preserves h

theorem iso_embeds (f : A ⟶ B) [IsIso f] :
    Embeds (X := obj A) (Y := obj B) (read.map f) :=
  ⟨_,iso_strict f,direct f⟩

theorem iso_projects (f : A ⟶ B) [IsIso f] : (raw f).Projects := by
  intro _ _
  rw [Region.push_level]
  constructor
  · rintro ⟨_,h,rfl⟩; exact (iso_strict f ..).mpr h
  · intro h
    have e : (raw (inv f)).comp (raw f) = Raw.id _ := Raw.ext fun _ => IsIso.inv_hom_id f
    exact ⟨_,(direct (inv f)).preserves h,by rw [← Raw.comp_run,e,Raw.id_run]⟩

theorem frame_embeds (s : SumFrame A B C) :
    Embeds (descProd (X := obj A) (Y := obj B) (Z := obj C)
      (s.image read).inl (s.image read).inr) := by
  have e : (Ban.bin A B).map s.bin (𝟙 _) (𝟙 _) = Ban.fst A B ≫ s.inl + Ban.snd A B ≫ s.inr := by
    simp [BinSum.map, BinSum.mat, BinSum.lift, BinSum.desc]
    rfl
  have m := iso_embeds ((Ban.bin A B).map s.bin (𝟙 _) (𝟙 _))
  rw [e, read.map_add, read.map_comp, read.map_comp, read_fst, read_snd] at m
  exact m

end Snap

/-! ## Sequential continuity

If the costs of a difference tend to zero at every fixed precision,
then on a sufficiently slow diagonal the germ maps coincide.
-/

abbrev Vanish {X Y : Fam ℕ P} (f : Ar X Y) :=
  ∀ a, Tendsto (fun j => ocost (f j) a) atTop (𝓝 0)

def vanishIdeal (P : Probe.{u}) [P.Saturated] : Ideal ℕ P where
  holds := Vanish
  add {X Y f g} hf hg a := by
    have h := (hf (a-1)).add (hg (a-1))
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun _ => ocost_add _ _ ?_)
    rw [Real.exp_sub,← two_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp 1,Real.exp_pos a]
  pre {X Y Z f g} h k a :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (k a) (fun _ => bot_le)
      (fun j => by simpa [h] using ocost_comp (f j) (g j) 0 a)
  post {X Y Z f g} h k a :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h a) (fun _ => bot_le)
      (fun j => by simpa [k] using ocost_comp (f j) (g j) a 0)

abbrev diag (G : Grid) : Test ℕ := ⟨G,id⟩

theorem diag_germ {J : Type*} [Finite J] {X Y : J → Fam ℕ P}
    {f g : ∀ k, Ar (X k) (Y k)}
    (hf : ∀ k, Tight (f k)) (hg : ∀ k, Tight (g k))
    (h : ∀ k, Vanish (fun n => f k n - g k n)) :
    ∃ G : Grid, G.Sparse ∧ ∀ k, (diag G).germ (f k) = (diag G).germ (g k) := by
  obtain ⟨v,t,w⟩ := Grid.slow
    (fun n r => ∀ k, ocost (f k r - g k r) (-(dy n^2)) ≤ ENNReal.ofReal (1 / dy n))
    (fun n => eventually_all.mpr fun k => (h k _).eventually (ge_mem_nhds (by unfold dy; positivity)))
  let s := diag (Grid.sparse v t)
  refine ⟨s.grid,inferInstance,fun k => ?_⟩
  ext ξ
  obtain ⟨x,r⟩ := exists_rep ξ
  let p := s.raw (fun n => f k n - g k n)
  have q : Rep (p.run x) (s.germ (f k) ξ - s.germ (g k) ξ) :=
    (s.direct (hf k)).sub (s.direct (hg k)) r
  have d : Fell (s.obj (X k)).std ((s.obj (Y k)).std.pull p) := by
    intro a
    refine (s.grid.small_div zero_le_one).mono ?_
    have hv : ∀ᶠ i in s.grid.F,
        ocost (p i) (-(i.T^2)) ≤ ENNReal.ofReal (1 / i.T) :=
      s.grid.eventually_sparse.mpr (w.mono fun _ h => h k)
    filter_upwards [hv, s.grid.tendsto_T.eventually (eventually_ge_atTop (-a))]
      with i hi ha
    rw [Ban.ocost_preimage] at hi
    refine le_trans (Profile.gap_anti _ _ (show -(i.T^2) ≤ a*i.T by
      change _ ≤ i.T at ha; nlinarith [i.T_pos])) ?_
    rw [Profile.gap,Obj.std_apply,Profile.ball_apply,Real.exp_zero]
    exact hi
  exact sub_eq_zero.mp (q.unique (Rep.zero_iff.mpr (Region.pull_tiny.mp
    ((fell_iff _ _).mp d x r.bdd))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
