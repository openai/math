module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Fence

/-!
# Testing families on grids; supports

Functoriality in tight arrows. Exact numerical unit graph
output criterion for germ capture by finite supports.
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

abbrev Fam (J : Type*) (P : Probe.{u}) := J → Ban ℝ P

abbrev Ar (X Y : Fam J P) := ∀ j, X j ⟶ Y j

variable {X Y Z : Fam J P} {f : Ar X Y}

/-- Testing setup. Each row is assigned a family index. -/
structure Test (J : Type*) where
  grid : Grid
  row : ℕ → J

namespace Test

variable (s : Test J)

abbrev obj (X : Fam J P) : Obj s.grid P := ⟨fun i => X (s.row i.row)⟩
abbrev raw (f : Ar X Y) : Raw (s.obj X) (s.obj Y) := ⟨fun i => f (s.row i.row)⟩
abbrev germ (f : Ar X Y) : Elt (s.obj X) ⟶ Elt (s.obj Y) := (s.raw f).germ

variable [P.Saturated]

theorem raw_tight (h : Tight f) : (s.raw f).Tight := by
  refine Region.tracks_const _ (tight_iff.mp (h.reindex s.row)) fun i => ?_
  funext t
  rw [Profile.gap,Ban.ocost_preimage]
  rw [Obj.std_apply, Profile.ball_apply,Real.exp_zero]
  rfl

theorem graph (h : Tight f) : Graph (s.raw f) (s.germ f) := (s.raw_tight h).graph

theorem direct [s.grid.Sparse] (h : Tight f) : Direct (s.raw f) (s.germ f) := (s.raw_tight h).direct

theorem joint {g : Ar X Z} (hf : Tight f) (hg : Tight g) (ξ) :
    ∃ x, Rep x ξ ∧ Rep ((s.raw f).run x) (s.germ f ξ) ∧ Rep ((s.raw g).run x) (s.germ g ξ) := by
  have h : Tight (fun j => Ban.lift (f j) (g j)) := by
    have e j : Ban.lift (f j) (g j) = f j ≫ Ban.inl _ _ + g j ≫ Ban.inr _ _ :=
      Ban.prod_ext (by simp [Preadditive.add_comp]) (by simp [Preadditive.add_comp])
    simp only [e]
    exact Tight.add (hf.comp (.contractive fun _ => Ban.ocost_inl))
      (hg.comp (.contractive fun _ => Ban.ocost_inr))
  obtain ⟨x,r,w⟩ := (s.graph h).lift ξ
  have v : ((s.obj Y).prod (s.obj Z)).std.Bdd (((s.raw f).lift (s.raw g)).run x) := w.bdd
  rw [Raw.lift_run, prod_bdd, Pre.p1_pair, Pre.p2_pair] at v
  exact ⟨x,r,(s.graph hf).rep r v.1,(s.graph hg).rep r v.2⟩

theorem comp {g : Ar Y Z} (hf : Tight f) (hg : Tight g) :
    s.germ (fun j => f j ≫ g j) = s.germ f ≫ s.germ g := by
  ext ξ
  obtain ⟨x,_,r,t⟩ := s.joint hf (hf.comp hg) ξ
  rw [show s.raw (fun j => f j ≫ g j) = (s.raw f).comp (s.raw g) by rfl, Raw.comp_run] at t
  exact t.unique ((s.graph hg).rep r t.bdd)

theorem add {g : Ar X Y} (hf : Tight f) (hg : Tight g) :
    s.germ (fun j => f j + g j) = s.germ f + s.germ g := by
  ext ξ
  obtain ⟨x,r,t,u⟩ := s.joint hf hg ξ
  have v := t.add u
  rw [← Raw.add_run] at v
  exact ((s.graph (hf.add hg)).rep r v.bdd).unique v

omit [P.Saturated] in
theorem germ_id (X : Fam J P) :
    s.germ (fun j => 𝟙 (X j)) = 𝟙 _ := (Direct.id _).germ

theorem germ_cancel {g : Ar Y X} (hf : Tight f) (hg : Tight g)
    (e : ∀ j, f j ≫ g j = 𝟙 _) :
    s.germ f ≫ s.germ g = 𝟙 _ := by
  rw [← s.comp hf hg]
  simp only [e,germ_id]

theorem germ_iso [∀ j, IsIso (f j)] (hf : Tight f) (hg : Tight (fun j => inv (f j))) :
    IsIso (s.germ f) :=
  ⟨_,s.germ_cancel hf hg (fun _ => IsIso.hom_inv_id _),
    s.germ_cancel hg hf (fun _ => IsIso.inv_hom_id _)⟩

end Test

/-! ## Supports -/

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

abbrev dy (n : ℕ) : ℝ := 2^n

theorem dy_one (n : ℕ) : 1 ≤ dy n := one_le_pow₀ (by norm_num)

theorem dy_shift (i : G.I) (k : ℕ) : dy (i.n+k) = dy k * i.T :=
  (pow_add ..).trans (mul_comm ..)

theorem small_test {c : J → ℕ → ℝ≥0∞} (h : Faint c) (s : Test J) (k : ℕ) :
    Grid.Small (fun i : s.grid.I => c (s.row i.row) (i.n+k)) := by
  intro ε he
  obtain ⟨N,hn⟩ := h ε he
  refine ⟨N,fun r a ha => ?_⟩
  have v := hn (s.row r) (a.image (·+k)) (by
    intro _ hex
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hex
    exact (ha n hn).1.trans (Nat.le_add_right ..))
  rwa [Finset.sum_image (by intro _ _ _ _ h; exact Nat.add_right_cancel h)] at v

theorem faint_of_test {c : J → ℕ → ℝ≥0∞}
    (h : ∀ s : Test J, Grid.Small (fun i : s.grid.I => c (s.row i.row) i.n)) :
    Faint c := by
  by_contra! q
  unfold Faint at q
  push Not at q
  obtain ⟨ε,he,q⟩ := q
  choose j a ha hbad using q
  obtain ⟨m,hm⟩ := h ⟨.full,j⟩ ε he
  exact (hbad m).not_ge (hm m (a m) (fun _ hn => ⟨ha m _ hn,trivial⟩))

section Raw
/-! The exact criterion even on arbitrary grids. -/
variable {U V K : Obj G P}

/-- A body-containment condition, from unit-size costs. -/
def Fell (R S : Region V) : Prop :=
  ∀ a : ℝ, Grid.Small (fun i => (R i).gap (S i) (a*i.T))

theorem fell_iff (R S : Region V) : Fell R S ↔ ∀ y, R.Bdd y → S.Tiny y := by
  constructor
  · rintro h y ⟨b,hb⟩
    refine Region.tiny_iff.mpr fun a => Pack.body_subset.mpr ?_ hb.mem
    simp_rw [Region.ball_apply, Profile.h_eq_gap, ← sub_mul]
    exact h (a-b)
  · intro h a
    have v : (R.ball 0).body ⊆ (S.ball a).body :=
      fun _ hy => (h _ (Region.bdd_of_mem hy)).mem a
    simpa only [Region.ball_apply, Profile.gap, zero_mul] using Pack.body_subset.mp v

theorem output_bdd (p : Raw U V) (y) :
    (U.std.push p ⊓ V.std).Bdd y ↔ (∃ x, U.std.Bdd x ∧ p.run x = y) ∧ V.std.Bdd y := by
  simp only [Region.Bdd, Region.inf_level, Region.push_level]
  constructor
  · rintro ⟨a,⟨x,h,e⟩,k⟩
    exact ⟨⟨x,⟨a,h⟩,e⟩,a,k⟩
  · rintro ⟨⟨x,⟨a,h⟩,e⟩,b,k⟩
    exact ⟨max a b,⟨x,h.mono (le_max_left ..),e⟩,k.mono (le_max_right ..)⟩

theorem image_tiny {j : Raw K V} (hj : j.Strict) {y η} (r : Rep y η) :
    (Region.push ⊤ j + V.std).Tiny y ↔ η ∈ Set.range j.germ := by
  rw [Region.add_tiny]
  constructor
  · rintro ⟨u,z,t,v,e⟩
    obtain ⟨w,_,rfl⟩ := Region.push_tiny.mp t
    obtain ⟨ζ,_,eq⟩ := hj.rep_of_image (z := w) (r.of_sub (by rw [← e]; simpa))
    exact ⟨ζ,eq⟩
  · rintro ⟨ζ,rfl⟩
    obtain ⟨w,t⟩ := exists_rep ζ
    exact ⟨_,_,Region.push_tiny.mpr ⟨w,Region.top_tiny,rfl⟩,
      r.sub_tiny (hj.direct t),add_sub_cancel ..⟩

theorem capture_iff {p : Raw U V} {g} (hg : Graph p g)
    {j : Raw K V} (hj : j.Strict) :
    (∀ ξ, g ξ ∈ Set.range j.germ) ↔
    Fell (U.std.push p ⊓ V.std) (Region.push ⊤ j + V.std) := by
  rw [fell_iff]
  simp_rw [output_bdd]
  constructor
  · rintro h _ ⟨⟨x,hx,rfl⟩,b⟩
    obtain ⟨_,r⟩ := hx.rep
    exact (image_tiny hj (hg.rep r b)).mpr (h _)
  · intro h ξ
    obtain ⟨x,r,t⟩ := hg.lift ξ
    exact (image_tiny hj t).mp (h _ ⟨⟨x,r.bdd,rfl⟩,t.bdd⟩)

end Raw

namespace Test

variable (s : Test J)

abbrev land (A : Fence Y) (k : ℕ) : Obj s.grid P :=
  ⟨fun i => A.obj (s.row i.row) (i.n+k)⟩

abbrev peg (A : Fence Y) (k : ℕ) : Raw (s.land A k) (s.obj Y) :=
  ⟨fun i => A.arrow (s.row i.row) (i.n+k)⟩

abbrev inc (A : Fence Y) (k : ℕ) : Elt (s.land A k) ⟶ Elt (s.obj Y) :=
  (s.peg A k).germ

theorem subexp (A : Fence Y) (k : ℕ) : SubexpRank (s.land A k) := by
  obtain ⟨p,h⟩ := A.bound
  exact ⟨p.shift k,fun _ => h ..⟩

variable {A : Fence Y}

theorem isometric (ha : A.Isometric) (k) : (s.peg A k).Isometric := fun _ => ha _ _

private def bill (f : Ar X Y) (A : Fence Y) (a : ℝ) (j n) :=
  h (Fence.output (f j)) (A.shadow j n + (Y j).ball (Real.exp (a * dy n)))

variable [P.Saturated]

private theorem captures_iff (hf : Tight f) (ha : A.Isometric) (k) :
    (∀ ξ, s.germ f ξ ∈ Set.range (s.inc A k)) ↔
    ∀ a : ℝ, Grid.Small (fun i : s.grid.I => bill f A a (s.row i.row) (i.n+k)) := by
  refine (capture_iff (s.graph hf) (s.isometric ha k).strict).trans ?_
  unfold Fell
  have v : Function.Surjective (· * dy k) :=
    fun a => ⟨_, div_mul_cancel₀ a (show dy k ≠ 0 by unfold dy; positivity)⟩
  rw [v.forall]
  simp [Profile.gap, bill, dy_shift, mul_assoc]
  rfl

theorem captures (hf : Tight f) (ha : A.Isometric) (h : A.Holds f) (k) (ξ) :
    s.germ f ξ ∈ Set.range (s.inc A k) :=
  (s.captures_iff hf ha k).mpr (fun a => small_test (h a) s k) ξ

theorem holds (hf : Tight f) (ha : A.Isometric)
    (h : ∀ (s : Test J) ξ, s.germ f ξ ∈ Set.range (s.inc A 0)) : A.Holds f :=
  fun a => faint_of_test fun s => (s.captures_iff hf ha 0).mp (h s) a

end Test

section
variable [P.Saturated] {A : Fence Y} {g : Ar X Y}

structure Catch (A : Fence Y) (f : Ar X Y) : Prop where
  tight : Tight f
  hits (s : Test J) (k : ℕ) (ξ) : s.germ f ξ ∈ Set.range (s.inc A k)

theorem catch_of_holds (hf : Tight f) (ha : A.Isometric) (h : A.Holds f) : Catch A f :=
  ⟨hf, fun s => s.captures hf ha h⟩

theorem Catch.pre {g : Ar Z X} (hf : Catch A f) (hg : Tight g) :
    Catch A (fun j => g j ≫ f j) := by
  refine ⟨hg.comp hf.tight, fun s k ξ => ?_⟩
  rw [s.comp hg hf.tight,comp_app]
  exact hf.hits s k _

theorem Catch.add (hf : Catch A f) (hg : Catch A g) :
    Catch A (fun j => f j + g j) := by
  refine ⟨hf.tight.add hg.tight, fun s k ξ => ?_⟩
  obtain ⟨x,r⟩ := hf.hits s k ξ
  obtain ⟨y,t⟩ := hg.hits s k ξ
  exact ⟨x+y,by rw [map_add,r,t,s.add hf.tight hg.tight,add_app]⟩

abbrev large (Y : Fam J P) : Filter (Fence Y) :=
  Filter.map Foot.fence atTop

omit [P.Saturated] in
theorem eventually_isometric (Y : Fam J P) :
    ∀ᶠ A in large Y, A.Isometric :=

  eventually_map.mpr (.of_forall Foot.isometric)

theorem eventually_catch (hf : Tamed f) : ∀ᶠ A in large Y, Catch A f :=
  eventually_map.mpr (hf.eventually.mono fun A => catch_of_holds hf.tight A.isometric)

theorem Catch.tamed (hf : Catch A f) (ha : A.Isometric) : Tamed f :=
  ⟨hf.tight,A,Test.holds hf.tight ha (fun s => hf.hits s 0)⟩

end

/-! ## First ideal properties -/

variable [P.Saturated]

theorem tamed_comp_left {g : Ar Y Z} (hg : Tamed g) (hf : Tight f) :
    Tamed (fun j => f j ≫ g j) := by
  obtain ⟨_,h,k⟩ := ((eventually_catch hg).and (eventually_isometric _)).exists
  exact (h.pre hf).tamed k

theorem tamed_add {g : Ar X Y} (hf : Tamed f) (hg : Tamed g) :
    Tamed (fun j => f j + g j) := by
  obtain ⟨_,h,k,l⟩ := ((eventually_catch hf).and
    ((eventually_catch hg).and (eventually_isometric _))).exists
  exact (h.add k).tamed l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
