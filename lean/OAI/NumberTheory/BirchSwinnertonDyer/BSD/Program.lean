module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Parallel

/-!
# Programs

We specify the seeds by an indexed family on a single line (a `Batch`),
each with a chosen arc (`Quill`). A program with target `Y` links
them via an arithmetic pipe from their product to `Y`.

Two modes measure flag hits:
* `far`: each seed flag is the cusp limit;
* `near τ`: seed flags taken along arcs.

We can combine programs on the same base, in parallel as well as
summing or intersecting hits. Ultimately we can export a program's
pipe to one on batch coordinates, matching the Ad arithmetic interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Plate Ad.Door Common.TruncPath P6.PoGeo Module Filter
open scoped TensorProduct Topology

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}

namespace Ad.Door.Batch
open Matrix

variable (d : Batch L t a)

/-- Product leaf. -/
def garden : Leaf (∀ j, d.ι j → ℚ) := Leaf.pi fun j ↦ (d.seed j).leaf

/-- Flat leaf on batch coordinates (same, block diagonal action). -/
def leaf : Leaf (d.I → ℚ) := Leaf.mat d.mon d.gal

/-- Product limit flag step. -/
def far (i : ℤ) := Leaf.pack fun j ↦ (d.seed j).far i

/-- Product actual flag step. -/
def near (q : d.J → Quill) (τ : ℂ) (i : ℤ) :=
  Leaf.pack fun j ↦ (d.seed j).near ((q j).loc τ) i

/-- Going from batch coordinates to the product. -/
def unpack : (d.I → ℚ) →ₗ[ℚ] ∀ j, d.ι j → ℚ :=
  LinearMap.pi fun j ↦ BC.select ℚ (Sigma.mk j)

lemma unpack_surjective : Function.Surjective d.unpack :=
  fun x ↦ ⟨fun i ↦ x i.1 i.2, rfl⟩

private lemma select_block {R : Type} [CommSemiring R] {K : Type} [Semiring K] [Algebra R K]
    (A : ∀ j, Matrix (d.ι j) (d.ι j) R)
    (x : d.I → K) (j : d.J) :
    BC.select K (Sigma.mk j) (VHS.extendMat K (blockDiagonal' A) *ᵥ x) =
      VHS.extendMat K (A j) *ᵥ BC.select K (Sigma.mk j) x := by
  have e : VHS.extendMat K (blockDiagonal' A) = blockDiagonal' (fun j ↦ VHS.extendMat K (A j)) :=
    blockDiagonal'_map _ (algebraMap R K) (map_zero _)
  rw [e]
  exact funext fun i ↦ block_vec _ x j i

lemma unpack_hom : d.leaf.Hom d.garden d.unpack := by
  apply Leaf.hom_pi
  intro j
  change d.leaf.Hom (d.seed j).leaf (BC.select ℚ (Sigma.mk j))
  constructor
  · intro x
    rw [leaf, Leaf.mono_mat, mon_apply, select_block]
    rfl
  · filter_upwards with g x
    apply (BC.col ℚ ℚ_[2] (d.ι j)).injective
    rw [leaf, Seed.leaf, BC.col_select, Leaf.col_gal_mat, Leaf.col_gal_mat,
      BC.col_select, gal_apply, select_block]

lemma hits_unpack (F : ∀ j, VHS.Fil (d.ι j)) (i : ℤ) :
    d.unpack_hom.pipe.hits (Leaf.flag (blockFil F) i) =
      Leaf.pack fun j ↦ Leaf.flag (F j) i := by
  rw [Leaf.Hom.hits_pipe]
  have : Leaf.flag (blockFil F) i =
      (Leaf.pack fun j ↦ Leaf.flag (F j) i).comap (d.unpack.baseChange ℂ) := by
    ext
    simp only [Leaf.mem_flag, mem_blockFil, Submodule.mem_comap, Leaf.mem_pack, unpack,
      Pipe.proj_bc_pi, BC.col_select]
    rfl
  rw [this, Submodule.map_comap_eq_of_surjective ((BC.surjective_bc ℂ).mpr d.unpack_surjective)]

/-- One seed as batch. -/
def single {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Seed L t a ι) (h : S.Generates) : Batch L t a where
  J := Unit
  ι _ := ι
  seed _ := S
  generates _ := h

/-- Chain batches together on one base. -/
def chain {I : Type} [Fintype I] [DecidableEq I] (d : I → Batch L t a) : Batch L t a where
  J := Σ i, (d i).J
  ι j := (d j.1).ι j.2
  seed j := (d j.1).seed j.2
  generates j := (d j.1).generates j.2

end Ad.Door.Batch

namespace P6.PoGeo

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
variable {X : Leaf V} {Y : Leaf W}

variable (L t a) in
structure Program (X : Leaf V) where
  d : Batch L t a
  q : d.J → Quill
  p : Pipe d.garden X

namespace Program

/-- Far hits. -/
def far (r : Program L t a X) (i : ℤ) := r.p.hits (r.d.far i)

/-- Near hits. -/
def near (r : Program L t a X) (τ : ℂ) (i : ℤ) := r.p.hits (r.d.near r.q τ i)

/-- Compile to batch coordinates. -/
def compile (r : Program L t a X) : Pipe r.d.leaf X :=
  r.d.unpack_hom.pipe.thenPipe r.p

lemma far_compile (r : Program L t a X) (i : ℤ) :
    r.compile.hits (Leaf.flag r.d.limit i) = r.far i := by
  rw [compile, Pipe.hits_thenPipe, Batch.limit, Batch.hits_unpack]
  rfl

lemma near_compile (r : Program L t a X) (τ : ℂ) (i : ℤ) :
    r.compile.hits (Leaf.flag (r.d.F (r.d.points r.q τ)) i) = r.near τ i := by
  rw [compile, Pipe.hits_thenPipe, Batch.F, Batch.hits_unpack]
  rfl

lemma compile_send (r : Program L t a X) (x) : r.compile.send x = r.p.send (r.d.unpack x) := rfl

lemma compile_dom (r : Program L t a X) :
    r.compile.dom = r.p.dom.comap r.d.unpack := top_inf_eq _

/-- Send to a new target through a pipe. -/
def thenPipe (r : Program L t a X) (p : Pipe X Y) : Program L t a Y where
  d := r.d
  q := r.q
  p := r.p.thenPipe p

lemma far_thenPipe (r : Program L t a X) (p : Pipe X Y) (i : ℤ) :
    (r.thenPipe p).far i = p.hits (r.far i) :=
  Pipe.hits_thenPipe r.p p _

lemma near_thenPipe (r : Program L t a X) (p : Pipe X Y) (τ : ℂ) (i : ℤ) :
    (r.thenPipe p).near τ i = p.hits (r.near τ i) :=
  Pipe.hits_thenPipe r.p p _

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (S : Seed L t a ι) (h : S.Generates) (q : Quill)

/-- Primitive program on one seed. -/
def single (S : Seed L t a ι) (h : S.Generates) (q : Quill) : Program L t a S.leaf where
  d := Batch.single S h
  q _ := q
  p := (Leaf.hom_proj (fun _ : Unit ↦ S.leaf) ()).pipe

private lemma hits_single (F : Submodule ℂ (ℂ ⊗[ℚ] (ι → ℚ))) :
    (single S h q).p.hits (Leaf.pack fun _ : Unit ↦ F) = F := by
  change (Leaf.hom_proj (fun _ : Unit ↦ S.leaf) ()).pipe.hits (Leaf.pack fun _ : Unit ↦ F) = F
  rw [Leaf.Hom.hits_pipe]
  ext x
  simp only [Submodule.mem_map, Leaf.mem_pack]
  constructor
  · rintro ⟨_,ha,rfl⟩
    exact ha ()
  · intro hx
    refine ⟨(BC.pi ℚ ℂ _).symm (fun _ ↦ x), ?_, BC.proj_pi_symm ..⟩
    simpa only [BC.proj_pi_symm] using (fun _ : Unit ↦ hx)

lemma far_single (i : ℤ) : (single S h q).far i = S.far i :=
  hits_single S h q (S.far i)

lemma near_single (τ : ℂ) (i : ℤ) : (single S h q).near τ i = S.near (q.loc τ) i :=
  hits_single S h q (S.near (q.loc τ) i)

end

variable {I : Type} [Fintype I] [DecidableEq I]

section
variable {U : I → Type} [∀ j, AddCommGroup (U j)] [∀ j, Module ℚ (U j)]
variable {Z : ∀ j, Leaf (U j)} (r : ∀ j, Program L t a (Z j))

/-- Assemble programs with direct product output. -/
def zip (r : ∀ j, Program L t a (Z j)) : Program L t a (Leaf.pi Z) where
  d := Batch.chain fun j ↦ (r j).d
  q j := (r j.1).q j.2
  p := (Pipe.curry fun j k ↦ ((r j).d.seed k).leaf).thenPipe (Pipe.zip fun j ↦ (r j).p)

private lemma hits_zip (S : ∀ j, ∀ k : (r j).d.J, Submodule ℂ (ℂ ⊗[ℚ] ((r j).d.ι k → ℚ))) :
    (zip r).p.hits (Leaf.pack fun jk : Σ j, (r j).d.J ↦ S jk.1 jk.2) =
      Leaf.pack fun j ↦ (r j).p.hits (Leaf.pack (S j)) := by
  refine (Pipe.hits_thenPipe (Pipe.curry fun j k ↦ ((r j).d.seed k).leaf)
    (Pipe.zip fun j ↦ (r j).p) (Leaf.pack fun jk : Σ j, (r j).d.J ↦ S jk.1 jk.2)).trans ?_
  rw [Pipe.hits_curry _ S]
  exact Pipe.hits_zip _ _

lemma far_zip (i : ℤ) :
    (zip r).far i = Leaf.pack fun j ↦ (r j).far i :=
  hits_zip r fun j k ↦ ((r j).d.seed k).far i

lemma near_zip (τ : ℂ) (i : ℤ) :
    (zip r).near τ i = Leaf.pack fun j ↦ (r j).near τ i :=
  hits_zip r fun j k ↦ ((r j).d.seed k).near (((r j).q k).loc τ) i

lemma zip_send (x : ∀ jk : Σ j, (r j).d.J, (r jk.1).d.ι jk.2 → ℚ) (j : I) :
    (zip r).p.send x j = (r j).p.send (fun k ↦ x ⟨j,k⟩) := by
  change (r j).p.send ((Pipe.curry fun j k ↦ ((r j).d.seed k).leaf).send x j) = _
  rw [Pipe.curry_send]

lemma zip_dom (x : ∀ jk : Σ j, (r j).d.J, (r jk.1).d.ι jk.2 → ℚ) :
    x ∈ (zip r).p.dom ↔ ∀ j, (fun k ↦ x ⟨j,k⟩) ∈ (r j).p.dom := by
  let c := Pipe.curry fun j k ↦ ((r j).d.seed k).leaf
  change (x ∈ c.dom ∧ c.send x ∈ Submodule.pi Set.univ (fun j ↦ (r j).p.dom)) ↔ _
  simp [c, Pipe.curry_dom, Pipe.curry_send]

end

/-- Assemble programs summing output. -/
def join (r : I → Program L t a X) : Program L t a X :=
  (zip r).thenPipe (Pipe.total I X)

lemma far_join (r : I → Program L t a X) (i : ℤ) :
    (join r).far i = ⨆ j, (r j).far i := by
  rw [join, far_thenPipe, far_zip, Pipe.hits_total]

lemma near_join (r : I → Program L t a X) (τ : ℂ) (i : ℤ) :
    (join r).near τ i = ⨆ j, (r j).near τ i := by
  rw [join, near_thenPipe, near_zip, Pipe.hits_total]

variable [Nonempty I]

/-- Assemble programs imposing diagonal output. -/
def meet (r : I → Program L t a X) : Program L t a X :=
  (zip r).thenPipe (Pipe.diag I X)

lemma far_meet (r : I → Program L t a X) (i : ℤ) :
    (meet r).far i = ⨅ j, (r j).far i := by
  rw [meet, far_thenPipe, far_zip, Pipe.hits_diag]

lemma near_meet (r : I → Program L t a X) (τ : ℂ) (i : ℤ) :
    (meet r).near τ i = ⨅ j, (r j).near τ i := by
  rw [meet, near_thenPipe, near_zip, Pipe.hits_diag]

end Program

/-! ## Interface to the arithmetic endgame -/

/-- Predicate saying `P` is the local dyadic orbit kernel. -/
def Leaf.Kernel (X : Leaf V) (e : V →ₗ[ℚ] ℚ) (P : Submodule ℚ V) : Prop :=
  ∀ x, x ∈ P.baseChange ℚ_[2] ↔ ∀ᶠ g in 𝓝 1, BC.row e (X.gal g x) = 0

/-- The three inputs from the arithmetic endgame as used to
prove the period orbit result with the pipeline here.

* **Rationality**: with a program onto a realization,
  a rational orbit kernel exists for any row.
* **Propagation**: suppose we can hit a particular step flag,
  precisely, by actual flags along good arcs. Then if that step
  pairs to zero with a rational row, it's actually in the orbit kernel.
* **Beacon**: for a nonzero arithmetic space obtained as subquotient
  with limit flag concentrated at index zero, there's a nonzero
  locally fixed vector. Applied in particular to arithmetic lines.
-/
structure POendGoal : Prop where
  rational {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    {V : Type} [AddCommGroup V] [Module ℚ V]
    (X : Rzn V) (r : Program L t a X.leaf)
    (i : ℤ) (h : r.far i = ⊤) (e : V →ₗ[ℚ] ℚ) :
    ∃ P, X.leaf.Kernel e P
  propagate {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    {V : Type} [AddCommGroup V] [Module ℚ V]
    (X : Rzn V) (r : Program L t a X.leaf)
    (v : ℂ ⊗[ℚ] V)
    (h : ∀ᶠ τ in high, r.near τ 0 = ⊤ ∧ r.near τ 1 = ℂ ∙ v)
    (e : V →ₗ[ℚ] ℚ) (P : Submodule ℚ V) (hP : X.leaf.Kernel e P)
    (he : BC.row e v = 0) :
    v ∈ P.baseChange ℂ
  beacon {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
      {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Nontrivial V]
      (X : Leaf V) (hX : X.mono = 1) (r : Program L t a X)
      (h : r.far 0 = ⊤) (h' : r.far 1 = ⊥) :
    ∃ x, x ≠ 0 ∧ ∀ᶠ g in 𝓝 1, X.gal g x = x

/-- Beacon on a line. -/
lemma POendGoal.marker (H : POendGoal)
    (X : Leaf ℚ) (hX : X.mono = 1) (r : Program L t a X)
    (h : r.far 0 = ⊤) (h' : r.far 1 = ⊥) :
    ∀ᶠ g in 𝓝 1, X.gal g = 1 := by
  obtain ⟨x,hx,t⟩ := H.beacon X hX r h h'
  filter_upwards [t] with g hg
  apply LinearMap.ext
  intro y
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℚ_[2]) x hx).mp
    (by rw [finrank_baseChange, finrank_self]) y
  rw [map_smul,hg]; rfl

end P6.PoGeo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
