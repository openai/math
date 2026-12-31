module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo

/-!
# Sobolev localization

The patches act between global and local (unit torus) Sobolev spaces,
with bumps supported in the cube as in the local geometry API.
Here we study the corresponding matrices `pull`, on all Sobolev shifts,
and their algebraic identities (partition, cutoff, differentiation).
Especially important in spacetime is a statement with estimates summed
on the whole mesh of patches, uniform on the large cylinder.

Contract: `[LocalSobAPI]`. Names grouped below. For spatial patches see
`SPatch`, for spacetime `Patch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Micro MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I : Type} {n : ℕ}

/-! ## Torus data in matrix language -/

/-- Physical torus representative (L²). Synthesis `vsynth` is only intended
for use above the continuity threshold; here one needs no pointwise reconstruction. -/
structure TorRep [Fintype I] (u : FSeq n I) (f : V n → I → ℂ) : Prop where
  per : TPer f
  memLp : MemLp f 2 tvol
  vanalyze_eq : vanalyze f = u

def torScalarOp (f : V n → ℂ) : MatOp (Λ n × I) (Λ n × I) :=
  ⟨fun j i => analyze f (j.1 - i.1) * unit i.2 j.2⟩

def torDiffOp (i : Fin n) : MatOp (Λ n × I) (Λ n × I) :=
  MatOp.pack (vdiffOp i)

/-- A continuous cutoff supported in the patch cube. -/
structure CubeCut (d : V n → ℝ) : Prop where
  supp : InCube d
  continuous : Continuous d

theorem Bump.cubeCut {b : Budget} {A : Hy ℝ} {d : Hy (V n → ℝ)} (hd : Bump b A d) :
    Ev (CubeCut d) := by
  filter_upwards [hd.inCube, hd.cd 1] with i h c
  exact ⟨h, c.continuous⟩

class LocalSobRep : Prop where
  fits {n : ℕ} {I : Type} [Fintype I] {u : FSeq n I} {f} (hf : TorRep u f) : Fits 1 u
  exists_rep {n : ℕ} {I : Type} [Fintype I] {u : FSeq n I} (hu : Fits 1 u) : ∃ f, TorRep u f
  ae_eq {n : ℕ} {I : Type} [Fintype I] {u : FSeq n I} {f g}
    (hf : TorRep u f) (hg : TorRep u g) : f =ᵐ[volume] g
  rep_vsynth {n : ℕ} {I : Type} [Fintype I] {u : FSeq n I}
    {s : ℝ} (hs : n < 2*s) (hu : Fits (vsob s) u) : TorRep u (vsynth u)
  vsynth_eq {n : ℕ} {I : Type} [Fintype I] {u : FSeq n I} {f} (hf : TorRep u f)
    {s : ℝ} (hs : n < 2*s) (hu : Fits (vsob s) u) {x} (hc : ContinuousAt f x) :
    vsynth u x = f x
  rep_unit {n : ℕ} {I : Type} [Fintype I] (i : Λ n × I) :
    TorRep (unit i) (fun x => osc i.1 x • unit i.2)
  scalar {n : ℕ} {I : Type} [Fintype I] {u : FSeq n I} {f} (hf : TorRep u f)
    {g : V n → ℂ} (hp : TPer g) (hg : Continuous g) :
    TorRep ((torScalarOp g) u) (fun x => g x • f x)

namespace TorRep
export LocalSobRep (fits exists_rep ae_eq rep_vsynth vsynth_eq rep_unit scalar)
end TorRep

class LocalSobPhysSPatch : Prop where
  -- Physical semantics and cutoff algebra.
  rep_pull (s : SPatch) {d : V 3 → ℝ} (hd : CubeCut d)
    {I : Type} [Fintype I] {u : SField I} {f} (hf : SRep u f) :
    TorRep (s.pull d u) (s.pullFn d f)
  rep_push (s : SPatch) {d : V 3 → ℝ} (hd : CubeCut d)
    {I : Type} [Fintype I] {u : FSeq 3 I} {f} (hf : TorRep u f) :
    SRep ((s.pull d)† u) (s.pushFn d f)
  pull_dag {I : Type} [Fintype I]
    (s : SPatch) {d e : V 3 → ℝ} (hd : CubeCut d) (he : CubeCut e) :
    s.pull (I := I) d ⊚ (s.pull e)† =
      torScalarOp (fun x => (d (intoCube x) * e (intoCube x) : ℝ))
  dag_pull {I : Type} [Fintype I]
    (s : SPatch) {d e : V 3 → ℝ} (hd : CubeCut d) (he : CubeCut e) :
    (s.pull (I := I) d)† ⊚ s.pull e =
      sscalarOp (fun p => (s.weight d p * s.weight e p : ℝ))
  pull_scalar {I : Type} [Fintype I]
    (s : SPatch) {d : V 3 → ℝ} (hd : CubeCut d)
    {f : S3 → ℝ} (hf : Continuous f) :
    s.pull (I := I) d ⊚ sscalarOp (fun p => f p) = s.pull (fun x => d x * f (s.pt x))
  scalar_pull {I : Type} [Fintype I]
    (s : SPatch) {d : V 3 → ℝ} (hd : CubeCut d)
    {f : V 3 → ℝ} (hp : TPer f) (hf : Continuous f) :
    torScalarOp (fun x => f x) ⊚ s.pull (I := I) d = s.pull (fun x => d x * f x)
  comm_scalar {I : Type} [Fintype I]
    (s : SPatch) {d : V 3 → ℝ} (hd : CubeCut d)
    {f : S3 → ℂ} (hf : Continuous f)
    {g : V 3 → ℂ} (ht : TPer g) (hg : Continuous g)
    (he : ∀ x, d x ≠ 0 → f (s.pt x) = g x) :
    s.pull (I := I) d ⊚ sscalarOp f = torScalarOp g ⊚ s.pull d
  square_partition {I : Type} [Fintype I] :
    ∑ i, ((spChart i).pull (I := I) spMesh)† ⊚ (spChart i).pull spMesh = 1

namespace SPatch
export LocalSobPhysSPatch (rep_pull rep_push pull_dag dag_pull pull_scalar scalar_pull
  comm_scalar square_partition)
end SPatch

class LocalSobPhysPatch : Prop where
  -- Physical semantics and cutoff algebra.
  rep_pull [Period] (s : Patch) {d : V 4 → ℝ} (hd : CubeCut d)
    {I : Type} [Fintype I] {u : CField I} {f} (hf : CRep u f) :
    TorRep (s.pull d u) (s.pullFn d f)
  rep_push [Period] (s : Patch) {d : V 4 → ℝ} (hd : CubeCut d)
    {I : Type} [Fintype I] {u : FSeq 4 I} {f} (hf : TorRep u f) :
    CRep ((s.pull d)† u) (s.pushFn d f)
  pull_dag [Period] {I : Type} [Fintype I]
    (s : Patch) {d e : V 4 → ℝ} (hd : CubeCut d) (he : CubeCut e) :
    s.pull (I := I) d ⊚ (s.pull e)† =
      torScalarOp (fun x => (d (intoCube x) * e (intoCube x) : ℝ))
  dag_pull [Period] {I : Type} [Fintype I]
    (s : Patch) {d e : V 4 → ℝ} (hd : CubeCut d) (he : CubeCut e) :
    (s.pull (I := I) d)† ⊚ s.pull e =
      scalarOp (fun p => (s.weight d p * s.weight e p : ℝ))
  pull_scalar [Period] {I : Type} [Fintype I]
    (s : Patch) {d : V 4 → ℝ} (hd : CubeCut d)
    {f : ESU → ℝ} (hp : Per f) (hf : Continuous f) :
    s.pull (I := I) d ⊚ scalarOp (fun p => f p) = s.pull (fun x => d x * f (s.pt x))
  scalar_pull [Period] {I : Type} [Fintype I]
    (s : Patch) {d : V 4 → ℝ} (hd : CubeCut d)
    {f : V 4 → ℝ} (hp : TPer f) (hf : Continuous f) :
    torScalarOp (fun x => f x) ⊚ s.pull (I := I) d = s.pull (fun x => d x * f x)
  comm_scalar [Period] {I : Type} [Fintype I]
    (s : Patch) {d : V 4 → ℝ} (hd : CubeCut d)
    {f : ESU → ℂ} (hp : Per f) (hf : Continuous f)
    {g : V 4 → ℂ} (ht : TPer g) (hg : Continuous g)
    (he : ∀ x, d x ≠ 0 → f (s.pt x) = g x) :
    s.pull (I := I) d ⊚ scalarOp f = torScalarOp g ⊚ s.pull d
  square_partition [Period] {I : Type} [Fintype I] :
    ∑ i, ((meshChart i).pull (I := I) mesh)† ⊚ (meshChart i).pull mesh = 1

namespace Patch
export LocalSobPhysPatch (rep_pull rep_push pull_dag dag_pull pull_scalar scalar_pull comm_scalar
  square_partition)
end Patch

/-- Derivative of a cutoff with the density factor included, divided back out. -/
def SPatch.cutDeriv (s : SPatch) (j : Fin 3) (d : V 3 → ℝ) (x : V 3) : ℝ :=
  pd j (d * s.half) x / s.half x

/-- Derivative of a cutoff with the density factor included, divided back out. -/
def Patch.cutDeriv (s : Patch) (j : Fin 4) (d : V 4 → ℝ) (x : V 4) : ℝ :=
  pd j (d * s.half) x / s.half x

/-- As `cutDeriv`, with reciprocal density (for pushforward). -/
def SPatch.cutDeriv' (s : SPatch) (j : Fin 3) (d : V 3 → ℝ) (x : V 3) : ℝ :=
  2 * pd j d x - s.cutDeriv j d x

/-- As `cutDeriv`, with reciprocal density (for pushforward). -/
def Patch.cutDeriv' (s : Patch) (j : Fin 4) (d : V 4 → ℝ) (x : V 4) : ℝ :=
  2 * pd j d x - s.cutDeriv j d x

class LocalSobDiffSPatch : Prop where
  diff_pull {I : Type} [Fintype I] (s : SPatch) {d : V 3 → ℝ}
    (hs : InCube d) (hd : ContDiff ℝ 1 d) (j) :
    torDiffOp j ⊚ s.pull (I := I) d =
      (∑ i, s.pull (fun x => d x * s.cot x j i) ⊚ sframeOp i) + s.pull (s.cutDeriv j d)
  pull_frame {I : Type} [Fintype I] (s : SPatch) {d : V 3 → ℝ}
    (hs : InCube d) (hd : ContDiff ℝ 1 d) (i) :
    s.pull (I := I) d ⊚ sframeOp i =
      ∑ j, (torDiffOp j ⊚ s.pull (fun x => d x * s.freq x i j) -
        s.pull (fun x => s.cutDeriv' j d x * s.freq x i j))
  bump_cutDeriv (s : Hy SPatch) {b : Budget} {A : Hy ℝ} {d : Hy (V 3 → ℝ)}
    (hd : Bump b A d) (j : Fin 3) :
    Bump b A (s.cutDeriv j d)
  bump_cutDeriv' (s : Hy SPatch) {b : Budget} {A : Hy ℝ} {d : Hy (V 3 → ℝ)}
    (hd : Bump b A d) (j : Fin 3) :
    Bump b A (s.cutDeriv' j d)

namespace SPatch
export LocalSobDiffSPatch (diff_pull pull_frame bump_cutDeriv bump_cutDeriv')
end SPatch

class LocalSobDiffPatch : Prop where
  diff_pull [Period] {I : Type} [Fintype I] (s : Patch) {d : V 4 → ℝ}
    (hs : InCube d) (hd : ContDiff ℝ 1 d) (j) :
    torDiffOp j ⊚ s.pull (I := I) d =
      (∑ i, s.pull (fun x => d x * s.cot x j i) ⊚ frameOp i) + s.pull (s.cutDeriv j d)
  pull_frame [Period] {I : Type} [Fintype I] (s : Patch) {d : V 4 → ℝ}
    (hs : InCube d) (hd : ContDiff ℝ 1 d) (i) :
    s.pull (I := I) d ⊚ frameOp i =
      ∑ j, (torDiffOp j ⊚ s.pull (fun x => d x * s.freq x i j) -
        s.pull (fun x => s.cutDeriv' j d x * s.freq x i j))
  bump_cutDeriv (s : Hy Patch) {b : Budget} {A : Hy ℝ} {d : Hy (V 4 → ℝ)}
    (hd : Bump b A d) (j : Fin 4) :
    Bump b A (s.cutDeriv j d)
  bump_cutDeriv' (s : Hy Patch) {b : Budget} {A : Hy ℝ} {d : Hy (V 4 → ℝ)}
    (hd : Bump b A d) (j : Fin 4) :
    Bump b A (s.cutDeriv' j d)

namespace Patch
export LocalSobDiffPatch (diff_pull pull_frame bump_cutDeriv bump_cutDeriv')
end Patch

class LocalSobBdSPatch : Prop where
  -- Classical and nonstandard localization bounds.
  mbd_pull_one {I : Type} [Fintype I]
    (s : SPatch) {d : V 3 → ℝ} (hd : CubeCut d)
    {A : ℝ} (h : ∀ x, ‖d x‖ ≤ A) :
    MBd 1 1 (s.pull (I := I) d) A

  mbd_pull {I : Type} [Fintype I] (r : ℝ) (k : ℕ) (hk : |r| ≤ k) :
    ∃ C : ℝ, ∀ (s : SPatch) (d : V 3 → ℝ) (A : ℝ), InCube d → ContDiff ℝ k d →
      (∀ x, jnorm k d x ≤ A) →
      MBd (spat r) (vsob r) (s.pull (I := I) d) (C * A)

  omb_pull {I : Type} [Fintype I] (s : Hy SPatch) {b : Budget} {A : Hy ℝ}
    {d : Hy (V 3 → ℝ)}
    (hd : Bump b A d) (r : ℝ) :
    OMB b (spat r) (vsob r) (s.pull (I := I) d) A
  omb_push {I : Type} [Fintype I] (s : Hy SPatch) {b : Budget} {A : Hy ℝ}
    {d : Hy (V 3 → ℝ)}
    (hd : Bump b A d) (r : ℝ) :
    OMB b (vsob r) (spat r) ((s.pull (I := I) d)†) A

namespace SPatch
export LocalSobBdSPatch (mbd_pull_one mbd_pull omb_pull omb_push)
end SPatch

class LocalSobBdPatch : Prop where
  -- Classical and nonstandard localization bounds.
  mbd_pull_one [Period] {I : Type} [Fintype I]
    (s : Patch) {d : V 4 → ℝ} (hd : CubeCut d)
    {A : ℝ} (h : ∀ x, ‖d x‖ ≤ A) :
    MBd 1 1 (s.pull (I := I) d) A

  mbd_pull {I : Type} [Fintype I] (r : ℝ) (k : ℕ) (hk : |r| ≤ k) :
    ∃ C : ℝ, ∀ [Period] (s : Patch) (d : V 4 → ℝ) (A : ℝ), InCube d → ContDiff ℝ k d →
      (∀ x, jnorm k d x ≤ A) →
      MBd (full r) (vsob r) (s.pull (I := I) d) (C * A)

  omb_pull [HPeriod] {I : Type} [Fintype I] (s : Hy Patch) {b : Budget} {A : Hy ℝ}
    {d : Hy (V 4 → ℝ)}
    (hd : Bump b A d) (r : ℝ) :
    OMB b (full r) (vsob r) (s.pull (I := I) d) A
  omb_push [HPeriod] {I : Type} [Fintype I] (s : Hy Patch) {b : Budget} {A : Hy ℝ}
    {d : Hy (V 4 → ℝ)}
    (hd : Bump b A d) (r : ℝ) :
    OMB b (vsob r) (full r) ((s.pull (I := I) d)†) A

namespace Patch
export LocalSobBdPatch (mbd_pull_one mbd_pull omb_pull omb_push)
end Patch

/-! ## Temporal weights and bounded matrix-valued multipliers -/

/-- Temporal weight on the unit torus of the patch. -/
def torTemp (r : ℝ) : Wt (Λ 4 × I) :=
  ⟨fun p => br (Micro.freq p.1 0) ^ r, fun _ => Real.rpow_pos_of_pos (br_pos _) _⟩

def torMatrixOp {J : Type} (f : V n → Matrix J I ℂ) : MatOp (Λ n × I) (Λ n × J) :=
  ⟨fun j i => analyze (fun x => f x j.2 i.2) (j.1 - i.1)⟩

class LocalSobTemporal : Prop where
  mbd_pull_temp {I : Type} [Fintype I] (r : ℝ) (k : ℕ) (hk : |r| ≤ k) :
    ∃ C : ℝ, ∀ [Period] (s : Patch) (d : V 4 → ℝ) (A : ℝ), InCube d → ContDiff ℝ k d →
      (∀ x, jnorm k d x ≤ A) →
      MBd (temp r) (torTemp r) (s.pull (I := I) d) (C * A)

  omb_pull_temp [HPeriod] {I : Type} [Fintype I] (s : Hy Patch)
    {b : Budget} {A : Hy ℝ} {d : Hy (V 4 → ℝ)} (hd : Bump b A d) (r : ℝ) :
    OMB b (temp r) (torTemp r) (s.pull (I := I) d) A
  omb_push_temp [HPeriod] {I : Type} [Fintype I] (s : Hy Patch)
    {b : Budget} {A : Hy ℝ} {d : Hy (V 4 → ℝ)} (hd : Bump b A d) (r : ℝ) :
    OMB b (torTemp r) (temp r) ((s.pull (I := I) d)†) A

  comm_matrix [Period] {I J : Type} [Fintype I] [Fintype J]
    (s : Patch) {d : V 4 → ℝ} (hd : CubeCut d)
    {f : ESU → Matrix J I ℂ} (hp : Per f) (hf : MemLp f ⊤ cylVol)
    {g : V 4 → Matrix J I ℂ} (ht : TPer g) (hg : MemLp g ⊤ tvol)
    (he : ∀ x, d x ≠ 0 → f (s.pt x) = g x) :
    s.pull d ⊚ matrixOp f = torMatrixOp g ⊚ s.pull d

namespace Patch
export LocalSobTemporal (mbd_pull_temp omb_pull_temp omb_push_temp comm_matrix)
end Patch

class LocalSobMatrix : Prop where
  torMatrixOp_rep {n : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : FSeq n I} {f}
    (hf : TorRep u f) {g : V n → Matrix J I ℂ} (hp : TPer g) (hg : MemLp g ⊤ tvol) :
    TorRep ((torMatrixOp g) u) (fun x => g x *ᵥ f x)
  mmaps_torMatrixOp {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {g : V n → Matrix J I ℂ} (hp : TPer g) (hg : MemLp g ⊤ tvol) :
    MMaps 1 1 (torMatrixOp g)
  dag_torMatrixOp {n : ℕ} {I J : Type} (g : V n → Matrix J I ℂ) :
    (torMatrixOp g)† = torMatrixOp (fun x => (g x)ᴴ)
  dag_torScalarOp {n : ℕ} {I : Type} (g : V n → ℂ) :
    (torScalarOp (I := I) g)† = torScalarOp (star g)
  dag_torDiffOp {n : ℕ} {I : Type} (i : Fin n) :
    (torDiffOp (I := I) i)† = -torDiffOp i

export LocalSobMatrix (torMatrixOp_rep mmaps_torMatrixOp dag_torMatrixOp dag_torScalarOp
  dag_torDiffOp)

/-! ## Vector fields and momenta -/

/-- Smooth coefficient on the local torus in the same nonstandard sense as
`Coeff`. -/
structure TorCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (A : Hy ℝ) (f : Hy (V n → E)) : Prop where
  per : Ev (TPer f)
  jet (x : Hy (V n)) : AllJetAt b A f x

theorem TorCoeff.cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {A : Hy ℝ} {f : Hy (V n → E)}
    (hf : TorCoeff b A f) (k : ℕ) : Ev (ContDiff ℝ k f) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun x => (hf.jet x k).cd

/-- Torus momentum. -/
def torMomOp (w : V n → V n) : MatOp (Λ n × I) (Λ n × I) :=
  let D := ∑ j, torScalarOp (I := I) (fun x => w x j) ⊚ torDiffOp j
  (-Complex.I / 2) • (D - D†)

def bumpDir (w : V n → V n) (d : V n → ℝ) (x : V n) : ℝ :=
  ∑ j, w x j * pd j d x

namespace Patch

def coeffTor {E : Type} [SMul ℝ E] (s : Patch) (d : V 4 → ℝ) (f : ESU → E) (x : V 4) : E :=
  let y := intoCube x
  d y • f (s.pt y)

def vectorTor (s : Patch) (d : V 4 → ℝ) (v : ESU → V 4) (x : V 4) : V 4 :=
  let y := intoCube x
  d y • ((s.freq y)ᵀ *ᵥ v (s.pt y))

def vectorCyl [Period] (s : Patch) (d : V 4 → ℝ) (w : V 4 → V 4) (p : ESU) : V 4 :=
  s.weight d p • ((s.cot (s.focus p))ᵀ *ᵥ w (s.focus p))

end Patch

class LocalSobVector : Prop where
  /-- Exact chart covariance of momenta (plus derivative of the cutoff). -/
  mom_pull [Period] {I : Type} [Fintype I] (s : Patch) {d : V 4 → ℝ}
    (hs : InCube d) (hd : ContDiff ℝ 1 d)
    {v : ESU → V 4} (hp : Per v) (hv : Continuous v)
    {w : V 4 → V 4} (ht : TPer w) (hw : Continuous w)
    (he : ∀ x, d x ≠ 0 → w x = (s.freq x)ᵀ *ᵥ v (s.pt x)) :
    s.pull (I := I) d ⊚ momOp v =
      torMomOp w ⊚ s.pull d + Complex.I • s.pull (bumpDir w d)

  coeffTor_pt {E : Type} [SMul ℝ E] (s : Patch) (d : V 4 → ℝ) (f : ESU → E)
    {x} (hx : ‖x‖ ≤ 25/64) : s.coeffTor d f x = d x • f (s.pt x)
  vectorTor_pt (s : Patch) (d : V 4 → ℝ) (v : ESU → V 4)
    {x} (hx : ‖x‖ ≤ 25/64) :
    s.vectorTor d v x = d x • ((s.freq x)ᵀ *ᵥ v (s.pt x))
  vectorCyl_pt [Period] (s : Patch) (d : V 4 → ℝ) (w : V 4 → V 4)
    {x} (hx : ‖x‖ ≤ 25/64) :
    (s.freq x)ᵀ *ᵥ s.vectorCyl d w (s.pt x) = d x • w x

  tangent_vectorTor (s : Patch) (d : V 4 → ℝ) {v : ESU → V 4} (hv : IsTangent v)
    (x : V 4) (hx : x 3 = 0) : s.vectorTor d v x 3 = 0
  tangent_vectorCyl [Period] (s : Patch) (d : V 4 → ℝ) {w : V 4 → V 4}
    (hw : ∀ x : V 4, x 3 = 0 → w x 3 = 0) : IsTangent (s.vectorCyl d w)

  torCoeff_coeffTor [HPeriod] {b : Budget} {A B : Hy ℝ}
    (s : Hy Patch) {d : Hy (V 4 → ℝ)} (hd : Bump b A d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ESU → E)} (hf : Coeff b B f) :
    TorCoeff b (A*B) (s.coeffTor d f)
  torCoeff_vectorTor [HPeriod] {b : Budget} {A B : Hy ℝ}
    (s : Hy Patch) {d : Hy (V 4 → ℝ)} (hd : Bump b A d)
    {v : Hy (ESU → V 4)} (hv : Coeff b B v) :
    TorCoeff b (A*B) (s.vectorTor d v)
  coeff_vectorCyl [HPeriod] {b : Budget} {A B : Hy ℝ}
    (s : Hy Patch) {d : Hy (V 4 → ℝ)} (hd : Bump b A d)
    {w : Hy (V 4 → V 4)}
    (hw : ∀ x : Hy (V 4), Ev (‖x‖ ≤ 25/64) → AllJetAt b B w x) :
    Coeff b (A*B) (s.vectorCyl d w)

  torCoeff_of_local {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {A B : Hy ℝ} {d : Hy (V n → ℝ)} (hd : Bump b A d)
    {f : Hy (V n → E)}
    (hf : ∀ x : Hy (V n), Ev (‖x‖ ≤ 25/64) → AllJetAt b B f x) :
    TorCoeff b (A*B) (fun x => d (intoCube x) • f (intoCube x))

  bump_bumpDir {n : ℕ} {b : Budget} {A B : Hy ℝ}
    {d : Hy (V n → ℝ)} (hd : Bump b A d)
    {w : Hy (V n → V n)} (hw : TorCoeff b B w) :
    Bump b (A*B) (bumpDir w d)

namespace Patch
export LocalSobVector (mom_pull coeffTor_pt vectorTor_pt vectorCyl_pt tangent_vectorTor
  tangent_vectorCyl torCoeff_coeffTor torCoeff_vectorTor coeff_vectorCyl torCoeff_of_local
  bump_bumpDir)
end Patch

/-! ## Square summation (cylinder) -/

/-- Localize into all patches of the mesh simultaneously.
The cutoff in each patch may be chosen separately. -/
def meshPull [Period] (d : Pane × Bool → V 4 → ℝ) :
    MatOp (CIdx × I) ((Λ 4 × I) × (Pane × Bool)) :=
  ⟨fun x k => ((meshChart x.2).pull (d x.2)).get x.1 k⟩

class LocalSobMesh : Prop where
  mbd_meshPull {I : Type} [Fintype I] (r : ℝ) (k : ℕ) (hk : |r| ≤ k) :
    ∃ C : ℝ, ∀ [Period] (d : Pane × Bool → V 4 → ℝ) (A : ℝ),
      (∀ i, InCube (d i) ∧ ContDiff ℝ k (d i) ∧ ∀ x, jnorm k (d i) x ≤ A) →
      MBd (full r) (vsob r).fiber (meshPull (I := I) d) (C * A)
  omb_meshPull [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ}
    {d : [UIdx] → Pane × Bool → V 4 → ℝ}
    (hd : ∀ i : [UIdx] → Pane × Bool, Bump b A (d i)) (r : ℝ) :
    OMB b (full r) (vsob r).fiber (meshPull (I := I) d) A

  omb_mesh_sum [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A B C : Hy ℝ} {r s : ℝ}
    {d e : [UIdx] → Pane × Bool → V 4 → ℝ}
    {Y : [UIdx] → Pane × Bool → MatOp (Λ 4 × I) (Λ 4 × J)}
    (hd : ∀ i : [UIdx] → Pane × Bool, Bump b A (d i))
    (he : ∀ i : [UIdx] → Pane × Bool, Bump b C (e i))
    (hy : ∀ i : [UIdx] → Pane × Bool,
      OMB b (vsob r) (vsob s) (Y i) B) :
    OMB b (full r) (full s)
      (∑ i, ((meshChart i).pull (d i))† ⊚ Y i ⊚ (meshChart i).pull (e i))
      (A * B * C)

  omb_mesh_sum_sum [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A B C : Hy ℝ} {r s : ℝ}
    {d e : [UIdx] → Pane × Bool → V 4 → ℝ}
    {Y : [UIdx] → Pane × Bool → Pane × Bool → MatOp (Λ 4 × I) (Λ 4 × J)}
    (hd : ∀ i : [UIdx] → Pane × Bool, Bump b A (d i))
    (he : ∀ i : [UIdx] → Pane × Bool, Bump b C (e i))
    (hy : ∀ i j : [UIdx] → Pane × Bool,
      OMB b (vsob r) (vsob s) (Y i j) (B / (1 + arc (mark i.1) (mark j.1)) ^ 2)) :
    OMB b (full r) (full s)
      (∑ i, ∑ j, ((meshChart i).pull (d i))† ⊚ Y i j ⊚ (meshChart j).pull (e j))
      (A * B * C)

  omb_meshPull_temp [HPeriod] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ}
    {d : [UIdx] → Pane × Bool → V 4 → ℝ}
    (hd : ∀ i : [UIdx] → Pane × Bool, Bump b A (d i)) (r : ℝ) :
    OMB b (temp r) (torTemp r).fiber (meshPull (I := I) d) A

export LocalSobMesh (mbd_meshPull omb_meshPull omb_mesh_sum omb_mesh_sum_sum omb_meshPull_temp)

/-- Localization, Sobolev bounds, and torus-patch algebra. -/
class LocalSobAPI : Prop where
  toLocalSobRep : LocalSobRep
  toLocalSobPhysSPatch : LocalSobPhysSPatch
  toLocalSobPhysPatch : LocalSobPhysPatch
  toLocalSobDiffSPatch : LocalSobDiffSPatch
  toLocalSobDiffPatch : LocalSobDiffPatch
  toLocalSobBdSPatch : LocalSobBdSPatch
  toLocalSobBdPatch : LocalSobBdPatch
  toLocalSobTemporal : LocalSobTemporal
  toLocalSobMatrix : LocalSobMatrix
  toLocalSobVector : LocalSobVector
  toLocalSobMesh : LocalSobMesh

attribute [instance]
  LocalSobAPI.toLocalSobRep
  LocalSobAPI.toLocalSobPhysSPatch
  LocalSobAPI.toLocalSobPhysPatch
  LocalSobAPI.toLocalSobDiffSPatch
  LocalSobAPI.toLocalSobDiffPatch
  LocalSobAPI.toLocalSobBdSPatch
  LocalSobAPI.toLocalSobBdPatch
  LocalSobAPI.toLocalSobTemporal
  LocalSobAPI.toLocalSobMatrix
  LocalSobAPI.toLocalSobVector
  LocalSobAPI.toLocalSobMesh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
