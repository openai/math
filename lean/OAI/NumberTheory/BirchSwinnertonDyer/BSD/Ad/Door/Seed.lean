module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lantern.Lucent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Plume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System.SystemCusp

/-!
# Seeds for arithmetic gates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open BSD.Common.TruncPath Matrix Filter Topology VHS

section Blocks
variable {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*} {R : Type*}

variable [∀ i, Fintype (J i)]

lemma block_vec [Semiring R] {K : I → Type*}
    (A : ∀ i, Matrix (K i) (J i) R) (x : Sigma J → R) (i : I) (j : K i) :
    (blockDiagonal' A *ᵥ x) ⟨i,j⟩ = (A i *ᵥ fun k => x ⟨i,k⟩) j := by
  unfold mulVec dotProduct
  rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [blockDiagonal'_apply_eq]
  · intro i' _ h
    simp [blockDiagonal'_apply_ne _ _ _ h.symm]

lemma vec_block [Semiring R] {K : I → Type*}
    (A : ∀ i, Matrix (J i) (K i) R) (x : Sigma J → R) (i : I) (j : K i) :
    (x ᵥ* blockDiagonal' A) ⟨i,j⟩ = ((fun k => x ⟨i,k⟩) ᵥ* A i) j := by
  unfold vecMul dotProduct
  rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [blockDiagonal'_apply_eq]
  · intro i' _ h
    simp [blockDiagonal'_apply_ne _ _ _ h]

variable [∀ i, DecidableEq (J i)]

lemma block_unit [Semiring R] {A : ∀ i, Matrix (J i) (J i) R} (h : ∀ i, IsUnit (A i)) :
    IsUnit (blockDiagonal' A) := by
  choose B hb hb' using fun i => isUnit_iff_exists.mp (h i)
  have : IsUnit A := isUnit_iff_exists.mpr ⟨B, funext hb, funext hb'⟩
  exact this.map (blockDiagonal'RingHom J R)

lemma block_inv [CommRing R] {A : ∀ i, Matrix (J i) (J i) R} (h : ∀ i, IsUnit (A i)) :
    (blockDiagonal' A)⁻¹ = blockDiagonal' fun i => (A i)⁻¹ := by
  apply inv_eq_left_inv
  rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
  exact congrArg _ (funext fun i => nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (h i)))

def blockHom [Semiring R] {S : Type*} [Monoid S] (f : ∀ i, S →* Matrix (J i) (J i) R) :
    S →* Matrix (Sigma J) (Sigma J) R :=
  (blockDiagonal'RingHom J R).toMonoidHom.comp (.pi f)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
def blockFil (F : ∀ i, Fil (J i)) : Fil (Sigma J) :=
  fun p => {
    carrier := {x | ∀ i, (fun j => x ⟨i,j⟩) ∈ F i p}
    zero_mem' := fun _ => Submodule.zero_mem _
    add_mem' := fun hx hy i => Submodule.add_mem _ (hx i) (hy i)
    smul_mem' := fun c _ hx i => Submodule.smul_mem _ c (hx i) }

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
lemma mem_blockFil {F : ∀ i, Fil (J i)} {p : ℤ} {x : Sigma J → ℂ} :
    x ∈ blockFil F p ↔ ∀ i, (fun j => x ⟨i,j⟩) ∈ F i p := .rfl

end Blocks


lemma Tip.plot {U : Set ℂ} (t : Tip U) {z : ℂ} (hz : t.floor < z.im) :
    PlotAt t.mark z where
  continuous := (t.open_half.eventually_mem hz).mono fun _ => t.continuousAt_mark
  analytic := (analyticAt_qexp z).congr ((t.open_half.eventually_mem hz).mono
    fun _ h => (t.proj_mark h).symm)

lemma Tip.plot_loc {U : Set ℂ} (t : Tip U) (q : Quill) :
    ∀ᶠ z in high, PlotAt (t.mark ∘ q.loc) z := by
  filter_upwards [q.loc_high.eventually (high_im t.floor), q.analytic_loc] with z hz ha
  exact ⟨((ha.continuousAt.eventually (t.plot hz).continuous).and ha.eventually_analyticAt).mono
    fun _ h => h.1.comp h.2.continuousAt, (t.plot hz).analytic.comp ha⟩

/-- Arithmetic variant of one Ad block. The arithmetic uses Track (= a
π₁ relative to representable Webs of the punctured base), hidden in
`Lantern`. Coordinates are Betti integral at `t.base`; the path `a`
specifies coordinates at the auxiliary fiber. Loop multiplication is travel
order, and `M` acts by *inverse* transport. `gal` is tangential action at
zero; Galois actions are forward as usual.

An additional generation property `Generates` is required for final use,
not for manipulating e.g. tensor experiments en route. -/
structure Seed (L : Latch) (t : Tip L.U) (a : Arc t.base L.one)
    (ι : Type) [Fintype ι] [DecidableEq ι] extends VHS.System ι t.base where
  gal : L.G →* Matrix ι ι ℤ_[2]
  auxGal : L.G →* Matrix ι ι ℤ_[2]
  arith : Lantern L t a M gal auxGal

namespace Seed
variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
  {ι : Type} [Fintype ι] [DecidableEq ι] (s : Seed L t a ι)

lemma cont_gal : Continuous s.gal := s.arith.continuous.1
lemma cont_auxGal : Continuous s.auxGal := s.arith.continuous.2

def Generates : Prop :=
  ∃ v : ι → ℤ, (fun i => (v i : ℂ)) ∈ s.F ⟨_,a⟩ 0 ∧
    (∀ᶠ g in 𝓝 (1 : L.G), s.auxGal g *ᵥ (fun i => (v i : ℤ_[2])) = (fun i => (v i : ℤ_[2]))) ∧
    Submodule.span ℚ (Set.range fun γ => fun i => ((s.M γ *ᵥ v) i : ℚ)) = ⊤

lemma cusp : Cusp s.w s.BC (s.MC t.turn) (s.F ∘ t.mark) :=
  s.toSystem.cusp ((high_im _).mono fun _ => t.plot)
    ((high_im _).mono fun _ => t.mark_add_one)

/-- Limit flag at the tip. -/
def limit : Fil ι :=
  limitFil s.w (s.MC t.turn) (s.F ∘ t.mark)

lemma cusp_loc (q : Quill) :
    Cusp s.w s.BC (s.MC t.turn) (s.F ∘ t.mark ∘ q.loc) := by
  apply s.toSystem.cusp (t.plot_loc q)
  filter_upwards [q.loc_high.eventually (high_im t.floor)] with z hz
  simp only [Function.comp_apply,q.loc_add_one,t.mark_add_one hz]

end Seed

/-- A batch of generating seeds on common base. -/
structure Batch (L : Latch) (t : Tip L.U) (a : Arc t.base L.one) where
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  ι : J → Type
  [finι : ∀ j, Fintype (ι j)]
  [decι : ∀ j, DecidableEq (ι j)]
  seed : ∀ j, Seed L t a (ι j)
  generates : ∀ j, (seed j).Generates

namespace Batch
variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one} (b : Batch L t a)

attribute [instance] fin dec finι decι

abbrev I := Sigma b.ι

def gal : L.G →* Matrix b.I b.I ℤ_[2] :=
  blockHom fun j => (b.seed j).gal

def M : (b.J → Loop t.base) →* Matrix b.I b.I ℤ :=
  blockHom fun j => (b.seed j).M.comp (Pi.evalMonoidHom _ j)

def mon : Matrix b.I b.I ℤ :=
  b.M (fun _ => t.turn)

lemma gal_apply (g : L.G) :
    b.gal g = blockDiagonal' (fun j => (b.seed j).gal g) := rfl

lemma cont_gal : Continuous b.gal :=
  (continuous_pi fun j => (b.seed j).cont_gal).matrix_blockDiagonal'

lemma M_apply (γ : b.J → Loop t.base) :
    b.M γ = blockDiagonal' (fun j => (b.seed j).M (γ j)) := rfl

lemma mon_apply :
    b.mon = blockDiagonal' (fun j => (b.seed j).M t.turn) := rfl

lemma mon_unit : IsUnit b.mon :=
  (Group.isUnit (fun _ : b.J => t.turn)).map b.M

def w (i : b.I) : ℤ := (b.seed i.1).w i.2

def BC : Matrix b.I b.I ℂ := blockDiagonal' fun j => (b.seed j).BC

abbrev monC : Matrix b.I b.I ℂ := extendMat ℂ b.mon
abbrev MC (γ : b.J → Loop t.base) : Matrix b.I b.I ℂ := extendMat ℂ (b.M γ)

lemma MC_apply (γ : b.J → Loop t.base) :
    b.MC γ = blockDiagonal' (fun j => (b.seed j).MC (γ j)) :=
  blockDiagonal'_map _ (algebraMap ℤ ℂ) (map_zero _)

lemma monC_apply : b.monC = blockDiagonal' (fun j => (b.seed j).MC t.turn) :=
  b.MC_apply _

def F (u : b.J → Univ t.base) : Fil b.I :=
  blockFil fun j => (b.seed j).F (u j)

def limit : Fil b.I :=
  blockFil fun j => (b.seed j).limit

def g (u : b.J → Univ t.base) : Matrix b.I b.I ℂ :=
  blockDiagonal' fun j => (b.seed j).frame (u j)

lemma unit_g (u : b.J → Univ t.base) : IsUnit (b.g u) :=
  block_unit fun j => ((b.seed j).ortho _).isUnit

def points (q : b.J → Quill) (z : ℂ) (j : b.J) : Univ t.base :=
  t.mark ((q j).loc z)

def frame (q : b.J → Quill) (z : ℂ) := b.g (b.points q z)

lemma unit_frame (q : b.J → Quill) (z : ℂ) : IsUnit (b.frame q z) := b.unit_g _

lemma points_add_int (q : b.J → Quill) :
    ∀ᶠ z in high, ∀ n : ℤ,
      b.points q (z+n) = (fun _ : b.J => t.turn ^ n) • b.points q z := by
  filter_upwards [eventually_all.mpr fun j => (q j).loc_high.eventually (high_im t.floor)] with z hz
  intro n
  funext j
  rw [points,Quill.loc_add_int,t.mark_add_int (hz j)]
  rfl

end Batch

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
