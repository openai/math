module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Frame
public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
import all OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence Tensor WireGeometry Schanuel TensorPrice Cube.Geodesic
open Filter Topology

variable {S : Type} [Laws] (p : Price ℚ S)

local instance : Geometry ℚ := geometry (Rat.castHom ℂ)

lemma wl : WireLaws p.d := Geometry.wirelaws p

lemma d_comm (x y : S) : p.d x y = p.d y x := (wl p).comm x y

lemma d_self (x : S) : p.d x x = 0 := (wl p).self x

lemma d_tri (x y z : S) : p.d x z ≤ p.d x y + p.d y z := (wl p).triangle x y z

lemma d_nn (x y : S) : 0 ≤ p.d x y := by
  linarith [d_tri p x y x, d_comm p x y, d_self p x]

lemma d_rect (x y z w : S) :
    p.d x w ≤ p.d x y + p.d y z + p.d z w := by
  linarith [d_tri p x z w, d_tri p x y z]

/-- CAT inequality for a site on a segment, as seen from `z`. -/
lemma d_cmp {a b c : S} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : Between p.d a b c t) (z : S) :
    p.d c z ^ 2 ≤ (1 - t) * p.d a z ^ 2 + t * p.d b z ^ 2 - t * (1 - t) * p.d a b ^ 2 := by
  let q : Price ℚ (Fin 4) := p.pull ![a, b, c, z]
  simpa [q] using (family ℚ).cat (d := q.d) ⟨q, rfl⟩ ht (x := 0) (y := 1) (o := 2)
    (by simpa [q, Between] using h) 3

lemma d_mid {a b c : S} (h : Between p.d a b c (1 / 2)) (z : S) :
    4 * p.d c z ^ 2 + p.d a b ^ 2 ≤ 2 * (p.d a z ^ 2 + p.d b z ^ 2) := by
  linarith [d_cmp p (by constructor <;> norm_num) h z]

/-- Quadruple inequality: sum of squared diagonals ≤ sum of squared sides (via adding a
midpoint). -/
lemma d_quad (a b c d : S) :
    p.d a b ^ 2 + p.d c d ^ 2 ≤
      p.d a c ^ 2 + p.d b c ^ 2 + p.d b d ^ 2 + p.d a d ^ 2 := by
  let r : Price ℚ (Fin 4) := p.pull ![a, b, c, d]
  obtain ⟨q, e, h⟩ := addSite r 0 1 (t := 1 / 2) (by constructor <;> norm_num)
  have s : (q.pull some).d 0 1 ^ 2 + (q.pull some).d 2 3 ^ 2 ≤
      (q.pull some).d 0 2 ^ 2 + (q.pull some).d 1 2 ^ 2 +
      (q.pull some).d 1 3 ^ 2 + (q.pull some).d 0 3 ^ 2 := by
    simp only [Price.d_pull]
    have t := pow_le_pow_left₀ (d_nn q _ _) (d_tri q (some 2) none (some 3)) 2
    rw [d_comm q _ none] at t
    linarith [d_mid q h (some 2), d_mid q h (some 3),
      sq_nonneg (q.d none (some 2) - q.d none (some 3))]
  rw [e] at s
  simpa [r] using s

omit [Laws] in
/-- No extra constraints in the wire family. -/
def free (F : Family) : Constraint F Empty where
  holds _ := F.good
  closed _ := F.closed _
  pull f _ h := F.pull h f
  good := id
  insert := F.insert

/-- Extending wire distances through a Euclidean placement, via the `Kirsz` file (`import all`
to access the `extend` proof). -/
lemma kirsz [Finite S] [Nonempty S] {T E : Type} [Finite T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : T → E) (i : S → T) (inj : Function.Injective i)
    (h : ∀ a b, p.d a b ≤ dist (f (i a)) (f (i b))) :
    ∃ q : Price ℚ T, (∀ a b, q.d (i a) (i b) = p.d a b) ∧
      ∀ a b, q.d a b ≤ dist (f a) (f b) := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite T
  have := Nonempty.map i inferInstance
  obtain ⟨_, ⟨q, rfl⟩, h', cap⟩ :=
    WireGeometry.extend (free (family ℚ)) f (d := p.d) (i := Empty.elim) ⟨p, rfl⟩ i inj h
  exact ⟨q, congrFun₂ h', cap⟩

/-- Pointwise ultralimits of bounded wire distances via properness. -/
lemma ultralimit [Nonempty S] {ι : Type} (U : Ultrafilter ι) (P : ι → Price ℚ S)
    (bdd : ∀ a b, ∃ c, ∀ᶠ i in U, (P i).d a b ≤ c) :
    ∃ q : Price ℚ S, ∀ a b, Tendsto (fun i => (P i).d a b) U (𝓝 (q.d a b)) := by
  have h a b : ∃ d, Tendsto (fun i => (P i).d a b) U (𝓝 d) := by
    obtain ⟨c, bnd⟩ := bdd a b
    obtain ⟨d, _, lim⟩ := isCompact_Icc (a := 0) (b := c) |>.ultrafilter_le_nhds
      (U.map fun i => (P i).d a b)
      (le_principal_iff.mpr (show ∀ᶠ i in U, (P i).d a b ∈ Set.Icc 0 c from
        bnd.mono fun i hi => ⟨d_nn _ _ _, hi⟩))
    exact ⟨_, lim⟩
  choose d lim using h
  have t : Tendsto (fun i => (P i).d) U (𝓝 d) :=
    tendsto_pi_nhds.mpr (fun a => tendsto_pi_nhds.mpr (lim a))
  obtain ⟨q, rfl⟩ := proper (K := ℚ) |>.isClosed_range.mem_of_tendsto t
    (.of_forall fun i => ⟨P i, rfl⟩)
  exact ⟨q, lim⟩

end OAI.NumberTheory.HeckeWeil.Flats.Euc
