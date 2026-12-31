module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Child
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.DepthBalanceAndClock
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.StepCount
public import OAI.Analysis.AsymptoticField.ISum

/-!
# Scores: grid and book operations

* §Grid keys and waves: first some elementary facts about the
  `Lattice` (in particular its denominator `ν` is a unit).
  Then: retaining path regularity and joint near-internality on
  these waves (`Family`, `AtomArray.sound`). This is why we can
  use Cartesian sums and concatenate books with the expected
  effect on delivery: not automatic for arbitrary summands since
  `isum` goes out to `cInt`.

* §Packing pulse scores: book and grid API including these sum
  formulas; `Receipt` for programs contributing a specified
  summand of the stress while respecting tilt reserves.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

section Keys

/-!
## Grid keys and waves

Includes the joint near-internality check for any valid response family,
so lists can be summed and unpacked.
-/

variable [Scale]

namespace Lattice

def lo (l : Lattice) := -2 * l.m
def hi (l : Lattice) := 2 * l.m
def step (l : Lattice) := l.m⁻¹

/-- Actual tangent slope. -/
def b (l : Lattice) (j : 𝓡) := (j / l.m) / l.ν j

/-- Axial tilt of normal after renormalizing the transverse component. -/
def angle (l : Lattice) (j : 𝓡) := l.α / l.ν j

variable {R : GramTriple}

theorem wave_x (l : Lattice) (h : R.Valid) (j c : 𝓡) :
    l.wave R j c ⬝ᵥ R.x = -(j / l.m) := by
  simp [wave, add_dotProduct, sub_dotProduct, smul_dotProduct, h.kx_x, R.ky_x, R.kd_x]

theorem wave_y (l : Lattice) (h : R.Valid) (j c : 𝓡) :
    l.wave R j c ⬝ᵥ R.y = l.ν j := by
  simp [wave, add_dotProduct, sub_dotProduct, smul_dotProduct,
    R.kx_y, h.ky_y, R.kd_y, ν, mul_comm (j / l.m)]

theorem wave_d (l : Lattice) (h : R.Valid) (j c : 𝓡) :
    l.wave R j c ⬝ᵥ R.d = c * l.α := by
  simp [wave, add_dotProduct, sub_dotProduct, smul_dotProduct, R.kx_d, R.ky_d, h.kd_d]

theorem ν_zero (l : Lattice) : l.ν 0 = 1 := by simp [ν]
theorem b_zero (l : Lattice) : l.b 0 = 0 := by simp [b]

theorem ne_zero (l : Lattice) {j} (hv : l.ν j ≠ 0) (hr : R.Valid) (c) : l.wave R j c ≠ 0 :=
  fun e => hv (by rw [← wave_y _ hr j c, e, zero_dotProduct])

theorem tangent (l : Lattice) {j} (hv : l.ν j ≠ 0) (hr : R.Valid) (c) :
    l.wave R j c ⬝ᵥ (R.x + l.b j • R.y) = 0 := by
  rw [dotProduct_add, dotProduct_smul, wave_x _ hr, wave_y _ hr, smul_eq_mul, b,
    div_mul_cancel₀ _ hv, neg_add_cancel]

namespace Good

variable [p : Params] {l : Lattice} (h : l.Good) {j : 𝓡}
include h

theorem lo : l.lo ∈ cInt := cInt.mul_mem (cInt.neg_mem (ofNat_mem _ _)) h.integer
theorem hi : l.hi ∈ cInt := cInt.mul_mem (ofNat_mem _ _) h.integer

theorem zero : 0 ∈ l.keys :=
  ⟨cInt.zero_mem, mul_nonpos_of_nonpos_of_nonneg (by norm_num) h.pos.le,
    mul_nonneg (by norm_num) h.pos.le⟩

theorem m : l.m ∈ l.keys :=
  ⟨h.integer, h.zero.2.1.trans h.pos.le, by linarith [h.pos]⟩

theorem nonempty : l.lo ≤ l.hi := h.zero.2.1.trans h.zero.2.2

end Good

variable {l : Lattice} {j : 𝓡}

theorem key_norm (hj : j ∈ l.keys) : ‖j‖ ≤ ‖l.m‖ := by
  have he : |j| ≤ 2 * l.m := abs_le.mpr ⟨by rw [← neg_mul]; exact hj.2.1, hj.2.2⟩
  trop [norm_mono (abs_nonneg _) he]

theorem ratio (hj : j ∈ l.keys) : ‖j / l.m‖ ≤ 1 := by trop [key_norm hj]

namespace Good
variable [p : Params] [Separated p] (h : l.Good)
include h

theorem unit (hj : j ∈ l.keys) : ‖l.ν j‖ = 1 := by
  unfold ν
  trop [ratio hj, h.shift]

theorem ν_pos (hj : j ∈ l.keys) : 0 < l.ν j :=
  sub_pos.mpr (col_lt zero_le_one (by trop [ratio hj, h.shift]))

theorem b (hj : j ∈ l.keys) : ‖l.b j‖ ≤ 1 := by
  unfold Lattice.b
  trop [ratio hj, h.unit hj]

theorem angle (hj : j ∈ l.keys) : ‖l.angle j‖ = (cost 365)⁻¹ := by
  unfold Lattice.angle
  trop [h.tilt, h.unit hj]

theorem angle_pos (hj : j ∈ l.keys) : 0 < l.angle j := div_pos h.tilt_pos (h.ν_pos hj)

end Good

end Lattice

/-- Path with volume and regularity; iterate through flashes. -/
structure Span (U : Set 𝓡) (F : Path) : Prop where
  openness : IsOpen U
  ord : U.OrdConnected
  reg : RegularOn F U
  det : ∀ t ∈ U, (F t).det = 1

section
variable {U : Set 𝓡}

theorem Span.flash {F} (h : Span U F) (k g : AsymptoticVector3) : (Stroke.flash F k g).Good U :=
  Stroke.good_flash h.openness.uniqueDiffOn h.ord h.reg h.det k g

theorem child_span {s : Stroke} (ho : IsOpen U) (h : s.Good U) {a} (ha : a ∈ U) :
    Span U (s.child a) :=
  ⟨ho, h.ord, h.child_reg ha, fun _ ht => h.child_det ha ht⟩

theorem nonzero_K {s : Stroke} (h : s.Good U) (hk : s.k ≠ 0) {t} (ht : t ∈ U) :
    s.K t ≠ 0 :=
  fun e => hk (by rw [← Stroke.trans_K (h.det _ ht), e, mulVec_zero])

theorem Scene.Good.span [Params] {s : Scene} (h : s.Good) {x} (hx : x ∈ s.run.Ω) :
    Span s.run.U (s.path x) :=
  ⟨h.run.openness, h.run.ord, (h.regular hx).1, h.det _ hx⟩

end

namespace Family

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {D : Set X} {U : Set 𝓡}

/-- Jointly near-internal family of paths. -/
structure Bundle (D : Set X) (U : Set 𝓡) (F : X → Path) : Prop where
  span : ∀ x ∈ D, Span U (F x)
  ni : NearlyInternalOn (fun p => F p.1 p.2) (D ×ˢ U)

/-- Bundle of strokes and joint near-internality. -/
structure Staff (D : Set X) (U : Set 𝓡) (s : X → Stroke) : Prop where
  good : ∀ x ∈ D, (s x).Good U
  F : Bundle D U (fun x => (s x).F)
  k : NearlyInternalOn (fun p => (s p.1).k) (D ×ˢ U)
  K : NearlyInternalOn (fun p => (s p.1).K p.2) (D ×ˢ U)
  L : NearlyInternalOn (fun p => (s p.1).L p.2) (D ×ˢ U)
  n : NearlyInternalOn (fun p => (s p.1).n p.2) (D ×ˢ U)

theorem Bundle.staff {F} (h : Bundle D U F)
    {k g : X → AsymptoticVector3} (hk : NearlyInternalOn k D)
      (hg : NearlyInternalOn g D) (hn : ∀ x ∈ D, k x ≠ 0) :
    Staff D U (fun x => Stroke.flash (F x) (k x) (g x)) := by
  let s x := Stroke.flash (F x) (k x) (g x)
  have hs x (hx : x ∈ D) : (s x).Good U := (h.span x hx).flash _ _
  have hi := h.ni.matInv (fun p hp => ne_zero_of_eq_one ((h.span _ hp.1).det _ hp.2))
  have hk' : NearlyInternalOn (fun p => (s p.1).K p.2) (D ×ˢ U) := hi.transpose.mulVec hk.liftLeft
  have hc := (hk'.dot hk').inv (fun p hp =>
    (asymptoticVector_dot_self_pos (nonzero_K (hs _ hp.1) (hn _ hp.1) hp.2)).ne')
  have hl : NearlyInternalOn (fun p => (s p.1).L p.2) (D ×ˢ U) :=
    (hi.matMul ((NearlyInternalOn.const _).sub (hc.smul (hk'.vecMulVec hk')))).matMul hi.transpose
  exact ⟨hs, h, hk.liftLeft, hk', hl, hl.mulVec hg.liftLeft⟩

namespace Staff

variable {s : X → Stroke} (h : Staff D U s) {a : 𝓡}
include h

theorem N : NearlyInternalOn (fun p => (s p.1).N p.2) (D ×ˢ U) := h.F.ni.mulVec h.n

private theorem prim (ha : a ∈ U) {f : X → 𝓡 → AsymptoticVector3}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (D ×ˢ U)) :
    NearlyInternalOn (fun p => intervalIntegral a p.2 (f p.1)) (D ×ˢ U) :=
  NearlyInternalOn.ci (hf.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
    (fun _ hp => ⟨hp.1.1, (h.good _ hp.1.1).ord.uIcc_subset ha hp.1.2 hp.2⟩))
    (.const _) NearlyInternalOn.id.snd

theorem child (ha : a ∈ U) : Bundle D U (fun x => (s x).child a) where
  span x hx := child_span (h.F.span _ hx).openness (h.good x hx) ha
  ni := h.F.ni.matMul ((NearlyInternalOn.const _).add
    ((h.prim ha (f := fun x => (s x).n) h.n).vecMulVec h.k))

variable {f : X → Path}

theorem column (hf : NearlyInternalOn (fun p => f p.1 p.2) (D ×ˢ U)) :
    NearlyInternalOn (fun p => (s p.1).column (f p.1) p.2) (D ×ˢ U) :=
  h.F.ni.transpose.mulVec (hf.mulVec h.K)

theorem feed (ha : a ∈ U) (hf : NearlyInternalOn (fun p => f p.1 p.2) (D ×ˢ U)) :
    NearlyInternalOn (fun p => (s p.1).feed a (f p.1) p.2) (D ×ˢ U) :=
  h.prim ha (f := fun x => (s x).column (f x)) (h.column (f := f) hf)

theorem pass (ha : a ∈ U) (hf : NearlyInternalOn (fun p => f p.1 p.2) (D ×ˢ U)) :
    NearlyInternalOn (fun p => (s p.1).pass a (f p.1) p.2) (D ×ˢ U) :=
  let hp := h.F.ni.mulVec (h.L.mulVec (h.feed ha (f := f) hf))
  hf.add ((h.N.vecMulVec hp).add (hp.vecMulVec h.N))

end Staff

variable {R : X → GramTriple}

theorem Ω (hr : NearlyInternalOn R D) : NearlyInternalOn (fun x => (R x).Ω) D :=
  hr.fst.fst.dot (hr.fst.snd.cross hr.snd)

theorem kx (hr : NearlyInternalOn R D) : NearlyInternalOn (fun x => (R x).kx) D :=
  (Ω hr).smul (hr.fst.snd.cross hr.snd)

theorem ky (hr : NearlyInternalOn R D) : NearlyInternalOn (fun x => (R x).ky) D :=
  (Ω hr).smul (hr.snd.cross hr.fst.fst)

theorem kd (hr : NearlyInternalOn R D) : NearlyInternalOn (fun x => (R x).kd) D :=
  (Ω hr).smul (hr.fst.fst.cross hr.fst.snd)

/-- A family of stress recipes with good internality on any good family of paths.
`prepend` prepends a flash, changing both path and stress. -/
def Plays (D : Set X) (U : Set 𝓡) (P : X → Path → Path) : Prop :=
  ∀ F, Bundle D U F → NearlyInternalOn (fun p => P p.1 (F p.1) p.2) (D ×ˢ U)

variable (l : Lattice) {j : X → 𝓡}

theorem wave (hr : NearlyInternalOn R D) (hj : NearlyInternalOn j D)
    {c} (hc : NearlyInternalOn c D) : NearlyInternalOn (fun x => l.wave (R x) (j x) (c x)) D :=
  ((ky hr).sub ((hj.div_const l.m).smul
    ((kx hr).add ((NearlyInternalOn.const _).smul (ky hr))))).add
      ((hc.mul (.const _)).smul (kd hr))

theorem ν (hj : NearlyInternalOn j D) : NearlyInternalOn (fun x => l.ν (j x)) D :=
  (NearlyInternalOn.const _).sub ((NearlyInternalOn.const _).mul (hj.div_const l.m))

variable {l} [p : Params] [Separated p] (hl : l.Good)
  (hr : NearlyInternalOn R D) (hv : ∀ x ∈ D, (R x).Valid)
include hl hr hv

theorem probe_plays (hj : NearlyInternalOn j D) (hk : MapsTo j D l.keys)
    {c} (hc : NearlyInternalOn c D) :
    Plays D U (fun x => probe l (R x) (j x) (c x)) := by
  intro F hf
  have n := (hf.staff (wave l hr hj hc) (kx hr)
    (fun x hx => l.ne_zero (hl.ν_pos (hk hx)).ne' (hv x hx) _)).N
  exact n.vecMulVec n

theorem prepend {a w} (ha : a ∈ U) (hj : NearlyInternalOn j D) (hk : MapsTo j D l.keys)
    (hw : NearlyInternalOn w D) {P} (hp : Plays D U P) :
    Plays D U (fun x => thenProbe l (R x) a (j x) (w x) (P x)) := by
  intro F hf
  let s x := Stroke.flash (F x) (l.wave (R x) (j x) 0)
    ((w x / l.ν (j x)) • (R x).kx)
  have h : Staff D U s :=
    hf.staff (wave l hr hj (.const 0))
      ((hw.div (ν l hj) (fun _ hx => (hl.ν_pos (hk hx)).ne')).smul (kx hr))
      (fun x hx => l.ne_zero (hl.ν_pos (hk hx)).ne' (hv x hx) _)
  exact h.pass ha (f := fun x => P x ((s x).child a))
    (hp _ (h.child ha))

end Family

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]

/-- Response to one atom (before multiplying by its weight). -/
def Scene.sound (s : Scene) (l : Lattice) (a : Atom) (p : 𝓡 × AsymptoticVector3) :=
  a.response l p.2 (s.basis p.2) s.run.launch (s.path p.2) p.1

namespace AtomArray

variable {D : Set I} {Ω : Set AsymptoticVector3} {l : Lattice} {g : I → Atom}

theorem comp {J : Type} {J₀ : ℕ → Type} [Model J J₀] {E : Set J} {k : J → I}
    (h : AtomArray D Ω l g) (hn : NearlyInternalOn k E) (hm : MapsTo k E D) :
    AtomArray E Ω l (fun j => g (k j)) :=
  ⟨fun _ hj => h.atoms _ (hm hj), fun j => (h.key j).comp hn hm, fun j =>
    (h.rate j).comp (hn.liftLeft.prod NearlyInternalOn.id.snd)
      (fun _ hj => ⟨hm hj.1, hj.2⟩), h.probe.comp hn hm, h.tilt.comp hn hm⟩

variable [p : Params] [Separated p] {s : Scene}
variable (h : AtomArray D s.run.Ω l g) (hs : s.Good) (hl : l.Good)
include h hs hl

open Family

theorem sound : NearlyInternalOn (fun p => s.sound l (g p.1) p.2) (D ×ˢ (s.run.U ×ˢ s.run.Ω)) := by
  let E := D ×ˢ s.run.Ω
  have hr : NearlyInternalOn (fun p => s.basis p.2) E := hs.basis.ni.liftRight
  have hv : ∀ p ∈ E, (s.basis p.2).Valid := fun _ he => hs.valid he.2
  have step (j) {P} (hp : Plays E s.run.U P) :=
    Family.prepend hl hr hv hs.run.launch (h.key j).liftLeft
      (fun _ he => (h.atoms _ he.1).keys j) (h.rate j) hp
  have hp : Plays E s.run.U
      (fun p => (g p.1).response l p.2 (s.basis p.2) s.run.launch) := by
    have n := step 0 (step 1 (step 2 (step 3
      (Family.probe_plays hl hr hv h.probe.liftLeft
        (fun _ he => (h.atoms _ he.1).probe) h.tilt.liftLeft))))
    exact n
  obtain ⟨_, _, _, hf⟩ := hs.filed
  have bun : Bundle E s.run.U (fun p => s.path p.2) :=
    ⟨fun _ he => hs.span he.2, hf.ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd)
      (fun _ he => ⟨he.2, he.1.2⟩)⟩
  have n := (hp _ bun).comp (S := D ×ˢ (s.run.U ×ˢ s.run.Ω))
    ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.snd).prod NearlyInternalOn.id.snd.fst)
    (fun _ he => ⟨⟨he.1, he.2.2⟩, he.2.1⟩)
  exact n

theorem here {x t} (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U) :
    NearlyInternalOn (fun i => s.sound l (g i) (t, x)) D :=
  (h.sound hs hl).holdRight (y := (t, x)) ⟨ht, hx⟩

end AtomArray

end Keys

section Books

/-!
## Packing pulse scores

Append signed books; form rectangular books indexed by two iranges.
The family NI condition lets us compute delivery in these forms.
-/

variable [Scale]

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

/-- Integer interval. -/
structure Rail where
  a : 𝓡
  b : 𝓡

namespace Rail

def keys (r : Rail) := irange r.a r.b
def count (r : Rail) := r.b - r.a + 1

structure Good (r : Rail) : Prop where
  left : r.a ∈ cInt
  right : r.b ∈ cInt
  ord : r.a ≤ r.b

namespace Good

variable {r : Rail} (h : r.Good)
include h

theorem count : r.count ∈ cInt := cInt.add_mem (cInt.sub_mem h.right h.left) cInt.one_mem
theorem pos : 0 < r.count := add_pos_of_nonneg_of_pos (sub_nonneg.mpr h.ord) zero_lt_one

theorem shift {i} (hi : i ∈ irange 0 (r.count - 1)) : r.a + i ∈ r.keys := by
  obtain ⟨z, l, u⟩ := hi
  unfold Rail.count at u
  exact ⟨cInt.add_mem h.left z, by linarith, by linarith⟩

theorem isum_shift {f : 𝓡 → E} (hf : NearlyInternalOn f r.keys) :
    isum 0 (r.count - 1) (fun i => f (r.a + i)) = isum r.a r.b f := by
  have p := niOn_and_isum_half_open (f := f) (x := isum r.a r.b f) h.left
    (cInt.add_mem h.right cInt.one_mem) (by linarith [h.ord])
  rw [add_sub_cancel_right] at p
  obtain ⟨g, n, d, v⟩ := p.mp ⟨hf, rfl⟩
  let k i := g (r.a + i)
  have nk : NearlyInternalOn k (irange 0 r.count) := by
    refine n.comp ((NearlyInternalOn.const r.a).add NearlyInternalOn.id) ?_
    rintro i ⟨z, l, u⟩
    unfold Rail.count at u
    exact ⟨cInt.add_mem h.left z, by linarith, by linarith⟩
  refine (isum_half_open_of_primitive cInt.zero_mem h.count h.pos.le nk
    (fun i hi => by dsimp [k]; rw [← add_assoc, d _ (h.shift hi)])).trans ?_
  dsimp [k]
  rw [show r.a + r.count = r.b + 1 by unfold Rail.count; ring, add_zero, v]

end Good
end Rail

def Lattice.rail (l : Lattice) : Rail := ⟨l.lo, l.hi⟩
theorem Lattice.Good.rail [Params] {l : Lattice} (h : l.Good) : l.rail.Good :=
  ⟨h.lo, h.hi, h.nonempty⟩

theorem Lattice.Good.count [p : Params] [Separated p] {l : Lattice} (h : l.Good) :
    ‖l.rail.count‖ ≤ cost 329.5 := by
  change ‖2 * l.m - -2 * l.m + 1‖ ≤ _
  trop [h.mesh]

/-- A rectangular index set. -/
structure Grid where
  x : Rail
  y : Rail

namespace Grid

def keys (g : Grid) := g.x.keys ×ˢ g.y.keys

def size (g : Grid) := g.x.count * g.y.count

def pair (g : Grid) (i : 𝓡) :=
  (g.x.a + iquot i g.y.count, g.y.a + irem i g.y.count)

def book (g : Grid) (a : 𝓡 × 𝓡 → Atom) : Book :=
  ⟨g.size, fun i => a (g.pair i)⟩

def weights (g : Grid) (w : 𝓡 × 𝓡 → AsymptoticVector3 → 𝓡) : Weights :=
  fun i => w (g.pair i)

/-- Grid sum, equal to nested sum under joint NI. -/
def total (g : Grid) (f : 𝓡 × 𝓡 → E) := isum 0 (g.size - 1) (fun i => f (g.pair i))

variable [p : Params]

structure Good (g : Grid) : Prop where
  x : g.x.Good
  y : g.y.Good
  price : ‖g.size‖ ≤ cost 329.9

namespace Good

variable {g : Grid} (h : g.Good)
include h

theorem pair : MapsTo g.pair (irange 0 (g.size - 1)) g.keys :=
  fun _ hi =>
    let e := mem_irange_iquot_irem h.x.count h.y.count h.y.pos hi
    ⟨h.x.shift e.1, h.y.shift e.2⟩

theorem ni : NearlyInternalOn g.pair (irange 0 (g.size - 1)) :=
  ((NearlyInternalOn.const _).add (NearlyInternalOn.id.iquot (.const _) (fun _ hi => hi.1)
    (fun _ _ => h.y.count) (fun _ _ => h.y.pos))).prod
  ((NearlyInternalOn.const _).add (NearlyInternalOn.id.irem (.const _) (fun _ hi => hi.1)
    (fun _ _ => h.y.count) (fun _ _ => h.y.pos)))

theorem integer : g.size ∈ cInt := cInt.mul_mem h.x.count h.y.count
theorem pos : 0 < g.size := mul_pos h.x.pos h.y.pos

omit [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] in
theorem flatten {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X}
    {f : X × (𝓡 × 𝓡) → E} (hf : NearlyInternalOn f (U ×ˢ g.keys)) :
    NearlyInternalOn (fun p => f (p.1, g.pair p.2)) (U ×ˢ irange 0 (g.size - 1)) :=
  hf.comp (NearlyInternalOn.id.fst.prod h.ni.liftRight) (fun _ hp => ⟨hp.1, h.pair hp.2⟩)

theorem total_eq {f : 𝓡 × 𝓡 → E} (hf : NearlyInternalOn f g.keys) :
    g.total f = isum g.x.a g.x.b (fun i => isum g.y.a g.y.b (fun j => f (i, j))) := by
  refine (isum_blocks_pair h.x.count h.y.count h.x.pos.le h.y.pos
    (f := fun i j => f (g.x.a + i, g.y.a + j)) ?_).trans ?_
  · exact hf.comp (((NearlyInternalOn.const _).add NearlyInternalOn.id.fst).prod
      ((NearlyInternalOn.const _).add NearlyInternalOn.id.snd))
        (fun _ hi => ⟨h.x.shift hi.1, h.y.shift hi.2⟩)
  · have hn : NearlyInternalOn (fun i => isum g.y.a g.y.b (fun j => f (i, j))) g.x.keys :=
      NearlyInternalOn.isum (f := fun i j => f (i, j)) hf
    refine (isum_congr ?_).trans (h.x.isum_shift hn)
    intro i hi
    exact h.y.isum_shift (hf.holdLeft (h.x.shift hi))

variable {l : Lattice} {a : 𝓡 × 𝓡 → Atom} {w : 𝓡 × 𝓡 → AsymptoticVector3 → 𝓡}

theorem valid {Ω} (ha : AtomArray g.keys Ω l a) : (g.book a).Valid l Ω :=
  ⟨ha.comp h.ni h.pair, h.pos, h.integer, h.price⟩

theorem paid {S : MovingDomain.Sheet AsymptoticVector3} {A}
    (hn : NearlyInternalOn (fun p => w p.1 p.2) (g.keys ×ˢ S.dom))
    (hb : ∀ i ∈ g.keys, MovingDomain.LineExtensionBound S (w i) A) :
    Paid S (g.book a) (g.weights w) A :=
  ⟨(h.flatten hn.swapPair).swapPair, fun _ hi => hb _ (h.pair hi)⟩

end Good
end Grid

theorem Grid.delivery (s : Scene) (l : Lattice) (g : Grid) (a) (w) (x t) :
    s.deliver l (g.book a) (g.weights w) x t =
    g.total (fun i => w i x • s.sound l (a i) (t, x)) := rfl

variable {s : Scene} {l : Lattice} {a b : Book} {v w : Weights}

namespace Book

/-- Concatenation. Tags, not atoms, index weights: no problem with repeats. -/
def join (a b : Book) : Book :=
  ⟨a.size + b.size, fun i => if a.size ≤ i then b.get (i - a.size) else a.get i⟩

def append (a : Book) (v w : Weights) : Weights :=
  fun i => if a.size ≤ i then w (i - a.size) else v i

private theorem left (ha : a.size ∈ cInt) {i} (hi : i ∈ (a.join b).tags)
    (h : ¬a.size ≤ i) : i ∈ a.tags :=
  (mem_irange_sub_one ha).mpr ⟨hi.1, hi.2.1, lt_of_not_ge h⟩

private theorem right (ha : a.size ∈ cInt) {i} (hi : i ∈ (a.join b).tags)
    (h : a.size ≤ i) : i - a.size ∈ b.tags :=
  ⟨cInt.sub_mem hi.1 ha, sub_nonneg.mpr h,
    by linarith [show i ≤ a.size + b.size - 1 from hi.2.2]⟩

private theorem ni (ha : a.size ∈ cInt) {f : Atom → 𝓡}
    (hx : NearlyInternalOn (fun i => f (a.get i)) a.tags)
    (hy : NearlyInternalOn (fun i => f (b.get i)) b.tags) :
    NearlyInternalOn (fun i => f ((a.join b).get i)) (a.join b).tags := by
  simp only [join, apply_ite f]
  refine (NearlyInternalOn.const _).ite_int_le NearlyInternalOn.id (fun _ _ => ha) (fun _ hi => hi.1)
    (hy.comp (NearlyInternalOn.id.sub (.const _)) ?_) (hx.mono ?_)
  · exact fun _ hi => right ha hi.1 hi.2
  · exact fun _ hi => left ha hi.1 hi.2

private theorem ni₂ (ha : a.size ∈ cInt) {Ω}
    (hx : NearlyInternalOn (fun p => v p.1 p.2) (a.tags ×ˢ Ω))
    (hy : NearlyInternalOn (fun p => w p.1 p.2) (b.tags ×ˢ Ω)) :
    NearlyInternalOn (fun p => a.append v w p.1 p.2) ((a.join b).tags ×ˢ Ω) := by
  simp only [append, ite_apply]
  refine (NearlyInternalOn.const _).ite_int_le NearlyInternalOn.id.fst
    (fun _ _ => ha) (fun _ hi => hi.1.1)
    (hy.comp ((NearlyInternalOn.id.fst.sub (.const _)).prod NearlyInternalOn.id.snd) ?_) (hx.mono ?_)
  · exact fun _ hi => ⟨right ha hi.1.1 hi.2, hi.1.2⟩
  · exact fun _ hi => ⟨left ha hi.1.1 hi.2, hi.1.2⟩

theorem cases_atom {P : Atom → Prop} (ha : a.size ∈ cInt)
    (hp : ∀ i ∈ a.tags, P (a.get i)) (hq : ∀ i ∈ b.tags, P (b.get i)) :
    ∀ i ∈ (a.join b).tags, P ((a.join b).get i) := by
  intro i hi
  simp only [join]
  split
  · exact hq _ (right ha hi ‹_›)
  · exact hp _ (left ha hi ‹_›)

private theorem plus (ha : a.size ∈ cInt) (hb : b.size ∈ cInt)
    (hx : 0 < a.size) (hy : 0 < b.size)
    {f g k : 𝓡 → E} (hn : NearlyInternalOn k (a.join b).tags)
    (hf : ∀ i, ¬a.size ≤ i → k i = f i)
    (hg : ∀ i, a.size ≤ i → k i = g (i - a.size)) :
    isum 0 (a.size + b.size - 1) k =
      isum 0 (a.size - 1) f + isum 0 (b.size - 1) g := by
  have hm := cInt.sub_mem ha cInt.one_mem
  have h₁ : cceil 0 ≤ a.size - 1 + 1 := by rw [sub_add_cancel, cceil_le ha]; exact hx.le
  have h₂ : a.size - 1 ≤ cfloor (a.size + b.size - 1) := by rw [le_cfloor hm]; linarith
  rw [← isum_append hm h₁ h₂ hn, sub_add_cancel]
  refine congrArg₂ (· + ·)
    (isum_congr (fun i hi => hf i (by linarith [hi.2.2]))) ?_
  have he := (cInt_succ_le_iff cInt.zero_mem hb).mpr hy
  let r : Rail := ⟨a.size, a.size + b.size - 1⟩
  have hr : r.Good :=
    ⟨ha, cInt.sub_mem (cInt.add_mem ha hb) cInt.one_mem, by dsimp [r]; linarith⟩
  have hn' : NearlyInternalOn k r.keys :=
    hn.mono (fun _ hi => ⟨hi.1, hx.le.trans hi.2.1, hi.2.2⟩)
  refine (hr.isum_shift hn').symm.trans ?_
  rw [show r.count = b.size by dsimp [r, Rail.count]; ring]
  exact isum_congr (fun _ hi => by dsimp [r]; rw [hg _ (le_add_of_nonneg_right hi.2.1),
    add_sub_cancel_left])

namespace Valid

variable [Params] {Ω} (ha : a.Valid l Ω)
include ha

theorem join (hb : b.Valid l Ω) : (a.join b).Valid l Ω := by
  refine ⟨?_, add_pos ha.pos hb.pos, cInt.add_mem ha.integer hb.integer,
    by change ‖a.size + b.size‖ ≤ _; trop [ha.size, hb.size]⟩
  refine ⟨cases_atom (P := fun z => z.Valid l) ha.integer ha.atoms hb.atoms,
    fun j => ni ha.integer (f := fun z => z.key j) (ha.key j) (hb.key j), ?_,
    ni ha.integer ha.probe hb.probe, ni ha.integer ha.tilt hb.tilt⟩
  intro j
  refine (ni₂ ha.integer (v := fun i => (a.get i).rate j) (w := fun i => (b.get i).rate j)
    (ha.rate j) (hb.rate j)).congr (fun _ _ => ?_)
  simp only [Book.join, append]
  split <;> rfl

end Valid
end Book

theorem Paid.append {S A} (hv : Paid S a v A) (hw : Paid S b w A)
    (ha : a.size ∈ cInt) :
    Paid S (a.join b) (a.append v w) A := by
  refine ⟨Book.ni₂ ha hv.ni hw.ni, fun i hi => ?_⟩
  rw [Book.append]
  split
  · exact hw.loan _ (Book.right ha hi ‹_›)
  · exact hv.loan _ (Book.left ha hi ‹_›)

theorem Paid.mono {S A B} (hv : Paid S a v A) (h : A ≤ B) : Paid S a v B :=
  ⟨hv.ni, fun i hi => (hv.loan i hi).mono h⟩

variable [p : Params]

theorem SlowBook.join {c} (ha : SlowBook s l c a) (hb : SlowBook s l c b) :
    SlowBook s l c (a.join b) := by
  refine ⟨ha.valid.join hb.valid, ?_, ?_⟩
  · exact Book.cases_atom (P := fun z => ∀ j,
      MovingDomain.LineExtensionBound _ (z.rate j) _) ha.valid.integer
      ha.rates hb.rates
  · exact Book.cases_atom (P := fun z => z.tilt ≠ 0 → ∀ x ∈ _, c.vort x + ∑ j, z.rate j x = 0)
      ha.valid.integer ha.cleared hb.cleared

section
variable [Separated p] (hs : s.Good) (hl : l.Good) {x t W A}
include hs hl

theorem ni_weighted (ha : a.Valid l s.run.Ω)
    (hv : Paid (s.run.land W) a v A) (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U) :
    NearlyInternalOn (fun i => v i x • s.sound l (a.get i) (t, x)) a.tags :=
  (hv.ni.holdRight hx).smul (ha.toAtomArray.here hs hl hx ht)

/-- Delivery is additive under book concatenation: need joint internality. -/
theorem deliver_add (ha : a.Valid l s.run.Ω) (hb : b.Valid l s.run.Ω)
    (hv : Paid (s.run.land W) a v A) (hw : Paid (s.run.land W) b w A)
    (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U) :
    s.deliver l (a.join b) (a.append v w) x t =
      s.deliver l a v x t + s.deliver l b w x t := by
  exact Book.plus ha.integer hb.integer ha.pos hb.pos
    (f := fun i => v i x • s.sound l (a.get i) (t, x))
    (g := fun i => w i x • s.sound l (b.get i) (t, x))
    (ni_weighted hs hl (ha.join hb) (hv.append hw ha.integer) hx ht)
    (fun i hi => by simp only [Book.join, Book.append, Scene.sound, ite_eq_right hi])
    (fun i hi => by simp only [Book.join, Book.append, Scene.sound, ite_eq_left hi])

end

/-- Reserve at a tilted tag. On the old run we cover this valuation; on
ordinary orders the amount need only be bounded relative to it. -/
def Bond (mode : Option ℝ) (reserve amount : 𝓡) : Prop :=
  match mode with
  | none => ‖reserve‖ ≤ ‖amount‖ ∧ 0 < amount ∧ (cost 365.5)⁻¹ ≤ ‖amount‖
  | some A => ‖amount‖ ≤ A * cost 308 * ‖reserve‖

/-- Book with reserve amounts (used by receipt addition). -/
structure Album where
  book : Book
  reserve : Weights

def Album.join (a b : Album) : Album :=
  ⟨a.book.join b.book, a.book.append a.reserve b.reserve⟩

/-- Exact receipt for a stress, including all tag prices. -/
structure Receipt (s : Scene) (l : Lattice) (c : Charge) (mode : Option ℝ)
    (W : Set AsymptoticVector3) (a : Album)
      (Z : 𝓡 × AsymptoticVector3 → AsymptoticMatrix3) : Prop where
  slow : SlowBook s l c a.book
  sale : ∃ v, Paid (s.run.land W) a.book v (cost 365.5) ∧
    (∀ i ∈ a.book.tags, (a.book.get i).tilt ≠ 0 → ∀ x ∈ s.run.Ω,
      Bond mode (a.reserve i x) (v i x)) ∧
    ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, s.deliver l a.book v x t = Z (t, x)

namespace Receipt

variable {a b : Album} {c : Charge} {m : Option ℝ} {W : Set AsymptoticVector3}
  {Z Y : 𝓡 × AsymptoticVector3 → AsymptoticMatrix3}

theorem congr (h : Receipt s l c m W a Z)
    (e : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, Z (t, x) = Y (t, x)) :
    Receipt s l c m W a Y :=
  let ⟨v, p, b, r⟩ := h.sale
  ⟨h.slow, v, p, b, fun x hx t ht => (r x hx t ht).trans (e x hx t ht)⟩

/-- Combine programs by simply adding receipts. The books and reserve amounts
concatenate, independently of which program outputs (`Z`, `Y`) were chosen. -/
theorem add [Separated p] (hs : s.Good) (hl : l.Good)
    (ha : Receipt s l c m W a Z) (hb : Receipt s l c m W b Y) :
    Receipt s l c m W (a.join b) (fun p => Z p + Y p) := by
  obtain ⟨v, hv, bv, rv⟩ := ha.sale
  obtain ⟨w, hw, bw, rw⟩ := hb.sale
  have hi := ha.slow.valid.integer
  refine ⟨ha.slow.join hb.slow, _, hv.append hw hi, ?_, fun x hx t ht =>
    (deliver_add hs hl ha.slow.valid hb.slow.valid hv hw hx ht).trans
      (congrArg₂ (· + ·) (rv x hx t ht) (rw x hx t ht))⟩
  intro i ht
  simp only [Album.join, Book.join, Book.append]
  split
  · exact bw _ (Book.right hi ht ‹_›)
  · exact bv _ (Book.left hi ht ‹_›)

end Receipt

end Books

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
