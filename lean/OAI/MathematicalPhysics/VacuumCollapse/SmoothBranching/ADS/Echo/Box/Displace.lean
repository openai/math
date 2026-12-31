module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI

/-!
# Displacement averaging

See ADS qecho: to use the de Rham homotopy while preserving microlocal
conditions we regularize by small displacements.

Here is an interface. A displacement goes from spacetime to spacetime,
depending on:

* the strip;
* an interpolation parameter (0 starts at identity);
* a noise variable (ultimately averaged).

We require uniform regularity. Most importantly, we require that displacing
a lab field and averaging, with any product of Jacobian entries inserted,

* preserves the palette, and at parameter 1 the result is phase-independent;
* at parameter 1 recovers the palette even if the input is phase-independent
  with only crude regularity and comoving control.

Two noise biases are needed for different boundary conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Rays

/-- Which way the displacement points near the wall. -/
inductive Bias
  | inward
  | outward

namespace Bias

section
variable [Zoom]

/-- Domain where we could need to read off the displaced field. -/
def zone : Bias → Set Vec4
  | .inward => kTube
  | .outward => Set.univ

theorem in_zone (b : Bias) : kTube ⊆ b.zone := by
  cases b
  · exact .rfl
  · exact Set.subset_univ _

variable {A : Type} [Zero A]

/-- Prepare the field for use on `zone`. In the outward case extend by zero. -/
def prep : Bias → (Vec4 → A) → (Vec4 → A)
  | .inward => id
  | .outward => Set.indicator kTube

theorem prep_eq (b : Bias) (u : Vec4 → A) {x} (hx : x ∈ kTube) :
    b.prep u x = u x := by
  cases b
  · rfl
  · exact Set.indicator_of_mem hx _

theorem prep_zero (b : Bias) (u : Vec4 → A) {x} (hz : x ∈ b.zone) (hx : x ∉ kTube) :
    b.prep u x = 0 := by
  cases b
  · exact (hx hz).elim
  · exact Set.indicator_of_notMem hx _

theorem prep_congr (b : Bias) {u v : Vec4 → A} (h : Set.EqOn u v kTube) :
    Set.EqOn (b.prep u) (b.prep v) b.zone := by
  intro x hz
  by_cases hx : x ∈ kTube
  · rw [prep_eq _ _ hx, prep_eq _ _ hx, h hx]
  · rw [prep_zero _ _ hz hx, prep_zero _ _ hz hx]

/-- Auxiliary readiness for extension by zero: in the outward case
we want vanishing on even a tiny collar. -/
def TinyZero (b : Bias) (r : ℝ) (u : Vec4 → A) : Prop :=
  b = .outward → ∀ x ∈ kTube, High r (kZ x) → u x = 0

variable {T X R : Type} [Reps A T] [Reps X R]
variable {b : Bias} {r : ℝ} {u : X → Vec4 → A}

theorem lifts_prep {U : Set X} (hw : ∀ z ∈ U, b.TinyZero r (u z))
    (hu : LiftsOn (Function.uncurry u) (U ×ˢ kTube)) :
    LiftsOn (fun p => b.prep (u p.1) p.2) (U ×ˢ b.zone) := by
  cases b
  · exact hu
  have h : LiftsOn (fun p => kZ p.2) (U ×ˢ outward.zone) := by
    unfold kZ KSph.factor
    refine ((LiftsOn.const _).div ((LiftsOn.const _).add ?_)
      (fun p _ => (KSph.one_add_dot_pos _).ne')).sub (.const _)
    unfold dotProduct space
    exact LiftsOn.sum fun _ _ => (LiftsOn.id.snd.apply _).mul (LiftsOn.id.snd.apply _)
  apply LiftsOn.glue₂ (.lt (.const 0) h) (.or (.lt h (.const 0)) (.highK h r))
  · intro p _
    rcases lt_trichotomy 0 (kZ p.2) with h'|h'|h'
    · exact .inl h'
    · exact .inr (.inr (h' ▸ High.zero))
    · exact .inr (.inl h')
  · refine (hu.mono ?_).congr ?_
    · exact fun _ hp => ⟨hp.1.1, (kTube_iff _).mpr hp.2.le⟩
    · exact fun _ hp => (prep_eq _ _ ((kTube_iff _).mpr hp.2.le)).symm
  · apply (LiftsOn.const 0).congr
    intro p hp
    change 0 = outward.prep _ _
    by_cases hx : p.2 ∈ kTube
    · rw [prep_eq _ _ hx, hw _ hp.1.1 rfl _ hx
        (hp.2.resolve_left ((kTube_iff _).mp hx).not_gt)]
    exact (prep_zero _ _ hp.1.2 hx).symm

variable [KmanTheory] [Arcs A] [Arcs X] [KClose X]

theorem regular_prep_field (hr : 0 ≤ r) (hw : ∀ z, b.TinyZero r (u z))
    (hu : RegularZ r (Function.uncurry u) (Set.univ ×ˢ kTube)) :
    RegularZ r (fun p => b.prep (u p.1) p.2) (Set.univ ×ˢ b.zone) := by
  cases b
  · exact hu
  constructor
  · exact (lifts_prep (fun z _ => hw z) hu.liftsOn).mono
      fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
  intro p _
  by_cases all : ∀ q ∈ kBall r p, q.2 ∈ kTube
  · exact (hu.hol _ ⟨Set.mem_univ _, all p mem_kBall⟩).congr
      fun q hq => (prep_eq _ _ (all q hq)).symm
  push Not at all
  obtain ⟨z, hz, hz'⟩ := all
  apply (Hol.const 0).congr
  intro q hq
  change 0 = outward.prep _ _
  by_cases hx : q.2 ∈ kTube
  · rw [prep_eq _ _ hx]
    symm
    apply hw _ rfl _ hx
    rw [← kBall_eq hq] at hz
    have hk : High r (kZ z.2 - kZ q.2) :=
      tightZ_kZ.mapsTo hr _ hx (mem_kBall_prod.mp hz).2
    rw [kTube_iff] at hx hz'
    apply hk.sub_symm.of_abs_le
    rw [abs_of_nonneg hx]
    apply le_trans _ (le_abs_self (kZ q.2 - kZ z.2))
    rw [le_sub_iff_add_le]
    exact add_le_of_nonpos_right (le_of_not_ge hz')
  · exact (prep_zero _ _ (Set.mem_univ _) hx).symm

theorem regular_prep {f : Vec4 → A} (hr : 0 ≤ r) (hw : b.TinyZero r f)
    (hf : RegularZ r f kTube) :
    RegularZ r (b.prep f) b.zone :=
  (regular_prep_field hr (fun _ : K => hw)
    (hf.pre_snd fun _ hx => hx.2)).right (a := 0) (fun _ hx => ⟨Set.mem_univ _, hx⟩)

end

end Bias

/-- Noise space for the displacement. -/
abbrev Noise [Zoom] := Patch × K × K × Vec

variable [Request] [Design] [Block]

/-- Wall collar test. -/
def atEdge (s : Strip) (x : Vec4) : Prop :=
  High 1.2 (kZ x / s.L (x 0 - K.pi / 2))

/-- Ready for displacement with a given bias.
In the outward case we require vanishing near the wall. -/
def Bias.Ready {A : Type} [Zero A] (b : Bias) (s : Strip) (u : Vec4 → A) : Prop :=
  b = .outward → ∀ x ∈ kTube, atEdge s x → u x = 0

theorem Bias.Ready.tiny_zero {A : Type} [Zero A] {b : Bias} {u : Vec4 → A} {s : Strip}
    (h : b.Ready s u) {k : ℝ} (hk : 10 * Jj ≤ k) (hs : s.OK k) :
    b.TinyZero (2*k) u :=
  fun hb x hx hz => h hb x hx (by
    unfold atEdge
    rw [div_eq_mul_inv]
    have h₁ : 1 ≤ Jj := by
      exact_mod_cast (show 1 ≤ c 80 from c_pos (by decide))
    exact (hz.mul_price (hs.floor _)).mono (by linarith))

structure Displacement where
  μ : Bias → MeasureZ Noise
  go : Strip → K → Noise → Vec4 → Vec4

namespace Displacement

abbrev Word := List (Fin 4 × Option (Fin 4))

section
variable (D : Displacement) (s : Strip) (a : K)

/-- Jacobian columns; `none` for the interpolation parameter. -/
def col (v : Noise) (x : Vec4) : Option (Fin 4) → Vec4
  | none => difZ (fun a => D.go s a v x) a 1
  | some j => kDderiv j (D.go s a v) x

/-- Product of Jacobian entries. -/
def jac (v : Noise) (x : Vec4) (w : Word) : K :=
  (w.map fun p => D.col s a v x p.2 p.1).prod

theorem jac_nil (v x) : D.jac s a v x [] = 1 := rfl

theorem jac_cons (v x i j w) :
    D.jac s a v x ((i,j) :: w) = D.col s a v x j i * D.jac s a v x w := by
  rw [jac, List.map_cons, List.prod_cons]; rfl

end

/-- Averaged pullback with Jacobian factors. -/
def avg (D : Displacement) (b : Bias) (w : Word) (s : Strip) (a : K)
    (u : Vec4 → K) (x : Vec4) : K :=
  ∫ᶻ v, D.jac s a v x w * b.prep u (D.go s a v x) ∂D.μ b

variable [Loom]

def Neutral {A : Type} (u : TField A) : Prop :=
  ∀ θ x, x ∈ kTube → u θ x = u 0 x

/-- Readiness of a family of fields. -/
def Ready {A X : Type} [Zero A] (b : Bias) (F : Family X) (u : X → TField A) : Prop :=
  ∀ x ∈ F.dom, ∀ θ, b.Ready (F.plan x).s (u x θ)

/-- Rough input (doesn't have to satisfy microlocal conditions, but
does have to be neutral). -/
structure Raw {X R : Type} [Reps X R] (F : Family X) (w : ℝ) (u : X → TField K) : Prop where
  neutral (z) : z ∈ F.dom → Neutral (u z)
  perT (z) : z ∈ F.dom → PerT (u z) kTube
  regular (z) : z ∈ F.dom →
    RegularZ (2*F.k) (Function.uncurry (u z)) (Set.univ ×ˢ kTube)
  price (z) : z ∈ F.dom → ∀ θ x, x ∈ kTube → Price w (u z θ x)
  joint : JointT u F.dom kTube
  arc {p f} : F.paths p f → ∀ θ x, x ∈ kTube →
    Arc (fun t => u (p t) θ (turnT (f t) x))

local notation "I" => Set.Icc (0 : K) 1

local macro "∀ok " k:ident s:ident ", " e:term : term =>
  `(∀ {$k} {$s : Strip}, 10 * Jj ≤ $k → Strip.OK $s $k → $e)

local macro "∀family " F:ident w:ident u:ident ", " e:term : term =>
  `(∀ {X R : Type} [Reps X R] {$F : Family X} {$w} {$u : X → TField K},
    Family.Valid $F → $e)

/-- Required properties. -/
structure Works (D : Displacement) : Prop where
  finite (b) : (D.μ b).Finite
  mass (b) : (D.μ b).mass = 1

  noise_price {b} : ∀ v ∈ (D.μ b).set, Price 0 v
  regular : ∀ok k s,
    RegularZ (2*k) (fun p => D.go s p.1 p.2.1 p.2.2) (tile K ×ˢ tile Noise ×ˢ kTube)
  close : ∀ok k s, ∀ {p}, p ∈ tile K ×ˢ tile Noise ×ˢ kTube →
    ∀ {r}, 2*k ≤ r → ∀ {q}, kClose r q p →
      kClose r (D.go s q.1 q.2.1 q.2.2) (D.go s p.1 p.2.1 p.2.2)

  maps : ∀ok k s, ∀ {b a v}, a ∈ I → v ∈ (D.μ b).set →
    Set.MapsTo (D.go s a v) kTube b.zone
  edge : ∀ok k s, ∀ {a v}, a ∈ I → v ∈ (D.μ .outward).set →
    ∀ {x}, x ∈ kTube → atEdge s x →
      D.go s a v x ∈ kTube → atEdge s (D.go s a v x)
  start : ∀ok k s, ∀ v, Set.EqOn (D.go s 0 v) id (kThick (2*k) kTube)

  -- Palette and motion
  avg_bulk : ∀family F w u, F.Bulk w u → ∀ {b}, Ready b F u →
    ∀ l {a}, a ∈ I →
    F.Bulk w (fun z θ => D.avg b l (F.plan z).s a (u z θ))

  avg_joint : ∀ {X R : Type} [Reps X R] {F : Family X} {u : X → TField K},
    F.Valid → JointT u F.dom kTube → ∀ {b}, Ready b F u →
    ∀ l, JointT (fun p θ => D.avg b l (F.plan p.1).s p.2 (u p.1 θ))
      (F.dom ×ˢ I) kTube

  avg_neutral : ∀ {k} {P : Plan} {u} {b : Bias},
    P.Valid k → P.Bulk k u → (∀ θ, b.Ready P.s (u θ)) →
    ∀ l, Neutral (fun θ => D.avg b l P.s 1 (u θ))

  avg_raw : ∀family F w u, Raw F w u → ∀ {b}, Ready b F u →
    ∀ l, F.Bulk w (fun z θ => D.avg b l (F.plan z).s 1 (u z θ))

namespace Works

variable {D : Displacement} (h : D.Works)
variable {k : ℝ} (hk : 10 * Jj ≤ k) {s : Strip} (hs : s.OK k)
include h hk hs
variable {b : Bias} {a : K} {v : Noise} {u u' : Vec4 → K}

theorem avg_congr (ha : a ∈ I) (hu : Set.EqOn u u' kTube) (w : Word) :
    Set.EqOn (D.avg b w s a u) (D.avg b w s a u') kTube :=
  fun _ hx => integralZ_congr fun _ hv =>
    congrArg (_ * ·) (b.prep_congr hu (h.maps hk hs ha hv hx))

theorem ready_go (ha : a ∈ I) (hv : v ∈ (D.μ b).set) (hu : b.Ready s u) :
    b.Ready s (b.prep u ∘ D.go s a v) := by
  rintro rfl x hx he
  have hy := h.maps hk hs ha hv hx
  by_cases hy' : D.go s a v x ∈ kTube
  · exact (Bias.prep_eq _ _ hy').trans (hu rfl _ hy' (h.edge hk hs ha hv hx he hy'))
  · exact Bias.prep_zero _ _ hy hy'

theorem ready_avg (ha : a ∈ I) (hu : b.Ready s u) (w : Word) :
    b.Ready s (D.avg b w s a u) :=
  fun hb x hx he => (integralZ_congr (fun _ hv =>
    mul_eq_zero_of_right _ (h.ready_go hk hs ha hv hu hb x hx he))).trans (integralZ_zero _)

end Works

end Displacement

class DisplaceTheory [Loom] : Prop where
  exists_displacement : ∃ D : Displacement, D.Works

export DisplaceTheory (exists_displacement)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
