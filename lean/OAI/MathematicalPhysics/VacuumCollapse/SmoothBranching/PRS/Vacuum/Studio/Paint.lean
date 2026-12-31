module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio.Exposed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Switch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickBill

/-!
# Colors for path alignment

The ordinary palette recipe does **not** attempt to track slots as
frequency varies. We simply pick disjoint slots indexed by mode, row
mod period, and a quarter-turn channel. This leaves us enough
structure to align the common modes **pairwise**, which is all we need.

For joining period P to 2P we also want disjointness across those
two palettes; by splitting the pool according to the parity of the
dyadic scale we can make all these pairwise joins. The joining
palette varies continuously on the circle in the only part of its
data that matters for the master recipe: the tags. Its colors need
only separate rows incongruent modulo P, even when producing
solutions at period 2P.

The class `Kit` abstracts away verifying the recipe on *one*
guarded set of stations (with arbitrary valid colors). Given a kit, we play and
double the tape, and align tapes using the slot matching. Crucial
to the latter step is that only the leading wave is compared:
we need no continuity in such choices as dependence of corrections
or mass on frequency (mass enters the leading wave too but is
cheap there by comparison to a dry wave).

Particularly compare PRS I.K.2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render Stat Stat.D
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped ComplexConjugate

namespace Paint

/-! ## Weighted colors

A row assigns a slot to each pair of mode and channel. A row
family plus good weights on channels makes a palette via stencil.
Combine two disjoint such families, so that a row has more channels
and we can blend continuously from one palette's tags to the other's.
-/

variable {Ω I K : Type} {s : Set I} {pool : Set Ω} {P : ℕ}

abbrev Row (Ω : Type) (s : Set I) (K : Type) := (s × K) ↪ Ω

def palette [Fintype K] (L : ℤ → Row Ω s K) (w : K → ℂ) (r : Equiv.Perm K) :
    Palette Ω I where
  dye j := Stencil.dye r (L j)
  tag j := Stencil.paint w (L j)

/-- Separation of a list of channels, up to period q (usually P, but
we allow reuse at a smaller period). -/
structure Separated (P q : ℕ) (pool : Set Ω) (L : ℤ → Row Ω s K) : Prop where
  reserve (j) : Set.range (L j) ⊆ pool
  apart (j k : ℤ) : ¬ (q : ℤ) ∣ j-k → Disjoint (Set.range (L j)) (Set.range (L k))
  echo (k : ℤ) : (P : ℤ) ∣ k → ∀ j, L (k+j) = L j

theorem Separated.ok [Fintype K] {q} {L : ℤ → Row Ω s K}
    (h : Separated P q pool L) (hp : P ∣ 2*q)
    (w : K → ℂ) (r : Equiv.Perm K)
    (ht : ∀ k, w (r k) = Complex.I * w k)
    (hw : ∑ k, w k * conj (w k) = 1) :
    (palette L w r).Ok P s pool where
  tags j := Stencil.tag w (L j) r ht hw
  reserve j := (Stencil.labels ..).trans_subset (h.reserve j)
  disjoint j k hn := by
    simp only [palette, Stencil.labels]
    exact h.apart _ _ fun e => hn <|
      dvd_trans (show (P : ℤ) ∣ 2 * q by exact_mod_cast hp)
        (mul_dvd_mul_left _ e)
  echo k hk j := by simp only [palette, h.echo k hk]

section
variable {q : ℕ} {L : Bool → ℤ → Row Ω s K}
  (hd : ∀ a b, a ≠ b → ∀ j k, Disjoint (Set.range (L a j)) (Set.range (L b k)))

def pack (j : ℤ) : Row Ω s (Bool × K) where
  toFun v := L v.2.1 j (v.1,v.2.2)
  inj' := by
    rintro ⟨i,a,k⟩ ⟨i',b,k'⟩ h
    change L a j (i,k) = L b j (i',k') at h
    obtain rfl : a = b := by
      by_contra hn
      exact Set.disjoint_left.mp (hd a b hn j j) ⟨_, h⟩ ⟨_, rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((L a j).injective h)
    rfl

theorem pack_sep (h : ∀ a, Separated P q pool (L a)) :
    Separated P q pool (pack hd) where
  reserve j := by
    rintro _ ⟨⟨i,a,k⟩,rfl⟩
    exact (h a).reserve j ⟨_,rfl⟩
  apart j k hn := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨i,a,t⟩,h₁⟩ ⟨⟨i',b,t'⟩,h₂⟩
    have : Disjoint (Set.range (L a j)) (Set.range (L b k)) := by
      obtain rfl | e := eq_or_ne a b
      · exact (h a).apart j k hn
      · exact hd a b e j k
    exact Set.disjoint_left.mp this ⟨_,h₁⟩ ⟨_,h₂⟩
  echo k hk j := by ext v; simp only [pack, Function.Embedding.coeFn_mk, (h _).echo k hk]

end

section
open Stat.Stencil

def single (L : ℤ → Row Ω s (Fin 4)) : Palette Ω I :=
  palette L quarter (Equiv.addRight 1)

theorem Separated.single_ok {L : ℤ → Row Ω s (Fin 4)} (h : Separated P P pool L) :
    (single L).Ok P s pool :=
  h.ok (dvd_mul_left ..) quarter _ next white

variable {q : ℕ} {L : Bool → ℤ → Row Ω s (Fin 4)}
  (hd : ∀ a b, a ≠ b → ∀ j k, Disjoint (Set.range (L a j)) (Set.range (L b k)))
  (θ : ℝ × ℝ)

def join : Palette Ω I :=
  palette (pack hd) (fun k => (cond k.1 θ.1 θ.2 : ℝ) * quarter k.2)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1))

theorem join_ok (hp : P ∣ 2*q) (h : ∀ a, Separated P q pool (L a))
    (ht : θ.1^2 + θ.2^2 = 1) :
    (join hd θ).Ok P s pool := by
  apply (pack_sep hd h).ok hp
  · rintro ⟨a,k⟩
    change _ * quarter (k+1) = _
    rw [next, mul_left_comm]
    rfl
  · have scale (r : ℝ) : ∑ k, (r * quarter k) * conj (r * quarter k) = (r : ℂ)^2 := by
      simp only [map_mul, Complex.conj_ofReal]
      simp_rw [mul_mul_mul_comm _ _ (r : ℂ) _, ← Finset.mul_sum]
      rw [white, mul_one, sq]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [cond, scale]
    exact_mod_cast ht

theorem join_tag (j : ℤ) (x) :
    (join hd θ).tag j x =
      θ.1 • (single (L true)).tag j x + θ.2 • (single (L false)).tag j x := by
  funext i
  simp only [join, single, palette, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  by_cases hi : i ∈ s
  · lift i to s using hi
    simp only [paint_apply, Fintype.sum_prod_type, Fintype.sum_bool, cond, mul_assoc,
      ← Finset.mul_sum]
    rfl
  · simp [paint_notMem _ _ _ hi]

end

/-- Recording the addresses we'll later align. -/
abbrev Addresses (s : Set I) (P : ℕ) (Ω : Type) :=
  (ZMod P × s × Fin 4) ↪ Ω

def rows (a : Addresses s P Ω) (j : ℤ) : Row Ω s (Fin 4) :=
  ⟨fun x => a (j,x), fun _ _ he => (Prod.mk.inj (a.injective he)).2⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem rows_sep (a : Addresses s P Ω) (h : Set.range a ⊆ pool)
    {Q q} (h₁ : P ∣ Q) (h₂ : q ∣ P) :
    Separated Q q pool (rows a) where
  reserve j := by
    rintro _ ⟨x,rfl⟩
    exact h ⟨_,rfl⟩
  apart j k hn := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,he⟩
    apply hn
    refine dvd_trans (show (q : ℤ) ∣ P by exact_mod_cast h₂) ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact (Prod.mk.inj (a.injective he.symm)).1
  echo k hk j := by
    have he : (k : ZMod P) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
        (dvd_trans (by exact_mod_cast h₁) hk)
    ext x
    simp [rows, he]

/-! ## Alternating addresses -/

end Paint

namespace Paint

def pool (n : ℝ) : Set (Slot n) := {ω | ω.1 = false}

def phase (P : ℕ) := Nat.log 2 P % 2

theorem phase_ne {P : ℕ} (h : P ≠ 0) : phase P ≠ phase (2*P) := by
  unfold phase
  rw [mul_comm, Nat.log_mul_base (by decide) h]
  omega

variable (n : ℝ) (c : Chart) (P : ℕ)

def colored : Set (Slot n) :=
  {ω | ω ∈ pool n ∧ ω.2.val % 2 = phase P}

/-- A palette with slots addressed on the period-by-box rectangle. -/
def HasAddresses (p : Palette (Slot n) Note) : Prop :=
  P ≠ 0 ∧
    ∃ a : Addresses (Wave.box c n) P (Slot n),
      Set.range a ⊆ colored n P ∧ p = single (rows a)

local instance {Ω I : Type} : Nonempty (Palette Ω I) :=
  ⟨⟨fun _ => ⟨∅,Equiv.refl _⟩, fun _ => 0⟩⟩

def base : Palette (Slot n) Note :=
  Classical.epsilon (HasAddresses n c P)

theorem base_addresses (hp : P ≠ 0) (hf : (Wave.box c n).Finite)
    (h : P * (Wave.box c n).ncard * 8 ≤ ⌈n ^ 12⌉₊) :
    HasAddresses n c P (base n c P) := by
  apply Classical.epsilon_spec
  have : NeZero P := ⟨hp⟩
  let := hf.fintype
  let e := Fintype.equivFin (ZMod P × Wave.box c n × Fin 4)
  have hi (x) : (e x).val * 2 + phase P < ⌈n ^ 12⌉₊ + 1 := by
    have hx := (e x).isLt
    simp [← mul_assoc] at hx
    unfold phase
    omega
  let a : Addresses (Wave.box c n) P (Slot n) :=
    ⟨fun x => (false, ⟨_, hi x⟩), by
      intro x y h
      have := Fin.mk.inj (Prod.mk.inj h).2
      exact e.injective (Fin.ext (by omega))⟩
  refine ⟨_, hp, a, ?_, rfl⟩
  rintro _ ⟨x,rfl⟩
  refine ⟨rfl, ?_⟩
  change (_ * 2 + phase P) % 2 = _
  unfold phase
  omega

local notation "N" => Freq.N

theorem addressed [Freq] [Later] {K : Hy (Set Core)} {c : Hy Chart} {P : Hy ℕ}
    (hr : Regime K P) (hc : Chart.Valid c) :
    Ev (HasAddresses N c P (base N c P)) := by
  have hf := (light_fence hc).rank EAlg.SymIx
  simp only [hatch_fence, noiseWeight] at hf
  have hn : Ev ((Real.sqrt ((Wave.box c N).ncard : ℝ))^2 = (Wave.box c N).ncard) :=
    .of_forall (Real.sq_sqrt (Nat.cast_nonneg _))
  have he : Ev ((P : ℝ) * (Wave.box c N).ncard * 8 < N ^ 12) := by
    fgrow [hf, hn, Freq.large, Freq.huge.pos, hr.small]
  filter_upwards [hr.huge.pos, he] with _ hp he
  exact base_addresses _ _ _ (ne_of_gt (by exact_mod_cast hp)) (finite_box c)
    (by exact_mod_cast he.le.trans (Nat.le_ceil _))

variable {n c P} {p p' : Palette (Slot n) Note}

theorem HasAddresses.ok (h : HasAddresses n c P p) :
    p.Ok P (Wave.box c n) (pool n) := by
  obtain ⟨-,a,ha,rfl⟩ := h
  exact (rows_sep a (fun _ hw => (ha hw).1) dvd_rfl dvd_rfl).single_ok

theorem arc (h : HasAddresses n c P p) (h' : HasAddresses n c (2*P) p') :
    ∃ q : ℝ × ℝ → Palette (Slot n) Note,
      (∀ θ, θ.1^2 + θ.2^2 = 1 → (q θ).Ok (2*P) (Wave.box c n) (pool n)) ∧
      (∀ θ j x, (q θ).tag j x = θ.1 • p.tag j x + θ.2 • p'.tag j x) := by
  obtain ⟨hp,a,ha,rfl⟩ := h
  obtain ⟨-,b,hb,rfl⟩ := h'
  let L (t : Bool) := cond t (rows a) (rows b)
  have hd (s t) (hne : s ≠ t) (j k : ℤ) : Disjoint (Set.range (L s j)) (Set.range (L t k)) := by
    have e (j k : ℤ) : Disjoint (Set.range (rows a j)) (Set.range (rows b k)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_,he⟩ ⟨_,he'⟩
      exact phase_ne hp <| (ha ⟨_,he⟩).2.symm.trans (hb ⟨_,he'⟩).2
    cases s <;> cases t
    · contradiction
    · exact (e k j).symm
    · exact e j k
    · contradiction
  refine ⟨join hd, fun θ => join_ok hd θ dvd_rfl ?_, join_tag hd⟩
  intro t
  cases t
  · exact rows_sep b (fun _ hw => (hb hw).1) dvd_rfl (dvd_mul_left ..)
  · exact rows_sep a (fun _ hw => (ha hw).1) (dvd_mul_left ..) dvd_rfl

/-! ## Pairwise slot alignment

At a shared period: extend the correspondence on slots from the
common modes to an injection from one entire slot space to the
other. The palette tags will agree at those modes under this
coupling.
-/

/-- Restrict an address book to a subset. -/
def restrict {Ω : Type} {s t : Set Note} (a : Addresses t P Ω) (h : s ⊆ t) :
    Addresses s P Ω :=
  (Function.Embedding.prodMap (.refl _) ((Set.embeddingOfSubset s t h).prodMap (.refl _))).trans a

theorem pair {n' : ℝ} {c' : Chart} {q : Palette (Slot n') Note}
    (hp : HasAddresses n c P p) (hq : HasAddresses n' c' P q)
    (h₁ : 0 ≤ n) (h₂ : n ≤ n') :
    ∃ ρ : Slot n → Slot n', Function.Injective ρ ∧
      ∀ j x, Set.EqOn (p.tag j (x ∘ ρ)) (q.tag j x) (Wave.box c n ∩ Wave.box c' n') := by
  obtain ⟨-,a,-,rfl⟩ := hp
  obtain ⟨-,b,-,rfl⟩ := hq
  let s := Wave.box c n ∩ Wave.box c' n'
  let e : Slot n ↪ Slot n' :=
    .prodMap (.refl _) (Fin.castLEEmb (by gcongr))
  let A : Addresses s P (Slot n') := (restrict a Set.inter_subset_left).trans e
  let B : Addresses s P (Slot n') := restrict b Set.inter_subset_right
  have := Finite.of_injective _ A.injective
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ A.injective B.injective
  refine ⟨σ ∘ e, σ.injective.comp e.injective, ?_⟩
  intro j x i hi
  simp only [single, palette]
  rw [Stencil.paint_apply _ _ _ ⟨i,hi.1⟩, Stencil.paint_apply _ _ _ ⟨i,hi.2⟩]
  exact Finset.sum_congr rfl fun k _ => congrArg (_ * x ·) (hσ (j,⟨i,hi⟩,k))

end Paint

/-! ## Arc of engines

The period-joining arc gives engines whose only varying input, the
troupe, is linear in θ. Indeed the palette enters through the tags and
feeds only linear operations, through to the initial first-chaos fields.

Consequently the fields are polynomial jointly in the two mixing
parameters, with degree at most five. This is a different count than
in `Err.Engine`, which did polynomiality in the parts input (more
costly there, since the solver also depends on that input).
-/

namespace Mix

abbrev Pair := ℝ × ℝ

/-- Mix two engines. Designed for a pair with the same divider and solver. -/
def engine {K : Type} (a b : Err.Engine K) (θ : Pair) : Err.Engine K where
  troupe d := ⟨θ.1 • (a.troupe d).field + θ.2 • (b.troupe d).field⟩
  divide := a.divide
  solve := a.solve

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def Span (θ : Pair) (x y z : E) : Prop := z = θ.1 • x + θ.2 • y

variable {θ : Pair} {x y z : E} (h : Span θ x y z)
include h

theorem Span.map (L : E →ₗ[ℝ] F) : Span θ (L x) (L y) (L z) := by
  unfold Span at h
  simp [Span, h]

theorem Span.prod {x' y' z' : F} (h' : Span θ x' y' z') :
    Span θ (x,x') (y,y') (z,z') :=
  Prod.ext h h'

end

section

variable [Wave.Data] [Duhamel]
  (n : ℝ) (c : Chart) (op : Divider) (δ : ℝ) (R : Core → Err.Unary)
  (p q : Palette (Slot n) Note)

local notation "E" r:max => Kino.engine n c op r δ R

theorem ends :
    engine (E p) (E q) (1,0) = E p ∧ engine (E p) (E q) (0,1) = E q := by
  simp [engine, Kino.engine]

theorem from_palette (r : Palette (Slot n) Note) (θ : Pair)
    (h : ∀ j x, r.tag j x = θ.1 • p.tag j x + θ.2 • q.tag j x) :
    E r = engine (E p) (E q) θ := by
  have main (d) (k) (u) (s) :
      Span θ (((E p).troupe d).field k u s)
        (((E q).troupe d).field k u s) (((E r).troupe d).field k u s) := by
    have rows :
        Span θ (fun j => (Kino.stage n c op p δ d).emit k u j s)
          (fun j => (Kino.stage n c op q δ d).emit k u j s)
          (fun j => (Kino.stage n c op r δ d).emit k u j s) := by
      refine funext fun j => ?_
      let a := Kino.score n c op p d j
      let b := Kino.score n c op q d j
      let e := Kino.score n c op r d j
      let x := unit s
      have ht : Span θ (a.tag x) (b.tag x) (e.tag x) := h j x
      have hb : Span θ (a.beginWith u x) (b.beginWith u x) (e.beginWith u x) :=
        (ht.map ((a.weigh (a.page u)).restrictScalars ℝ)).map (vsynth.restrictScalars ℝ)
      have hs (m) : Span θ (a.sound m u x) (b.sound m u x) (e.sound m u x) := by
        induction m with
        | zero => simp [Score.sound_zero, Span]
        | succ m ih =>
            simp only [Score.sound_succ]
            exact (hb.prod (ih.map ((play a.K (a.extra u)).restrictScalars ℝ))).map
              ((Duhamel.solve a.box (a.G 0)).restrictScalars ℝ)
      change Span θ (a.music _ k u x) (b.music _ k u x) (e.music _ k u x)
      simp only [Score.music_apply]
      exact (hs _).map ((play a.K (a.sing k u)).restrictScalars ℝ)
    simp only [Kino.engine, Backstage.toTroupe_field]
    exact (rows.map ((chorus c).restrictScalars ℝ)).map ((noiseWeight n / n) • twiceReal)
  unfold engine Kino.engine
  refine congrArg (Err.Engine.mk · _ _) (funext fun d => ?_)
  exact congrArg Troupe.mk (funext fun k => funext fun u => funext (main d k u))

end

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private theorem linear (x y : E) :
    LinePoly 1 (fun θ : Pair => θ.1 • x + θ.2 • y) :=
  LinePoly.linear ((LinearMap.fst ℝ ℝ ℝ).smulRight x + (LinearMap.snd ℝ ℝ ℝ).smulRight y)

private theorem cubic {f : E → F} {v : Pair → ℝ} {r : Pair → E} {n}
    (hf : LinePoly n f) (hv : LinePoly 1 v) (hr : LinePoly 2 r) (x : E) :
    LinePoly 3 (fun θ => linDiff (fun y => v θ • f y) x (r θ)) := by
  have he (θ) : linDiff (fun y => v θ • f y) x (r θ) = v θ • hf.diffLinear x (r θ) :=
    hf.diff_map (LinearMap.lsmul ℝ F (v θ)) ..
  simp_rw [he]
  exact hv.smul (hr.map _)

private theorem diff {f g : E → F} {r : Pair → E} {n m}
    (hf : LinePoly n f) (hg : LinePoly m g) (hr : LinePoly 2 r) (x : E) :
    LinePoly 3 (fun θ : Pair => linDiff (fun y => θ.1 • f y + θ.2 • g y) x (r θ)) := by
  simp only [linDiff_add]
  exact (cubic hf (.linear (LinearMap.fst ..)) hr x).add
    (cubic hg (.linear (LinearMap.snd ..)) hr x)

end

open Stat.D.Err

variable {K : Type}

private theorem trace12 [Fintype K] {n : ℕ} {f : Pair → K → K × K → Tensor}
    (h : ∀ i j, LinePoly n (fun θ => f θ i j)) (k) :
    LinePoly n (fun θ => cross12₁ (f θ) k) :=
  .add (.sum _ fun _ _ => h ..) (.sum _ fun _ _ => h ..)

private theorem trace23 [Fintype K] {n : ℕ} {f : Pair → K × K → K × K × K → Tensor}
    (h : ∀ i j, LinePoly n (fun θ => f θ i j)) :
    (∀ k, LinePoly n (fun θ => cross23₁ (f θ) k)) ∧
    (∀ k, LinePoly n (fun θ => cross23₃ (f θ) k)) := by
  unfold cross23₁ cross23₃
  constructor
  all_goals
    intro k
    iterate 5 refine LinePoly.add ?_ (.sum _ fun _ _ => h ..)
    exact .sum _ fun _ _ => h ..

variable (a b : Engine K) (N : ℝ) (d : Core) (u : Parts)

local notation "e" => engine a b

private theorem A (k) : LinePoly 1 (fun θ => (e θ).A N d u k) :=
  linear (a.A N d u k) (b.A N d u k)

private theorem short (i) (k) : LinePoly 2 (fun θ => (e θ).zShort N d u i k) :=
  ((A a b N d u k.1).map₂ (A a b N d u k.2) (a.divide d N N i)).neg

private theorem Z (i) (k) : LinePoly 2 (fun θ => (e θ).Z N d u i k) := by
  have h := (A a b N d u k.1).map₂ (A a b N d u k.2) (sprayL d (Parts.w N u))
  have s := short a b N d u i k
  have l := (h.map (lp i)).add (s.map (move d (cool N u)))
  exact s.add (l.map (a.solve d (cool N u))).neg

private theorem r (k) : LinePoly 2 (fun θ => (e θ).r N d u k) :=
  .sum (lower N) fun i _ => Z a b N d u i k

variable [Fintype K] (g : K → ℝ)

private theorem V (i) : LinePoly 3 (fun θ => ((e θ).master N d u).readV g i) := by
  have h := A a b N d u
  have high k : LinePoly 2 (fun θ => (e θ).zHigh N d u k) :=
    .sum (upper N) fun i _ => short a b N d u i k
  have kick j k : LinePoly 3 (fun θ => (e θ).kick N d u j k) :=
    (h j).map₂ (high k) (Q d)
  have t i j k : LinePoly 3 (fun θ => (e θ).triple N d u i j k) :=
    ((h i).map₂ (h j) (T d)).map₂ (h k) LinearMap.id
  have m k : LinePoly 1 (fun θ => (e θ).μ N d u k) :=
    linear (a.μ N d u k) (b.μ N d u k)
  have p1 k : LinePoly 3 (fun θ => (e θ).p1 N d u k) :=
    .sub (.add ((LinePoly.sum Finset.univ (fun j _ => t k j j)).const_smul 3)
      ((trace12 kick k).const_smul 2)) ((m k).mono (by decide))
  have p3 k : LinePoly 3 (fun θ => (e θ).p3 N d u k) :=
    (t k.1 k.2.1 k.2.2).add ((kick k.1 k.2).const_smul 2)
  let L := -(a.solve d (cool N u) ∘ₗ lp i)
  exact .add ((LinePoly.pi fun k => (p1 k).map L).map (wick1 g))
    ((LinePoly.pi fun k => (p3 k).map L).map (wick3 g))

variable {a b d}
  {P Q' n m : ℕ} (ha : Troupe.Exact P n (a.troupe d)) (hb : Troupe.Exact Q' m (b.troupe d))

include ha hb in
private theorem HW : LinePoly 3 (fun θ => ((e θ).master N d u).readH g) ∧
    LinePoly 5 (fun θ => ((e θ).master N d u).readW g) := by
  have hr := r a b N d u
  have ins s k : LinePoly 3 (fun θ => (e θ).insert N d u s k) :=
    diff (ha.poly_slot .wave s) (hb.poly_slot .wave s)
      ((hr k).prodMk (.const 0)) (controls N u)
  have h1 k : LinePoly 3 (fun θ => (e θ).H1 N d u k) := trace12 ins k
  have h3 k : LinePoly 3 (fun θ => (e θ).H3 N d u k) := ins k.1 k.2
  refine ⟨.add ((LinePoly.pi h1).map (wick1 g)) ((LinePoly.pi h3).map (wick3 g)), ?_⟩
  have r1 i j : LinePoly 5 (fun θ => (e θ).return1 N d u i j) :=
    (h1 i).map₂ (hr j) (Q d)
  have r3 i j : LinePoly 5 (fun θ => (e θ).return3 N d u i j) :=
    (hr i).map₂ (h3 j) (Q d)
  have w1 k : LinePoly 5 (fun θ => (e θ).wLoad1 N d u k) :=
    ((trace12 r1 k).add ((trace23 r3).1 k)).const_smul 2
  have w3 k : LinePoly 5 (fun θ => (e θ).wLoad3 N d u k) :=
    ((r1 k.1 k.2).add ((trace23 r3).2 k)).const_smul 2
  have w5 k : LinePoly 5 (fun θ => (e θ).wLoad5 N d u k) :=
    (r3 (k.1,k.2.1) k.2.2).const_smul 2
  let L := -a.solve d (Parts.w N u)
  exact .add (.add ((LinePoly.pi fun k => (w1 k).map L).map (wick1 g))
    ((LinePoly.pi fun k => (w3 k).map L).map (wick3 g)))
    ((LinePoly.pi fun k => (w5 k).map L).map (wick5 g))

include ha hb in
theorem poly :
    LinePoly 5 (fun θ u => ((e θ).master N d u).X N g) ∧
      LinePoly 5 (fun θ => ((e θ).master N d 0).readA g) := by
  have h u : LinePoly 5 (fun θ => ((e θ).master N d u).readA g) :=
    ((LinePoly.pi (A a b N d u)).map (wick1 g)).mono (by decide)
  refine ⟨LinePoly.pi fun u => ?_, h 0⟩
  obtain ⟨hh,hw⟩ := HW N u g ha hb
  have z i : LinePoly 5 (fun θ => ((e θ).master N d u).readZ g i) :=
    ((LinePoly.pi (Z a b N d u i)).map (wick2 g)).mono (by decide)
  exact ((h u).add ((hh.mono (by decide)).add hw)).add (LinePoly.sum (active N) fun i _ =>
    (z i).add ((V a b N d u g i).mono (by decide)))

end Mix

/-! ## Recording the choices

Use any setting of the remaining dials (local operators, small
exponents) that succeeds for good palettes. We'll establish their
existence (`Kit`) separately.
-/

structure Rig where
  op : ℝ → Divider
  solve : ℝ → Chart → Wave.Fixer
  ag : ℝ
  δ : ℝ
  goodAg : GoodAg ag
  goodDelta : GoodDelta ag δ

local notation "N" => Freq.N

section
variable [Wave.Data] [Duhamel]

namespace Rig

variable (r : Rig)

def engine (n : ℝ) (c : Chart) (p : Palette (Slot n) Note) :=
  Kino.engine n c (r.op n) p r.δ (r.solve n c)

@[instance_reducible]
def tape : Tape where
  ag := r.ag
  δ := r.δ
  goodAg := r.goodAg
  goodDelta := r.goodDelta
  engine n c P := r.engine n c (Paint.base n c P)

def venue [Freq] [UIdx] (c : Chart) (P : ℕ) (p : Palette NoiseSlot Note) (d : Core) :=
  Venue.build c P (r.op N) p d

structure Success [Freq] (K : Hy (Set Core)) (c : Hy Chart) (P : Hy ℕ)
    (p : Family (Palette NoiseSlot Note)) : Prop where
  ad : @Ad r.tape _ K P (r.engine N c p)
  valid ⦃d : Hy Core⦄ : Ev (d ∈ K) → Venue.Valid (r.venue c P p d)
  scene ⦃d : Hy Core⦄ : Ev (d ∈ K) →
    Scene c d (r.venue c P p d).m P r.δ ((r.venue c P p d).stage r.δ)

structure Good : Prop where
  locality (n) : (r.op n).Operational
  footprint (n c) : c.Works → Wave.Private c (r.solve n c)
  run [Freq] [Later] {K : Hy (Set Core)} {c : Hy Chart} {P : Hy ℕ}
      {p : Family (Palette NoiseSlot Note)} :
    Guard K c P → Ev (p.Ok P (Wave.box c N) Venue.pool) → r.Success K c P p

end Rig

class Kit : Prop where
  setUp : ∃ r : Rig, r.Good

namespace Rig.Good

variable {r : Rig} (h : Good r)
include h

theorem base [Freq] [Later] {K : Hy (Set Core)} {c : Hy Chart} {P : Hy ℕ}
    (hc : Guard K c P) : r.Success K c P (Paint.base N c P) :=
  h.run hc ((Paint.addressed hc.reg hc.valid).mono fun hp => hp.ok)

theorem exposed : @Exposed r.tape _ _ := by
  let := r.tape
  exact ⟨r.op, r.solve, Paint.base, h.locality, h.footprint, fun _ _ _ => rfl⟩

theorem deck : @DeckAPI r.tape _ := by
  let := r.tape
  constructor
  intro _ _ K c P hc
  have s := h.base hc
  exact ⟨fun d => (r.venue c P (Paint.base N c P) d).stage r.δ, r.op N, s.ad.quiet,
    fun _ hd => ⟨(s.valid hd).day, s.scene hd⟩⟩

theorem play : @Play r.tape := by
  let := r.tape
  constructor
  · exact fun hc => (h.base hc).ad
  intro _ _ K c P hc hP
  have hc' : Guard K c (2*P) := ⟨hP, hc.valid, hc.clear⟩
  let a : Family (Err.Engine NoiseSlot) := Tape.engine N c P
  let b : Family (Err.Engine NoiseSlot) := Tape.engine N c (2*P)
  have hq : Ev (∃ q : ℝ × ℝ → Palette NoiseSlot Note,
      (∀ θ, θ.1^2 + θ.2^2 = 1 → (q θ).Ok (2*P) (Wave.box c N) Venue.pool) ∧
      (∀ θ, r.engine N c (q θ) = Mix.engine a b θ)) := by
    filter_upwards [Paint.addressed hc.reg hc.valid, Paint.addressed hP hc.valid] with _ h₁ h₂
    obtain ⟨q,hq,ht⟩ := Paint.arc h₁ h₂
    exact ⟨q,hq, fun θ => Mix.from_palette _ _ _ _ _ _ _ _ _ (ht θ)⟩
  have [UIdx] : Nonempty (Palette NoiseSlot Note) := ⟨Paint.base N c P⟩
  obtain ⟨q,hq⟩ := ev_exists'.mp hq
  refine ⟨fun θ => r.engine N c (q θ), ?_, ?_, ?_⟩
  · filter_upwards [hq] with _ hq
    rw [hq.2, hq.2]
    exact Mix.ends ..
  · obtain ⟨_,_,_,_,ha⟩ := (h.base hc).ad.plan
    obtain ⟨_,_,_,_,hb⟩ := (h.base hc').ad.plan
    filter_upwards [hq, ha.script, hb.script] with _ hq ha hb d hd g
    simp only [hq.2]
    exact Mix.poly N g (ha d hd) (hb d hd)
  · intro θ ht
    refine (h.run hc' (p := q θ) ?_).ad
    filter_upwards [hq, ht] with _ hq ht using hq.1 θ ht

end Rig.Good

end

namespace Sync

open Filter
open scoped Stat.Peers

/-! ## Crossing to nearby frequencies

For pairwise alignment we do not assume any continuity in mass
(e.g. the diagonal preassigned mass accounts for lattice effects).
Instead pass by way of the dry comparator: same palette but zero
mass. We have

* cheap actual-minus-dry by bill estimates and Wick readout;
* agreement to arbitrary polynomial accuracy between dry comparators
  at two sufficiently near frequencies, after matching their slots.

The second item is entirely slot-by-slot at fixed controls. For the
first we work with batches (uniformity over the batch being crucial).
-/

section
variable [Freq]

-- Here to avoid importing all Catalog.

private theorem odds_le (D : Hy ℝ) : odds ≤ gauss NoiseSlot D := by
  intro _ hs q
  obtain ⟨s,h,hs⟩ := hs q
  exact ⟨s, h.mono (fun h => le_trans h (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (by simp) (Nat.cast_nonneg _))))), hs⟩

theorem noise [WickTheory] [MaskTheory] :
    ∀ᶠ g in odds, ∀ i : Family NoiseSlot, g i ≲[poly] 1 := by
  filter_upwards [gauss_ball (b := poly) (D := 1)] with g hg i
  have hi := hg.coord i
  simp only [Wt.one_apply, Complex.norm_real, one_mul, Real.norm_eq_abs, max_self,
    Real.sqrt_one, mul_one] at hi
  dgrow [hi, Err.card_poly NoiseSlot]

def Near (x y : Hy Tensor) : Prop :=
  ∀ z : Hy (V 4), dist (x z) (y z) ≲ₛ N ^ (-1.80 : ℝ)

variable {x y w : Hy Tensor}

theorem Near.symm (h : Near x y) : Near y x := by
  intro z
  simpa only [dist_comm] using h z

theorem Near.trans (h : Near x y) (h' : Near y w) : Near x w :=
  fun z => Budget.Bound.trans (.of_le (.of_forall dist_nonneg) (.of_forall (dist_triangle ..)))
    ((h z).add (h' z))

theorem near_fuzz (h : x ≋ y) : Near x y := by
  intro z
  exact (h z).small (Freq.tame.rpow_posBase Freq.huge.pos _)

end

theorem Near.peers {f g : Freq} (h : Peers f g)
    {x y : Hy Tensor} (hx : @Near f x y) : @Near g x y := by
  intro z
  rw [← h.subpow_eq]
  exact (hx z).trans ((@subpow f).of_bound (h.rpow _).1)

section
variable [Freq] [Wave.Data] [Duhamel]

def heard [UIdx] (v : Venue) (δ : ℝ) (u : Seed) (ω : Dice) : Tensor :=
  wick1 ω ((v.cast δ).wave u)

variable {v : Family Venue} {δ : ℝ}

theorem echo (hv : Venue.Valid v) :
    Ev (∀ k : ℤ, (v.P : ℤ) ∣ k → ∀ u s,
      (v.cast δ).wave (scroll k u) s = scroll k ((v.cast δ).wave u s)) := by
  obtain ⟨_,he⟩ := hv.exact δ
  filter_upwards [he, hv.valid.works] with _ he hw
  exact (he.troupe hw _).echo .wave

variable [Later] [PacketAPI] [MaskTheory] [WickTheory] [SwitchTheory]

theorem actual {K : Hy (Set Core)} (hr : Regime K v.P)
    (hv : Venue.Valid v) (hw : Venue.Valid v.dry) (hδ : 0 < δ) (hδ' : δ < 1)
    {I : Hy Type} [∀ [UIdx], Nonempty I] {U : Family (I → Parts)}
    (hu : Troupe.Batch δ (fun i => Err.controls N (U i))) (hl : BatchLoops v.P U) :
    ∀ᶠ ω : Family Dice in odds, ∀ i : Family I,
      Near (heard v δ (Err.controls N (U i)) ω) (heard v.dry δ (Err.controls N (U i)) ω) := by
  have hd : Real.log N ≲ max 1 (Real.log N) :=
    .of_le (Freq.huge.log.pos.mono le_of_lt) (.of_forall (le_max_right ..))
  let F : Family (I → NoiseSlot → Tensor) := fun i =>
    (v.cast δ).wave (Err.controls N (U i)) - (v.dry.cast δ).wave (Err.controls N (U i))
  apply (odds_le (Real.log N))
  filter_upwards [gaussNet.fix () (gaussNet.mbill hd (.max (.refl _) Freq.huge.log_subpow)
    (hr.huge.pos.mono Nat.cast_pos.mp) (hr.small.1.mono subpow_le_poly)
    (Err.card_poly _) slots1 (fun _ => F))] with ω hω i
  have est := hω ?_ (SwitchTheory.cost hv hw hδ hδ' hu false) i
  · simp only [F, map_sub] at est
    intro z
    simp only [dist_eq_norm]
    refine (est.sup z).trans ?_
    unfold noiseWeight bern
    fgrow [Freq.huge.one_lt]
  · intro k j
    obtain ⟨j',he⟩ := ev_exists'.mp (Ev.mono hl (fun h => h _ (dvd_mul_left _ k) j))
    refine ⟨j', fun s => ?_⟩
    filter_upwards [he, echo (δ := δ) hv, echo (δ := δ) hw] with _ he e e'
    change F j' s = scroll _ (F j s)
    simp only [F, Pi.sub_apply, he, (Err.Engine.tracked_controls 0 _ _).echo,
      e _ (dvd_mul_left _ _), e' (k * v.P) (dvd_mul_left _ _), map_sub]

end

/-! ### Padding and comparing -/

section
variable {I J : Type} {ρ : I → J}

open Classical in
def pad (ρ : I → J) (j : J) : Option I :=
  if h : j ∈ Set.range ρ then some h.choose else none

theorem pad_image (h : Function.Injective ρ) (i : I) : pad ρ (ρ i) = some i := by
  have hj : ρ i ∈ Set.range ρ := ⟨i,rfl⟩
  rw [pad, dite_eq_left hj, h hj.choose_spec]

theorem pad_unit (h : Function.Injective ρ) (j : J) :
    (pad ρ j).elim 0 unit = unit j ∘ ρ := by
  by_cases hj : j ∈ Set.range ρ
  · obtain ⟨i,rfl⟩ := hj
    rw [pad_image h]
    classical
    funext k
    simp only [Option.elim_some, Function.comp_apply, unit, Set.indicator,
      Set.mem_singleton_iff, h.eq_iff]
  · rw [pad, dite_eq_right hj]
    exact funext fun i => (Set.indicator_of_notMem (s := {j})
      (fun e => hj ⟨i,e⟩) (fun _ => (1 : ℂ))).symm

theorem heard_pad [Freq] [UIdx] [Wave.Data] [Duhamel] [WickTheory] [Fintype J]
    (v : Venue) {ρ : NoiseSlot → J} (h : Function.Injective ρ)
    (δ : ℝ) (u : Seed) (ω : J → ℝ) :
    heard v.dry δ u (ω ∘ ρ) = ∑ j, ω j • v.soloDry δ u (pad ρ j) := by
  rw [heard, wick1_apply]
  apply Fintype.sum_of_injective ρ h
  · intro j hj
    rw [pad, dite_eq_right hj, Venue.soloDry, Option.elim_none, smul_zero]
  · intro i
    rw [pad_image h]
    rfl

end

/-- Two venues with coupled slots. -/
structure Link (f g : Freq) (v : Family (@Venue f)) (w : Family (@Venue g))
    (ρ : Family (Slot f.N → Slot g.N)) : Prop where
  freq : @Tiny g (g.N - f.N)
  room : @Tiny g ((atFreq[g] w.c.B) - (atFreq[f] v.c.B))
  mild : @Tiny g ((atFreq[g] w.c.m) - (atFreq[f] v.c.m))
  bg : Ev ((atFreq[g] w.d) = (atFreq[f] v.d))
  inj : Ev (Function.Injective ρ)
  colors : Ev (∀ j x, Set.EqOn (atFreq[f] v.palette.tag j (x ∘ ρ))
    (atFreq[g] w.palette.tag j x)
    ((atFreq[f] Wave.box v.c N) ∩ (atFreq[g] Wave.box w.c N)))

theorem Link.row {f : Freq} [g : Freq] {v : Family (@Venue f)} {w : Family Venue}
    {ρ : Family (Slot f.N → Slot g.N)} (h : Link f g v w ρ) (i : Family NoiseSlot) :
    Ev (∀ j k, k ∈ Wave.box w.c N → k ∈ (atFreq[f] Wave.box v.c N) →
      w.row (some i) j k = (atFreq[f] v.row (pad ρ i) j k)) := by
  filter_upwards [h.colors, h.inj] with _ hc hi j k hw hv
  simp only [Venue.row, pad_unit hi, Option.elim_some]
  exact (hc j (unit i) ⟨hv,hw⟩).symm

variable [Wave.Data] [Duhamel] [SwitchTheory]

theorem Link.match [WickTheory]
    {f : Freq} [g : Freq] [Later] {v : Family (@Venue f)} {w : Family Venue}
    {ρ : Family (Slot f.N → Slot g.N)} (h : Link f g v w ρ)
    {δ : ℝ} {u u' : Hy Seed}
    (hv : atFreq[f] Venue.Active v.dry δ u)
    (hw : Venue.Active w.dry δ u') (hu : Ev (u = u'))
    {ω : Family Dice} (hω : ∀ i : Family NoiseSlot, ω i ≲[poly] 1) :
    Near (atFreq[f] heard v.dry δ u (ω ∘ ρ)) (heard w.dry δ u' ω) := by
  apply near_fuzz
  refine (Fuzz.of_eq (h.inj.mono (fun h => atFreq[f] heard_pad v h δ u ω))).trans ?_
  simp only [heard, wick1_apply]
  apply Fuzz.hsum (Err.univ_poly _)
  intro i _
  have e := SwitchTheory.couple hw hv h.freq h.room h.mild h.bg (hu.mono Eq.symm) (h.row i)
  intro z
  simp only [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact (e.symm.norm_sub z).mul_left (hω i).abs

def home (r : Rig) [Freq] [UIdx] (c : Chart) (P : ℕ) (d : Core) :=
  r.venue c P (Paint.base N c P) d

variable [WickTheory] [MaskTheory] [PacketAPI] [SliceFeeAPI] [BridgeAPI]
    {r : Rig} {K : Hy (Set Core)} {c : Hy Chart} {P : Hy ℕ} {d : Hy Core}

theorem side [Freq] [Later] (hr : r.Good) (hc : Guard K c P) (hd : Ev (d ∈ K))
    {I : Hy Type} [∀ [UIdx], Nonempty I] {U : Family (I → Parts)}
    (hu : Batch d r.δ U) (hl : BatchLoops P U) :
    (∀ i : Family I, Venue.Active (home r c P d).dry r.δ (Err.controls N (U i))) ∧
    ∀ᶠ ω : Family Dice in odds, ∀ i : Family I,
      Near (heard (home r c P d) r.δ (Err.controls N (U i)) ω)
        (heard (home r c P d).dry r.δ (Err.controls N (U i)) ω) := by
  have b := hr.base hc
  have hv : Venue.Valid (home r c P d) := b.valid hd
  have hw := SwitchTheory.dry hv (hc.reg.loops hd)
  have hδ := r.goodDelta.1
  have hδ' : r.δ < 1 := r.goodDelta.2.trans
    (lt_trans (div_lt_div_of_pos_right r.goodAg.2 (by positivity)) (by norm_num [gap]))
  let := r.tape
  obtain ⟨_,_,_,_,hs⟩ := b.ad.plan
  have hb : Troupe.Batch r.δ (fun i => Err.controls N (U i)) := by
    refine ⟨fun i => Err.Visit.small ⟨⟨hs,hd⟩,hu i⟩, U, .of_forall (by intros; rfl), ?_⟩
    intro i _ hj
    have k := (hu i).slot hj
    exact ⟨k.bundle.low, k.slice⟩
  exact ⟨fun i => ⟨hw,hδ,hδ',hb.small i⟩, actual hc.reg hv hw hδ hδ' hb hl⟩

theorem align (hr : r.Good) : @Align r.tape := by
  let := r.tape
  constructor
  intro f g K c c' P d lf lg hc hc' hd hn hle hb hm
  have peers := Peers.of_tiny hn
  have h : Ev (∃ ρ : Slot f.N → Slot g.N, Function.Injective ρ ∧
      ∀ j x, Set.EqOn ((Paint.base f.N c P).tag j (x ∘ ρ)) ((Paint.base g.N c' P).tag j x)
        (Wave.box c f.N ∩ Wave.box c' g.N)) := by
    filter_upwards [atFreq[f] Paint.addressed hc.reg hc.valid,
      atFreq[g] Paint.addressed hc'.reg hc'.valid, f.huge.pos, hle] with _ a b h hle
    exact Paint.pair a b h.le hle
  obtain ⟨ρ,h⟩ := ev_exists'.mp h
  let : Freq := g
  have link : Link f g (atFreq[f] home r c P d) (home r c' P d) ρ :=
    ⟨peers.tiny hn, peers.tiny hb, .of_zero (hm.mono fun e => sub_eq_zero.mpr e.symm),
      .of_forall rfl, h.mono And.left, h.mono And.right⟩
  refine ⟨ρ, link.inj, ?_⟩
  intro I _ U U' hu hu' hl hl' he
  obtain ⟨av,p⟩ := atFreq[f] side hr hc hd hu hl
  obtain ⟨aw,q⟩ := side hr hc' hd hu' hl'
  filter_upwards [(Cross.tendsto_gauss_inj link.inj).eventually p, q, noise] with ω p q hω i
  exact (Near.peers peers (p i)).trans
    ((link.match (av i) (aw i) (he.mono fun e => e i) hω).trans (q i).symm)

end Sync

variable [Wave.Data] [Duhamel]
variable [Kit]

def rig : Rig := Kit.setUp.choose

theorem rig_good : rig.Good := Kit.setUp.choose_spec

@[instance_reducible]
def makeTape : Tape := rig.tape

theorem makePlay : @Play makeTape := rig_good.play

theorem makeDeck : @DeckAPI makeTape _ := rig_good.deck

theorem makeExposed : @Exposed makeTape _ _ := rig_good.exposed

theorem makeAlign [SwitchTheory] [WickTheory] [MaskTheory] [PacketAPI] [SliceFeeAPI]
    [BridgeAPI] : @Align makeTape := Sync.align rig_good

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance]
  SmoothBranching.PRS.Vacuum.Studio.makeTape SmoothBranching.PRS.Vacuum.Studio.makePlay
  SmoothBranching.PRS.Vacuum.Studio.makeDeck SmoothBranching.PRS.Vacuum.Studio.makeExposed
  SmoothBranching.PRS.Vacuum.Studio.makeAlign

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio
