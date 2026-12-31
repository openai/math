module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyAdmissible

/-!
# Tracking the slots

Quadratic and cubic operators (`Sys.q`, `Sys.c`) are built from
atomic products of slots. Here we put them in a
convenient normal form recording the leading dependence on the
low fields in specified slots. We then give tiered estimates for
the resulting linear operators.

* `duet_system`, `trio_system`: 2 times the quadratic term,
  and 3 times the cubic term (the latter in cyclic format,
  `crew_once`, `crew_twice`), have the normal forms.
* `Duet.leading`, `Trio.leading`: when a low field occupies the
  first (resp. first two) slot(s), approximate by a sum of voices,
  each a narrow operator applied after marking.
* `Duet.stress`, `Trio.stress`, `Trio.fee`: stress estimates
  on pairs, exploiting regularity of the diagonal.

This is for the correction of the covariance depending on
low fields in Rf7. Working directly with markers lets us quickly
separate the roles of the different slots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Streak

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open Freq (N)

variable {I J K L M P : Type}

/-! ## Rearrangements -/

abbrev Quadratic (I : Type) := FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FSeq 3 I

abbrev Cubic (I : Type) := FSeq 3 I →ₗ[ℂ] Quadratic I

section
variable (G : Cubic I) (x y z : FSeq 3 I)

/-- Cycle inputs. -/
def spin (G : Cubic I) : Cubic I :=
  LinearMap.lflip.toLinearMap ∘ₗ G.flip

theorem spin_apply : spin G x y z = G z x y := rfl

def triple (G : Cubic I) : Cubic I := G + spin G + spin (spin G)

theorem triple_apply : triple G x y z = G x y z + G z x y + G y z x := rfl

theorem triple_add (H : Cubic I) : triple (G + H) = triple G + triple H := by
  refine LinearMap.ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => ?_
  simp only [LinearMap.add_apply, triple_apply]
  abel

theorem triple_once : (3 : ℂ) • sym₃ G x = sym₂ (triple G x) := by
  refine LinearMap.ext fun _ => LinearMap.ext fun _ => ?_
  simp only [LinearMap.smul_apply, sym₃_apply, sym₂_apply, triple_apply]
  module

theorem triple_twice : (3 : ℂ) • sym₃ G x x = triple G x x := by
  refine LinearMap.ext fun _ => ?_
  simp only [LinearMap.smul_apply, sym₃_apply, triple_apply]
  module

end

attribute [irreducible] spin triple

abbrev Ink (M J : Type) := V 3 → Matrix M J ℂ

/-- Rearrange the columns of the coefficient in an atom. -/
def columns (a : Ink M J) (e : K → J) : Ink M K :=
  fun x => Matrix.of fun i k => a x i (e k)

section

variable [Fintype J] [Fintype K] [Fintype L]

theorem flip_atom (A : FOp 3 I J) (B : FOp 3 I K) (c : Ink M (J × K))
    (W : FOp 3 M I) :
    (atom₂ A B c W).flip = atom₂ B A (columns c Prod.swap) W := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  rw [LinearMap.flip_apply, atom₂_apply, atom₂_apply]
  congr 2
  funext z i
  simp only [Matrix.mulVec, dotProduct]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p =>
    congrArg (_ * ·) (mul_comm _ _)

theorem spin_atom (A : FOp 3 I J) (B : FOp 3 I K) (C : FOp 3 I L)
    (c : Ink M (J × K × L)) (W : FOp 3 M I) :
    spin (atom₃ A B C c W) =
      atom₃ B C A (columns c fun p => (p.2.2, p.1, p.2.1)) W := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
  rw [spin_apply, atom₃_apply, atom₃_apply]
  congr 2
  funext v i
  simp only [Matrix.mulVec, dotProduct]
  exact Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)) _ _
    fun p => congrArg (_ * ·) ((mul_comm _ _).trans (mul_assoc ..))

end

/-! ## Peeling off a field -/

/-- The contribution from a quadratic atom with low field in
its first slot involves a column block of the coefficient. -/
def block (c : Ink M (J × K)) (j : J) : Ink M K :=
  fun x => sliceCol (c x) j

section

variable [Fintype J] [Fintype K]

theorem block_expand (c : Ink M (J × K)) (x : V 3) (u : Arr J) (v : Arr K) :
    c x *ᵥ outer u v = ∑ j, block c j x *ᵥ (u j • v) := by
  funext i
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rfl

theorem clear_vmul {c : Ink M J} (hc : Continuous c)
    {v : FSeq 3 J} (hv : Fits (vsob 2) v) :
    vmulOp c v = vanalyze fun y => c y *ᵥ vsynth v y :=
  vmulOp_eq_vanalyze (matLp hc _) (hv.summable_vsob (by norm_num))

theorem peel₂ (A : FOp 3 I J) (B : FOp 3 I K) (c : Ink M (J × K))
    (W : FOp 3 M I) (x : FSeq 3 I) (ha : Fits (vsob 2) (A x))
    (hb : ∀ y, Fits (vsob 2) (B y)) (hc : ∀ j, Continuous (block c j)) :
    atom₂ A B c W x =
      ∑ j, (W ∘ₗ vmulOp (block c j)) ∘ₗ marker (pr j (A x)) ∘ₗ B := by
  refine LinearMap.ext fun y => ?_
  have e j := clear_vmul (hc j) (fits_marker (ha.pr j) (hb y))
  rw [atom₂_apply]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, e, ← map_sum]
  congr 2
  funext v
  rw [block_expand, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [synth_marker (ha.pr j) (hb y)]
  rfl

theorem peel₃ [Fintype L] (A : FOp 3 I J) (B : FOp 3 I K) (C : FOp 3 I L)
    (c : Ink M (J × K × L)) (W : FOp 3 M I) (x : FSeq 3 I)
    (ha : Fits (vsob 2) (A x)) (hd : ∀ z, Fits (vsob 2) (C z)) :
    atom₃ A B C c W x =
      ∑ j, atom₂ B (marker (pr j (A x)) ∘ₗ C) (block c j) W := by
  refine LinearMap.ext fun y => LinearMap.ext fun z => ?_
  rw [atom₃_apply]
  simp only [LinearMap.sum_apply, atom₂_apply, LinearMap.comp_apply, ← map_sum]
  congr 2
  funext v
  rw [block_expand, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [synth_marker (ha.pr j) (hd z), map_smul]
  rfl

end

/-! ## Ingredients -/

/-- Maps arbitrary inputs to decent regularity. -/
def Clear (A : Hy (FOp 3 I J)) : Prop :=
  Ev (∀ x, Fits (vsob 2) (A x))

variable {p : Paint} {𝓥 : Venue}

structure Input (p : Paint) [Fintype I] [Fintype J] (a : ℝ) (A : Hy (FOp 3 I J)) : Prop where
  ink : InkOp p sharp a A
  real : Ev (RealOp A)
  clear : Clear A
  order : -1 ≤ a

structure Output (𝓥 : Venue) [Fintype I] [Fintype M] (v : ℝ) (W : Hy (FOp 3 M I)) : Prop where
  ink : InkOp 𝓥.narrow sharp v W
  order : v = 0 ∨ v = 1

def Clean [Fintype M] [Fintype J] (c : Hy (Ink M J)) : Prop :=
  Symb sharp 1 0 0 (fun z => c z.1)

section

variable [Fintype I] [Fintype J] [Fintype K] [Fintype M]

variable {c : Hy (Ink M J)} {a v : ℝ}

theorem Clean.columns (h : Clean c) (e : K → J) : Clean (columns c e) :=
  SymOn.matrix fun m k => SymOn.entry h m (e k)

theorem Clean.block {d : Hy (Ink M (J × K))} (h : Clean d) (j : J) :
    Clean (block d j) :=
  h.columns (Prod.mk j)

theorem Clean.cont (h : Clean c) : Ev (Continuous c) :=
  (SymOn.continuous h).mono fun g =>
    g.comp (continuous_id.prodMk (continuous_const (y := 0)))

theorem Clean.cont_block {d : Hy (Ink M (J × K))} (h : Clean d) :
    Ev (∀ j, Continuous (Streak.block d j)) :=
  Filter.eventually_all.mpr fun j => (h.block j).cont

variable [QTAPI]

omit [QTAPI] in
theorem Input.wide {A : Hy (FOp 3 I J)} (h : Input 𝓥.narrow a A) : Input 𝓥.wide a A :=
  { h with ink := 𝓥.widen h.ink }

theorem Output.vmul {W : Hy (FOp 3 M I)} (h : Output 𝓥 v W) (g : Clean c) :
    Output 𝓥 v (W ∘ₗ vmulOp c) :=
  ⟨(h.ink.comp (.of_std (Leading.vmul g).std)).cong_order (add_zero _), h.order⟩

theorem slot_in [Freq] [p.Law] {A : Hy (Slot I J)} (h : SmoothSlot p a A) (ha : -1 ≤ a) (t : Hy ℝ) :
    Input p a (A.inGal N t) where
  ink := ((h.ink t).comp (.of_std standard_cut)).cong_order (add_zero _)
  real := h.real.mono fun g => (g _).comp (vflipConj_lpLow _)
  clear := by
    filter_upwards [((h.ink t).ord.bd 2).maps, Freq.huge.one_lt] with _ hg hn
    intro x
    exact hg.ap (((capped_lpLow hn.le x).finSupp (finite_cap _)).fits _)
  order := ha

theorem slot_out [Freq] {W : Hy (Slot M I)} (h : SmoothSlot 𝓥.narrow v W) (hv : v = 0 ∨ v = 1)
    (t : Hy ℝ) : Output 𝓥 v (W.outGal N t) :=
  ⟨((InkOp.of_std standard_cut).comp (h.ink t)).cong_order (zero_add _), hv⟩

end

/-! ## Voices

The second argument of the relation `Duet 𝓥 L` records the
leading contribution when a low field is fed to the first slot
of the operator in its first argument. Specifically we record
the operator multiplying each component of L applied to this
low field, as if we could freeze that component to a constant.
Likewise for `Trio` with two low fields.
-/

def voice [Fintype K] (B : FOp 3 I K) (c : Ink M (J × K))
    (W : FOp 3 M I) (j : J) : FOp 3 I I :=
  (W ∘ₗ vmulOp (block c j)) ∘ₗ B

def chorus [Fintype L] (C : FOp 3 I L) (c : Ink M (J × K × L))
    (W : FOp 3 M I) (j : J) (k : K) : FOp 3 I I :=
  voice C (block c j) W k

variable [Fintype I] [Fintype P]

/-- All outputs suitable for marking. -/
def Fountain (𝓥 : Venue) (R : Hy (FOp 3 I P)) : Prop :=
  ∀ (x : Hy (FSeq 3 I)) (j : P), 𝓥.coherent (pr j (R x))

inductive Duet (𝓥 : Venue) (L : Hy (FOp 3 I P)) :
    Hy (Quadratic I) → Hy (P → FOp 3 I I) → Prop
  | lead {K M : Type} [Fintype K] [Fintype M]
      {B : Hy (FOp 3 I K)} {c : Hy (Ink M (P × K))}
      {W : Hy (FOp 3 M I)} {b v : ℝ} :
      Fountain 𝓥 L →
      Input 𝓥.wide (-1) L → Input 𝓥.narrow b B → Clean c → Output 𝓥 v W → b + v = 1 →
      Duet 𝓥 L (atom₂ L B c W) (voice B c W)

  | lower {J K M : Type} [Fintype J] [Fintype K] [Fintype M]
      {A : Hy (FOp 3 I J)} {B : Hy (FOp 3 I K)}
      {c : Hy (Ink M (J × K))} {W : Hy (FOp 3 M I)} {a b v : ℝ} :
      Input 𝓥.wide a A → Input 𝓥.wide b B → Clean c → Output 𝓥 v W → a + b + v = 0 → 0 ≤ a →
      (InkOp 𝓥.narrow sharp a A ∨ InkOp 𝓥.narrow sharp b B) →
      Duet 𝓥 L (atom₂ A B c W) 0
  | add {F G : Hy (Quadratic I)} {f g : Hy (P → FOp 3 I I)} :
      Duet 𝓥 L F f → Duet 𝓥 L G g → Duet 𝓥 L (F+G) (f+g)

inductive Trio (𝓥 : Venue) (R : Hy (FOp 3 I P)) :
    Hy (Cubic I) → Hy (P → P → FOp 3 I I) → Prop
  | lead {L M : Type} [Fintype L] [Fintype M]
      {C : Hy (FOp 3 I L)} {c : Hy (Ink M (P × P × L))}
      {W : Hy (FOp 3 M I)} {d v : ℝ} :
      Fountain 𝓥 R →
      Input 𝓥.wide (-1) R → Input 𝓥.narrow d C → Clean c → Output 𝓥 v W → d + v = 1 →
      Trio 𝓥 R (atom₃ R R C c W) (chorus C c W)

  | lower {J K L M : Type} [Fintype J] [Fintype K] [Fintype L] [Fintype M]
      {A : Hy (FOp 3 I J)} {B : Hy (FOp 3 I K)} {C : Hy (FOp 3 I L)}
      {c : Hy (Ink M (J × K × L))} {W : Hy (FOp 3 M I)} {a b d v : ℝ} :
      Input 𝓥.wide a A → Input 𝓥.wide b B → Input 𝓥.wide d C → Clean c → Output 𝓥 v W →
      a + b + d + v = -1 → (0 ≤ a ∨ 0 ≤ b) →
      Trio 𝓥 R (atom₃ A B C c W) 0
  | add {F G : Hy (Cubic I)} {f g : Hy (P → P → FOp 3 I I)} :
      Trio 𝓥 R F f → Trio 𝓥 R G g → Trio 𝓥 R (F+G) (f+g)

section

variable [Fintype J] [Fintype K] [Fintype L] [Fintype M]

theorem Duet.full
    {R : Hy (FOp 3 I P)} {A : Hy (FOp 3 I J)} {B : Hy (FOp 3 I K)}
    {c : Hy (Ink M (J × K))} {W : Hy (FOp 3 M I)} {a b v : ℝ}
    (ha : Input 𝓥.wide a A) (hb : Input 𝓥.narrow b B) (hc : Clean c) (hw : Output 𝓥 v W)
    (ord : b + a + v = 0) (pos : 0 ≤ b)
    {f : Hy (P → FOp 3 I I)} (hf : Duet 𝓥 R (atom₂ A B c W) f) :
    Duet 𝓥 R (atom₂ A B c W + (atom₂ A B c W).flip) f := by
  simp only [flip_atom]
  simpa only [add_zero] using hf.add
    (.lower hb.wide ha (hc.columns Prod.swap) hw ord pos (.inl hb.ink))

theorem Trio.add_low {R : Hy (FOp 3 I P)} {F G : Hy (Cubic I)}
    {f : Hy (P → P → FOp 3 I I)} (hf : Trio 𝓥 R F f) (hg : Trio 𝓥 R G 0) :
    Trio 𝓥 R (F + G) f := by
  simpa only [add_zero] using hf.add hg

theorem Trio.full
    {R : Hy (FOp 3 I P)} {A : Hy (FOp 3 I J)} {B : Hy (FOp 3 I K)}
    {C : Hy (FOp 3 I L)} {c : Hy (Ink M (J × K × L))} {W : Hy (FOp 3 M I)} {a b d v : ℝ}
    (ha : Input 𝓥.wide a A) (hb : Input 𝓥.wide b B) (hd : Input 𝓥.wide d C)
    (hc : Clean c) (hw : Output 𝓥 v W)
    (ord : a + b + d + v = -1) (pos : 0 ≤ d)
    {f : Hy (P → P → FOp 3 I I)} (hf : Trio 𝓥 R (atom₃ A B C c W) f) :
    Trio 𝓥 R (triple (atom₃ A B C c W)) f := by
  simp only [triple, spin_atom]
  exact .add_low
    (.add_low hf (.lower hb hd ha (hc.columns _) hw (by rw [← ord]; abel) (.inr pos)))
    (.lower hd ha hb ((hc.columns _).columns _) hw (by rw [← ord]; abel) (.inl pos))

theorem Duet.add_low {R : Hy (FOp 3 I P)} {F G : Hy (Quadratic I)}
    {f : Hy (P → FOp 3 I I)} (hf : Duet 𝓥 R F f) (hg : Duet 𝓥 R G 0) :
    Duet 𝓥 R (F + G) f := by
  simpa only [add_zero] using hf.add hg

end

/-! ## The system -/

section

variable {X Y : Indices}

section
omit [Fintype I]

theorem sym_expand (F G H : Quadratic I) :
    (2 : ℂ) • sym₂ (F+G+H) =
      (F+F.flip) + (G+G.flip) + (H+H.flip) := by
  rw [sym₂, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  change F+G+H+(F.flip+G.flip+H.flip) = _
  abel

theorem prefOne_eq (s : Sys I X) (n t : ℝ) :
    s.prefOne n t =
      voice (s.U₀.inGal n t) (s.q₀ t) (s.V₁.outGal n t) +
      voice (s.U₁.inGal n t) (s.q₁ t) (s.V₀.outGal n t) := by
  funext j
  rw [Sys.prefOne, Sys.frozenOp]
  rfl

theorem prefTwo_eq (s : Sys I X) (n t : ℝ) :
    s.prefTwo n t =
      chorus (s.U₀.inGal n t) (s.t₀ t) (s.V₁.outGal n t) +
      chorus (s.U₁.inGal n t) (s.t₁ t) (s.V₀.outGal n t) := by
  funext j k
  rw [Sys.prefTwo, Sys.frozenOp]
  rfl

/-- Cyclic version of the cubic term to facilitate reading
specified slots as low fields. -/
def crew (s : PairSheet I X Y) (n t : ℝ) : Cubic I :=
  triple (
    atom₃ (s.L.inGal n t) (s.L.inGal n t) (s.base.U₀.inGal n t)
      (s.base.t₀ t) (s.base.V₁.outGal n t) +
    atom₃ (s.L.inGal n t) (s.L.inGal n t) (s.base.U₁.inGal n t)
      (s.base.t₁ t) (s.base.V₀.outGal n t) +
    atom₃ (s.L.inGal n t) (s.U.inGal n t) (s.base.U₀.inGal n t)
      (s.base.t₂ t) (s.base.V₀.outGal n t))

variable (s : PairSheet I X Y) (n t : ℝ) (x : FSeq 3 I)

theorem crew_once : (3 : ℂ) • s.sys.c n t x = sym₂ (crew s n t x) := by
  rw [crew, PairSheet.c_atoms, triple_once]

theorem crew_twice : (3 : ℂ) • s.sys.c n t x x = crew s n t x x := by
  rw [crew, PairSheet.c_atoms, triple_twice]

end

attribute [irreducible] voice chorus crew

variable [QTAPI] [Freq] {s : Hy (PairSheet I X Y)}

theorem duet_system (hs : PairSheet.Valid 𝓥 s) (t : Hy ℝ) :
    Duet 𝓥 (s.L.inGal N t) ((2 : ℂ) • s.sys.q N t) (s.base.prefOne N t) := by
  have l := slot_in hs.L le_rfl t
  have u := slot_in hs.U (by norm_num) t
  have a := slot_in hs.base.U₀ (by norm_num) t
  have b := slot_in hs.base.U₁ (by norm_num) t
  have d := slot_out hs.base.V₁ (.inr rfl) t
  have e := slot_out hs.base.V₀ (.inl rfl) t
  have p : Clean (s.base.q₀ t) := hs.base.q₀.sym t
  have q : Clean (s.base.q₁ t) := hs.base.q₁.sym t
  have r : Clean (s.base.q₂ t) := hs.base.q₂.sym t
  simp only [PairSheet.q_atoms, sym_expand, prefOne_eq]
  refine .add_low (.add ?_ ?_) ?_
  · exact .full l a p d (by norm_num) le_rfl (.lead (hs.coh t) l a p d (by norm_num))
  · exact .full l b q e (by norm_num) (by norm_num) (.lead (hs.coh t) l b q e (by norm_num))
  · exact .full u a r e (by norm_num) le_rfl (.lower u a.wide r e (by norm_num) le_rfl (.inr a.ink))

theorem trio_system (hs : PairSheet.Valid 𝓥 s) (t : Hy ℝ) :
    Trio 𝓥 (s.L.inGal N t) (crew s N t) (s.base.prefTwo N t) := by
  have l := slot_in hs.L le_rfl t
  have u := slot_in hs.U (by norm_num) t
  have a := slot_in hs.base.U₀ (by norm_num) t
  have b := slot_in hs.base.U₁ (by norm_num) t
  have d := slot_out hs.base.V₁ (.inr rfl) t
  have e := slot_out hs.base.V₀ (.inl rfl) t
  have p : Clean (s.base.t₀ t) := hs.base.t₀.sym t
  have q : Clean (s.base.t₁ t) := hs.base.t₁.sym t
  have r : Clean (s.base.t₂ t) := hs.base.t₂.sym t
  simp only [crew, triple_add, prefTwo_eq]
  refine .add_low (.add ?_ ?_) ?_
  · exact .full l l a.wide p d (by norm_num) le_rfl (.lead (hs.coh t) l a p d (by norm_num))
  · exact .full l l b.wide q e (by norm_num) (by norm_num) (.lead (hs.coh t) l b q e (by norm_num))
  · exact .full l u a.wide r e (by norm_num) le_rfl
      (.lower l u a.wide r e (by norm_num) (.inr le_rfl))

end

/-! ## Narrow bounds on the voices -/

variable [QTAPI] {R : Hy (FOp 3 I P)}
variable {F : Hy (Quadratic I)} {f : Hy (P → FOp 3 I I)}
variable {G : Hy (Cubic I)} {g : Hy (P → P → FOp 3 I I)}

theorem Duet.ink (h : Duet 𝓥 R @F @f) (j : P) : InkOp 𝓥.narrow sharp 1 (f j) := by
  induction h with
  | lead _ _ hb hc hw ord =>
      simp only [voice]
      exact ((hw.vmul (hc.block j)).ink.comp hb.ink).cong_order ((add_comm ..).trans ord)
  | lower => exact .zero
  | add _ _ ih ig => exact ih.add ig

theorem Trio.ink (h : Trio 𝓥 R @G @g) (j k : P) : InkOp 𝓥.narrow sharp 1 (g j k) := by
  induction h with
  | lead _ _ hd hc hw ord =>
      simp only [chorus, voice]
      exact ((hw.vmul ((hc.block j).block k)).ink.comp hd.ink).cong_order ((add_comm ..).trans ord)
  | lower => exact .zero
  | add _ _ ih ig => exact ih.add ig

/-! ## Leading low-input dependence

The low field contributes handles which multiply as markers.
Thus, for example, for a quadratic operator F with voices f,
`F x` agrees to leading order with

  Σⱼ fⱼ ∘ (stamp for component j of R x),

where R is the slot defining the voices.
-/

def playOne (n : ℝ) (f : P → FOp 3 I I) (y : FSeq 3 P) : FOp 3 I I :=
  ∑ j, f j ∘ₗ stamp n (pr j y)

def playTwo (n : ℝ) (g : P → P → FOp 3 I I) (y : FSeq 3 P) : FOp 3 I I :=
  ∑ j, ∑ k, g j k ∘ₗ stamp n (pr k y) ∘ₗ stamp n (pr j y)

variable [Freq] {x : Hy (FSeq 3 I)}
section
variable [p.Law] {s a b d v : ℝ} {X Y : Hy ℝ}

theorem Input.low [Fintype J] {A : Hy (FOp 3 I J)} (h : Input p a A)
    (hx : Low s x X) :
    Low (s+1) (A x) (N ^ (a+1) * X) := by
  simpa only [← add_assoc, sub_add_cancel] using
    (hx.ord h.ink.ord).raise (e := a+1) (neg_le_iff_add_nonneg.mp h.order)

theorem Input.low' [Fintype J] {A : Hy (FOp 3 I J)} (h : Input p a A)
    (hx : Low (s-1) x X) :
    Low s (A x) (N ^ (a+1) * X) := by
  simpa only [sub_add_cancel] using h.low hx

theorem Input.low_pay [Fintype J] {A : Hy (FOp 3 I J)} (h : Input p a A)
    (ha : 0 ≤ a) (hx : Low s x X) :
    Low s (A x) (N ^ a * X) := by
  simpa only [sub_add_cancel] using (hx.ord h.ink.ord).raise ha

theorem Input.minus (h : Input p (-1) R) (hx : Low s x X) :
    Low (s+1) (R x) X := by
  simpa only [sub_neg_eq_add] using hx.ord h.ink.ord

theorem Input.minus' (h : Input p (-1) R) (hx : Low (s-1) x X) :
    Low s (R x) X := by
  simpa only [sub_add_cancel] using h.minus hx

end

variable {s a b d v : ℝ} {X Y : Hy ℝ} {i : Tier}

omit [Fintype I] [QTAPI] in
theorem carry_of {A B : Hy (FOp 3 I J)} (he : Ev (A = B)) (h : Acts i B X) :
    Acts i A X := h.congr (he.mono fun g => g.symm)

omit [Fintype I] [QTAPI] in
theorem carry_sub_of {A B C : Hy (FOp 3 I J)} (he : Ev (A = B)) (h : Acts i (B-C) X) :
    Acts i (A-C) X := h.congr (he.mono fun g => by rw [g])

section
variable [Fintype J] [Fintype K] [Fintype M]
variable {A : Hy (FOp 3 I J)} {B : Hy (FOp 3 I K)} {W : Hy (FOp 3 M I)}

omit [QTAPI] [Freq] [Fintype I] in
theorem peel_ev (ha : Clear A) (hb : Clear B)
    {c : Hy (Ink M (J × K))} (hc : Clean c) (W : Hy (FOp 3 M I)) (x : Hy (FSeq 3 I)) :
    Ev (atom₂ A B c W x =
      ∑ j, (W ∘ₗ vmulOp (block c j)) ∘ₗ marker (pr j (A x)) ∘ₗ B) := by
  filter_upwards [ha, hb, hc.cont_block] with _ ha hb hc
  exact peel₂ _ _ _ _ _ (ha _) hb hc

theorem duet_lower (ha : Input 𝓥.wide a A) (hb : Input 𝓥.wide b B) {c : Hy (Ink M (J × K))}
    (hc : Clean c) (hw : Output 𝓥 v W) (ord : a+b+v = 0) (pos : 0 ≤ a)
    (i : Tier) (hx : Low i.s x X) :
    Acts i (atom₂ A B c W x) X := by
  refine carry_of (peel_ev ha.clear hb.clear hc W x) ?_
  refine Acts.sum fun j _ => ?_
  have m := (((ha.low_pay pos hx).pr j).acts i).comp hb.ink.acts .right
  exact ((hw.vmul (hc.block j)).ink.acts.comp m .left).trans (.of_ev_eq (by
    filter_upwards [Freq.huge.pos] with _ p
    calc
      _ = (N^a * N^b * N^v) * X := by ring
      _ = X := by rw [← Real.rpow_add p, ← Real.rpow_add p, ord, Real.rpow_zero, one_mul]))

theorem duet_lead (fr : Fountain 𝓥 R) (hr : Input 𝓥.wide (-1) R) (hb : Input 𝓥.narrow b B)
    {c : Hy (Ink M (P × K))}
    (hc : Clean c) (hw : Output 𝓥 v W) (ord : b+v = 1)
    (i : Tier) (hx : Low i.s x X) :
    Acts i (atom₂ R B c W x - playOne N (voice B c W) (R x)) X := by
  refine carry_sub_of (peel_ev hr.clear hb.clear hc W x) ?_
  simp only [playOne, ← Finset.sum_sub_distrib]
  refine Acts.sum fun j _ => ?_
  simp only [voice, LinearMap.comp_assoc, ← LinearMap.comp_sub]
  have h := ((hr.minus hx).pr j).pull_marker i (fr x j) hb.ink
  refine ((hw.vmul (hc.block j)).ink.acts.comp h .left).trans (.of_ev_eq ?_)
  filter_upwards [Freq.huge.pos] with _ p
  rw [← mul_assoc, ← Real.rpow_add p, ← add_sub_assoc, add_comm v b, ord, sub_self,
    Real.rpow_zero, one_mul]

end

theorem Duet.leading (h : Duet 𝓥 R @F @f) (i : Tier) (hx : Low i.s x X) :
    Acts i (F x - playOne N f (R x)) X := by
  induction h with
  | lead fr hr hb hc hw ord => exact duet_lead fr hr hb hc hw ord i hx
  | lower ha hb hc hw ord pos =>
      simp only [playOne, Pi.zero_apply, LinearMap.zero_comp, Finset.sum_const_zero, sub_zero]
      exact duet_lower ha hb hc hw ord pos i hx
  | add _ _ ih ig =>
      simpa only [playOne, LinearMap.add_apply, Pi.add_apply, LinearMap.add_comp,
        Finset.sum_add_distrib, add_sub_add_comm] using ih.add ig

section

variable [Fintype J] [Fintype K] [Fintype L] [Fintype M]
variable {A : Hy (FOp 3 I J)} {B : Hy (FOp 3 I K)} {C : Hy (FOp 3 I L)}
    {W : Hy (FOp 3 M I)} {c : Hy (Ink M (J × K × L))}

omit [QTAPI] [Freq] [Fintype I] [Fintype M] in
theorem peel_once (ha : Clear A) (hd : Clear C)
    (B : Hy (FOp 3 I K)) (c : Hy (Ink M (J × K × L))) (W : Hy (FOp 3 M I))
    (x : Hy (FSeq 3 I)) :
    Ev (atom₃ A B C c W x =
      ∑ j, atom₂ B (marker (pr j (A x)) ∘ₗ C) (block c j) W) := by
  filter_upwards [ha, hd] with _ ha hd
  exact peel₃ _ _ _ _ _ _ (ha _) hd

omit [QTAPI] [Freq] [Fintype I] [Fintype J] [Fintype L] in
theorem clear_marker (ha : Clear A) (hd : Clear C)
    (x : Hy (FSeq 3 I)) (j : J) : Clear (marker (pr j (A x)) ∘ₗ C) := by
  filter_upwards [ha, hd] with _ ha hd
  exact fun _ => fits_marker ((ha _).pr j) (hd _)

omit [QTAPI] [Freq] [Fintype I] in
theorem peel_twice (ha : Clear A) (hb : Clear B) (hd : Clear C)
    (hc : Clean c) (W : Hy (FOp 3 M I)) (x : Hy (FSeq 3 I)) :
    Ev (atom₃ A B C c W x x =
      ∑ j, ∑ k, (W ∘ₗ vmulOp (block (block c j) k)) ∘ₗ
        marker (pr k (B x)) ∘ₗ marker (pr j (A x)) ∘ₗ C) := by
  have h := Filter.eventually_all.mpr fun j =>
    peel_ev hb (clear_marker ha hd x j) (hc.block j) W x
  filter_upwards [peel_once ha hd B c W x, h] with _ he hj
  rw [he, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hj j

/-- Cost the pair of low slots, putting the s-regularity
on one of nonnegative order. -/
theorem low_pair (ha : Input 𝓥.wide a A) (hb : Input 𝓥.wide b B) (pos : 0 ≤ a ∨ 0 ≤ b)
    (i : Tier) (hx : Low i.s x X) (hy : Low (high-1) x Y) (j : J) (k : K) :
    Acts i (marker (I := L) (pr k (B x)) ∘ₗ marker (pr j (A x)))
      (N ^ (a+b+1) * (X*Y)) := by
  rcases pos with pa | pb
  · refine ((((hb.low' hy).pr k).acts .strong).comp
      (((ha.low_pay pa hx).pr j).acts i) .left).trans (.of_ev_eq ?_)
    filter_upwards [Freq.huge.pos] with _ p
    simp only [Real.rpow_add p]
    ac_rfl
  · refine ((((hb.low_pay pb hx).pr k).acts i).comp
      (((ha.low' hy).pr j).acts .strong) .right).trans (.of_ev_eq ?_)
    filter_upwards [Freq.huge.pos] with _ p
    simp only [Real.rpow_add p]
    ac_rfl

theorem trio_lower (ha : Input 𝓥.wide a A) (hb : Input 𝓥.wide b B) (hd : Input 𝓥.wide d C)
    (hc : Clean c) (hw : Output 𝓥 v W) (ord : a+b+d+v = -1) (pos : 0 ≤ a ∨ 0 ≤ b)
    (i : Tier) (hx : Low i.s x X) (hy : Low (high-1) x Y) :
    Acts i (atom₃ A B C c W x x) (X*Y) := by
  refine carry_of (peel_twice ha.clear hb.clear hd.clear hc W x) ?_
  refine Acts.sum fun j _ => Acts.sum fun k _ => ?_
  have h := (low_pair ha hb pos i hx hy j k).comp hd.ink.acts .right
  simp only [LinearMap.comp_assoc] at h
  refine ((hw.vmul ((hc.block j).block k)).ink.acts.comp h .left).trans (.of_ev_eq ?_)
  have e : v+(a+b+1)+d = 0 := by
    calc
      _ = a+b+d+v+1 := by abel
      _ = 0 := by rw [ord, neg_add_cancel]
  filter_upwards [Freq.huge.pos] with _ p
  calc
    _ = (N^v * N^(a+b+1) * N^d) * (X*Y) := by ac_rfl
    _ = _ := by rw [← Real.rpow_add p, ← Real.rpow_add p, e, Real.rpow_zero, one_mul]

/-- Two markers moving through an input. -/
theorem pull_pair (fr : Fountain 𝓥 R) (hr : Input 𝓥.wide (-1) R) (hd : Input 𝓥.narrow d C)
    (i : Tier) (hx : Low i.s x X) (hy : Low (high-1) x Y) (j k : P) :
    Acts i (marker (pr k (R x)) ∘ₗ marker (pr j (R x)) ∘ₗ C -
      C ∘ₗ stamp N (pr k (R x)) ∘ₗ stamp N (pr j (R x)))
      (N ^ (d-1) * X * Y) := by
  have l := hr.minus hx
  have m := hr.minus' hy
  have h := ((m.pr k).acts .strong).comp ((l.pr j).pull_marker i (fr x j) hd.ink) .left
  have g := ((l.pr k).pull_marker i (fr x k) hd.ink).comp ((m.pr j).act_stamp .strong) .right
  refine ((h.trans ?_).add g).congr (.of_forall ?_)
  · exact .of_ev_eq (.of_forall (mul_comm ..))
  · intro
    rw [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
        LinearMap.comp_assoc, sub_add_sub_cancel]

theorem trio_lead (fr : Fountain 𝓥 R) (hr : Input 𝓥.wide (-1) R) (hd : Input 𝓥.narrow d C)
    {c : Hy (Ink M (P × P × L))}
    (hc : Clean c) (hw : Output 𝓥 v W) (ord : d+v = 1)
    (i : Tier) (hx : Low i.s x X) (hy : Low (high-1) x Y) :
    Acts i (atom₃ R R C c W x x - playTwo N (chorus C c W) (R x)) (X*Y) := by
  refine carry_sub_of (peel_twice hr.clear hr.clear hd.clear hc W x) ?_
  simp only [playTwo, ← Finset.sum_sub_distrib]
  refine Acts.sum fun j _ => Acts.sum fun k _ => ?_
  simp only [chorus, voice, LinearMap.comp_assoc, ← LinearMap.comp_sub]
  have h := pull_pair fr hr hd i hx hy j k
  refine ((hw.vmul ((hc.block j).block k)).ink.acts.comp h .left).trans (.of_ev_eq ?_)
  filter_upwards [Freq.huge.pos] with _ p
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add p, ← add_sub_assoc, add_comm v d,
    ord, sub_self, Real.rpow_zero, one_mul]

end

theorem Trio.leading (h : Trio 𝓥 R @G @g)
    (i : Tier) (hx : Low i.s x X) (hy : Low (high-1) x Y) :
    Acts i (G x x - playTwo N g (R x)) (X*Y) := by
  induction h with
  | lead fr hr hd hc hw ord => exact trio_lead fr hr hd hc hw ord i hx hy
  | lower ha hb hd hc hw ord pos =>
      simp only [playTwo, Pi.zero_apply, LinearMap.zero_comp, Finset.sum_const_zero, sub_zero]
      exact trio_lower ha hb hd hc hw ord pos i hx hy
  | add _ _ ih ig =>
      simpa only [playTwo, LinearMap.add_apply, Pi.add_apply, LinearMap.add_comp,
        Finset.sum_add_distrib, add_sub_add_comm] using ih.add ig

omit [Fintype I] [QTAPI] in
theorem Low.one_more (hx : Low (s-1) x X) : Low s x (N*X) := by
  simpa only [sub_add_cancel, Real.rpow_one] using hx.raise zero_le_one

theorem Duet.cost (h : Duet 𝓥 R F f) (hr : Input 𝓥.wide (-1) R)
    (i : Tier) (hx : Low (i.s-1) x X) :
    Acts i (F x) (N*X) := by
  have g : Acts i (playOne N f (R x)) (N*X) := by
    refine Acts.sum fun j _ => ?_
    simpa only [Real.rpow_one] using
      (h.ink j).acts.comp (((hr.minus' hx).pr j).act_stamp i) .left
  simpa only [sub_add_cancel] using (h.leading i hx.one_more).add g

theorem Trio.cost (h : Trio 𝓥 R G g) (hr : Input 𝓥.wide (-1) R)
    (i : Tier) (hx : Low (i.s-1) x X) (hy : Low (high-1) x Y) :
    Acts i (G x x) (N*X*Y) := by
  have u : Acts i (playTwo N g (R x)) (N*X*Y) := by
    refine Acts.sum fun j _ => Acts.sum fun k _ => ?_
    have m := ((hr.minus' hx).pr k).act_stamp (I := I) i
    have l := ((hr.minus' hy).pr j).act_stamp (I := I) .strong
    simpa only [Real.rpow_one, mul_assoc] using
      (h.ink j k).acts.comp (m.comp l .right) .left
  simpa only [sub_add_cancel] using (h.leading i hx.one_more hy).add u

/-! ## Stress

We estimate stress in positive regularity, for a pair
with good light. We also give cubic estimates
with one low field and a pair with weaker control.
-/

variable [PairBoundsAPI] {Z : Hy ℝ} {T : Hy (FPair I I)}

section

variable [Fintype J] [Fintype K] [Fintype M]
variable {A : Hy (FOp 3 I J)} {B : Hy (FOp 3 I K)} {c : Hy (Ink M (J × K))}
  {W : Hy (FOp 3 M I)}

omit [Fintype I] [QTAPI] in
theorem atom_exact (hfin : Ev (FinSupp T)) (ha : Clear A) (hb : Clear B)
    (hc : Clean c) (h : Ev (Fits (vsob 2) (pairDiag N (crossOp A B T))))
    (W : Hy (FOp 3 M I)) :
    Ev (imprint N (atom₂ A B c W) T =
      (W ∘ₗ vmulOp c) (pairDiag N (crossOp A B T))) := by
  filter_upwards [hfin, ha, hb, hc.cont, h] with _ hf ha hb hc h
  rw [imprint_atom₂ _ _ _ _ _ (fun u _ => ha u) (fun v _ => hb v) hf,
      LinearMap.comp_apply, clear_vmul hc h]
  rfl

theorem atom_diag (hfin : Ev (FinSupp T)) (ha : Clear A) (hb : Clear B)
    (hc : Clean c) (hw : Output 𝓥 v W)
    (h : Ev (Fits (vsob 2) (pairDiag N (crossOp A B T))))
    (hg : OBall sharp (vsob (s+v)) (pairDiag N (crossOp A B T)) X) :
    OBall sharp (vsob s) (imprint N (atom₂ A B c W) T) X := by
  refine RBall.congr ?_ ((atom_exact hfin ha hb hc h W).mono fun g => g.symm)
  simpa only [one_mul] using ((hw.vmul hc).ink.ord.bd s).ap hg

theorem atom_lamp (hfin : Ev (FinSupp T)) (ha : Clear A) (hb : Clear B)
    (hc : Clean c) (hw : Output 𝓥 v W) (h : Lamp (crossOp A B T) X) :
    OBall sharp (vsob 0.9) (imprint N (atom₂ A B c W) T) (N ^ v * X) :=
  atom_diag hfin ha hb hc hw
    (h.weighs.pair.diag (by norm_num : (0:ℝ) ≤ 2)).fits
    (h.diag v (by rcases hw.order with rfl | rfl <;> norm_num))

theorem atom_stress (ha : Input 𝓥.wide a A) (hb : Input 𝓥.wide b B)
    (hc : Clean c) (hw : Output 𝓥 v W) (ord : a+b+v = 0)
    (n : InkOp 𝓥.narrow sharp a A ∨ InkOp 𝓥.narrow sharp b B)
    (hfin : Ev (FinSupp T)) (h : Light 𝓥 T Z) :
    OBall sharp (vsob 0.9) (imprint N (atom₂ A B c W) T) Z := by
  have g := h.cross ha.ink hb.ink ha.real hb.real n
  refine (atom_lamp hfin ha.clear hb.clear hc hw g).trans (.of_ev_eq ?_)
  filter_upwards [Freq.huge.pos] with _ p
  rw [← mul_assoc, ← Real.rpow_add p, add_comm v _, ord, Real.rpow_zero, one_mul]

theorem atom_pair (hfin : Ev (FinSupp T)) (ha : Clear A) (hb : Clear B)
    (hc : Clean c) (hw : Output 𝓥 v W) (h : PairCost sharp (crossOp A B T) X)
    (hs : 0 ≤ s) :
    OBall sharp (vsob s) (imprint N (atom₂ A B c W) T) (N ^ (s+v) * X) :=
  atom_diag hfin ha hb hc hw (h.diag (by norm_num : (0:ℝ) ≤ 2)).fits
    (h.diag (add_nonneg hs (by rcases hw.order with rfl | rfl <;> norm_num)))

end

theorem Duet.stress (hd : Duet 𝓥 R @F @f) (hfin : Ev (FinSupp T)) (h : Light 𝓥 T Z) :
    OBall sharp (vsob 0.9) (imprint N F T) Z := by
  induction hd with
  | lead _ hr hb hc hw ord =>
      exact atom_stress hr hb.wide hc hw (by rw [add_assoc, ord, neg_add_cancel])
        (.inr hb.ink) hfin h
  | lower ha hb hc hw ord _ n => exact atom_stress ha hb hc hw ord n hfin h
  | add _ _ ih ig =>
      simp only [map_add, LinearMap.add_apply]
      exact ih.add ig

section
variable [Fintype J] [Fintype K] [Fintype L] [Fintype M]
variable {A : Hy (FOp 3 I J)} {B : Hy (FOp 3 I K)} {C : Hy (FOp 3 I L)}
    {W : Hy (FOp 3 M I)} {c : Hy (Ink M (J × K × L))}

omit [QTAPI] [PairBoundsAPI] [Fintype M] [Fintype I] in
theorem peel_stress (ha : Clear A) (hd : Clear C)
    (h : ∀ j : J, OBall sharp (vsob s)
      (imprint N (atom₂ B (marker (pr j (A x)) ∘ₗ C) (block c j) W) T) X) :
    OBall sharp (vsob s) (imprint N (atom₃ A B C c W x) T) X := by
  have g : OBall sharp (vsob s)
      (∑ j, imprint N (atom₂ B (marker (pr j (A x)) ∘ₗ C) (block c j) W) T) X :=
    RBall.sum fun j _ => h j
  exact g.congr ((peel_once ha hd B c W x).mono fun e => by rw [e, map_sum, LinearMap.sum_apply])

omit [Freq] [QTAPI] [PairBoundsAPI] in
theorem atom_price (ord : a+b+d+v = -1) (n x z : ℝ) (p : 0 < n) :
    n ^ v * (n ^ b * ((n ^ (a+1) * x) * n ^ d * z)) = x * z := by
  have e : a+1+b+d+v = 0 := by
    calc
      _ = a+b+d+v+1 := by abel
      _ = _ := by rw [ord, neg_add_cancel]
  calc
    _ = n ^ (a+1+b+d+v) * (x*z) := by simp only [Real.rpow_add p]; ac_rfl
    _ = _ := by rw [e, Real.rpow_zero, one_mul]

theorem trio_gloss (ha : Input 𝓥.wide a A) (hb : Input 𝓥.wide b B) (hd : Input 𝓥.wide d C)
    (hc : Clean c) (hw : Output 𝓥 v W) (ord : a+b+d+v = -1)
    (hx : Low 0 x X) (hfin : Ev (FinSupp T)) (h : Gloss 𝓥 T) :
    OBall sharp (vsob 0.9) (imprint N (atom₃ A B C c W x) T) X := by
  refine peel_stress ha.clear hd.clear fun j => ?_
  have hx' : Low 1 (A x) (N ^ (a+1) * X) := by simpa only [zero_add] using ha.low hx
  have g := h.touch (hx'.pr j) hb.ink hd.ink hb.real hd.real
  refine (atom_lamp hfin hb.clear (clear_marker ha.clear hd.clear x j)
    (hc.block j) hw g.2).trans (.of_ev_eq ?_)
  filter_upwards [Freq.huge.pos] with _ p
  simpa only [Real.rpow_add p, mul_one, one_mul, mul_assoc, mul_left_comm, mul_comm] using
    atom_price ord _ X 1 p

theorem trio_pair (ha : Input 𝓥.wide a A) (hb : Input 𝓥.wide b B) (hd : Input 𝓥.wide d C)
    (hc : Clean c) (hw : Output 𝓥 v W) (ord : a+b+d+v = -1)
    (hx : Low (high-1) x X) (hfin : Ev (FinSupp T)) (h : PairCost sharp T Z)
    (hs : 0 ≤ s) :
    OBall sharp (vsob s) (imprint N (atom₃ A B C c W x) T) (N ^ s * (X*Z)) := by
  refine peel_stress ha.clear hd.clear fun j => ?_
  have g := (((ha.low' hx).pr j).acts .strong).comp hd.ink.acts .left
  refine (atom_pair hfin hb.clear (clear_marker ha.clear hd.clear x j)
    (hc.block j) hw (X := N^b*(N^(a+1)*X*N^d*Z)) ?_ hs).trans (.of_ev_eq ?_)
  · simp only [crossOp_eq, LinearMap.comp_apply]
    have h' : Weighs .weak T Z := h
    exact (h'.right g .left).left hb.ink.acts .left
  · filter_upwards [Freq.huge.pos] with _ p
    rw [Real.rpow_add p, mul_assoc, atom_price ord _ _ _ p]

end

theorem Trio.stress (hd : Trio 𝓥 R @G @g)
    (hx : Low 0 x X) (hfin : Ev (FinSupp T)) (h : Gloss 𝓥 T) :
    OBall sharp (vsob 0.9) (imprint N (G x) T) X := by
  induction hd with
  | lead _ hr hc hl hw ord =>
      exact trio_gloss hr hr hc.wide hl hw (by rw [add_assoc, ord]; norm_num) hx hfin h
  | lower ha hb hc hl hw ord _ => exact trio_gloss ha hb hc hl hw ord hx hfin h
  | add _ _ ih ig =>
      simp only [LinearMap.add_apply, map_add]
      exact ih.add ig

theorem Trio.fee (hd : Trio 𝓥 R @G @g)
    (hx : Low (high-1) x X) (hfin : Ev (FinSupp T)) (h : PairCost sharp T Z)
    (hs : 0 ≤ s) :
    OBall sharp (vsob s) (imprint N (G x) T) (N ^ s * (X*Z)) := by
  induction hd with
  | lead _ hr hc hl hw ord =>
      exact trio_pair hr hr hc.wide hl hw (by rw [add_assoc, ord]; norm_num) hx hfin h hs
  | lower ha hb hc hl hw ord _ => exact trio_pair ha hb hc hl hw ord hx hfin h hs
  | add _ _ ih ig =>
      simp only [LinearMap.add_apply, map_add]
      exact ih.add ig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Streak
