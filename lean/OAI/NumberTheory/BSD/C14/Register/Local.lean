module

public import OAI.NumberTheory.BSD.C14.Register.Colim
public import OAI.NumberTheory.BSD.C14.Register.Bank

import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Bank from finite stages

This file reduces construction of a bank to finite calculations.
Assumes a rank lattice at each finite support, with compatible
actions. We extend the actions to the completed union and check
the laws there.

Two details:
* To avoid a finite check of gate covariance under arbitrary
  (possibly infinite) bit renaming, we deduce that property in
  the limit from (i) the case of non-bit renaming and (ii) an
  address-gate condition. We approximate any bit renaming by
  address gates, exactly matching on any specified finite support.
* We need neutral membership to reflect at each finite stage.
  A compatible Lipschitz detector ensures that neutral elements at
  larger supports cannot approximate a non-neutral element.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Filter

namespace OAI.NumberTheory.BSD.C14
universe u v

/-- A gate lives here. -/
@[expose] public def Hosted {σ : Type*} (S : Finset (Addr σ)) (g : Gate) : Prop :=
  g.On (bitPart S)

namespace Hosted

variable {σ : Type*} {S T : Finset (Addr σ)} {g k : Gate}

public theorem one (S : Finset (Addr σ)) : Hosted S 1 := Gate.on_one _

public theorem mul (hg : Hosted S g) (hk : Hosted S k) : Hosted S (g*k) := Gate.On.mul hg hk

public theorem iff_bits : Hosted S g ↔ bits g.bits ⊆ S := by
  rw [Hosted, g.on_iff, bits_subset]; rfl

public theorem mono (hg : Hosted S g) (h : S ⊆ T) : Hosted T g :=
  iff_bits.mpr ((iff_bits.mp hg).trans h)

public theorem of_on {s : Finset ℕ} (hg : g.On s) (h : bits s ⊆ S) : Hosted S g :=
  hg.mono (bits_subset.mp h)

public theorem tail (g : Gate) : ∀ᶠ (S : Finset (Addr σ)) in atTop, Hosted S g :=
  (eventually_ge_atTop (bits g.bits)).mono fun _ h => iff_bits.mpr h

public theorem move_fixed (hg : Hosted S g) {r : Rename σ} (hr : r.bit = 1) :
    Hosted (r.map S) g := by
  apply iff_bits.mpr
  intro a ha
  have hs := Rename.apply_mem_map (r := r) |>.mpr ((iff_bits.mp hg) ha)
  obtain ⟨i, hi, rfl⟩ := mem_bits.mp ha
  rwa [Rename.apply_bit, hr] at hs

public theorem fixed_of_addr (hg : Hosted S g) {p} (ha : g.Addr p)
    {i} (hi : i ∉ bitPart S) : p i = i := by
  have h (x : TapeBits) : x i = x (p.symm i) := by
    have h := ha x (p.symm i)
    rwa [p.apply_symm_apply, Based.out hg _ hi] at h
  by_contra hne
  have hne' : p.symm i ≠ i := fun he => hne (p.eq_symm_apply.mp he.symm)
  simpa [hne'] using h (fun j => decide (j = i))

public theorem preserves_of_addr (hg : Hosted S g) {p} (ha : g.Addr p)
    (i) : p i ∈ bitPart S ↔ i ∈ bitPart S := by
  constructor
  · contrapose!
    intro hi; rwa [fixed_of_addr hg ha hi]
  · contrapose!
    intro hi
    have he := p.injective (fixed_of_addr hg ha hi)
    rwa [he] at hi

public theorem map_addr (hg : Hosted S g) {p} (ha : g.Addr p) :
    (Rename.ofBit p).map S = S := by
  ext a
  obtain ⟨a, rfl⟩ := (Rename.ofBit p).surjective a
  rw [Rename.apply_mem_map]
  cases a using Addr.cases_bit_slot with
  | bit i => simpa using (hg.preserves_of_addr ha i).symm
  | slot => rfl

end Hosted

variable {σ : Type (max u v)}
  (N : RankNet.{max u v,v} (Finset (Addr σ)))

/-- Local hypotheses on a directed system indexed by supports,
sufficient to make a bank. -/
public structure LocalBank where
  normalized (S) : N.scale S * total (N.A S) = 1
  indep {S T} (d : Disjoint S T) (x : N.A S) (y : N.A T) :
    N.scale (S ∪ T) * len (N.up Finset.subset_union_left x ⊓
      N.up Finset.subset_union_right y : N.A (S ∪ T)) =
      (N.scale S * len x) * (N.scale T * len y)

  clean (S) : Set (N.A S)
  basis (S) : IsBasisLattice (clean S)
  test (S) : N.A S → ℝ
  test_zero (S) (x) : test S x = 0 ↔ x ∈ clean S
  test_up {S T} (h : S ⊆ T) (x) : test T (N.up h x) = test S x
  test_lip (S) (x y) : dist (test S x) (test S y) ≤ N.scale S * dist x y

  op (S) (g) : Hosted S g → RIso (N.A S) (N.A S)
  op_clean (S) (g) (h) : Set.MapsTo (op S g h) (clean S) (clean S)
  op_one (S) (x) : op S 1 (.one S) x = x
  op_mul {S g k} (hg : Hosted S g) (hk : Hosted S k) (x) :
    op S (g*k) (hg.mul hk) x = op S g hg (op S k hk x)
  op_up {S T} (h : S ⊆ T) (g) (hg : Hosted S g) (x) :
    op T g (hg.mono h) (N.up h x) = N.up h (op S g hg x)
  op_fix {S} {g : Gate} (d : Disjoint (bits g.bits) S) (x : N.A S) :
    op (bits g.bits ∪ S) g (.of_on g.on_bits Finset.subset_union_left)
      (N.up Finset.subset_union_right x) = N.up Finset.subset_union_right x

  relabel {S T} (r : Rename σ) : r.map S = T → RIso (N.A S) (N.A T)
  rel_clean {S T} (r : Rename σ) (h : r.map S = T) :
    Set.MapsTo (relabel r h) (clean S) (clean T)
  rel_one {S} (x) : relabel 1 (Rename.one_map S) x = x
  rel_mul {S T U} (r s : Rename σ) (hs : s.map S = T) (hr : r.map T = U)
      (ht : (r*s).map S = U) (x) :
    relabel (r*s) ht x = relabel r hr (relabel s hs x)
  rel_congr {S T} (r s : Rename σ) (hr : r.map S = T) (hs : s.map S = T)
      (h : Set.EqOn r s S) (x) :
    relabel r hr x = relabel s hs x
  rel_up {S T : Finset (Addr σ)} (h : S ⊆ T) (r : Rename σ) (x) :
    relabel r rfl (N.up h x) = N.up (r.map_mono h) (relabel r rfl x)
  rel_op_fixed (r : Rename σ) (hr : r.bit = 1) {S g} (hg : Hosted S g) (x) :
    relabel r rfl (op S g hg x) =
      op (r.map S) g (hg.move_fixed hr) (relabel r rfl x)
  op_addr {S g} (hg : Hosted S g) {p} (ha : g.Addr p) (x) :
    op S g hg x = relabel (.ofBit p) (hg.map_addr ha) x

variable {N}

namespace LocalBank

/-- Output with compatibility. -/
public structure Build (D : LocalBank N) where
  bank : Bank σ
  put (S) : N.A S → bank.L
  embed (S) : Embed (N.scale S) (put S)
  here (S) (x) : bank.Here S (put S x)
  onto {S z} : bank.Here S z → ∃ x, put S x = z
  neutral (S) (x) : put S x ∈ bank.neutral ↔ x ∈ D.clean S
  dense_fin : Dense {z : bank.L | ∃ S, bank.Here S z}
  neutral_dense : (bank.neutral : Set bank.L) ⊆
    closure {z : bank.L | z ∈ bank.neutral ∧ ∃ S, bank.Here S z}
  put_up {S T} (h : S ⊆ T) (x) : put T (N.up h x) = put S x
  put_op {S g} (hg : Hosted S g) (x) : put S (D.op S g hg x) = bank.gate g (put S x)
  put_relabel {S} (r) (x : N.A S) :
    put _ (D.relabel r rfl x) = bank.rename r (put S x)

variable (D : LocalBank N) (C : N.Limit)
  {S T : Finset (Addr σ)} {I J : Set (Addr σ)}


/-! ## Support -/

theorem basis_sub (I : Set (Addr σ)) :
    IsBasisLattice {z : C.L | ∃ S : Finset (Addr σ), ↑S ⊆ I ∧ ∃ x, C.incl S x = z} := by
  let s := {S : Finset (Addr σ) | ↑S ⊆ I}
  have hs : s.Nonempty := ⟨∅, by simp [s]⟩
  refine C.isBasis_sub hs ?_
  intro S hS T hT
  exact ⟨S ∪ T, show ↑(S ∪ T : Finset _) ⊆ I by rw [Finset.coe_union]; exact Set.union_subset hS hT,
    Finset.subset_union_left, Finset.subset_union_right⟩

def sub (I : Set (Addr σ)) : CompleteSublattice C.L :=
  (basis_sub C I).complete

theorem incl_mem (h : ↑S ⊆ I) (x) : C.incl S x ∈ sub C I :=
  (basis_sub C I).subset_complete ⟨S, h, x, rfl⟩

theorem sub_induction {P : C.L → Prop} (h : IsClosed {z | P z})
    (hp : ∀ (S : Finset (Addr σ)), ↑S ⊆ I → ∀ x, P (C.incl S x))
    {z} (hz : z ∈ sub C I) : P z := by
  refine closure_minimal ?_ h ((basis_sub C I).mem_complete.mp hz)
  rintro _ ⟨S, hS, x, rfl⟩
  exact hp _ hS x

theorem sub_mono : Monotone (sub C) := by
  intro I J h z
  exact sub_induction C (sub C J).isClosed
    (fun _ hS x => incl_mem C (hS.trans h) x)

theorem sub_fin {z} (hz : z ∈ sub C S) : ∃ x, C.incl S x = z :=
  sub_induction C (C.isClosed_range S)
    (fun _ h x => ⟨_, C.incl_up h x⟩) hz

include D in
theorem independent (d : Disjoint I J) {x y} (hx : x ∈ sub C I) (hy : y ∈ sub C J) :
    len (x ⊓ y) = len x * len y := by
  refine sub_induction C (P := fun x => len (x ⊓ y) = len x * len y)
    (by apply isClosed_eq <;> fun_prop) ?_ hx
  intro S hS x
  refine sub_induction C (P := fun y =>
    len (C.incl S x ⊓ y) = len (C.incl S x) * len y)
    (by apply isClosed_eq <;> fun_prop) ?_ hy
  intro T hT y
  rw [(C.embed S).len_eq, (C.embed T).len_eq,
    ← C.incl_up (show S ≤ S ∪ T from Finset.subset_union_left) x,
    ← C.incl_up (show T ≤ S ∪ T from Finset.subset_union_right) y,
    ← (C.embed _).inf, (C.embed _).len_eq]
  exact D.indep (Finset.disjoint_coe.mp (d.mono hS hT)) x y

/-! ## Neutral sublattice -/

theorem clean_up (h : S ⊆ T) (x) : N.up h x ∈ D.clean T ↔ x ∈ D.clean S := by
  rw [← D.test_zero, D.test_up, D.test_zero]

theorem basis_neutral :
    IsBasisLattice {z : C.L | ∃ S, ∃ x ∈ D.clean S, C.incl S x = z} :=
  C.isBasis_cocone D.basis (fun _ _ h _ => (D.clean_up h _).mpr)

def neutral : CompleteSublattice C.L :=
  (D.basis_neutral C).complete

theorem neutral_induction {P : C.L → Prop} (h : IsClosed {z | P z})
    (hp : ∀ S, ∀ x ∈ D.clean S, P (C.incl S x))
    {z} (hz : z ∈ D.neutral C) : P z := by
  refine closure_minimal ?_ h ((D.basis_neutral C).mem_complete.mp hz)
  rintro _ ⟨S, x, hx, rfl⟩
  exact hp S x hx

theorem incl_neutral (S) (x) : C.incl S x ∈ D.neutral C ↔ x ∈ D.clean S := by
  refine ⟨fun hz => ?_, fun hx => (D.basis_neutral C).subset_complete ⟨S, x, hx, rfl⟩⟩
  obtain ⟨test, hc, ht⟩ := C.extend (eventually_true _) (fun T _ => D.test T)
    (fun _ _ h _ _ => D.test_up h) (fun T _ => D.test_lip T)
  rw [← D.test_zero, ← ht S trivial]
  exact D.neutral_induction C (isClosed_eq hc continuous_const)
    (fun T y hy => (ht T trivial y).trans ((D.test_zero T y).mpr hy)) hz

/-! ## Gates -/

theorem extend_op (g : Gate) :
    ∃ a : RIso C.L C.L, ∀ S (h : Hosted S g) x,
      a (C.incl S x) = C.incl S (D.op S g h x) := by
  refine C.extend_iso (Hosted.tail g) (fun S h x => C.incl S (D.op S g h x)) ?_ ?_ ?_
  · intro S T h hg hg' x
    rw [D.op_up h g hg, C.incl_up]
  · intro S hg
    rw [← mul_one (N.scale S)]
    exact (C.embed S).comp (D.op S g hg).embed
  · filter_upwards [Hosted.tail g] with S hg x
    exact ⟨S, hg, _, congrArg _ ((D.op S g hg).apply_symm_apply x)⟩

def gate (g : Gate) : RIso C.L C.L :=
  (D.extend_op C g).choose

theorem gate_incl {g} (hg : Hosted S g) (x) :
    D.gate C g (C.incl S x) = C.incl S (D.op S g hg x) :=
  (D.extend_op C g).choose_spec S hg x

theorem gate_one : D.gate C 1 = 1 := by
  apply RIso.ext
  refine C.induction (isClosed_eq (D.gate C 1).toPush.continuous
    (RIso.toPush _).continuous) ?_
  intro S x
  rw [D.gate_incl C (.one S), D.op_one, RIso.one_apply]

theorem gate_mul (g k) : D.gate C (g*k) = D.gate C g * D.gate C k := by
  apply RIso.ext
  refine C.induction' (isClosed_eq (RIso.toPush _).continuous
    (RIso.toPush _).continuous) ?_
  filter_upwards [Hosted.tail g, Hosted.tail k] with S hg hk x
  rw [D.gate_incl C (hg.mul hk), RIso.mul_apply, D.gate_incl C hk,
    D.gate_incl C hg, D.op_mul]

theorem gate_fix {g : Gate} {w : Set ℕ} (hg : g.On w)
    (hd : Disjoint (Addr.bit '' w) I) {z} (hz : z ∈ sub C I) :
    D.gate C g z = z := by
  refine sub_induction C (isClosed_eq (D.gate C g).toPush.continuous continuous_id') ?_ hz
  intro S hS x
  have d : Disjoint (bits g.bits) S := by
    rw [← Finset.disjoint_coe, coe_bits]
    exact hd.mono (Set.image_mono ((g.on_iff).mp hg)) hS
  have h : Hosted (bits g.bits ∪ S) g := Hosted.iff_bits.mpr Finset.subset_union_left
  rw [← C.incl_up (show S ≤ bits g.bits ∪ S from Finset.subset_union_right),
    D.gate_incl C h, D.op_fix d]

theorem gate_mem {g : Gate} {w : Set ℕ} (hg : g.On w)
    (hw : Addr.bit '' w ⊆ I) {z} (hz : z ∈ sub C I) :
    D.gate C g z ∈ sub C I := by
  refine sub_induction C ((sub C I).isClosed.preimage (D.gate C g).toPush.continuous) ?_ hz
  intro S hS x
  have h : Hosted (bits g.bits ∪ S) g := Hosted.iff_bits.mpr Finset.subset_union_left
  rw [← C.incl_up (show S ≤ bits g.bits ∪ S from Finset.subset_union_right),
    D.gate_incl C h]
  apply incl_mem
  rw [Finset.coe_union, coe_bits]
  exact Set.union_subset ((Set.image_mono (g.on_iff.mp hg)).trans hw) hS

theorem gate_neutral (g) {z} (hz : z ∈ D.neutral C) :
    D.gate C g z ∈ D.neutral C := by
  refine D.neutral_induction C
    ((D.neutral C).isClosed.preimage (D.gate C g).toPush.continuous) ?_ hz
  intro S x hx
  change D.gate C g (C.incl S x) ∈ D.neutral C
  have h : Hosted (bits g.bits ∪ S) g := Hosted.iff_bits.mpr Finset.subset_union_left
  rw [← C.incl_up (show S ≤ bits g.bits ∪ S from Finset.subset_union_right),
    D.gate_incl C h, D.incl_neutral]
  exact D.op_clean _ _ _ ((D.clean_up _ _).mpr hx)

/-! ## Address renamings -/

include D in
theorem scale_relabel (r : Rename σ) (h : r.map S = T) :
    N.scale S = N.scale T := by
  have htot : total (N.A T) = total (N.A S) :=
    ((D.relabel r h).embed.toGrade.total_eq).trans (one_mul _)
  have hne : total (N.A S) ≠ 0 := fun hzero =>
    one_ne_zero ((D.normalized S).symm.trans (by rw [hzero, mul_zero]))
  apply mul_right_cancel₀ hne
  rw [D.normalized, ← htot, D.normalized]

theorem rel_onto (r : Rename σ) (h : r.map S = T) (y : N.A T) :
    ∃ x : N.A S, C.incl _ (D.relabel r rfl x) = C.incl T y := by
  subst T
  exact ⟨_, congrArg _ ((D.relabel r rfl).apply_symm_apply y)⟩

theorem extend_relabel (r : Rename σ) :
    ∃ a : RIso C.L C.L, ∀ S (x : N.A S),
      a (C.incl S x) = C.incl _ (D.relabel r rfl x) := by
  suffices hh : ∃ a : RIso C.L C.L, ∀ S, True → ∀ x : N.A S,
      a (C.incl S x) = C.incl _ (D.relabel r rfl x) by simpa using hh
  refine C.extend_iso (eventually_true _)
    (fun _ _ x => C.incl _ (D.relabel r rfl x)) ?_ ?_ ?_
  · intro S T h _ _ x
    rw [D.rel_up, C.incl_up]
  · intro S _
    rw [D.scale_relabel r (S := S) rfl, ← mul_one (N.scale _)]
    exact (C.embed _).comp (D.relabel r rfl).embed
  · exact Eventually.of_forall fun T y =>
      ⟨_, trivial, D.rel_onto C r (r.map_inv_map T) y⟩

def rename (r : Rename σ) : RIso C.L C.L :=
  (D.extend_relabel C r).choose

theorem rename_incl (r : Rename σ) (h : r.map S = T) (x) :
    D.rename C r (C.incl S x) = C.incl T (D.relabel r h x) := by
  subst T
  exact (D.extend_relabel C r).choose_spec S x

theorem rename_one : D.rename C 1 = 1 := by
  apply RIso.ext
  refine C.induction (isClosed_eq (RIso.toPush _).continuous
    (RIso.toPush _).continuous) ?_
  intro S x
  rw [D.rename_incl C _ (Rename.one_map S), D.rel_one, RIso.one_apply]

theorem rename_mul (r s) : D.rename C (r*s) = D.rename C r * D.rename C s := by
  apply RIso.ext
  refine C.induction (isClosed_eq (RIso.toPush _).continuous
    (RIso.toPush _).continuous) ?_
  intro S x
  rw [D.rename_incl C _ (Rename.mul_map r s S), RIso.mul_apply,
    D.rename_incl C s rfl, D.rename_incl C r rfl, D.rel_mul r s rfl rfl]

theorem rename_congr {z} (hz : z ∈ sub C I) {r s : Rename σ}
    (h : Set.EqOn r s I) : D.rename C r z = D.rename C s z := by
  refine sub_induction C (isClosed_eq (D.rename C r).toPush.continuous
    (D.rename C s).toPush.continuous) ?_ hz
  intro S hS x
  rw [D.rename_incl C r (Rename.map_congr (h.mono hS)), D.rename_incl C s rfl,
    D.rel_congr r s _ rfl (h.mono hS)]

theorem rename_mem (r : Rename σ) {z} (hz : z ∈ sub C I) :
    D.rename C r z ∈ sub C (r '' I) := by
  refine sub_induction C
    ((sub C (r '' I)).isClosed.preimage (D.rename C r).toPush.continuous) ?_ hz
  intro S hS x
  rw [D.rename_incl C r rfl]
  exact incl_mem C (by rw [Rename.coe_map]; exact Set.image_mono hS) _

theorem rename_neutral (r) {z} (hz : z ∈ D.neutral C) :
    D.rename C r z ∈ D.neutral C := by
  refine D.neutral_induction C
    ((D.neutral C).isClosed.preimage (D.rename C r).toPush.continuous) ?_ hz
  intro S x hx
  rw [D.rename_incl C r rfl]
  exact (D.incl_neutral C _ _).mpr (D.rel_clean r rfl hx)

/-! ## Rename covariance -/

theorem gate_addr {g : Gate} {p} (ha : g.Addr p) :
    D.gate C g = D.rename C (.ofBit p) := by
  apply RIso.ext
  refine C.induction' (isClosed_eq (RIso.toPush _).continuous
    (RIso.toPush _).continuous) ?_
  filter_upwards [Hosted.tail g] with S hg x
  rw [D.gate_incl C hg, D.rename_incl C _ (hg.map_addr ha), D.op_addr hg ha]

theorem rename_gate_fixed (r : Rename σ) (hr : r.bit = 1) (g) (z) :
    D.rename C r (D.gate C g z) = D.gate C g (D.rename C r z) := by
  have cr := (D.rename C r).toPush.continuous
  have cg := (D.gate C g).toPush.continuous
  refine C.induction' (isClosed_eq (cr.comp cg) (cg.comp cr)) ?_ z
  filter_upwards [Hosted.tail g] with S hg x
  rw [D.gate_incl C hg, D.rename_incl C r rfl, D.rename_incl C r rfl,
    D.gate_incl C (hg.move_fixed hr), D.rel_op_fixed r hr]

/-- First handle pure bit renaming. Approximate by a gate on any finite
support containing the support of g. -/
theorem rename_gate_bit (q : Equiv.Perm ℕ) (g) (z) :
    D.rename C (.ofBit q) (D.gate C g z) =
      D.gate C (Gate.rename q.toEmbedding g) (D.rename C (.ofBit q) z) := by
  have cr := (D.rename C (.ofBit q)).toPush.continuous
  refine C.induction' (isClosed_eq (cr.comp (RIso.toPush _).continuous)
    ((RIso.toPush _).continuous.comp cr)) ?_ z
  filter_upwards [Hosted.tail g] with S hg x
  obtain ⟨k, _, p, hk, hp⟩ := Gate.exists_addr_between (.refl ℕ)
    q.toEmbedding (bitPart S).finite_toSet
  have he : Set.EqOn (Rename.ofBit q) (Rename.ofBit p) (↑S : Set (Addr σ)) := by
    intro a ha
    cases a using Addr.cases_bit_slot with
    | bit i => exact congrArg Addr.bit (hp i (mem_bitPart.mpr ha)).symm
    | slot => rfl
  have he' : Gate.rename q.toEmbedding g = Gate.rename p.toEmbedding g :=
    Gate.On.rename_congr hg (fun _ hi => (hp _ hi).symm)
  have hx : C.incl S x ∈ sub C S := incl_mem C le_rfl x
  have hy : D.gate C g (C.incl S x) ∈ sub C S := by
    rw [D.gate_incl C hg]
    exact incl_mem C le_rfl _
  rw [he', D.rename_congr C hy he, D.rename_congr C hx he, ← D.gate_addr C hk,
    ← RIso.mul_apply, ← RIso.mul_apply, ← D.gate_mul, ← D.gate_mul, hk.mul_eq]

theorem rename_gate (r : Rename σ) (g) (z) :
    D.rename C r (D.gate C g z) =
      D.gate C (Gate.rename r.bit.toEmbedding g) (D.rename C r z) := by
  let s : Rename σ := (Rename.ofBit r.bit)⁻¹ * r
  have hs : s.bit = 1 := by simp [s]
  have h : D.rename C r = D.rename C (.ofBit r.bit) * D.rename C s := by
    rw [← D.rename_mul]
    simp [s]
  rw [h, RIso.mul_apply, RIso.mul_apply, D.rename_gate_fixed C s hs,
    D.rename_gate_bit]

/-! ## Conclusion -/

def assemble : Bank σ where
  L := C.L
  total_eq := (C.total_eq ∅).trans (D.normalized ∅)
  sub := sub C
  sub_mono := sub_mono C
  indep d _ _ hx hy := D.independent C d hx hy
  neutral := D.neutral C
  rename :=
    { toFun := D.rename C
      map_one' := D.rename_one C
      map_mul' := D.rename_mul C }
  rename_congr hz _ _ h := D.rename_congr C hz h
  rename_mem r hz := D.rename_mem C r hz
  rename_neutral r hz := D.rename_neutral C r hz
  gate :=
    { toFun := D.gate C
      map_one' := D.gate_one C
      map_mul' := D.gate_mul C }
  gate_fix hz _ _ hg hd := D.gate_fix C hg hd hz
  gate_mem hz _ _ hg hw := D.gate_mem C hg hw hz
  gate_neutral g hz := D.gate_neutral C g hz
  rename_gate := D.rename_gate C
  gate_addr h := D.gate_addr C h

set_option backward.isDefEq.respectTransparency false in
def ofLimit (C : N.Limit) : Build D where
  bank := D.assemble C
  put := C.incl
  embed := C.embed
  here _ := incl_mem C le_rfl
  onto hz := sub_fin C hz
  neutral := D.incl_neutral C
  dense_fin := by
    apply C.dense.mono
    rw [Set.iUnion_subset_iff]
    rintro S _ ⟨x, rfl⟩
    exact ⟨S, incl_mem C le_rfl x⟩
  neutral_dense := by
    intro z hz
    refine closure_mono ?_ ((D.basis_neutral C).mem_complete.mp hz)
    rintro _ ⟨S, x, hx, rfl⟩
    exact ⟨(D.incl_neutral C S x).mpr hx, S, incl_mem C le_rfl x⟩
  put_up h := C.incl_up h
  put_op h x := (D.gate_incl C h x).symm
  put_relabel r x := (D.rename_incl C r rfl x).symm

public def build : Build D := D.ofLimit N.limit

end LocalBank
end OAI.NumberTheory.BSD.C14
