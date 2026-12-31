module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Patches

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

variable {d : ℕ} {m : Machine d}
local notation "Aut" d:arg => PC d ≃ PC d

/-- In both directions, continuously differentiable near point,
with derivative cost at point. -/
structure Tame (x : PC d) (K : ℝ) (f : Aut d) : Prop where
  regular : ContDiffAt ℝ 1 f x
  regular_symm : ContDiffAt ℝ 1 f.symm (f x)
  bound : ‖fderiv ℝ f x‖ ≤ K
  bound_symm : ‖fderiv ℝ f.symm (f x)‖ ≤ K

structure Route (m : Machine d) where
  src : m.Phase
  enter : Aut d
  path : List m.Edge
  tgt : m.Phase
  leave : Aut d

def cursor (T : Table m) (f : Aut d) (l : List m.Edge) :=
  f.trans (run T.act l)

namespace Route

variable (r : Route m)

/-- A valid itinerary inside the machine's disk. -/
structure Valid (T : Table m) (x : PC d) : Prop where
  trail : m.Trail r.src r.path r.tgt
  endpoint : cursor T r.enter r.path = r.leave
  reads (u e) : u ++ [e] <+: r.path → cursor T r.enter u x ∈ e.K
  exit : r.leave x ∈ m.disk

/-- Length and derivative costs along any segment, either direction. -/
structure Fast (T : Table m) (x : PC d) (K : ℝ) : Prop extends r.Valid T x where
  short : (r.path.length : ℝ) ≤ K
  access : ∀ u, u <+: r.path → Tame x K (cursor T r.enter u)
  tame : ∀ u v, u ++ v <+: r.path →
    Tame (cursor T r.enter u x) K (run T.act v)

end Route

namespace Scheme

variable (s : Scheme m)

/-- Expand a child route into parent steps. `U`: parent table. -/
def expand (U : Table m) (r : Route m) : Route m :=
  ⟨m.cut, r.enter.trans (s.emb U r.src), r.path.flatMap s.sub,
    m.cut, r.leave.trans (s.emb U r.tgt)⟩

/-- Expand, also taking the exit through the send link. -/
def send (U : Table m) (r : Route m) : Route m :=
  let e := s.expand U r
  ⟨e.src, e.enter, e.path ++ s.linkPath false, m.gate, r.leave.trans (s.link U false)⟩

/-- Expand with an entry from the receive link. -/
def recv (U : Table m) (r : Route m) : Route m :=
  let e := s.expand U r
  ⟨m.next m.gate, r.enter.trans (s.link U true), s.linkPath true ++ e.path, e.tgt, e.leave⟩

/-- Route at depth `i`, obtained by expansion from depth `i + n`
(initial variable in depth `i+n` coordinates). -/
inductive Expanded (a : Door d) (M : ℝ) (T : Table m) (x : PC d) :
    ℕ → ℕ → Route m → Prop
  | start {i r} : r.enter = Equiv.refl _ → r.path.length ≤ Nat.card m.Phase →
      r.Valid (s.level T i) x →
      Expanded a M T x i 0 r
  | plain {i n r} : Expanded a M T x (i+1) n r →
      Expanded a M T x i (n+1) (s.expand (s.level T i) r)
  | out {i n r} : Expanded a M T x (i+1) n r →
      r.tgt = m.gate → r.leave x ∈ a.band M false →
      Expanded a M T x i (n+1) (s.send (s.level T i) r)
  | via {i n r} : Expanded a M T x (i+1) n r →
      r.src = m.next m.gate → r.enter x ∈ a.band M true →
      Expanded a M T x i (n+1) (s.recv (s.level T i) r)

/-- Path costs at a single expansion. `Fast` controls derivatives of
every one-level prefix (including its inverse). -/
structure Cost (a : Door d) (M : ℝ) (U : Table m) : Prop where
  through (e : m.Edge) (x) : x ∈ e.K →
    Route.Fast ⟨m.cut, s.emb U e.src, s.sub e, m.cut,
      ((s.step U).act e).trans (s.emb U e.tgt)⟩ U x (M^64)
  send (x) : x ∈ a.band M false →
    Route.Fast ⟨m.cut, s.emb U m.gate, s.linkPath false, m.gate, s.link U false⟩ U x (M^64)
  recv (x) : x ∈ a.band M true →
    Route.Fast ⟨m.next m.gate, s.link U true, s.linkPath true, m.cut,
      s.emb U (m.next m.gate)⟩ U x (M^64)

/-- Costs under expansion, with prefactor `C` allowed to depend on radix.
Absolute exponents. -/
structure Bills (a : Door d) (M C : ℝ) (T : Table m) : Prop where
  one (i) : s.Cost a M (s.level T i)
  many {x i n r} : s.Expanded a M T x i n r →
    r.Fast (s.level T i) x (C * (M^64)^n)

end Scheme


open Set Filter Symp FinOrder
open scoped Topology

/-- Buffer for the landing at the parent. Any neighborhood of the box,
even just of its reserved axis, will do. -/
def Problem.Buffers (p : Problem d) (B : Door d → Bool → Set (PC d)) : Prop :=
  ∀ a ∈ p.doors, ∀ b, B a b ∈ 𝓝ˢ (a.axis b)

/-- Higher spatial orders. Uniform for a compact continuous (in order-`j`)
family of such roots. Use a singleton to get convergence at any given
parameter (requiring spatial regularity only at that one parameter value).
In particular smooth roots give convergence in every fixed higher order. -/
def Scheme.Higher (s : Scheme m) (k : ℕ) (η : ℝ) : Prop :=
  ∀ j : ℕ, k ≤ j →
    ∀ (A : Type) [TopologicalSpace A] [CompactSpace A] (T : A → Table m),
    (∀ a, FRoot (T a) k η) → (∀ a, FRegular (T a) j) →
    (∀ a, ∀ e : m.Edge, CConvOn j (𝓝 a) e.K (fun b => ⇑(T b e)) (T a e)) →
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ a,
      FClose (s.level (T a) i) nominal j ε

/-- Obligations for the reproduction scheme with one set of links (one door).
The only door-dependent part of the obligations is the links.
In `Through` use right errors like in the manuscript. -/
structure Scheme.Serves (s : Scheme m) (p : Problem d) (a : Door d)
    (B : Door d → Bool → Set (PC d)) (M : ℝ) (k D : ℕ) (η C : ℝ) : Prop
    extends s.Planned p.q M p.patch p.holes (a.model M) where
  through : Through s a M 1 k D η C
  higher : s.Higher k η
  ports {T} : FRoot T k η → ∀ i b, MapsTo (s.link (s.level T i) b) (a.band M b) (B a b)
  cost {T} : FRoot T k η → s.Bills a M C T

structure Scheme.Production (s : Scheme m) (p : Problem d)
    (B : Door d → Bool → Set (PC d)) (L : PC d →L[ℝ] PC d)
    (M ρ : ℝ) (k D : ℕ) (η C : ℝ) : Prop where
  clean (i : m.Phase) : CleanSlot p.q (m.slot i)
  divides : Nat.card m.Phase ∣ s.len
  centered : ∀ j x, x ∈ m.disk →
    CBound k (fun z => M • (s.base j z - s.base j 0) - L z) x ρ
  serves : ∀ a ∈ p.doors, ∃ links, (s.withLinks links).Serves p a B M k D η C

def Hierarchy : Prop :=
  ∃ c : ℕ, 0 < c ∧
    ∀ (d : ℕ), 2 ≤ d → ∀ (p : Problem d) B, p.Valid → p.Buffers B →
    ∀ (h D : ℕ), 0 < D →
    ∃ (k : ℕ) (L : PC d →L[ℝ] PC d), h < k ∧ Preserves (std d) (std d) L ∧
      ∀ᶠ n in atTop,
        ∃ (m : Machine d) (s : Scheme m), ∃ η > 0, ∃ C > 0,
          s.Production p B L (radix c n) (resolution n : ℝ)⁻¹ k D η C



/-! ### Request interface

Here is how to directly request a reproduction scheme, given just the external
instructions and reservations. No fit checks needed for instructions next to
the distinguished slot: pad on each side with a copy of its waiting instruction.
See also the more general `Problem.Valid`; e.g., if prescribing local traffic
to/from the boxes, request it also on these wait slots (include corresponding
versions; they must stay off the axes).
-/

def pad (air : Slot d) (rest : List (Slot d)) (doors : Set (Door d))
    (wrapRadius radius : ℝ) : Problem d where
  q :=
    { left := [air]
      air
      right := air :: rest
      radius
      wrapRadius }
  patch := IsPatch
  doors := doors

/-- Just the external list (cyclically starting at the distinguished slot)
and the door boxes. -/
theorem pad_valid
    (air : Slot d) (rest : List (Slot d)) (doors : Set (Door d))
    (reg : ∀ S ∈ air :: rest, RegularSlot S IsPatch ∧ HasAxis S)
    (wait : ∀ v ∈ air, v.word = [])
    (hne : doors.Nonempty) (hf : doors.Finite) (good : ∀ a ∈ doors, a.Valid)
    (hd : ∀ b, doors.PairwiseDisjoint (fun a => a.box b))
    (reserve : ∀ v ∈ air, ∀ a ∈ doors, ∀ b, Disjoint v.K (a.box b))
    (r : ℝ) (hr : 0 < r) :
    ∃ R, (pad air rest doors r R).Valid := by
  have hc : IsCompact (⋃ a ∈ doors, ⋃ b, a.box b) :=
    hf.isCompact_biUnion fun a ha => isCompact_iUnion (good a ha).compact
  obtain ⟨R, pos, room⟩ := hc.isBounded.subset_closedBall_lt 0 0
  let p := pad air rest doors r R
  have sub : ∀ S ∈ p.q.slots, S ∈ air :: rest := by
    intro S h
    change S ∈ air :: air :: air :: rest at h
    simp only [List.mem_cons, or_self_iff, ← or_assoc] at h
    exact List.mem_cons.mpr h
  have free : ∀ v ∈ air, Disjoint v.K p.holes := by
    intro v hv
    apply disjoint_left.mpr
    rintro x hx ⟨a,ha,b,hx'⟩
    exact disjoint_left.mp (reserve v hv a ha b) hx hx'
  have off (b) : ∀ v ∈ air, Disjoint v.K (p.axes b) := by
    intro v hv
    apply (free v hv).mono_right
    rintro x ⟨a,ha,hx⟩
    exact ⟨a,ha,b,(good a ha).axis_subset b hx⟩
  refine ⟨R,
    { pos := pos
      wrap_pos := hr
      regular := fun S h => (reg S (sub S h)).1
      hasAxis := fun S h => (reg S (sub S h)).2
      left := List.cons_ne_nil _ _
      right := List.cons_ne_nil _ _
      air := fun v hv => ⟨wait v hv, free v hv⟩
      send := ?_
      recv := off true
      convex := fun h j => .convex h j
      patch := fun _ => id
      finite := hf
      nonempty := hne
      door := good
      disjoint := hd
      room := ?_ }⟩
  · intro v hv
    rw [Version.image, Version.G, wait v hv]
    simpa only [Word.equiv_nil, Equiv.coe_refl, image_id] using off false v hv
  · rintro x ⟨a, ha, b, hx⟩
    exact room (mem_iUnion₂_of_mem ha (mem_iUnion_of_mem b hx))

/-! ### Right errors as permutations -/

open Metric

/-- If a right-error transformation is derivative-close to identity near
the patch, it can be made into a permutation without changing it near the
patch (so there's no need to assume injectivity separately). If derivative
closeness holds throughout a fixed neighborhood, can agree throughout a
fixed, possibly smaller, one. -/
theorem totalize_patch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Bil E} (hΩ : IsSymp Ω) {K : Set E}
    (h : ∃ D g, PatchEmb Ω D g ∧ K = g '' D) :
    ∃ η > 0, ∀ U ∈ 𝓝ˢ K, ∃ V ∈ 𝓝ˢ K, ∀ f : E → E,
      (∀ x ∈ U, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ (id - f) x‖ ≤ η) →
      ∃ e : Equiv.Perm E, EqOn e f V := by
  have small {p : ℝ → Prop} (hp : ∀ᶠ x in 𝓝 0, p x) : ∃ x > 0, p x :=
    ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).and
      (hp.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨D, g, hg, rfl⟩ := h
  -- Bounds for the parametrization and inverse on a fixed enlargement
  obtain ⟨r, hr, big⟩ := small (hg.eventually_cthickening hΩ)
  obtain ⟨C, hC⟩ := big.compact.exists_bound_of_continuousOn (f := fderiv ℝ g)
    (fun _ hx => ((big.contDiffAt hx).continuousAt_fderiv (by simp)).continuousWithinAt)
  obtain ⟨u, inv, -, hu, -⟩ := big.exists_inverse hΩ
  have localLip : LocallyLipschitzOn (g '' cthickening r D) u := by
    intro x hx
    obtain ⟨L, t, ht, lip⟩ := ((hu.self_of_nhdsSet x hx).of_le
      (by decide)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, lip⟩
  obtain ⟨L, lip⟩ := localLip.exists_lipschitzOnWith_of_compact big.compact_image
  have cf : Continuous (fun η : ℝ => (L : ℝ) * (η * C)) :=
    continuous_const.mul (continuous_id.mul continuous_const)
  obtain ⟨η, pos, shrink⟩ := small (cf.continuousAt.eventually_lt
    (continuousAt_const (y := 1)) (by simp))
  refine ⟨η, pos, fun U hU => ?_⟩
  -- Totalize from a smaller enlargement inside U
  obtain ⟨s, hs, fits⟩ := (hasBasis_nhdsSet_cthickening hg.compact).mem_iff.mp
    (inter_mem (cthickening_mem_nhdsSet D hr) (hg.tendsto hU))
  have sub := fits.trans inter_subset_left
  have into := image_subset_iff.mpr (fits.trans inter_subset_right)
  have a := big.mono sub hg.compact.cthickening (hg.convex.cthickening _)
  refine ⟨g '' cthickening s D, ?_, fun f hf => exists_equiv_eqOn a.compact_image.isBounded ?_
    ((a.compact_image.image_of_continuousOn (fun _ hx =>
      (hf _ (into hx)).1.continuousAt.continuousWithinAt)).isBounded)⟩
  · apply (eventually_image (by simp) (fun _ hx => hg.regularAt hΩ hx)).mpr
    exact (eventually_mem_set.mpr (cthickening_mem_nhdsSet D hs)).mono fun _ hx =>
      mem_image_of_mem g hx
  -- Injectivity: a coincidence would give ‖g x − g y‖ ≤ η C ‖x − y‖
  have dg x (hx : x ∈ cthickening s D) := (a.contDiffAt hx).differentiableAt (by simp)
  have df x hx := differentiableAt_id.sub (hf (g x) (fits hx).2).1
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ eq
  have mv := a.convex.norm_image_sub_le_of_norm_fderiv_le (C := η * C)
    (fun x h => (df x h).comp x (dg x h))
    (fun z hz => by
      rw [fderiv_comp _ (df z hz) (dg z hz)]
      exact (ContinuousLinearMap.opNorm_comp_le ..).trans
        (mul_le_mul (hf _ (fits hz).2).2 (hC _ (sub hz)) (norm_nonneg _) pos.le)) hy hx
  simp only [Function.comp_apply, Pi.sub_apply, id_eq, eq, sub_sub_sub_cancel_right] at mv
  have ll := lip.norm_sub_le (mem_image_of_mem g (sub hx)) (mem_image_of_mem g (sub hy))
  rw [inv.self_of_nhdsSet _ (sub hx), inv.self_of_nhdsSet _ (sub hy)] at ll
  replace ll := ll.trans (mul_le_mul_of_nonneg_left mv L.coe_nonneg)
  rw [← mul_assoc] at ll
  exact congrArg g (not_ne_iff.mp fun hne =>
    (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hne) shrink).not_ge ll)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
