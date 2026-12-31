module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Target
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

/-!
# Setting for both halves of the corridor estimate

We will ultimately work at a specially chosen large tile scale K,
in effect the polynomial budget of the high frequency argument.
Even at this scale K, we will want vacuum accuracy sufficiently high.

Here is the strategy at the heart of the proof. At a diagonal stage,
K is larger than every fixed power of the geometric scale k and
vacuum errors are negligible to all orders in K. The time allowance
on diagonalized patches lets us choose a second, slow scale Q exceeding
all powers of the low geometry parameter A, with Q times the duration still
small relative to log K (fits our budget). See `Bank`.

* In this situation the low estimate suffices in a qualitative formulation
  asserting disappearance of roughly unit-size solutions with negligible
  forcing, as long as we already control higher derivatives moderately
  (definition `Low`).
* Also K will be enough to pay for a high frequency certificate,
  by an argument dividing growth into rates (paid for at the slow scale)
  and endpoints (growing within polynomial budgets in K).
* From the certificate follows a tame high estimate up to a C¹ loss term.
  Backing out from this asymptotic case will let us absorb this low-order
  remainder.

This module fixes the geometric
setting and gives some prerequisites including a countability argument
to allow diagonalization over the low geometry assumptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough

set_option autoImplicit false

noncomputable section
open scoped Price
open scoped Accelerate

@[expose] public section

open Set

namespace Corridor

variable (c : Corridor)

/-- Slant the top null face very slightly; an outflow margin
for the high frequency argument. -/
def exit (k : ℝ) (x : X 4) : ℝ :=
  x 0 - c.hi 0 + k⁻¹ / 2 + (x 1 - c.lo 1) * (k⁻¹)^4

def inner (k : ℝ) : Set (X 4) :=
  c.rect ∩ {x | c.exit k x < 0}

def inside (k : ℝ) : Set (X 4) :=
  c.B.y '' c.inner k

/-- Solution on the larger, slanted domain where the high estimate can
be closed up to a low norm there. -/
structure Sol {s : Shape} (k : ℝ) (Z : Set (X 4)) (f u : Field s) : Prop where
  nice : Nice u (c.inside k) Z
  eqn : ∀ x ∈ c.inside k, pds [0, 0] u x - (c.B.wave s x).acc u x = f x

end Corridor

/-- A corridor and geometric scale. -/
structure Patch where
  k : ℝ
  c : Corridor
  deriving Inhabited

namespace Patch

variable (p : Patch)

structure Ok : Prop extends p.c.Valid [] 0 p.k where
  big : 10 ≤ p.k
  short : p.c.Coarse p.k []

def span := 1 + p.c.width 0 + p.c.width 1

lemma Ok.pos {p : Patch} (h : p.Ok) : 0 < p.k := by price only [h.big]
lemma Ok.one {p : Patch} (h : p.Ok) : 1 ≤ p.k := by price only [h.big]

open Topology in
lemma Ok.nearby {p : Patch} (h : p.Ok) {x} (m : x ∈ p.c.rect) :
    p.c.enlarge p.k ∈ 𝓝 x :=
  pi_Icc_mem_nhds
    (fun i => (sub_lt_self _ (inv_pos.mpr h.pos)).trans_le (m.1 i))
    (fun i => (m.2 i).trans_lt (lt_add_of_pos_right _ (inv_pos.mpr h.pos)))

lemma Ok.bodies {p : Patch} (h : p.Ok) : p.c.rect ⊆ p.c.enlarge p.k :=
  fun _ m => mem_of_mem_nhds (h.nearby m)

end Patch

/-- Geometry at a larger tile scale K. The coarse data have symbol
estimates with exponents proportional to δ (usually very small). -/
structure Calm (K : Scale) (p : ℋ Patch) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  ok : Ev p.Ok
  size : K.Bd δ p.k
  coarse (w) : Ev (p.c.Coarse p.k w)
  reg (x : ℋ (X 4)) : Ev (x ∈ p.c.enlarge p.k) →
    K.Bd 0 (temporalSize (ER.tensor p.c.B.g (p.c.B.y x)))

/-- Geometric hypotheses for the diagonal case. -/
structure Bank (K Q : Scale) (p : ℋ Patch) : Prop extends Calm K p 0 where
  probe (a) : Ev (p.c.Valid [a] 0 p.k)
  cheap : Q.Bd 0 p.c.A
  room : Ev (100 * (Q.val * p.span) ≤ Real.log K.val)
  acc (N : ℕ) : Ev (∀ x ∈ p.c.enlarge p.k, ‖p.c.B.error (p.c.B.y x)‖ ≤ (K.val^N)⁻¹)

/-- Situation of the low estimate. -/
structure LowData {s : Shape} (K Q : Scale) (p : ℋ Patch) (Z : ℋ (Set (X 4)))
    (f u : ℋ (Field s)) : Prop extends Bank K Q p where
  adm : Ev (p.c.Admissible p.k Z)
  sol : Ev (p.c.Sol p.k Z f u)
  source (N : ℕ) : Ev (Upr f p.c.pts 0 (K.val^N)⁻¹)
  modt (j) : ∃ N : ℕ, Ev (Upr u (p.c.inside p.k) j (K.val^N))

/-- Low estimate, qualitative. It suffices to state a small
universal bound on a low norm. -/
def Low : Prop :=
  ∀ (s : Shape) (K Q : Scale) (p : ℋ Patch) (Z : ℋ (Set (X 4)))
    (f u : ℋ (Field s)),
    LowData K Q p Z f u →
    Ev (Upr u (p.c.inside p.k) 1 (1/2))

end

open Set

/-! ### Elementary lemmas -/

public section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : X 4 → V}
  {D S Z : Set (X 4)} {m n : ℕ} {A B : ℝ}

/-- Extend data on a compact set by smoothly returning to a constant. -/
lemma extend_on {K U : Set (X 4)} (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    {f : X 4 → V} (hf : COn ⊤ f U) (b : V) :
    ∃ g : X 4 → V, (∀ x, CAt ⊤ g x) ∧ EqOn g f K ∧ (∃ C, ∀ x, ‖g x‖ ≤ C) ∧
      ∀ x, g x = b ∨ x ∈ U ∧ ∃ t : ℝ, g x = t • (f x - b) + b := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hs
  obtain ⟨p, one, zero, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (X 4)) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  let g := fun x => p x • (f x - b) + b
  have off (x) (hx : x ∉ L) : g x = b := by simp [g, zero x hx]
  have c (x) : CAt ⊤ g x := by
    by_cases hx : x ∈ L
    · exact (p.contMDiff.contDiff.contDiffAt.smul
        ((hf x (hLU hx)).sub (CAt.const _))).add (CAt.const _)
    · exact (CAt.const b).congr ((hL.isClosed.isOpen_compl.eventually_mem hx).mono off)
  refine ⟨g, c, fun x hx => ?_, ?_, ?_⟩
  · simp [g, one.self_of_nhdsSet x hx]
  · obtain ⟨C, h⟩ := hL.exists_bound_of_continuousOn (f := g)
      fun x _ => (c x).continuousAt.continuousWithinAt
    refine ⟨max C ‖b‖, fun x => ?_⟩
    by_cases hx : x ∈ L
    · exact (h x hx).trans (le_max_left ..)
    · rw [off x hx]; exact le_max_right ..
  · intro x
    by_cases hx : x ∈ L
    · exact .inr ⟨hLU hx, _, rfl⟩
    · exact .inl (off x hx)

lemma Nice.mono (h : Nice u D Z) (hS : S ⊆ D) : Nice u S Z where
  smooth := by obtain ⟨t, o, d, s⟩ := h.smooth; exact ⟨_, o, hS.trans d, s⟩
  support x hx := h.support x (hS hx)

lemma Nice.cat (h : Nice u D Z) {x} (hx : x ∈ D) : CAt ⊤ u x := by
  obtain ⟨_, _, d, s⟩ := h.smooth
  exact s _ (d hx)

lemma Nice.smul (h : Nice u D Z) (r : ℝ) : Nice (r • u) D Z where
  smooth := by
    obtain ⟨t, o, d, s⟩ := h.smooth
    exact ⟨t, o, d, fun _ hx => (CAt.const r).smul (s _ hx)⟩
  support x hx hz := by rw [Pi.smul_apply, h.support x hx hz, smul_zero]

lemma Upr.mono (h : Upr u D m A) (hAB : A ≤ B) : Upr u D m B :=
  fun _ hx _ hw => (h _ hx _ hw).trans hAB

lemma Upr.on (h : Upr u D m A) (hS : S ⊆ D) : Upr u S m A :=
  fun _ hx => h _ (hS hx)

lemma Upr.lower (h : Upr u D m A) (hn : n ≤ m) : Upr u D n A :=
  fun _ hx _ hw => h _ hx _ (hw.trans hn)

lemma pds_csmul (w : List (Fin 4)) (r : ℝ) {x} (hu : CAt ⊤ u x) :
    pds w (r • u) x = r • pds w u x :=
  pds_clm (r • ContinuousLinearMap.id ℝ V) w (hu.lower le_top)

lemma upr_iff (hn : Nice u D Z) (pos : 0 < B) :
    Upr (B⁻¹ • u) D m A ↔ Upr u D m (B*A) := by
  unfold Upr
  refine forall_congr' fun x => forall_congr' fun hx => forall_congr' fun w =>
    forall_congr' fun _ => ?_
  rw [pds_csmul _ _ (hn.cat hx), norm_smul, Real.norm_of_nonneg (inv_pos.mpr pos).le,
    inv_mul_le_iff₀ pos]

lemma exists_min_upr (h : ∃ M, Upr u D m M) :
    ∃ M, 0 ≤ M ∧ Upr u D m M ∧ ∀ B, 0 ≤ B → Upr u D m B → M ≤ B := by
  let s := {x | 0 ≤ x ∧ Upr u D m x}
  obtain ⟨C, hC⟩ := h
  have ne : s.Nonempty := ⟨max 0 C, le_max_left .., hC.mono (le_max_right ..)⟩
  have z : ∀ b ∈ s, 0 ≤ b := fun _ hb => hb.1
  exact ⟨sInf s, le_csInf ne z,
    fun _ hx _ hw => le_csInf ne (fun _ hb => hb.2 _ hx _ hw),
    fun _ b h => csInf_le ⟨0, fun _ hb => z _ hb⟩ ⟨b, h⟩⟩

end

variable {c : Corridor} {k : ℝ} {ps qs : List Probe} {m n : ℕ}

namespace Corridor

public lemma Valid.width_pos (h : c.Valid ps n k) (hk : 0 < k) (i) : 0 < c.width i :=
  lt_of_lt_of_le (div_pos (by norm_num) hk) (h.size i).1

lemma Valid.change_probes (h : c.Valid ps n k)
    (hqs : ∀ x ∈ c.enlarge k, ∀ p ∈ qs, |p.f c.B x| ≤ c.A * major (c.r.W x) p.level) :
    c.Valid qs n k :=
  { h with low := fun x hx => { h.low x hx with bounds := hqs x hx } }

public lemma Valid.mono (h : c.Valid ps n k) (hk : 0 < k) (hm : m ≤ n) (hs : qs ⊆ ps) :
    c.Valid qs m k := by
  have t : 0 ≤ 1 + c.width 0 + c.width 1 :=
    add_nonneg (add_nonneg zero_le_one (h.width_pos hk _).le) (h.width_pos hk _).le
  have ha := pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2).trans h.A) hm
  have h' : c.Valid ps m k :=
    { h with time := (mul_le_mul_of_nonneg_right ha t).trans h.time }
  exact h'.change_probes fun x hx p hp => (h.low x hx).bounds p (hs hp)

public lemma Accurate.mono (h : c.Accurate k n) (hk : 1 ≤ k) (hm : m ≤ n) :
    c.Accurate k m :=
  fun x hx => (h x hx).trans
    (inv_anti₀ (pow_pos (zero_lt_one.trans_le hk) _) (pow_le_pow_right₀ hk hm))

public lemma Valid.output (h : c.Valid ps n k) (hk : 2 ≤ k) : c.output k ⊆ c.inside k := by
  apply image_mono
  rintro x ⟨rx, (hx : x 0 ≤ _)⟩
  refine ⟨rx, ?_⟩
  change c.exit k x < 0
  unfold exit
  have ht : x 1 - c.lo 1 ≤ k := (sub_le_sub_right (rx.2 1) _).trans (h.size 1).2
  have : (x 1 - c.lo 1) * (k⁻¹)^4 < k⁻¹/2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (by positivity))
    price +logs only [hk]
  linarith only [hx, this]

end Corridor

public lemma span_lb {p : Patch} (g : p.Ok) : 1 ≤ p.span :=
  (le_add_of_nonneg_right (g.toValid.width_pos g.pos 0).le).trans
    (le_add_of_nonneg_right (g.toValid.width_pos g.pos 1).le)

public lemma Bank.afford {K Q : Scale} {p : ℋ Patch} (g : Bank K Q p) :
    Ev (Q.val ≤ Real.log K.val) := by
  evt [g.ok, g.room] with h r
  price only [r, span_lb h, Q.pos]

/-! ### Exhausting probes

Probes can involve arbitrary functions, so need not be countable as presented.
But they are built from a countable grammar modulo agreement on valid boxes.
Use induction on `Grade` to express every probe by a representative
in one of the countable sets `grown n`. Agreement respects regular
derivatives because box domains are open.
-/

open Axial ER Filter Topology

local instance : Countable Axial.Flag :=
  Function.Injective.countable (f := Flag.level) (by
    intro x y; cases x <;> cases y <;> decide)

def seeds : Set CF :=
  {(CF.u 0 0)⁻¹, Box.depth, (Box.depth : CF)⁻¹, Box.σ, (Box.σ : CF)⁻¹} ∪
  range CF.g ∪ range (Function.uncurry CF.u) ∪ range CF.aux ∪
  range (Function.uncurry CF.fr) ∪ range (fun q : ℚ => (fun _ _ => q : CF))

def grown : ℕ → Set CF
  | 0 => seeds
  | n+1 =>
    let s := grown n
    s ∪ (⋃ i, CF.reg i '' s) ∪ image2 (·+·) s s ∪ image2 (·*·) s s

lemma grown_countable (n) : (grown n).Countable := by
  induction n with
  | zero =>
    rw [grown, seeds]
    iterate 5 refine Set.Countable.union ?_ (countable_range _)
    exact (((((countable_singleton _).insert _).insert _).insert _).insert _)
  | succ n h =>
    rw [grown]
    exact ((h.union (countable_iUnion fun _ => h.image _)).union
      (h.image2 h _)).union (h.image2 h _)

lemma grown_mono : Monotone grown := monotone_nat_of_le_succ fun n => by
  rw [grown]
  exact fun _ h => .inl (.inl (.inl h))

def Reachable (f : CF) : Prop :=
  ∃ n, ∃ g ∈ grown n, Agree f g

lemma seed_reachable {f : CF} (h : f ∈ seeds) : Reachable f :=
  ⟨0, f, h, fun _ _ _ _ => rfl⟩

lemma reachable_of_grade {f : CF} (h : Grade n f) : Reachable f := by
  induction h with
  | rat q => exact seed_reachable (.inr ⟨q, rfl⟩)
  | fr a i => exact seed_reachable (.inl (.inr ⟨(a, i), rfl⟩))
  | aux i => exact seed_reachable (.inl (.inl (.inr ⟨i, rfl⟩)))
  | u i j => exact seed_reachable (.inl (.inl (.inl (.inr ⟨(i, j), rfl⟩))))
  | g i => exact seed_reachable (.inl (.inl (.inl (.inl (.inr ⟨i, rfl⟩)))))
  | inv00 | depth | depth_inv | scale | scale_inv =>
    apply seed_reachable
    iterate 5 left
    repeat' first | exact Or.inl rfl | rfl | right
  | reg i h ih =>
    obtain ⟨n, g, hg, e⟩ := ih
    refine ⟨n+1, CF.reg i g, ?_, ?_⟩
    · rw [grown]
      exact .inl (.inl (.inr (mem_iUnion.mpr ⟨i, g, hg, rfl⟩)))
    · intro B hB x hx
      unfold CF.reg Box.reg
      apply Finset.sum_congr rfl
      intro j _
      rw [pd_congr j ((hB.open_dom.eventually_mem hx).mono fun _ hy => e B hB hy)]
  | mono _ _ ih => exact ih
  | congr _ e ih =>
    obtain ⟨n, g, hg, r⟩ := ih
    exact ⟨n, g, hg, fun B h x hx => (e B h hx).symm.trans (r B h hx)⟩
  | add _ _ i j =>
    obtain ⟨m, f, hf, e⟩ := i
    obtain ⟨n, g, hg, r⟩ := j
    refine ⟨max m n + 1, f + g, ?_, fun B h x hx => congrArg₂ _ (e B h hx) (r B h hx)⟩
    rw [grown]
    exact .inl (.inr ⟨f, grown_mono (le_max_left ..) hf, g, grown_mono (le_max_right ..) hg, rfl⟩)
  | mul _ _ i j =>
    obtain ⟨m, f, hf, e⟩ := i
    obtain ⟨n, g, hg, r⟩ := j
    refine ⟨max m n + 1, f * g, ?_, fun B h x hx => congrArg₂ _ (e B h hx) (r B h hx)⟩
    rw [grown]
    exact .inr ⟨f, grown_mono (le_max_left ..) hf, g, grown_mono (le_max_right ..) hg, rfl⟩

local instance : Inhabited Probe :=
  ⟨⟨.d, _, (Tagged.rat 0).mono (Nat.zero_le _) (show 0 ≤ (0:ℕ) from Nat.le_refl _)⟩⟩

lemma probe_seq : ∃ q : ℕ → Probe, ∀ p : Probe, ∃ i,
    p.level = (q i).level ∧ Agree p.f (q i).f := by
  classical
  let s := ⋃ n, grown n
  let T := Axial.Flag × ↥s
  have : Countable ↥s := (countable_iUnion grown_countable).to_subtype
  let mk : T → Probe := fun x =>
    if h : Tagged 10 x.1 x.2.val then ⟨_, _, h⟩ else default
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option T)
  refine ⟨fun n => (f n).elim default mk, fun p => ?_⟩
  obtain ⟨_, gr⟩ := p.ok.generated
  obtain ⟨n, g, hg, e⟩ := reachable_of_grade gr
  obtain ⟨i, r⟩ := hf (some (p.level, ⟨g, mem_iUnion.mpr ⟨n, hg⟩⟩))
  exact ⟨i, by simp only [r, Option.elim_some, mk, dite_eq_left (p.ok.congr e)]; exact ⟨trivial, e⟩⟩

/-- Increasing probe list, eventually subsuming any one probe. -/
public def stock (n : ℕ) : List Probe :=
  (List.range n).map probe_seq.choose

public lemma stock_valid (p : Probe) : ∃ i, ∀ {k : ℝ} {n : ℕ} {c : Corridor},
    i ≤ n → 0 < k → c.Valid (stock n) n k → c.Valid [p] 0 k := by
  obtain ⟨i, e, r⟩ := probe_seq.choose_spec p
  refine ⟨i+1, fun {_ _ _} hi hk h => ?_⟩
  apply (h.mono hk (Nat.zero_le _) (fun _ h => h)).change_probes
  intro x hx q hq
  rw [List.mem_singleton.mp hq, e, r _ h.box (h.sub hx)]
  exact (h.low _ hx).bounds _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-! ### Primitive estimates used in both branches -/

public section

/-- Smooth primitive controlled directly by the coarse data. -/
structure Proto {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Box → X 4 → V) : Prop where
  reg : ∀ B, B.Valid → COn ⊤ (f B) B.dom
  bd : ∀ B, B.Valid → ∀ x ∈ B.dom, ∀ w R, CoarseAt B x w R → ‖pds w (f B) x‖ ≤ R

lemma Proto.get {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {f : Box → X 4 → ι → V} (h : Proto f) (i) : Proto (fun B x => f B x i) where
  reg _ v _ hx := CAt.pi_iff.mp (h.reg _ v _ hx) _
  bd _ v _ hx w _ hw := by
    rw [pds_apply w ((h.reg _ v _ hx).lower le_top)]
    exact (norm_le_pi_norm ..).trans (h.bd _ v _ hx _ _ hw)

lemma proto_fr : Proto Box.frame where
  reg _ v _ hx := CAt.pi_iff.mpr fun i => v.smooth_fr i _ hx
  bd _ _ _ _ _ _ hw := hw.fr

lemma proto_back : Proto (fun B x => (B.frame x).inv) where
  reg _ v _ hx := (proto_fr.reg _ v _ hx).matInv (v.det_fr _ hx)
  bd _ _ _ _ _ _ hw := hw.fr_inv

lemma proto_jac : Proto Box.J where
  reg _ v _ hx := jac_reg ((v.smooth_y _ hx).lower le_top)
  bd _ _ _ _ _ _ hw := hw.J

lemma proto_jinv : Proto (fun B x => (B.J x).inv) where
  reg _ v _ hx := (proto_jac.reg _ v _ hx).matInv (v.det_J _ hx)
  bd _ _ _ _ _ _ hw := hw.J_inv

lemma proto_g : Proto (fun B => B.g ∘ B.y) where
  reg _ v _ hx := CAt.pi_iff.mpr fun i => (Generated.g i).smooth v _ hx
  bd _ _ _ _ _ _ hw := hw.g

lemma proto_u : Proto (fun B x => (tensor B.g (B.y x)).inv) where
  reg _ v _ hx := CAt.pi_iff.mpr fun i => CAt.pi_iff.mpr fun j =>
    (Generated.u i j).smooth v _ hx
  bd _ _ _ _ _ _ hw := hw.inv

lemma proto_aux : Proto (fun B => B.a ∘ B.y) where
  reg _ v _ hx := CAt.pi_iff.mpr fun i => (Generated.aux i).smooth v _ hx
  bd _ _ _ _ _ _ hw := hw.aux

private lemma proto_scalar {f : CF} (g : Generated f)
    (b : ∀ {B x w R}, CoarseAt B x w R → ‖pds w (f B) x‖ ≤ R) :
    Proto f :=
  ⟨fun _ v => g.smooth v, fun _ _ _ _ _ _ => b⟩

lemma proto_inv00 : Proto (CF.u 0 0)⁻¹ := proto_scalar .inv00 CoarseAt.inv00
lemma proto_depth : Proto Box.depth := proto_scalar .depth CoarseAt.depth
lemma proto_depth_inv : Proto (Box.depth : CF)⁻¹ := proto_scalar .depth_inv CoarseAt.depth_inv
lemma proto_scale : Proto Box.σ := proto_scalar .scale CoarseAt.scale
lemma proto_scale_inv : Proto (Box.σ : CF)⁻¹ := proto_scalar .scale_inv CoarseAt.scale_inv

/-- As frameCases, with optical coordinate labels. -/
@[elab_as_elim] lemma coordCases {P : Fin 4 → Prop} (i : Fin 4)
    (u : P 0) (t : P 1) (y : ∀ j, P (screen j)) : P i :=
  frameCases i u t y

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough
