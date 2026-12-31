module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Hardware
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Certificate
import OAI.MathematicalPhysics.NewtonianGravity.Read

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

open Set Metric

variable {d : ℕ} {c : Config d}

abbrev VF (d : ℕ) := PC d → PC d

/-! ## Common parameters -/

/-- Bounds on the scales in use; all available for sufficiently large resolution
and appropriate choice of global bound `R`. -/
structure Roomy (c : Config d) (k : ℕ) (R : ℝ) : Prop where
  problem : c.req.Valid
  radius : c.radius ≤ R
  one_le_R : 1 ≤ R
  scale : 12000 ≤ 3 * c.C
  two_le_N : 2 ≤ c.N
  comp : (k + 1).factorial * R ^ (k + 1) ≤ c.N
  tag (b : c.Bin) : ‖c.lanes.tag b‖ ≤ c.N
  /-- Elementary bounded-degree interpolation estimate used for shot placements. -/
  quad (f : VF d) :
    IsPoly 2 f → (∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ (c.N ^ 4)⁻¹) →
    CBound 2 f 0 (c.N ^ 3)⁻¹

/-- Analytic parameters of the schedule, at one resolution. -/
structure Setup (c : Config d) where
  k : ℕ
  R : ℝ
  δ : ℝ
  ε : ℝ
  axis : Fin d
  L : Bool → Layout d
  compile : Gen d × ℝ → List (Tick d)
  ε_nn : 0 ≤ ε
  encodes : Encodes k (c.n ^ 2) c.N c.M R δ ε axis L compile
  roomy : Roomy c k R
  config : c.Valid
  covers (t) : Covers k R c.radius (c.overlay t)

/-! ## Sharing -/

/-- Scale signature of a map. -/
def scaleError (G : Aut d) : VF d := readField G euler - euler

/-- Share errors on active slots with the same token and version.
Test for the scale on translations. -/
def Env.sharing (e : Env c) : Sharing e.machine where
  rel a b :=
    a.toVersion = b.toVersion ∧ e.token a.src = e.token b.src ∧
    (a = b ∨ (c.active a.src ∧ c.active b.src))
  equivalence := by
    constructor
    · exact fun _ => ⟨rfl, rfl, Or.inl rfl⟩
    · rintro _ _ ⟨h, h', h''⟩
      exact ⟨h.symm, h'.symm, h''.imp Eq.symm And.symm⟩
    · rintro _ _ _ ⟨h, h', h''⟩ ⟨g, g', g''⟩
      refine ⟨h.trans g, h'.trans g', ?_⟩
      rcases h'' with rfl | ha
      · exact g''
      · rcases g'' with rfl | gb
        · exact .inr ha
        · exact .inr ⟨ha.1, gb.2⟩
  version h := h.1
  special a := ∃ v, a.G = Equiv.addRight v
  saturated := by
    intro a b h
    rw [h.1]
    exact id

/-! ## Bookkeeping for negligible errors -/

/-- Agreement to tolerance (`ε` per unit of cost). -/
def Near (s : Setup c) (K : Set (PC d)) (n : ℕ) (f g : VF d) : Prop :=
  ∀ x ∈ K, CBound s.k (f - g) x (n * s.ε)

namespace Near

variable {s : Setup c} {K D : Set (PC d)} {n m : ℕ} {f g h f' g' : VF d}

theorem one (hf : ∀ x ∈ K, CBound s.k (f - g) x s.ε) : Near s K 1 f g := by
  simpa only [Near, Nat.cast_one, one_mul] using hf

theorem mono (hf : Near s K n f g) (hl : n ≤ m) : Near s K m f g :=
  fun x hx => (hf x hx).mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) s.ε_nn)

theorem restrict (hf : Near s K n f g) (hl : D ⊆ K) : Near s D n f g :=
  fun x hx => hf x (hl hx)

theorem refl : Near s K n f f := by
  intro x _
  rw [sub_self]
  exact CBound.zero.mono (mul_nonneg (Nat.cast_nonneg n) s.ε_nn)

theorem symm (hf : Near s K n f g) : Near s K n g f := by
  intro x hx
  rw [← neg_sub]
  exact (hf x hx).neg

theorem trans (hf : Near s K n f g) (hg : Near s K m g h) :
    Near s K (n + m) f h := by
  intro x hx
  rw [← sub_add_sub_cancel f g h, Nat.cast_add, add_mul]
  exact (hf x hx).add (hg x hx)

theorem add (hf : Near s K n f g) (hg : Near s K m f' g') :
    Near s K (n + m) (f + f') (g + g') := by
  intro x hx
  rw [add_sub_add_comm, Nat.cast_add, add_mul]
  exact (hf x hx).add (hg x hx)

theorem sub (hf : Near s K n f g) (hg : Near s K m f' g') :
    Near s K (n + m) (f - f') (g - g') := by
  intro x hx
  rw [sub_sub_sub_comm, Nat.cast_add, add_mul]
  exact (hf x hx).sub (hg x hx)

theorem sub_right (hf : Near s K n f g) (h : VF d) :
    Near s K n (f - h) (g - h) := by
  intro x hx
  rw [sub_sub_sub_cancel_right]
  exact hf x hx

variable {ι : Type} [Fintype ι] {f g : ι → VF d}

theorem sum {b : ι → ℕ} (hf : ∀ i, Near s K (b i) (f i) (g i)) :
    Near s K (∑ i, b i) (∑ i, f i) (∑ i, g i) := by
  intro x hx
  rw [← Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_mul, Finset.sum_fn]
  exact CBound.sum (fun i _ => hf i x hx)

theorem sum_same (hf : ∀ i, Near s K n (f i) (g i)) :
    Near s K (Fintype.card ι * n) (∑ i, f i) (∑ i, g i) := by
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using Near.sum hf

end Near

/-! ## Trips -/

/-- An uninterrupted path, including geometry of all reads. -/
structure Leg (s : Setup c) (D : Set (PC d)) (ρ : ℝ)
    {e : Env c} (p q : c.Label) (n : ℕ) (f g : Aut d) (rs : List (Read e.machine)) : Prop
    extends PathOn D p f rs q g where
  length : rs.length = n
  small : ∀ r ∈ rs, r.Small s.k ρ D

/-- A path only required on links; no contraction, just a first-derivative bound. -/
structure Reach (c : Config d) (D : Set (PC d))
    {e : Env c} (p : c.Label) (f : Aut d) (rs : List (Read e.machine)) (q : c.Label)
    (g : Aut d) : Prop extends PathOn D p f rs q g where
  cost : ∀ r ∈ rs, ∀ x ∈ D, ‖fderiv ℝ r.before x‖ ≤ c.M ^ 2

/-- One role's path of a voyage. The gap if any is the gate, and its endpoints
are the prescribed port maps. When there's a gap the list `rs` is only a placeholder;
we won't require ledgers for voyages with gaps. We only need to give the two paths
in a range of `ρ` where ordinary legs meet the cost bound (see `Leg.reach`). -/
structure Trip (s : Setup c) (D : Set (PC d)) (pin : Bool → Aut d) (ρ : ℝ)
    {e : Env c} (p q : c.Label) (n : ℕ) (f g : Aut d) (rs : List (Read e.machine))
    (gap : Prop) : Prop where
  straight : ¬gap → Leg s D ρ p q n f g rs
  via : ρ ≤ c.M ^ 2 → gap → ∃ l r : List (Read e.machine), l ≠ [] ∧ r ≠ [] ∧
    n = l.length + 1 + r.length ∧
    Reach c D p f l c.gate (pin false) ∧ Reach c D (e.next c.gate) (pin true) r q g

section

variable {s : Setup c} {D : Set (PC d)} {ρ τ : ℝ} {pin : Bool → Aut d}
variable {e : Env c} {p q r : c.Label} {n m : ℕ} {f g h : Aut d}
variable {rs us : List (Read e.machine)} {gap : Prop}

theorem Reach.append (h₁ : Reach c D p f rs q g) (h₂ : Reach c D q g us r h) :
    Reach c D p f (rs ++ us) r h :=
  ⟨h₁.toPathOn.append h₂.toPathOn, List.forall_mem_append.mpr ⟨h₁.cost, h₂.cost⟩⟩

namespace Leg

theorem reach (h₁ : Leg s D ρ p q n f g rs) (h : ρ ≤ c.M ^ 2) :
    Reach c D p f rs q g where
  toPathOn := h₁.toPathOn
  cost r hr x hx := by
    rw [← fderiv_sub_const r.site]
    exact (((h₁.small r hr).bound x hx).norm_fderiv_le (Nat.succ_pos _)).trans h

theorem nil : Leg s D ρ p p 0 f f ([] : List (Read e.machine)) where
  toPathOn := .nil
  length := rfl
  small _ hu := (List.not_mem_nil hu).elim

theorem append (h₁ : Leg s D ρ p q n f g rs) (h₂ : Leg s D ρ q r m g h us) :
    Leg s D ρ p r (n + m) f h (rs ++ us) where
  toPathOn := h₁.toPathOn.append h₂.toPathOn
  length := by rw [List.length_append, h₁.length, h₂.length]
  small := List.forall_mem_append.mpr ⟨h₁.small, h₂.small⟩

theorem relax (h₁ : Leg s D ρ p q n f g rs) (hl : ρ ≤ τ) :
    Leg s D τ p q n f g rs where
  toPathOn := h₁.toPathOn
  length := h₁.length
  small a ha := { h₁.small a ha with bound := fun x hx => ((h₁.small a ha).bound x hx).mono hl }

theorem trip (h₁ : Leg s D ρ p q n f g rs) : Trip s D pin ρ p q n f g rs False :=
  ⟨fun _ => h₁, fun _ => False.elim⟩

theorem then_trip (h₁ : Leg s D ρ p q n f g rs)
    (h₂ : Trip s D pin ρ q r m g h us gap) :
    Trip s D pin ρ p r (n + m) f h (rs ++ us) gap where
  straight hn := h₁.append (h₂.straight hn)
  via hρ hg := by
    obtain ⟨l, u, hl, hu, hlen, hl', hu'⟩ := h₂.via hρ hg
    refine ⟨rs ++ l, u, ?_, hu, ?_, (h₁.reach hρ).append hl', hu'⟩
    · exact fun he => hl (List.append_eq_nil_iff.mp he).2
    · rw [hlen, List.length_append, h₁.length, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

end Leg

namespace Trip

theorem leg (h₁ : Trip s D pin ρ p q n f g rs False) : Leg s D ρ p q n f g rs :=
  h₁.straight id

theorem then_leg (h₁ : Trip s D pin ρ p q n f g rs gap)
    (h₂ : Leg s D ρ q r m g h us) :
    Trip s D pin ρ p r (n + m) f h (rs ++ us) gap where
  straight hn := (h₁.straight hn).append h₂
  via hρ hg := by
    obtain ⟨l, u, hl, hu, hlen, hl', hu'⟩ := h₁.via hρ hg
    refine ⟨l, u ++ us, hl, ?_, ?_, hl', hu'.append (h₂.reach hρ)⟩
    · exact fun he => hu (List.append_eq_nil_iff.mp he).1
    · rw [hlen, List.length_append, h₂.length, Nat.add_assoc]

theorem relax (h₁ : Trip s D pin ρ p q n f g rs gap) (hl : ρ ≤ τ) :
    Trip s D pin τ p q n f g rs gap where
  straight hn := (h₁.straight hn).relax hl
  via hτ := h₁.via (hl.trans hτ)

end Trip

end

/-! ## Ledger -/

/-- Which data and labels to service (`track` if we need the ledger).
In any mission we serve all labels with the indicated token. -/
structure Mission (c : Config d) where
  D : Set (PC d)
  token : c.Tok
  track : Prop
  /-- Endpoints at the gate, for an interrupted path. -/
  pin : Bool → Aut d

/-- Payoff family. -/
abbrev Bill (e : Env c) := c.Label → Samples e.machine → VF d

/-- Symbolic cancellation goals:

* for **active** labels the total readings are near a common signature;
* for **shared** error samples they are near the indicated payoff. -/
def Ledger (s : Setup c) (M : Mission c) {e : Env c} (cost : ℕ)
    (total payoff : Bill e) : Prop :=
  ∃ sig : Samples e.machine → VF d,
    M.track → ∀ j, e.token j = M.token → ∀ Y : Samples e.machine, Y.Valid s.k →
    (c.active j → Near s M.D cost (total j Y) (sig Y)) ∧
    (e.sharing.Shared Y → Near s M.D cost (total j Y) (payoff j Y))

namespace Ledger

variable {s : Setup c} {e : Env c} {M : Mission c} {n m : ℕ} {a b a' b' : Bill e}

theorem mono (h : Ledger s M n a b) (hl : n ≤ m) : Ledger s M m a b := by
  obtain ⟨sig, hs⟩ := h
  refine ⟨sig, fun ht j hj Y hY => ?_⟩
  obtain ⟨h₁, h₂⟩ := hs ht j hj Y hY
  exact ⟨fun ha => (h₁ ha).mono hl, fun ha => (h₂ ha).mono hl⟩

theorem small (h : M.track → ∀ j, e.token j = M.token → ∀ Y : Samples e.machine,
    Y.Valid s.k → Near s M.D n (a j Y) 0) :
    Ledger s M n a 0 :=
  ⟨0, fun ht j hj Y hY =>
    ⟨fun _ => h ht j hj Y hY, fun _ => h ht j hj Y hY⟩⟩

theorem add (h : Ledger s M n a b) (h' : Ledger s M m a' b') :
    Ledger s M (n + m) (a + a') (b + b') := by
  obtain ⟨sig, hs⟩ := h
  obtain ⟨sig', hs'⟩ := h'
  refine ⟨sig + sig', fun ht j hj Y hY => ?_⟩
  obtain ⟨h₁, h₂⟩ := hs ht j hj Y hY
  obtain ⟨h₁', h₂'⟩ := hs' ht j hj Y hY
  exact ⟨fun ha => (h₁ ha).add (h₁' ha), fun ha => (h₂ ha).add (h₂' ha)⟩

theorem sum {ι : Type} [Fintype ι] {n : ι → ℕ} {a b : ι → Bill e}
    (h : ∀ i, Ledger s M (n i) (a i) (b i)) :
    Ledger s M (∑ i, n i) (∑ i, a i) (∑ i, b i) := by
  choose sig hs using h
  refine ⟨∑ i, sig i, fun ht j hj Y hY => ?_⟩
  simp only [Finset.sum_apply]
  exact ⟨fun ha => Near.sum (fun i => (hs i ht j hj Y hY).1 ha),
    fun ha => Near.sum (fun i => (hs i ht j hj Y hY).2 ha)⟩

end Ledger

/-! ## Voyage -/

variable {ι : Type} [Fintype ι]

/-- Endpoints indexed by label and role. -/
abbrev FleetPos (c : Config d) (ι : Type) := c.Label → ι → Aut d

/-- Contract for service on an interval of a program.

* `p`, `q` – phases of the interval
* `n` – duration
* `b` – cost per role, for tolerating ledger errors
* `src`, `dst` – endpoints
* `pay` – payoff for shared samples
* `gaps` – which roles are interrupted (will use `track` only for voyages with none) -/
def Voyage (s : Setup c) (e : Env c) (M : Mission c) (p q : c.Label) (n b : ℕ)
    (src dst : FleetPos c ι) (pay : Bill e) (gaps : Set ι := ∅) : Prop :=
  ∃ paths : c.Label → ι → List (Read e.machine),
    (∀ j, e.token j = M.token → ∀ i,
      Trip s M.D M.pin (c.N ^ 2)⁻¹ p q n (src j i) (dst j i) (paths j i) (i ∈ gaps)) ∧
    Ledger s M (Fintype.card ι * b) (fun j Y => ∑ i, tally Y (paths j i)) pay

namespace Voyage

variable {s : Setup c} {e : Env c} {M : Mission c} {p q r : c.Label}
  {n m b b' : ℕ} {f g h f' g' : FleetPos c ι} {pay pay' : Bill e} {G : Set ι}

theorem mono (hv : Voyage s e M p q n b f g pay G) (hl : b ≤ b') :
    Voyage s e M p q n b' f g pay G := by
  obtain ⟨paths, ht, hl'⟩ := hv
  exact ⟨paths, ht, hl'.mono (Nat.mul_le_mul_left _ hl)⟩

theorem endpoints (hv : Voyage s e M p q n b f g pay G)
    (he : ∀ j, e.token j = M.token → ∀ i, f j i = f' j i ∧ g j i = g' j i) :
    Voyage s e M p q n b f' g' pay G := by
  obtain ⟨paths, ht, hl⟩ := hv
  refine ⟨paths, fun j hj i => ?_, hl⟩
  rw [← (he j hj i).1, ← (he j hj i).2]
  exact ht j hj i

theorem payoff (hv : Voyage s e M p q n b f g pay G) (he : pay = pay') :
    Voyage s e M p q n b f g pay' G :=
  he ▸ hv

/-- Zero payoff via a small total for each label. -/
theorem small (hs : ∀ j, e.token j = M.token → ∃ paths : ι → List (Read e.machine),
    (∀ i, Trip s M.D M.pin (c.N ^ 2)⁻¹ p q n (f j i) (g j i) (paths i) (i ∈ G)) ∧
    (M.track → ∀ Y : Samples e.machine, Y.Valid s.k →
      Near s M.D (Fintype.card ι * b) (∑ i, tally Y (paths i)) 0)) :
    Voyage s e M p q n b f g 0 G := by
  choose! paths ht hl using hs
  exact ⟨paths, ht, Ledger.small (fun hm j hj => hl j hj hm)⟩

theorem empty [IsEmpty ι] : Voyage s e M p q n b f g 0 G := by
  apply small
  intro _ _
  refine ⟨fun _ => [], isEmptyElim, fun _ _ _ => ?_⟩
  rw [Fintype.sum_empty]
  exact .refl

/-! ### Sequential -/

theorem nil : Voyage s e M p p 0 b f f 0 := by
  apply small
  intro _ _
  refine ⟨fun _ => [], fun _ => Leg.nil.trip, fun _ _ _ => ?_⟩
  rw [Finset.sum_eq_zero (fun _ _ => tally_nil _)]
  exact .refl

private theorem seq_aux {G₁ G₂ : Set ι}
    (hv : Voyage s e M p q n b f g pay G₁)
    (hw : Voyage s e M q r m b' g h pay' G₂)
    (hg : G₁ = ∅ ∧ G₂ = G ∨ G₁ = G ∧ G₂ = ∅) :
    Voyage s e M p r (n + m) (b + b') f h (pay + pay') G := by
  obtain ⟨paths, ht, hl⟩ := hv
  obtain ⟨paths', ht', hl'⟩ := hw
  refine ⟨fun j i => paths j i ++ paths' j i, fun j hj i => ?_, ?_⟩
  · rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (ht j hj i).leg.then_trip (ht' j hj i)
    · exact (ht j hj i).then_leg (ht' j hj i).leg
  · simp only [Nat.mul_add, tally_append, Finset.sum_add_distrib]
    exact hl.add hl'

/-- Compose sequentially (interruptions, if any, in the second piece). -/
theorem seq (hv : Voyage s e M p q n b f g pay)
    (hw : Voyage s e M q r m b' g h pay' G) :
    Voyage s e M p r (n + m) (b + b') f h (pay + pay') G :=
  seq_aux hv hw (.inl ⟨rfl, rfl⟩)

theorem seq' (hv : Voyage s e M p q n b f g pay G)
    (hw : Voyage s e M q r m b' g h pay') :
    Voyage s e M p r (n + m) (b + b') f h (pay + pay') G :=
  seq_aux hv hw (.inr ⟨rfl, rfl⟩)

/-! ### Parallel -/

variable {α β : Type} [Fintype α] [Fintype β]

theorem reindex (a : α ≃ ι)
    (hv : Voyage s e M p q n b (fun j x => f j (a x)) (fun j x => g j (a x)) pay (a ⁻¹' G)) :
    Voyage s e M p q n b f g pay G := by
  obtain ⟨paths, ht, hl⟩ := hv
  refine ⟨fun j i => paths j (a.symm i), fun j hj i => ?_, ?_⟩
  · simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using ht j hj (a.symm i)
  · have H (j) (Y : Samples e.machine) :
        ∑ i, tally Y (paths j (a.symm i)) = ∑ x, tally Y (paths j x) :=
      a.symm.sum_comp (fun x => tally Y (paths j x))
    simpa only [H, Fintype.card_congr a] using hl

/-- Parallel with zero payoff on the left. -/
theorem split (a : α ⊕ β ≃ ι)
    (hl : Voyage s e M p q n b
      (fun j x => f j (a (.inl x))) (fun j x => g j (a (.inl x))) 0
      ((fun x => a (.inl x)) ⁻¹' G))
    (hr : Voyage s e M p q n b
      (fun j x => f j (a (.inr x))) (fun j x => g j (a (.inr x))) pay
      ((fun x => a (.inr x)) ⁻¹' G)) :
    Voyage s e M p q n b f g pay G := by
  apply reindex a
  obtain ⟨l, hlt, hll⟩ := hl
  obtain ⟨r, hrt, hrl⟩ := hr
  refine ⟨fun j => Sum.elim (l j) (r j), fun j hj x => ?_, ?_⟩
  · cases x with
    | inl x => exact hlt j hj x
    | inr x => exact hrt j hj x
  · simp only [Fintype.sum_sum_type, Fintype.card_sum, Nat.add_mul]
    rw [← zero_add pay]
    exact hll.add hrl

/-- Parallel family with zero payoffs. -/
theorem sigma {β : α → Type} [∀ i, Fintype (β i)] (a : Sigma β ≃ ι)
    (hv : ∀ x, Voyage s e M p q n b
      (fun j y => f j (a ⟨x, y⟩)) (fun j y => g j (a ⟨x, y⟩)) 0
      ((fun y => a ⟨x, y⟩) ⁻¹' G)) :
    Voyage s e M p q n b f g 0 G := by
  apply reindex a
  choose paths ht hl using hv
  refine ⟨fun j z => paths z.1 j z.2, fun j hj z => ht z.1 j hj z.2, ?_⟩
  have h := Ledger.sum hl
  rw [Finset.sum_const_zero, Finset.sum_fn] at h
  simp only [Finset.sum_fn (α := Samples e.machine)] at h
  simp only [Fintype.sum_sigma, Fintype.card_sigma, Finset.sum_mul]
  exact h

end Voyage

/-! ## Programs -/

/-- Program contract: for any execution, a voyage costing at most four units
per slot (per role). -/
def Pays (s : Setup c) (e : Env c) (M : Mission c) (ops : List (Op c))
    (src dst : FleetPos c ι) (pay : Bill e) (gaps : Set ι := ∅) : Prop :=
  ∀ ⦃p q n⦄, e.Drives p ops q n →
    Voyage s e M p q n (4 * n) src dst pay gaps

namespace Pays

variable {s : Setup c} {e : Env c} {M : Mission c} {ops ops' : List (Op c)}
  {f g h f' g' : FleetPos c ι} {pay pay' : Bill e} {G : Set ι}

theorem endpoints (hv : Pays s e M ops f g pay G)
    (he : ∀ j, e.token j = M.token → ∀ i, f j i = f' j i ∧ g j i = g' j i) :
    Pays s e M ops f' g' pay G :=
  fun _ _ _ hd => (hv hd).endpoints he

theorem payoff (hv : Pays s e M ops f g pay G) (he : pay = pay') :
    Pays s e M ops f g pay' G :=
  he ▸ hv

theorem nil : Pays s e M [] f f 0 := by
  intro _ _ _ hd
  cases hd
  exact .nil

theorem seq (hv : Pays s e M ops f g pay)
    (hw : Pays s e M ops' g h pay' G) :
    Pays s e M (ops ++ ops') f h (pay + pay') G := by
  intro _ _ _ hd
  obtain ⟨_, _, _, rfl, hd₁, hd₂⟩ := hd.split
  rw [Nat.mul_add]
  exact (hv hd₁).seq (hw hd₂)

theorem seq' (hv : Pays s e M ops f g pay G)
    (hw : Pays s e M ops' g h pay') :
    Pays s e M (ops ++ ops') f h (pay + pay') G := by
  intro _ _ _ hd
  obtain ⟨_, _, _, rfl, hd₁, hd₂⟩ := hd.split
  rw [Nat.mul_add]
  exact (hv hd₁).seq' (hw hd₂)

variable {α β : Type} [Fintype α] [Fintype β]

theorem reindex (a : α ≃ ι)
    (hv : Pays s e M ops (fun j x => f j (a x)) (fun j x => g j (a x)) pay (a ⁻¹' G)) :
    Pays s e M ops f g pay G :=
  fun _ _ _ hd => Voyage.reindex a (hv hd)

theorem split (a : α ⊕ β ≃ ι)
    (hl : Pays s e M ops
      (fun j x => f j (a (.inl x))) (fun j x => g j (a (.inl x))) 0
      ((fun x => a (.inl x)) ⁻¹' G))
    (hr : Pays s e M ops
      (fun j x => f j (a (.inr x))) (fun j x => g j (a (.inr x))) pay
      ((fun x => a (.inr x)) ⁻¹' G)) :
    Pays s e M ops f g pay G :=
  fun _ _ _ hd => Voyage.split a (hl hd) (hr hd)

end Pays

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

/-!
# Scales, frames and geometry

Infrastructure for voyages. The schedule must process data for each version,
including each "ghost" version for release. `Scene` describes which of these
we are handling. The scene gives us a `Mission` (which labels, on which data,
and whether to track the ledger).

We also give lemmas about scales and placements.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

open Metric Set

variable {d : ℕ} {c : Config d}

def Config.disk (c : Config d) : Set (PC d) := closedBall 0 c.radius

/-! ## Scale arithmetic -/

namespace Config

variable (c)

theorem one_le_N : 1 ≤ c.N :=
  Nat.one_le_cast.mpr (one_le_pow₀ (by decide))

theorem N_pos : 0 < c.N :=
  zero_lt_one.trans_le c.one_le_N

theorem one_le_M : 1 ≤ c.M :=
  one_le_pow₀ c.one_le_N

theorem M_pos : 0 < c.M :=
  zero_lt_one.trans_le c.one_le_M

theorem ell_pos : 0 < c.ell :=
  mul_pos (pow_pos c.N_pos _) (inv_pos.mpr c.M_pos)

theorem inv_M_le_ell : c.M⁻¹ ≤ c.ell :=
  le_mul_of_one_le_left (inv_nonneg.mpr c.M_pos.le) (one_le_pow₀ c.one_le_N)

theorem inv_sq : (c.N ^ 2)⁻¹ ≤ c.N⁻¹ :=
  inv_anti₀ c.N_pos (le_self_pow₀ c.one_le_N (by decide))

end Config

namespace Setup

variable (s : Setup c)
include s

theorem pow_le_M {i : ℕ} (hi : i ≤ 12000) : c.N ^ i ≤ c.M :=
  pow_le_pow_right₀ c.one_le_N (hi.trans s.roomy.scale)

theorem N_le_M : c.N ≤ c.M :=
  (pow_one c.N).symm.trans_le (s.pow_le_M (by decide))

theorem two_le_M : 2 ≤ c.M :=
  s.roomy.two_le_N.trans s.N_le_M

theorem disk_bound {z} (hz : z ∈ c.disk) : ‖z‖ ≤ s.R :=
  (mem_closedBall_zero_iff.mp hz).trans s.roomy.radius

theorem version_point {t} {v : Version d} (hv : v ∈ c.slot t) {z} (hz : z ∈ v.K) :
    ‖z‖ ≤ s.R :=
  s.disk_bound (ball_subset_closedBall (s.config.input t v hv hz))

theorem pinned (i : c.Port) : ∃ z ∈ i.val.ghost.K, z ∈ c.req.holes :=
  ⟨_, interior_subset ((s.roomy.problem.door _ i.property).center_mem false),
    ⟨_, i.property, _, interior_subset ((s.roomy.problem.door _ i.property).center_mem false)⟩⟩

theorem ghost_inj : Function.Injective (fun i : c.Port => i.val.ghost) := by
  intro i j h
  change i.val.ghost = j.val.ghost at h
  apply Subtype.ext
  by_contra hne
  obtain ⟨z, hz, _⟩ := s.pinned i
  exact Set.disjoint_left.mp (s.roomy.problem.disjoint false i.property j.property hne) hz
    (show z ∈ j.val.ghost.K from h ▸ hz)

/-- Mark the ghosts; there is exactly one per door. -/
def marks : c.Port ↪ Version d :=
  ⟨fun i => i.val.ghost, s.ghost_inj⟩

end Setup

/-! ## Frames -/

/-- An admissible frame on data domain `D`. -/
structure Frame (s : Setup c) (D : Set (PC d)) (f : Aut d) : Prop where
  exact : Exact f
  maps : MapsTo f D c.disk
  bound : ∀ x ∈ D, CBound (s.k + 1) f x s.R

theorem Frame.refl {s : Setup c} {D} (hD : D ⊆ c.disk) : Frame s D (.refl _) where
  exact := .refl
  maps _ hx := hD hx
  bound _ hx := CBound.id.mono (max_le s.roomy.one_le_R (s.disk_bound (hD hx)))

/-! ## Scenes -/

/-- Full-disk mission (no through transformation). -/
def Mission.full (c : Config d) (t : c.Tok) : Mission c :=
  ⟨c.disk, t, True, fun _ => .refl _⟩

/-- One of the versions to process; also include the link. -/
inductive Scene (c : Config d)
  | through (t : c.Tok) (v : Version d) (mem : v ∈ c.slot t)
  | ghost (i : c.Port)

namespace Scene

def token : Scene c → c.Tok
  | through t _ _ => t
  | ghost _ => c.air

def version : Scene c → Version d
  | through _ v _ => v
  | ghost i => i.val.ghost

def G (x : Scene c) : Aut d := x.version.G

def D : Scene c → Set (PC d)
  | through _ v _ => v.K
  | ghost i => i.val.band c.M false

def gap : Scene c → Prop
  | through .. => False
  | ghost _ => True

/-- Left to the sending model, right back from the receiving model on translated data. -/
def pins (i : c.Port) : Bool → Aut d
  | false => i.val.model c.M false
  | true => i.val.ghost.G.trans (i.val.model c.M true)

def pin : Scene c → Bool → Aut d
  | through .. => fun _ => .refl _
  | ghost i => pins i

def mission (x : Scene c) : Mission c :=
  ⟨x.D, x.token, ¬x.gap, x.pin⟩

variable (x : Scene c)

theorem mem : x.version ∈ c.overlay x.token := by
  cases x with
  | through t v h =>
    change v ∈ c.overlay t
    rw [Config.overlay]
    split
    · exact .inl h
    · exact h
  | ghost i =>
    change _ ∈ c.overlay c.air
    rw [Config.overlay, ite_eq_left rfl]
    exact Or.inr (mem_image_of_mem _ i.property)

theorem air_of_gap (h : x.gap) : x.token = c.air := by
  cases x
  · exact False.elim h
  · rfl

variable (s : Setup c)
include s

theorem sub_version : x.D ⊆ x.version.K := by
  cases x with
  | through => exact subset_rfl
  | ghost i => exact (s.roomy.problem.door _ i.property).band_box c.one_le_M false

theorem sub_disk : x.D ⊆ c.disk :=
  (x.sub_version s).trans ((s.covers _).src _ x.mem)

theorem frame : Frame s x.D x.G where
  exact := by
    cases x with
    | through t v h => exact Exact.word ((s.config.regular t).version _ h).dyadic
    | ghost i => exact Exact.word (s.roomy.problem.door _ i.property).ghost_dyadic
  maps z hz := (s.covers _).tgt _ x.mem (mem_image_of_mem _ (x.sub_version s hz))
  bound _ hz := (s.covers _).bound _ x.mem _ (x.sub_version s hz)

theorem ghost_of_mark (hx : x.token = c.air) {i} (h : x.version = s.marks i) :
    x = ghost i := by
  cases x with
  | ghost j => exact congrArg ghost (s.marks.injective h)
  | through t v hv =>
    change v = _ at h
    change t = _ at hx
    subst t v
    obtain ⟨z, hz, hz'⟩ := s.pinned i
    exact (Set.disjoint_left.mp (s.config.wait _ hv).2 hz hz').elim

theorem marked (hx : x.token = c.air) :
    x.version ∈ Set.range s.marks ↔ x.gap := by
  constructor
  · rintro ⟨i, h⟩
    rw [x.ghost_of_mark s hx h.symm]
    trivial
  · cases x with
    | through => exact False.elim
    | ghost i => exact fun _ => ⟨i, rfl⟩

end Scene

def Env.scene (e : Env c) (a : e.machine.Edge) : Scene c :=
  .through (e.token a.src) a.toVersion a.mem

theorem Env.scene_eq (e : Env c) {a b} (h : e.sharing.rel a b) : e.scene a = e.scene b := by
  rw [scene, scene, Scene.through.injEq]
  exact ⟨h.2.1, h.1⟩

/-! ## Through precomposition -/

variable {s : Setup c} {e : Env c}

theorem Leg.pre {p q : c.Label} {n : ℕ} {f g h : Aut d} {rs : List (Read e.machine)} {D}
    (hl : Leg s c.disk (c.N ^ 2)⁻¹ p q n g h rs) (hf : Frame s D f) :
    Leg s D c.N⁻¹ p q n (f.trans g) (f.trans h) (preReads f rs) where
  toPathOn := hl.toPathOn.pre hf.maps
  length := by rw [length_preReads, hl.length]
  small _ hmem := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    have h₁ := hl.small r hr
    refine ⟨h₁.convex, h₁.inside.comp hf.maps, h₁.site, fun x hx => ?_⟩
    have hc := (h₁.bound _ (hf.maps hx)).comp (hf.bound _ hx)
    rw [max_eq_right s.roomy.one_le_R, mul_right_comm] at hc
    refine hc.mono ((mul_le_mul_of_nonneg_right s.roomy.comp ?_).trans ?_)
    · exact inv_nonneg.mpr (sq_nonneg _)
    · rw [sq, mul_inv, mul_inv_cancel_left₀ c.N_pos.ne']

/-- Read tally through a frame. -/
theorem tally_pre {rs : List (Read e.machine)} {f : Aut d}
    (hf : Exact f) (hr : ∀ r ∈ rs, IsPlacement c.M r.before)
    (Y : Samples e.machine) :
    tally Y (preReads f rs) = readField f (tally Y rs) := by
  induction rs with
  | nil => exact (map_zero _).symm
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := List.forall_mem_cons.mp hr
    change tally Y (r.pre f :: preReads f rs) = _
    rw [tally_cons, tally_cons, map_add, ih hrs]
    exact congrArg (· + _) (readField_trans hf.isChart (hr.ratio c.M_pos.ne') _)

/-- The scale signature of a translation is constant. -/
theorem Env.special_scaleError (e : Env c) {a} (ha : e.sharing.special a) :
    ∃ z, scaleError a.G = (fun _ => z) := by
  obtain ⟨v, hv⟩ := ha
  refine ⟨euler v, ?_⟩
  rw [scaleError, hv, readField_addRight]
  funext x
  change (1 / 2 : ℝ) • (x + v) - (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • v
  rw [smul_add, add_sub_cancel_left]

/-! ## Drawings -/

/-- Invariants of the local position in data units, to be composed with outer
placements (home and during sealed travels). -/
structure Drawing (s : Setup c) (D : Set (PC d)) (f : Aut d) : Prop where
  exact : Exact f
  bound : ∀ x ∈ D, CBound (s.k + 1) f x (c.N ^ 5)

namespace Drawing

variable {D : Set (PC d)} {f g : Aut d}

theorem room (hf : Drawing s D f) : MapsTo f D c.room :=
  fun _ hx => mem_closedBall_zero_iff.mpr (hf.bound _ hx).norm_le

theorem placement (hf : Drawing s D f) (hg : IsPlacement c.M g) :
    IsPlacement c.M (f.trans g) := by
  obtain ⟨w, hw, rfl⟩ := hf.exact
  exact hg.pre hw

theorem small (hf : Drawing s D f) (hg : Tight c.N g) {x} (hx : x ∈ D) :
    CBound (s.k + 1) (fun z => f.trans g z - g 0) x (c.N ^ 2)⁻¹ := by
  obtain ⟨L, hL, h⟩ := hg
  have he (z) : f.trans g z - g 0 = L (f z) := by
    rw [Equiv.trans_apply, h, add_sub_cancel_left]
  rw [funext he]
  refine ((hf.bound x hx).clm L).mono
    ((mul_le_mul_of_nonneg_right hL (pow_nonneg c.N_pos.le 5)).trans ?_)
  rw [show 7 = 2 + 5 from rfl, pow_add, mul_inv, inv_mul_cancel_right₀ (pow_ne_zero _ c.N_pos.ne')]

theorem shrink (hf : Drawing s D f) (hg : Tight c.N g) {x} (hx : x ∈ D) :
    ‖fderiv ℝ (f.trans g) x‖ ≤ c.N⁻¹ := by
  rw [← fderiv_sub_const (g 0)]
  exact ((hf.small hg hx).norm_fderiv_le (Nat.succ_pos _)).trans c.inv_sq

end Drawing

/-! ## Lanes and chambers -/

theorem lane_ratio (c : Config d) (b : c.Bin) :
    Ratio (c.lanes.enter c.N b) (((c.N ^ 24)⁻¹) ^ 2) :=
  (IsChart.addRight (std d) _).one_trans (ratio_dil (inv_ne_zero (pow_ne_zero _ c.N_pos.ne')))

theorem Setup.lane (s : Setup c) (b : c.Bin) :
    Shrunk c.N c.M s.R (c.lanes.enter c.N b) := by
  have hn : 0 < c.N ^ 24 := pow_pos c.N_pos _
  have hnn := inv_nonneg.mpr hn.le
  refine ⟨⟨_, lane_ratio c b, ?_⟩, ?_, ?_⟩
  · rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr c.M_pos.le)
      (inv_anti₀ hn (s.pow_le_M (by decide))) _
  · rw [Lanes.enter_apply _ c.N_pos.ne', zero_add, norm_smul_of_nonneg hnn,
      norm_smul_of_nonneg (pow_nonneg c.N_pos.le 8)]
    apply le_trans _ s.roomy.one_le_R
    rw [inv_mul_le_iff₀ hn, mul_one]
    apply (mul_le_mul_of_nonneg_left (s.roomy.tag b) (pow_nonneg c.N_pos.le 8)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ c.one_le_N (by decide)
  · refine ⟨(c.N ^ 24)⁻¹ • ContinuousLinearMap.id ℝ _, ?_, fun z => ?_⟩
    · have hl : c.N ^ 7 ≤ c.N ^ 24 := pow_le_pow_right₀ c.one_le_N (by decide)
      apply le_trans _ (inv_anti₀ (pow_pos c.N_pos _) hl)
      exact ContinuousLinearMap.opNorm_le_bound _ hnn (fun z => (norm_smul_of_nonneg hnn z).le)
    · rw [Lanes.enter_apply _ c.N_pos.ne', Lanes.enter_apply _ c.N_pos.ne',
        zero_add, smul_add, add_comm]
      rfl

theorem TickPlan.ratio (w : TickPlan c) (a : c.Chamber) : Ratio (w.box a) (c.ell ^ 2) :=
  (ratio_dil c.ell_pos.ne').trans_one (.addRight _ _)

theorem Config.box_lower (c : Config d) : (c.M ^ 2)⁻¹ ≤ c.ell ^ 2 := by
  rw [← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr c.M_pos.le) c.inv_M_le_ell _

/-! ## Calibration -/

/-- Calibration with valid sites and coefficient. -/
structure Meter (e : Env c) where
  cal : Calibration e.machine
  coeff : IsDyad cal.coeff
  coeff_bound : |cal.coeff| ≤ c.M
  q : DyadPoint cal.q.site ∧ cal.q.site ∈ interior cal.q.edge.K
  p : DyadPoint cal.p.site ∧ cal.p.site ∈ interior cal.p.edge.K
  convex_q : Convex ℝ cal.q.edge.K
  convex_p : Convex ℝ cal.p.edge.K

def Meter.charge (m : Meter e) (Y : Samples e.machine) : ℝ :=
  m.cal.trace (fun a x => Y a x x)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec
