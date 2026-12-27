module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatrixCenter

/-!
A `Pulse` is a bounded family of controlled gates varying over both
indices n (stabilization) and i (cloud scaling index).
Used for the strong continuity locus and thermal estimate.
The one-copy alphabet `X` and ghost register label `G` stay fixed.

These families are not quotiented here.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

variable {X Y G H P : Type} [Finite G] [Finite H] [Finite P]

@[ext]
structure Pulse (X G : Type) [Finite G] where
  val : ℕ → ℕ → X → MatU G
  bound : ∃ a : ℝ, ∀ n i x, (val n i x).Bound a

namespace Pulse

instance : CoeFun (Pulse X G) (fun _ => ℕ → ℕ → X → MatU G) := ⟨Pulse.val⟩

instance : One (Pulse X G) := ⟨⟨1, 0, fun _ _ _ => MatU.Bound.one⟩⟩

instance : Mul (Pulse X G) :=
  ⟨fun p q => ⟨p.val * q.val, by
    obtain ⟨a,ha⟩ := p.bound
    obtain ⟨b,hb⟩ := q.bound
    exact ⟨a+b, fun n i x => (ha n i x).mul (hb n i x)⟩⟩⟩

instance : Inv (Pulse X G) :=
  ⟨fun p => ⟨p.val⁻¹, p.bound.imp fun _ h n i x => (h n i x).inv⟩⟩

instance : Group (Pulse X G) where
  one_mul p := Pulse.ext (one_mul p.val)
  mul_one p := Pulse.ext (mul_one p.val)
  mul_assoc p q r := Pulse.ext (mul_assoc p.val _ _)
  inv_mul_cancel p := Pulse.ext (inv_mul_cancel p.val)


variable (p q : Pulse X G) (n i : ℕ) (x : X)

@[simp] theorem one_apply : (1 : Pulse X G) n i x = 1 := rfl

@[simp] theorem mul_apply : (p*q) n i x = p n i x * q n i x := rfl

@[simp] theorem inv_apply : p⁻¹ n i x = (p n i x)⁻¹ := rfl

theorem ext_apply {p q : Pulse X G} (h : ∀ n i x, p n i x = q n i x) :
    p = q :=
  Pulse.ext (funext fun n => funext fun i => funext (h n i))

@[expose] def pull (u : Y → X) : Pulse Y G :=
  ⟨fun n i y => p n i (u y), p.bound.imp fun _ h n i y => h n i (u y)⟩

@[simp] theorem pull_apply (u : Y → X) (y) : p.pull u n i y = p n i (u y) := rfl

@[expose] def kron (t : Pulse X H) : Pulse X (G × H) :=
  ⟨fun n i x => (p n i x).kron (t n i x), by
    obtain ⟨a,ha⟩ := p.bound
    obtain ⟨b,hb⟩ := t.bound
    exact ⟨a+b, fun n i x => (ha n i x).kron (hb n i x)⟩⟩

@[simp] theorem kron_apply (t : Pulse X H) :
    p.kron t n i x = (p n i x).kron (t n i x) := rfl


@[expose] def reindex (e : G ≃ H) : Pulse X H :=
  ⟨fun n i x => (p n i x).reindex e,
   p.bound.imp fun _ h n i x => (h n i x).reindex e⟩

@[simp] theorem reindex_apply (e : G ≃ H) :
    p.reindex e n i x = (p n i x).reindex e := rfl

@[expose] def block (r : Pulse (X × P) G) : Pulse X (P × G) :=
  ⟨fun n i x => MatU.block (fun t => r n i (x,t)),
   r.bound.imp fun _ h n i x => MatU.Bound.block (fun t => h n i (x,t))⟩

@[simp] theorem block_apply (r : Pulse (X × P) G) :
    r.block n i x = MatU.block (fun t => r n i (x,t)) := rfl

@[simp] theorem block_one :
    (1 : Pulse (X × P) G).block = 1 := by
  apply ext_apply
  simp

theorem block_mul (r s : Pulse (X × P) G) :
    (r*s).block = r.block * s.block := by
  apply ext_apply
  simp [MatU.block_mul]

theorem block_inv (r : Pulse (X × P) G) :
    r⁻¹.block = r.block⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simp [← block_mul]

section
variable [Finite X] (f g : X → MatU G)

@[expose] def const : Pulse X G :=
  ⟨fun _ _ => f, by
   obtain ⟨a,_,ha⟩ := MatU.bound_of_compact (Set.finite_range f).isCompact
   exact ⟨a, fun _ _ x => ha _ ⟨x,rfl⟩⟩⟩


@[simp] theorem const_apply : const f n i x = f x := rfl

@[simp] theorem const_one : const (1 : X → MatU G) = 1 := rfl

theorem const_mul : const (f*g) = const f * const g := rfl

theorem const_inv : const f⁻¹ = (const f)⁻¹ := rfl

end

/-! ### Small tuples -/

theorem bound_pos : ∃ a : ℝ, 0 < a ∧ ∀ n i x, (p n i x).Bound a := by
  obtain ⟨a,ha⟩ := p.bound
  exact ⟨max a 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    fun n i x => (ha n i x).mono (le_max_left ..)⟩

theorem small_bound (G : Type) [Finite G] :
    ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ, ∀ u : MatU G, dist u 1 ≤ δ → u.Bound a := by
  obtain ⟨K,hK,h⟩ := exists_compact_mem_nhds (1 : MatU G)
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨a,_,ha⟩ := MatU.bound_of_compact hK
  exact ⟨δ,hδ,a,fun u hu => ha u (hb hu)⟩


theorem small_conj {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ n i x (u : MatU G), dist u 1 ≤ δ →
        dist ((p n i x)⁻¹ * u * (p n i x)) 1 ≤ ε := by
  obtain ⟨a,ha⟩ := p.bound
  let c : MatU G × MatU G → ℝ := fun (v,u) => dist (v⁻¹ * u * v) 1
  have hc : Continuous c := by unfold c; fun_prop
  obtain ⟨s,t,_,ht,h1,h2,h3⟩ := generalized_tube_lemma (MatU.isCompact_bound a)
    (isCompact_singleton (x := (1 : MatU G))) (isOpen_lt hc (continuous_const (y := ε))) (by
      rintro ⟨v,u⟩ ⟨-, (rfl : u = 1)⟩
      simpa [c])
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ht.mem_nhds (h2 rfl))
  exact ⟨δ,hδ, fun n i x u hu =>
    le_of_lt (show c (p n i x,u) < ε from @h3 (p n i x,u) ⟨h1 (ha n i x), h hu⟩)⟩


open Topology Filter

theorem bound_compact [Finite X] {f : ℕ → ℕ → X → MatU G}
    {s : Set (X → MatU G)} (hs : IsCompact s) (hf : ∀ n i, f n i ∈ s) :
    ∃ a : ℝ, ∀ n i x, (f n i x).Bound a := by
  obtain ⟨a,_,ha⟩ := MatU.bound_of_compact
    (isCompact_iUnion (fun x => hs.image (continuous_apply x)))
  exact ⟨a, fun n i x => ha _ (Set.mem_iUnion.mpr ⟨x,_,hf n i,rfl⟩)⟩

theorem range_compact : ∃ s : Set (X → MatU G), IsCompact s ∧ ∀ n i, p n i ∈ s := by
  obtain ⟨a,ha⟩ := p.bound
  exact ⟨_, isCompact_pi_infinite (fun _ => MatU.isCompact_bound a), ha⟩

theorem clip [Finite X] {l : Filter (ℕ × ℕ)} {δ : ℝ}
    (hp : Tendsto (fun ni => p ni.1 ni.2) l (𝓝 1))
    (hδ : 0 < δ) :
    ∃ r : Pulse X G, (∀ n i x, dist (r n i x) 1 ≤ δ) ∧
      (∀ n i, r n i = p n i ∨ r n i = 1) ∧
      ∀ᶠ ni in l, r ni.1 ni.2 = p ni.1 ni.2 := by
  classical
  obtain ⟨a,ha,ba⟩ := p.bound_pos
  let ok n i := ∀ x, dist (p n i x) 1 ≤ δ
  let f n i := if ok n i then p n i else 1
  have hf : ∀ n i x, (f n i x).Bound a := by
    intro n i x
    unfold f
    split
    · apply ba
    · exact MatU.Bound.one.mono ha.le
  refine ⟨⟨f,a,hf⟩,?_,?_,?_⟩
  · intro n i x
    change dist (f n i x) 1 ≤ δ
    unfold f
    split
    · exact ‹ok n i› x
    · simpa using hδ.le
  · intro n i
    by_cases h : ok n i
    · exact .inl (_root_.ite_eq_left h)
    · exact .inr (_root_.ite_eq_right h)
  · have h : ∀ᶠ ni in l, ok ni.1 ni.2 := eventually_all.mpr fun x =>
      (tendsto_pi_nhds.mp hp x) (Metric.closedBall_mem_nhds 1 hδ)
    exact h.mono fun _ h' => _root_.ite_eq_left h'

end Pulse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
