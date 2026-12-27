module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Frame


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery

variable {m : Mark} {K : Base} {M : Type} [Field M] [Algebra K M]

local notation "Letter" => M →ₐ[K] Ω
local notation "H" => K.fixingSubgroup

variable {j : M →ₐ[K] Ω}
lemma Cubic.outside (c : Cubic m j) (g τ : G) (hg : g ∉ H) (hτ : m.I τ)
    (d : H) (hd : (d : G) = g⁻¹ * τ * g) (i : Letter) :
    move d i = i := by
  obtain ⟨a, rfl⟩ := move_transitive j i
  rw [← move_conj_eq, move_eq]
  change ((a : G)⁻¹ * d * a) ∈ _
  rw [hd, ← show (g * (a : G))⁻¹ * τ * (g * (a : G)) = (a : G)⁻¹ * (g⁻¹ * τ * g) * a from by group]
  exact c.quiet _ _ (fun h => hg (((H).mul_mem_cancel_right a.property).mp h)) hτ

open scoped Classical

namespace Cubic

variable (c : Cubic m j)
include c

open Finset in
lemma three {a b : Letter} (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j) (i : Letter) :
    i = j ∨ i = a ∨ i = b := by
  have : FiniteDimensional K M := FiniteDimensional.of_finrank_pos (by rw [c.degree]; decide)
  have h : {j, a, b} = univ := by
    refine eq_univ_of_card _ ?_
    rw [AlgHom.card, c.degree]
    simp [aj.symm, bj.symm, ab]
  simpa using show i ∈ ({j, a, b} : Finset _) from h ▸ mem_univ i

lemma fixes {t : H} (ht : m.I t) : move t j = j := (move_eq _ _).mpr (c.distinguished _ ht.1)

lemma stabilizer {a b : Letter} (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    (π : Equiv.Perm (M →ₐ[K] Ω)) (h : π j = j) :
    π = 1 ∨ π = Equiv.swap a b := by
  have h₁ := (c.three ab aj bj (π a)).resolve_left (h ▸ π.injective.ne aj)
  have h₂ := (c.three ab aj bj (π b)).resolve_left (h ▸ π.injective.ne bj)
  rcases h₁ with ha | ha <;> rcases h₂ with hb | hb
  · exact (π.injective.ne ab (ha.trans hb.symm)).elim
  · left
    refine Equiv.ext fun i => ?_
    rcases c.three ab aj bj i with rfl | rfl | rfl <;> assumption

  · right
    refine Equiv.ext fun i => ?_
    rcases c.three ab aj bj i with rfl | rfl | rfl
    · rw [h, Equiv.swap_apply_of_ne_of_ne aj.symm bj.symm]
    · rw [ha, Equiv.swap_apply_left]
    · rw [hb, Equiv.swap_apply_right]
  · exact (π.injective.ne ab (ha.trans hb.symm)).elim

lemma edge : ∃ τ, Nonempty (Edge m K M τ) := by
  obtain ⟨g, hg, τ, h, hh⟩ := c.active
  let t : H := ⟨τ, fixing_le (c.distinguished _ h.1)⟩
  let a := move ⟨g, hg⟩ j
  have ne : move t a ≠ a :=
    fun ha => hh ((move_eq _ _).mp ((move_conj_eq ⟨g, hg⟩ t j).mpr ha))
  have hj := c.fixes (t := t) h
  have aj : a ≠ j := by rintro e; exact ne (by rw [e, hj])
  refine ⟨τ, ⟨h, t.property, a, move t a, ne.symm, ?_⟩⟩
  exact (c.stabilizer ne.symm aj (hj ▸ (move_inj t).ne aj) (play K M t) hj).resolve_left
    (fun hπ => ne (by rw [← play_apply, hπ]; rfl))

variable {τ : G} (e : Edge m K M τ)

lemma fix_j : move e.t j = j := c.fixes e.inertia

lemma aj : e.a ≠ j := by
  rintro rfl
  exact e.ne ((c.fix_j e).symm.trans e.left)

lemma bj : e.b ≠ j := by
  rintro rfl
  exact e.ne (e.right.symm.trans (c.fix_j e))

lemma all (i : Letter) : i = j ∨ i = e.a ∨ i = e.b :=
  c.three e.ne (c.aj e) (c.bj e) i

lemma stabilizer_eq (π : Equiv.Perm (M →ₐ[K] Ω)) (h : π j = j) :
    π = 1 ∨ π = play K M e.t := by
  rw [e.t_swap]
  exact c.stabilizer e.ne (c.aj e) (c.bj e) π h

lemma fixed {i : Letter} (h : move e.t i = i) : i = j := by
  rcases c.all e i with rfl | rfl | rfl
  · rfl
  · exact (e.ne (h.symm.trans e.left)).elim
  · exact (e.ne (e.right.symm.trans h)).elim

lemma unique {i : Letter} (hi : Distinguished m i) : j = i := by
  obtain ⟨τ, ⟨e⟩⟩ := c.edge
  exact (c.fixed e ((move_eq _ _).mpr (hi _ e.inertia.1))).symm

lemma symmetricExtension : SymmetricExtension m K M where
  three := c.degree.ge
  full π := by
    obtain ⟨τ, ⟨e⟩⟩ := c.edge
    obtain ⟨g, hg⟩ := move_transitive j (π j)
    rcases c.stabilizer_eq e (play K M g⁻¹ * π) (by
      rw [Equiv.Perm.mul_apply, play_apply, ← hg, move_left]) with h | h
    · exact ⟨g, by rw [map_inv] at h; exact inv_mul_eq_one.mp h⟩
    · exact ⟨g * e.t, by rw [map_mul, ← h, map_inv, mul_inv_cancel_left]⟩
  swap := by
    obtain ⟨τ, ⟨e⟩⟩ := c.edge
    exact ⟨e.t, e.inertia, ⟨_, _, e.ne, e.t_swap⟩,
      fun σ h => c.stabilizer_eq e _ (c.fixes (t := σ) h)⟩
  quiet g τ hg ht i :=
    (move_eq ⟨_, fixing_le (c.quiet g τ hg ht)⟩ i).mp (c.outside g τ hg ht _ rfl i)

end Cubic

variable {W A : Type} [AddCommGroup W] [AddCommGroup A]

namespace Frame

/-- Such g act by an operator commuting with the action of τ. -/
def Central (T : Frame K M W A) (τ g : G) : Prop :=
  ∀ x, T.act g (T.delta τ x) = T.delta τ (T.act g x)

/-- A nontrivial frame with a cubic mark. -/
structure Triangle (T : Frame K M W A) (m : Mark) (j : M →ₐ[K] Ω) : Prop extends T.Marked m where
  cubic : Cubic m j
  nt : Nontrivial A

variable {T : Frame K M W A} {τ : G}

namespace Triangle

variable (t : T.Triangle m j) (e : Edge m K M τ)
include t e

lemma outside {g : G} (hc : T.Central τ g) : g ∈ H := by
  have := t.nt
  by_contra hg
  apply t.active e
  ext x
  apply T.localize (t.supported_delta e.inertia x) T.supported_zero
  intro i
  have h := t.supported_delta e.inertia (T.act g x) i g⁻¹
    (mt ((H).inv_mem_iff).mp hg)
  rwa [← hc, ← T.act_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply, ← map_zero (T.proj i)] at h

lemma central_fix (g : H) (hc : T.Central τ g) : move g j = j := by
  have := t.nt
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  obtain ⟨y, hy⟩ := (t.range_delta e).ge ⟨x, rfl⟩
  have hj (w : W) : T.proj j (T.delta τ w) = 0 := by
    simpa only [t.cubic.fix_j e, sub_self] using t.proj_delta (d := e.t) e.inertia j w
  have h := T.equiv j g⁻¹ (T.act g (T.delta τ y))
  rw [← T.act_mul, Subgroup.coe_inv, inv_mul_cancel, map_one, AddMonoid.End.one_apply,
    hc, hj, map_zero, hy, T.proj_anti e.ne] at h
  rw [← (move_inj g⁻¹).eq_iff, move_left]
  split_ifs at h with ha hb
  · contradiction
  · exact (hx (neg_eq_zero.mp h)).elim
  exact ((t.cubic.all e _).resolve_right (not_or.mpr ⟨ha, hb⟩)).symm

lemma fix_central (g : H) (h : move g j = j) : T.Central τ g := by
  have comm (i : Letter) : move g (move e.t i) = move e.t (move g i) := by
    simp only [← play_apply]
    rcases t.cubic.stabilizer_eq e (play K M g) h with h|h <;> rw [h]
    rfl
  intro x
  change _ = T.delta e.t _
  apply T.localize (T.supported_act g (t.supported_delta e.inertia x)) (t.supported_delta e.inertia _)
  intro i
  obtain ⟨i, rfl⟩ : ∃ k, move g (move e.t k) = i :=
    ⟨move e.t⁻¹ (move g⁻¹ i), by rw [move_right, move_right]⟩
  rw [T.equiv, t.proj_delta e.inertia, map_sub, comm, t.proj_delta e.inertia,
    ← comm, T.equiv, T.equiv]

/-- Vertex stabilizer. -/
lemma image_iff (g : G) : g ∈ (image j).fixingSubgroup ↔ T.Central τ g :=
  ⟨fun h => t.fix_central e ⟨g, fixing_le h⟩ ((move_eq _ _).mpr h),
    fun h => (move_eq _ _).mp (t.central_fix e ⟨g, t.outside e h⟩ h)⟩

/-- Component stabilizer: conjugation by g⁻¹ preserves the vertex
or gives an adjacent vertex. -/
lemma base_iff (g : G) :
    g ∈ H ↔ T.Central τ g ∨ ¬ T.Central τ (g⁻¹ * τ * g) := by
  constructor
  · intro hg
    rw [or_comm, ← imp_iff_not_or]
    intro h
    let d : H := ⟨g, hg⟩
    have s := t.central_fix e (d⁻¹ * e.t * d) h
    rw [move_conj_eq] at s
    exact t.fix_central e d (t.cubic.fixed e s)
  · rintro (hc | ha)
    · exact t.outside e hc
    · by_contra hg
      exact ha ((t.image_iff e _).mp (t.cubic.quiet _ _ hg e.inertia))

end Triangle

variable {K' : Base} {M' : Type} [Field M']
  {W' B : Type} [AddCommGroup W'] [AddCommGroup B]
  {f : W ≃+ W'}

namespace Inter

section
variable [Algebra K' M'] {j' : M' →ₐ[K'] Ω} {T' : Frame K' M' W' B}
variable (h : T.Inter T' f)
include h

lemma central (τ g : G) : T.Central τ g ↔ T'.Central τ g := by
  unfold Central
  rw [f.surjective.forall]
  refine forall_congr' fun x => ?_
  have inj : Function.Injective (f : W →+ W') := f.injective
  rw [← inj.eq_iff, h, h.delta, h.delta, h]
  rfl

variable (t : T.Triangle m j) (t' : T'.Triangle m j')
include t t'

lemma edge (e : Edge m K M τ) : Nonempty (Edge m K' M' τ) := by
  have := t.nt
  refine (t'.edge_or_zero e.inertia).resolve_right fun hz => t.active e ?_
  ext x
  have inj : Function.Injective (f : W →+ W') := f.injective
  apply inj
  rw [h.delta, hz]
  simp

lemma image_eq : image j = image j' := by
  obtain ⟨τ, ⟨e⟩⟩ := t.cubic.edge
  apply fix_inj
  apply SetLike.ext
  intro g
  rw [t.image_iff e, t'.image_iff (h.edge t t' e).some, h.central]

lemma base_eq : K = K' := by
  obtain ⟨τ, ⟨e⟩⟩ := t.cubic.edge
  apply fix_inj
  apply SetLike.ext
  intro g
  rw [t.base_iff e, t'.base_iff (h.edge t t' e).some, h.central, h.central]

end

lemma pair [Algebra K M'] {j' : M' →ₐ[K] Ω} {T' : Frame K M' W' B}
    (h : T.Inter T' f) (t : T.Triangle m j) (t' : T'.Triangle m j') :
    Nonempty (T.Pair m T') := by
  obtain ⟨τ, ⟨e⟩⟩ := t.cubic.edge
  refine ⟨t.toMarked, t'.toMarked, fun g => ?_, τ, e, (h.edge t t' e).some⟩
  rw [fixes_all j, fixes_all j', h.image_eq t t']

end Inter
end Frame

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
