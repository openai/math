module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Recognition
public import Mathlib.FieldTheory.Galois.Infinite


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery

variable {m : Mark} {K : Base} {M : Type} [Field M] [Algebra K M]

local notation "Letter" => M →ₐ[K] Ω
local notation "H" => K.fixingSubgroup

variable {j : M →ₐ[K] Ω}
def move (g : H) (i : Letter) : Letter :=
  (K.fixingSubgroupEquiv g).toAlgHom.comp i

lemma move_one (i : Letter) : move 1 i = i := rfl

lemma move_mul (g h : H) (i : Letter) : move (g * h) i = move g (move h i) := rfl

lemma move_left (g : H) (i : Letter) : move g⁻¹ (move g i) = i := by
  rw [← move_mul, inv_mul_cancel, move_one]

lemma move_right (g : H) (i : Letter) : move g (move g⁻¹ i) = i := by
  rw [← move_mul, mul_inv_cancel, move_one]

lemma move_eq (g : H) (i : Letter) : move g i = i ↔ (g : G) ∈ (image i).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact DFunLike.congr_fun h x
  · intro h
    exact AlgHom.ext fun x => h _ ⟨x, rfl⟩

lemma move_transitive (i j : Letter) : ∃ g : H, move g i = j := by
  let : Algebra M Ω := i.toRingHom.toAlgebra
  have : IsScalarTower K M Ω := .of_algebraMap_eq' i.comp_algebraMap.symm
  refine ⟨K.fixingSubgroupEquiv.symm (AlgEquiv.ofBijective (j.liftNormal Ω)
    (AlgHom.normal_bijective K Ω Ω _)), ?_⟩
  exact AlgHom.ext fun x => j.liftNormal_commutes Ω x

lemma move_inj (g : H) : Function.Injective (move (M := M) g) :=
  Function.LeftInverse.injective (move_left g)

lemma move_conj_eq (g h : H) (i : Letter) :
    move (g⁻¹ * h * g) i = i ↔ move h (move g i) = move g i := by
  rw [← (move_inj g).eq_iff]
  simp only [move_mul, move_right]

lemma image_le : K ≤ image j := by
  rintro x hx
  exact ⟨_, j.commutes ⟨x, hx⟩⟩

lemma fixing_le : (image j).fixingSubgroup ≤ H :=
  IntermediateField.fixingSubgroup_antitone image_le

lemma fixes_all (j : Letter) (g : H) : (∀ i : Letter, move g i = i) ↔
    ∀ h : H, ((h⁻¹ * g * h : H) : G) ∈ (image j).fixingSubgroup := by
  simp only [← move_eq, move_conj_eq]
  refine ⟨fun ha _ => ha _, fun ha i => ?_⟩
  obtain ⟨h, rfl⟩ := move_transitive j i
  exact ha h

open scoped Classical

lemma play_apply (g : H) (i : Letter) : play K M g i = move g i := rfl

instance : m.J.Normal := by unfold Mark.J; infer_instance

lemma Mark.iJ {τ : G} (h : m.I τ) : τ ∈ m.J :=
  Subgroup.subset_normalClosure h

lemma Mark.le (N : Subgroup G) (h : ∀ g τ : G, m.I τ → g⁻¹ * τ * g ∈ N) :
    m.J ≤ N :=
  (Subgroup.closure_le _).mpr (by
    intro x hx
    obtain ⟨τ, ht, e⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp e
    simpa using (h g⁻¹ τ ht))

lemma GoodBase.le (b : GoodBase m K) : m.J ≤ H := m.le _ b.unram

variable (m K M) in
structure Edge (τ : G) where
  inertia : m.I τ
  mem : τ ∈ H
  a : Letter
  b : Letter
  ne : a ≠ b
  swap : play K M ⟨τ, mem⟩ = Equiv.swap a b

namespace Edge

variable {τ : G} (e : Edge m K M τ)

abbrev t : H := ⟨τ, e.mem⟩

lemma t_swap : play K M e.t = Equiv.swap e.a e.b := e.swap

lemma left : move e.t e.a = e.b := by rw [← play_apply, e.t_swap, Equiv.swap_apply_left]

lemma right : move e.t e.b = e.a := by rw [← play_apply, e.t_swap, Equiv.swap_apply_right]

lemma fixed {i} (ha : i ≠ e.a) (hb : i ≠ e.b) : move e.t i = i := by
  rw [← play_apply, e.t_swap, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Conjugates of a swap generate. -/
lemma generate [Finite (M →ₐ[K] Ω)]
    (pair : ∀ i j : Letter, i ≠ j → ∃ g : H, move g e.a = i ∧ move g e.b = j)
    (N : Subgroup H) (h : ∀ g : H, g * e.t * g⁻¹ ∈ N)
    (π : Equiv.Perm (M →ₐ[K] Ω)) :
    ∃ g ∈ N, play K M g = π := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, N.one_mem, map_one _⟩
  | swap_mul π i j ne ih =>
    obtain ⟨g, rfl, rfl⟩ := pair i j ne
    obtain ⟨_, hx, rfl⟩ := ih
    exact ⟨_, N.mul_mem (h g) hx, by
      rw [map_mul, map_mul, map_mul, map_inv, e.t_swap,
        Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right]
      rfl⟩

end Edge

namespace SymmetricExtension

variable (s : SymmetricExtension m K M)
include s

lemma fd : FiniteDimensional K M :=
  FiniteDimensional.of_finrank_pos (lt_of_lt_of_le (by decide) s.three)

open Finset in
lemma third {i j : Letter} (ne : i ≠ j) : ∃ k, k ≠ i ∧ k ≠ j := by
  have := s.fd
  have h : ({i,j} : Finset (M →ₐ[K] Ω)).card < (univ (α := M →ₐ[K] Ω)).card := by
    rw [card_pair ne, card_univ, AlgHom.card]
    exact s.three
  simpa using exists_mem_notMem_of_card_lt_card h

lemma pair {a b : Letter} (hab : a ≠ b) (i j : Letter) (hij : i ≠ j) :
    ∃ g : H, move g a = i ∧ move g b = j := by
  obtain ⟨g, rfl⟩ := move_transitive a i
  obtain ⟨h, hh⟩ := s.full (Equiv.swap (move g b) j)
  refine ⟨h * g, ?_, ?_⟩
  · rw [move_mul, ← play_apply h, hh, Equiv.swap_apply_of_ne_of_ne ((move_inj g).ne hab) hij]
  · rw [move_mul, ← play_apply h, hh, Equiv.swap_apply_left]

lemma edge : ∃ τ, Nonempty (Edge m K M τ) := by
  obtain ⟨t, ht, ⟨i, j, ne, h⟩, _⟩ := s.swap
  exact ⟨t, ⟨ht, t.property, i, j, ne, h⟩⟩

lemma edge_or_nil (t : H) (ht : m.I t) :
    Nonempty (Edge m K M t) ∨ ∀ i : Letter, move t i = i := by
  obtain ⟨t₀, _, ⟨i, j, ne, h⟩, dich⟩ := s.swap
  rcases dich t ht with h' | h'
  · exact .inr fun i => by rw [← play_apply, h']; rfl
  · exact .inl ⟨ht, t.property, i, j, ne, h'.trans h⟩

end SymmetricExtension

variable (m K) in
/-- The root group (uses conjugation just over K). -/
def Mark.root : Subgroup H := Subgroup.normalClosure {τ | m.I τ}

local notation "N" => m.root K

instance : (m.root K).Normal := by unfold Mark.root; infer_instance

lemma Mark.iRoot {g : H} (h : m.I g) : g ∈ m.root K :=
  Subgroup.subset_normalClosure h

lemma Mark.rootJ : m.root K ≤ m.J.subgroupOf H :=
  Subgroup.normalClosure_le_normal fun _ h => m.iJ h

namespace SymmetricExtension

variable (s : SymmetricExtension m K M)
include s

lemma generate (π : Equiv.Perm (M →ₐ[K] Ω)) : ∃ h ∈ N, play K M h = π := by
  have := s.fd
  obtain ⟨τ, ⟨e⟩⟩ := s.edge
  exact e.generate (s.pair e.ne) _ (fun g =>
    (inferInstance : (m.root K).Normal).conj_mem e.t (m.iRoot e.inertia) g) π

lemma fill (π : Equiv.Perm (M →ₐ[K] Ω)) :
    ∃ g : H, (g : G) ∈ m.J ∧ play K M g = π := by
  obtain ⟨h, hh, e⟩ := s.generate π
  exact ⟨h, m.rootJ hh, e⟩

lemma root_quiet (g : G) (hg : g ∉ H) (i : Letter) {h} (hh : h ∈ m.root K) :
    g⁻¹ * (h : G) * g ∈ (image i).fixingSubgroup := by
  let R := (image i).fixingSubgroup.comap
    ((MulAut.conj g⁻¹).toMonoidHom.comp (H).subtype)
  have : h ∈ R := by
    apply (show N ≤ R from ?_) hh
    refine (Subgroup.closure_le _).mpr fun x hx => ?_
    obtain ⟨τ, ht, e⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨d, rfl⟩ := isConj_iff.mp e
    exact s.quiet ((d : G)⁻¹ * g) τ
      (mt ((H).mul_mem_cancel_left ((H).inv_mem d.property)).mp hg) ht i
  exact this
end SymmetricExtension

variable (K M) in
/-- Coordinates (over the identity embedding of K). Holds for either
full or kernel variant, on any of our probes. -/
structure Frame (W A : Type) [AddCommGroup W] [AddCommGroup A] where
  act : G →* AddMonoid.End W
  coeff : H →* AddMonoid.End A
  proj : Letter → W →+ A
  equiv (i : Letter) (g : H) (x : W) : proj (move g i) (act g x) = coeff g (proj i x)
  detect (x : W) : (∀ i g, proj i (act g x) = 0) → x = 0
  anti : Letter → Letter → A →+ W
  proj_l {i u} : i ≠ u → ∀ x, proj i (anti i u x) = x
  proj_r {i u} : i ≠ u → ∀ x, proj u (anti i u x) = -x
  proj_z {i u v} : v ≠ i → v ≠ u → ∀ x, proj v (anti i u x) = 0
  support (i u v g) : g ∉ H → ∀ x, proj v (act g (anti i u x)) = 0

variable {W A : Type} [AddCommGroup W] [AddCommGroup A]

namespace Frame

variable (T : Frame K M W A)

def Supported (x : W) : Prop := ∀ i g, g ∉ H → T.proj i (T.act g x) = 0

lemma proj_act (i : Letter) (g : H) (x : W) :
    T.proj i (T.act g x) = T.coeff g (T.proj (move g⁻¹ i) x) := by
  simpa only [move_right] using T.equiv (move g⁻¹ i) g x

lemma supported_anti (i u : Letter) (x) : T.Supported (T.anti i u x) :=
  fun v g hg => T.support _ _ v g hg x

lemma supported_zero : T.Supported 0 := by simp [Supported]

lemma act_mul (g h : G) (x) : T.act (g * h) x = T.act g (T.act h x) := by
  rw [map_mul]
  rfl

lemma supported_act (g : H) {x} (hx : T.Supported x) : T.Supported (T.act g x) := by
  intro i h hh
  rw [← T.act_mul]
  exact hx i _ (mt ((H).mul_mem_cancel_right g.property).mp hh)

lemma localize {x y} (hx : T.Supported x) (hy : T.Supported y)
    (h : ∀ i, T.proj i x = T.proj i y) : x = y := by
  apply sub_eq_zero.mp
  apply T.detect
  intro i g
  rw [map_sub, map_sub, sub_eq_zero]
  by_cases hg : g ∈ H
  · let d : H := ⟨g, hg⟩
    change T.proj i (T.act d x) = T.proj i (T.act d y)
    rw [T.proj_act, T.proj_act, h]
  · rw [hx i g hg, hy i g hg]

def delta (τ : G) : AddMonoid.End W := 1 - T.act τ

lemma delta_app (τ : G) (x : W) : T.delta τ x = x - T.act τ x := rfl

lemma proj_anti {i u} (ne : i ≠ u) (x : A) (v) :
    T.proj v (T.anti i u x) = if v = i then x else if v = u then -x else 0 := by
  split
  · subst v; exact T.proj_l ne x
  · split
    · subst v; exact T.proj_r ne x
    · exact T.proj_z ‹_› ‹_› x

lemma act_anti {i u} (ne : i ≠ u) (g : H) (x : A) :
    T.act g (T.anti i u x) = T.anti (move g i) (move g u) (T.coeff g x) := by
  apply T.localize (T.supported_act g (T.supported_anti _ _ _)) (T.supported_anti _ _ _)
  intro v
  obtain ⟨v, rfl⟩ : ∃ k, move g k = v := ⟨_, move_right g v⟩
  rw [T.equiv, T.proj_anti ne, T.proj_anti ((move_inj g).ne ne)]
  simp only [(move_inj g).eq_iff]
  split_ifs <;> simp

variable (m) in
structure Calm : Prop where
  le : m.J ≤ H
  trivial (g : H) : (g : G) ∈ m.J → T.coeff g = 1

variable (m) in
structure Marked : Prop extends T.Calm m where
  sym : SymmetricExtension m K M

variable {T}

lemma Calm.atBlock (t : T.Calm m) (g h : G) (hh : h ∈ m.J) (d : H)
    (hd : (d : G) = g * h * g⁻¹) (i : Letter) (x : W) :
    T.proj (move d i) (T.act g (T.act h x)) = T.proj i (T.act g x) := by
  have dj : (d : G) ∈ m.J := hd.symm ▸ (inferInstance : m.J.Normal).conj_mem h hh g
  have mul : (d : G) * g = g * h := by rw [hd]; group
  rw [← T.act_mul, ← mul, T.act_mul, T.equiv, t.trivial d dj, AddMonoid.End.one_apply]

variable {τ : G}

lemma Marked.localized (t : T.Marked m) {h} (hh : h ∈ m.root K) (x) :
    T.Supported (T.delta h x) := by
  intro i g hg
  rw [delta_app, map_sub, map_sub, sub_eq_zero]
  have hj := m.rootJ hh
  let d : H := ⟨_, t.le ((inferInstance : m.J.Normal).conj_mem h hj g)⟩
  have hd : move d i = i :=
    (move_eq d i).mpr (t.sym.root_quiet g⁻¹ (mt (H).inv_mem_iff.mp hg) i hh)
  simpa only [hd] using (t.atBlock g h hj d rfl i x).symm

lemma Marked.supported_delta (t : T.Marked m) (h : m.I τ) (x) : T.Supported (T.delta τ x) :=
  t.localized (h := ⟨τ,t.le (m.iJ h)⟩) (m.iRoot h) x

lemma Calm.proj_delta (t : T.Calm m) {d : H} (h : m.I d) (i) (x) :
    T.proj (move d i) (T.delta d x) = T.proj (move d i) x - T.proj i x := by
  rw [delta_app, map_sub, T.equiv, t.trivial d (m.iJ h), AddMonoid.End.one_apply]

variable (e : Edge m K M τ)

section
variable (T)

abbrev sectionMap : A →+ W := T.anti e.a e.b

lemma proj_section (x) : T.proj e.a (T.sectionMap e x) = x := T.proj_l e.ne x

lemma section_inj : Function.Injective (T.sectionMap e) :=
  Function.LeftInverse.injective (T.proj_section e)
end

namespace Marked

variable (t : T.Marked m)
include t

lemma edge_or_zero (h : m.I τ) : Nonempty (Edge m K M τ) ∨ T.delta τ = 0 := by
  let d : H := ⟨τ, t.le (m.iJ h)⟩
  rcases t.sym.edge_or_nil d h with he | hf
  · exact .inl he
  · right
    ext x
    apply T.localize (t.supported_delta h x) T.supported_zero
    intro i
    simpa only [hf i, sub_self, map_zero] using t.proj_delta (d := d) h i x

lemma delta_eq (x) :
    T.delta τ x = T.sectionMap e (T.proj e.a x - T.proj e.b x) := by
  apply T.localize (t.supported_delta e.inertia x) (T.supported_anti _ _ _)
  intro i
  rw [T.proj_anti e.ne]
  split
  · subst i
    simpa only [e.right] using t.proj_delta (d := e.t) e.inertia e.b x
  split
  · subst i
    rw [neg_sub]
    simpa only [e.left] using t.proj_delta (d := e.t) e.inertia e.a x
  · simpa only [e.fixed ‹_› ‹_› (i := i), sub_self] using t.proj_delta (d := e.t) e.inertia i x

/-- The anti-diagonal is the image of 1-τ, even on 2-torsion. -/
lemma range_delta : Set.range (T.delta τ) = Set.range (T.sectionMap e) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (t.delta_eq e y).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨i, ha, hb⟩ := t.sym.third e.ne
    refine ⟨T.anti e.a i y, ?_⟩
    rw [t.delta_eq e, T.proj_l ha.symm, T.proj_z e.ne.symm hb.symm, sub_zero]

include e in
lemma active [Nontrivial A] : T.delta τ ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  obtain ⟨y, hy⟩ := (t.range_delta e).ge ⟨x, rfl⟩
  intro h
  rw [h] at hy
  exact hx ((T.section_inj _).eq_iff.mp (hy.symm.trans (map_zero _).symm))

/-! ### The corrected action -/

lemma act_eq {a b} (ha : a ∈ m.root K) (hb : b ∈ m.root K)
    (hp : play K M a = play K M b) :
    T.act a = T.act b := by
  ext x
  suffices T.delta a x = T.delta b x from sub_right_injective (b := x) this
  refine T.localize (t.localized ha x) (t.localized hb x) (fun i => ?_)
  rw [delta_app, delta_app, map_sub, map_sub,
    T.proj_act, T.proj_act, t.trivial _ (m.rootJ ha), t.trivial _ (m.rootJ hb),
    ← play_apply, ← play_apply, map_inv, map_inv, hp]

/-- `n g`: lift the permutation of `g` into the group generated by
the root swaps acting on W. -/
def liftPerm (g : H) : AddMonoid.End W := T.act (t.sym.generate (play K M g)).choose

lemma liftPerm_eq (g : H) {a} (ha : a ∈ m.root K) (hp : play K M a = play K M g) :
    t.liftPerm g = T.act a :=
  let h := (t.sym.generate (play K M g)).choose_spec
  t.act_eq h.1 ha (h.2.trans hp.symm)

def n : H →* AddMonoid.End W where
  toFun := t.liftPerm
  map_one' := (t.liftPerm_eq 1 (m.root K).one_mem rfl).trans (map_one _)
  map_mul' a b := by
    obtain ⟨x, hx, ha⟩ := t.sym.generate (play K M a)
    obtain ⟨y, hy, hb⟩ := t.sym.generate (play K M b)
    rw [t.liftPerm_eq a hx ha, t.liftPerm_eq b hy hb,
      t.liftPerm_eq _ ((m.root K).mul_mem hx hy) (by rw [map_mul, ha, hb, map_mul]),
      Subgroup.coe_mul, map_mul]

lemma n_eq (g : H) {a} (ha : a ∈ m.root K) (hp : play K M a = play K M g) :
    t.n g = T.act a :=
  t.liftPerm_eq g ha hp

lemma conjugate (g h : H) : T.act g * t.n h = t.n (g * h * g⁻¹) * T.act g := by
  obtain ⟨a, ha, hp⟩ := t.sym.generate (play K M h)
  rw [t.n_eq h ha hp, t.n_eq _ ((inferInstance : (m.root K).Normal).conj_mem a ha g)
    (by simp only [map_mul, hp]), ← map_mul, ← map_mul]
  simp

lemma commute_n (g h : H) : Commute (t.n g⁻¹ * T.act g) (t.n h) := by
  unfold Commute SemiconjBy
  rw [mul_assoc, t.conjugate, ← mul_assoc, ← map_mul, ← mul_assoc (t.n h), ← map_mul]
  simp [← mul_assoc]

def corrected : H →* AddMonoid.End W where
  toFun g := t.n g⁻¹ * T.act g
  map_one' := by simp
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, Subgroup.coe_mul, map_mul, mul_assoc, ← mul_assoc _ _ (T.act h),
      (t.commute_n g h⁻¹).left_comm]

lemma correction (g : H) : t.corrected g = t.n g⁻¹ * T.act g := rfl

lemma undo (g : H) :
    ∃ k : H, t.corrected g = T.act k ∧ T.coeff k = T.coeff g ∧ ∀ i : Letter, move k i = i := by
  obtain ⟨a, ha, hp⟩ := t.sym.generate (play K M g⁻¹)
  refine ⟨a * g, ?_, ?_, fun i => ?_⟩
  · rw [correction, t.n_eq _ ha hp, Subgroup.coe_mul, map_mul]
  · rw [map_mul, t.trivial a (m.rootJ ha), one_mul]
  · rw [← play_apply, map_mul, hp, map_inv, inv_mul_cancel]
    rfl

lemma corrected_anti {i j} (ne : i ≠ j) (g : H) (x) :
    T.anti i j (T.coeff g x) = t.corrected g (T.anti i j x) := by
  obtain ⟨k, e, eq, hf⟩ := t.undo g
  rw [e, T.act_anti ne, hf, hf, eq]

lemma corrected_proj (i) (g : H) (x) :
    T.proj i (t.corrected g x) = T.coeff g (T.proj i x) := by
  obtain ⟨k, e, eq, hf⟩ := t.undo g
  rw [e, ← eq]
  simpa only [hf] using T.equiv i k x

end Marked
variable {K' : Base} {M' : Type} [Field M']
  {W' B : Type} [AddCommGroup W'] [AddCommGroup B]

section
variable [Algebra K' M']

variable (T) in
def Inter (T' : Frame K' M' W' B) (u : W →+ W') : Prop :=
  ∀ g x, u (T.act g x) = T'.act g (u x)

variable {T' : Frame K' M' W' B}

lemma Inter.delta {u : W →+ W'} (h : T.Inter T' u) (τ : G) (x) :
    u (T.delta τ x) = T'.delta τ (u x) := by rw [T.delta_app, map_sub, h, T'.delta_app]

lemma Inter.symm {f : W ≃+ W'} (h : T.Inter T' f) : T'.Inter T f.symm := by
  intro g x
  apply f.injective
  simpa using (h g (f.symm x)).symm

end

variable [Algebra K M']

variable (m T) in
/-- Compatible marks. -/
structure Pair (T' : Frame K M' W' B) where
  left : T.Marked m
  right : T'.Marked m
  kernel (g : H) : (∀ i : Letter, move g i = i) ↔ (∀ i : M' →ₐ[K] Ω, move g i = i)
  τ : G
  e : Edge m K M τ
  e' : Edge m K M' τ

namespace Pair

variable {T' : Frame K M' W' B}
variable (p : T.Pair m T')

def symm : T'.Pair m T :=
  ⟨p.right, p.left, fun g => (p.kernel g).symm, p.τ, p.e', p.e⟩

def restrict (u : W →+ W') : A →+ B :=
  (T'.proj p.e'.a).comp (u.comp (T.sectionMap p.e))

lemma section_restrict {u : W →+ W'} (hu : T.Inter T' u) (x) :
    T'.sectionMap p.e' (p.restrict u x) = u (T.sectionMap p.e x) := by
  obtain ⟨w, hw⟩ := (p.left.range_delta p.e).ge ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := (p.right.range_delta p.e').le ⟨u w, rfl⟩
  unfold restrict
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    ← hw, hu.delta, ← hy, T'.proj_section]

lemma corrected {u : W →+ W'} (hu : T.Inter T' u) (g : H) (x) :
    u (p.left.corrected g x) = p.right.corrected g (u x) := by
  obtain ⟨a, ha, hp⟩ := p.left.sym.generate (play K M g⁻¹)
  have hp' : play K M' a = play K M' g⁻¹ := by
    have e : play K M' (g * a) = 1 :=
      Equiv.ext ((p.kernel (g * a)).mp (fun i => by
        rw [← play_apply, map_mul, hp, map_inv, mul_inv_cancel]; rfl))
    rw [map_mul] at e; rw [map_inv]; exact (inv_eq_of_mul_eq_one_right e).symm
  rw [p.left.correction, p.right.correction, p.left.n_eq _ ha hp, p.right.n_eq _ ha hp',
    ← map_mul, ← map_mul, hu]

lemma coeff_action {u : W →+ W'} (hu : T.Inter T' u) (g : H) (x) :
    p.restrict u (T.coeff g x) = T'.coeff g (p.restrict u x) := by
  unfold restrict
  simp only [AddMonoidHom.comp_apply, sectionMap]
  rw [p.left.corrected_anti p.e.ne, p.corrected hu, p.right.corrected_proj]

lemma inverse {f : W ≃+ W'} (hf : T.Inter T' f) (x) :
    p.symm.restrict f.symm (p.restrict f x) = x := by
  change T.proj p.e.a (f.symm (T'.sectionMap p.e' _)) = _
  rw [p.section_restrict hf]
  simpa using T.proj_section p.e x

def equiv {f : W ≃+ W'} (hf : T.Inter T' f) : A ≃+ B where
  __ := p.restrict f
  invFun := p.symm.restrict f.symm
  left_inv := p.inverse hf
  right_inv := p.symm.inverse hf.symm

end Pair
end Frame

lemma fix_inj : Function.Injective (fun K : Base => K.fixingSubgroup) :=
  (show Function.LeftInverse IntermediateField.fixedField _ from
    fun K => InfiniteGalois.fixedField_fixingSubgroup K).injective

namespace Frame
variable [NumberField K] [NumberField M] (T : Frame K M W A)

def SumZero : Prop := ∀ x, ∑ i : Letter, T.proj i x = 0

/-- Supported block contains these letter values. -/
def Contains (f : Letter → A) : Prop := ∃ x, T.Supported x ∧ ∀ i, T.proj i x = f i

def piece (a : Letter) (f : Letter → A) : W :=
  ∑ i ∈ Finset.univ.erase a, T.anti i a (f i)

lemma contains_piece (h : T.SumZero) (a : Letter) (f : Letter → A) (zero : ∑ i, f i = 0) :
    T.Supported (T.piece a f) ∧ ∀ v, T.proj v (T.piece a f) = f v := by
  refine ⟨fun v g hg => ?_, fun v => ?_⟩
  · simp only [piece, map_sum]
    exact Finset.sum_eq_zero fun i _ => T.support i a v g hg _
  have off (i) (hi : i ≠ a) : T.proj i (T.piece a f) = f i := by
    rw [piece, map_sum, Finset.sum_eq_single_of_mem i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩), T.proj_l hi]
    intro j _ ne
    exact T.proj_z ne.symm hi _
  by_cases hv : v = a
  · subst v
    have same := (h (T.piece a f)).trans zero.symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ f (Finset.mem_univ a),
      Finset.sum_congr rfl (fun i hi => off i (Finset.mem_erase.mp hi).1), add_left_inj] at same
    exact same
  · exact off v hv

local notation "C" => G ⧸ K.fixingSubgroup

def display (x : W) (c : C) (i : Letter) : A :=
  T.proj i (T.act c.out⁻¹ x)

omit [NumberField M]
section
omit [NumberField K]

lemma read (f : G → (M →ₐ[K] Ω) → A) (x)
    (equiv : ∀ (r : H) g i, f ((r:G)*g) (move r i) = T.coeff r (f g i))
    (base : ∀ c i, T.display x c i = f c.out⁻¹ i)
    (g : G) (i : Letter) : T.proj i (T.act g x) = f g i := by
  let c : C := (g⁻¹ : G)
  have mem : g * c.out ∈ H := by
    simpa only [inv_inv, QuotientGroup.out_eq'] using
      (QuotientGroup.eq (a := g⁻¹) (b := c.out) (s := H)).mp (QuotientGroup.out_eq' c).symm
  let r : H := ⟨_,mem⟩
  rw [← show (r:G)*c.out⁻¹ = g from mul_inv_cancel_right _ _, ← move_right r i,
    T.act_mul, T.equiv, equiv]
  exact congrArg _ (base c _)

lemma display_inj : Function.Injective T.display := by
  intro x y e
  have eq := T.read (fun g i => T.proj i (T.act g y)) x
    (fun r g i => by rw [T.act_mul, T.equiv])
    (by rw [e]; intros; rfl)
  exact sub_eq_zero.mp (T.detect _ fun i g => by rw [map_sub, map_sub, eq, sub_self])

lemma display_paste [Fintype C] (y : C → W) (sup : ∀ c, T.Supported (y c)) (c : C) (i) :
    T.display (∑ d, T.act d.out (y d)) c i = T.proj i (y c) := by
  rw [display, map_sum, map_sum, Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · rw [← T.act_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply]
  · intro d _ ne
    rw [← T.act_mul]
    refine sup d i _ (fun h => ne ?_)
    simpa using ((QuotientGroup.eq (s := H)).mpr h).symm

end

lemma fill (f : C → (M →ₐ[K] Ω) → A) (hf : ∀ c, T.Contains (f c)) :
    ∃ x, T.display x = f := by
  have := (H).quotient_finite_of_isOpen K.fixingSubgroup_isOpen
  let := Fintype.ofFinite (G ⧸ K.fixingSubgroup)
  choose y sup eq using hf
  exact ⟨_, funext fun c => funext fun i => (T.display_paste y sup c i).trans (eq c i)⟩

lemma assemble (f : G → (M →ₐ[K] Ω) → A)
    (equiv : ∀ (r : H) g i, f ((r:G)*g) (move r i) = T.coeff r (f g i))
    (hf : ∀ g, T.Contains (f g)) :
    ∃ x, ∀ g i, T.proj i (T.act g x) = f g i := by
  obtain ⟨x,e⟩ := T.fill (fun c => f c.out⁻¹) (fun c => hf _)
  exact ⟨x, T.read f x equiv (by rw [e]; intros; rfl)⟩

end Frame

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
