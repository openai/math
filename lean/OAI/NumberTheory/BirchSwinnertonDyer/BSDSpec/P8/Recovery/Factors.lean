module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Aug.Character
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Swap

/-! # Embeddings, independent factors and their slot permutations -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery

open scoped Classical

variable {m : Mark}
variable {k : Type} [Field k]
  {W : Type} [AddCommGroup W] [Module k W] {ρ : G →* Module.End k W}
variable {K L : Base} {M N : Type} [Field M] [Algebra K M] [Field N] [Algebra L N]
  {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

local notation "H" => K.fixingSubgroup
local notation "H'" => L.fixingSubgroup
local notation "letter" => M →ₐ[K] Ω
local notation "index" => N →ₐ[L] Ω

variable (le : m.J ≤ K.fixingSubgroup)

def turn (c : G) : m.J →* K.fixingSubgroup :=
  (Subgroup.inclusion le).comp (MulAut.conjNormal c⁻¹).toMonoidHom

variable (M) in
def factor (c : G) : m.J →* Equiv.Perm (M →ₐ[K] Ω) := (play K M).comp (turn le c)

local notation "π" => factor M le

lemma factor_conj (c g : G) (t) :
    π c (MulAut.conjNormal g t) = π (g⁻¹ * c) t := by
  rfl

namespace SymmetricExtension

variable (s : SymmetricExtension m K M)
include s

lemma pure (σ : Equiv.Perm (M →ₐ[K] Ω)) :
    ∃ t, π 1 t = σ ∧ ∀ c : G, c ∉ H → π c t = 1 := by
  obtain ⟨a, ha, h⟩ := s.generate σ
  let u : m.J := ⟨a, m.rootJ ha⟩
  refine ⟨u, h, fun c hc => Equiv.ext fun i => (move_eq (turn le c u) i).mpr (s.root_quiet c hc i ha)⟩

local notation "C" => G ⧸ K.fixingSubgroup

lemma adjust (c : G) (σ : Equiv.Perm (M →ₐ[K] Ω)) :
    ∃ t, π c t = σ ∧ ∀ b : G, (c : C) ≠ b → π b t = 1 := by
  obtain ⟨t, ht, h⟩ := s.pure le σ
  refine ⟨MulAut.conjNormal c t, ?_, ?_⟩
  · rw [factor_conj, inv_mul_cancel, ht]
  · intro b ne; rw [factor_conj]; exact h _ (mt QuotientGroup.eq.mpr ne)

lemma onto (c : G) : Function.Surjective (π c) := by
  intro σ
  obtain ⟨t, ht, -⟩ := s.adjust le c σ
  exact ⟨t, ht⟩

lemma simultaneous (σ : Equiv.Perm (M →ₐ[K] Ω)) (S : Finset C) :
    ∃ t, ∀ c ∈ S, π c.out t = σ := by
  induction S using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | @insert c S hc ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨r, hr, h⟩ := s.adjust le c.out (σ * (π c.out t)⁻¹)
    refine ⟨r * t, fun b hb => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [hr, inv_mul_cancel_right]
    · have ne : (c.out : C) ≠ b.out := by
        rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
        exact ne_of_mem_of_not_mem hb hc |>.symm
      rw [h _ ne, ht _ hb, one_mul]

lemma size [FiniteDimensional K M] : 3 ≤ Fintype.card (M →ₐ[K] Ω) := by
  rw [AlgHom.card]
  exact s.three

lemma nt [FiniteDimensional K M] : Nontrivial (M →ₐ[K] Ω) :=
  Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by decide) s.size)

lemma many_cycle [NumberField K] [FiniteDimensional K M] :
    ∃ t, ∀ c : C, Aug.fixed (π c.out t) = ∅ := by
  have := (H).quotient_finite_of_isOpen K.fixingSubgroup_isOpen
  let := Fintype.ofFinite (G ⧸ K.fixingSubgroup)
  have := s.nt
  obtain ⟨σ, hσ⟩ := Aug.cycle (X := M →ₐ[K] Ω)
  obtain ⟨t, ht⟩ := s.simultaneous le σ Finset.univ
  refine ⟨t, fun c => Finset.eq_empty_of_forall_notMem (fun i hi => ?_)⟩
  rw [ht _ (Finset.mem_univ _), Aug.mem_fixed] at hi
  exact hσ 1 Nat.one_pos (lt_of_lt_of_le (by decide) s.size) i (by simpa)

end SymmetricExtension

section Embeddings
variable {T : Type} [Field T] [NumberField T]

def send : G →* Equiv.Perm (T →ₐ[ℚ] Ω) where
  toFun g := AlgEquiv.arrowCongr (AlgEquiv.refl) g
  map_one' := rfl
  map_mul' _ _ := rfl

lemma send_surj (x y : T →ₐ[ℚ] Ω) : ∃ g : G, send g x = y := by
  let := x.toRingHom.toAlgebra
  exact ⟨AlgEquiv.ofBijective (y.liftNormal Ω) (AlgHom.normal_bijective ℚ Ω Ω _),
    AlgHom.ext fun t => y.liftNormal_commutes Ω t⟩

lemma send_eq (g : G) (x : T →ₐ[ℚ] Ω) :
    send g x = x ↔ g ∈ x.fieldRange.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h _ ⟨t, ht⟩ => by subst_vars; exact DFunLike.congr_fun h t,
    fun h => AlgHom.ext fun t => h _ ⟨t,rfl⟩⟩

lemma send_conj (g : G) (u : m.J) (x : T →ₐ[ℚ] Ω) :
    send u (send g x) = send g x ↔ send (MulAut.conjNormal g⁻¹ u) x = x :=
  (send g).symm_apply_eq.symm

end Embeddings

variable [NumberField K] [NumberField M]
local notation "C" => G ⧸ K.fixingSubgroup
local notation "X" => M →ₐ[ℚ] Ω

def chart (c : C) (i : letter) : X := send c.out (i.restrictScalars ℚ)

omit [NumberField K] in
lemma chart_inj {c d : C} {i j : letter}
    (h : chart c i = chart d j) : c = d ∧ i = j := by
  obtain rfl : c = d := by
    have mem : c.out⁻¹ * d.out ∈ H := by
      intro x
      apply c.out.symm_apply_eq.mpr
      have e : c.out (i (algebraMap K M x)) = d.out (j (algebraMap K M x)) :=
        DFunLike.congr_fun h _
      rw [i.commutes, j.commutes] at e
      exact e.symm
    simpa using QuotientGroup.eq.mpr mem
  exact ⟨rfl, AlgHom.ext fun x => c.out.injective (DFunLike.congr_fun h x)⟩

lemma chart_surj (x : X) : ∃ c : C, ∃ i : letter, chart c i = x := by
  let i : letter := IsAlgClosed.lift
  obtain ⟨g,rfl⟩ := send_surj (i.restrictScalars ℚ) x
  let c : C := g
  let d : H := ⟨c.out⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' c)⟩
  refine ⟨c, move d i, AlgHom.ext fun y => ?_⟩
  exact c.out.apply_symm_apply (g (i y))

omit [NumberField K] in
lemma send_chart (u : m.J) (c : C) (i : letter) :
    send u (chart c i) = chart c (π c.out u i) :=
  AlgHom.ext fun x => (c.out.apply_symm_apply ((u:G) (c.out (i x)))).symm

omit [NumberField K] in
lemma send_chart_eq (u : m.J) (c : C) (i : letter) :
    send u (chart c i) = chart c i ↔ π c.out u i = i := by
  rw [send_chart le]
  exact ⟨fun h => (chart_inj h).2, congrArg _⟩

include le in
lemma SymmetricExtension.unique (s : SymmetricExtension m K M) (x y : X)
    (h : ∀ u : m.J, send u x = x ↔ send u y = y) : x = y := by
  obtain ⟨c,i,rfl⟩ := chart_surj (K := K) x
  obtain ⟨d,j,rfl⟩ := chart_surj (K := K) y
  simp only [send_chart_eq le] at h
  obtain rfl : c = d := by
    by_contra ne
    have := s.nt
    obtain ⟨z,hz⟩ := exists_ne i
    obtain ⟨u,hu,r⟩ := s.adjust le c.out (Equiv.swap i z)
    specialize h u
    rw [hu, Equiv.swap_apply_left, r d.out (by simpa)] at h
    exact hz (h.mpr rfl)
  congr 1
  by_contra ne
  obtain ⟨z,hi,hj⟩ := s.third ne
  obtain ⟨u,hu⟩ := s.onto le c.out (Equiv.swap i z)
  specialize h u
  rw [hu, Equiv.swap_apply_left] at h
  exact hi (h.mpr (Equiv.swap_apply_of_ne_of_ne (Ne.symm ne) hj.symm))

variable (K M) in
def atlas : ((G ⧸ K.fixingSubgroup) × (M →ₐ[K] Ω)) ≃ (M →ₐ[ℚ] Ω) :=
  Equiv.ofBijective (fun x => chart x.1 x.2) ⟨
    fun _ _ h => Prod.ext (chart_inj h).1 (chart_inj h).2,
    fun x => by obtain ⟨c,i,rfl⟩ := chart_surj (K := K) x; exact ⟨(c,i),rfl⟩⟩

variable {ι : Type}

variable (m M ι) in
def slots : m.J →* Equiv.Perm ((M →ₐ[ℚ] Ω) × ι) where
  toFun u := Equiv.prodCongr (send u) (Equiv.refl _)
  map_one' := rfl
  map_mul' _ _ := rfl

namespace Scene

variable (S : Scene ρ K M A)
  (b : A ≃ₗ[k] (ι → k))

def array : W →ₗ[k] (((M →ₐ[ℚ] Ω) × ι) → k) :=
  LinearMap.pi fun slot =>
    let ci := (atlas K M).symm slot.1
    LinearMap.proj slot.2 ∘ₗ b.toLinearMap ∘ₗ S.proj ci.2 ∘ₗ ρ ci.1.out⁻¹

lemma array_at (x : W) (c : C) (i : letter) (l : ι) :
    S.array b x (chart c i, l) = b (S.frame.display x c i) l := by
  let d := (atlas K M).symm (chart c i)
  change b (S.frame.display x d.1 d.2) l = _
  rw [show d = (c,i) from (atlas K M).symm_apply_apply (c,i)]

lemma complete : Function.Bijective (S.array b) := by
  constructor
  · intro x y e
    exact S.frame.display_inj (funext fun c => funext fun i =>
      b.injective (funext fun l => by rw [← S.array_at, ← S.array_at, e]))
  · intro f
    obtain ⟨x,h⟩ := S.frame.fill (fun c i => b.symm (fun l => f (chart c i,l)))
      (fun c => ⟨S.block _, S.supported _, S.proj_block _⟩)
    refine ⟨x, funext ?_⟩
    rintro ⟨d,l⟩
    obtain ⟨c,i,rfl⟩ := chart_surj (K := K) d
    rw [S.array_at, h, b.apply_symm_apply]

def flatten := LinearEquiv.ofBijective (S.array b) (S.complete b)

lemma permutes (t : S.frame.Calm m) (u : m.J) (x : W) :
    S.flatten b (ρ u x) = Aug.perm (slots m M ι u) (S.flatten b x) := by
  apply funext
  intro d
  obtain ⟨⟨d,l⟩,rfl⟩ := (slots m M ι u).surjective d
  obtain ⟨c,i,rfl⟩ := chart_surj (K := K) d
  rw [Aug.perm_at]
  change S.array b (ρ u x) (send u (chart c i),l) = S.array b x (chart c i,l)
  rw [send_chart t.le, S.array_at, S.array_at]
  exact congrArg (fun v => b v l)
    (t.atBlock c.out⁻¹ u u.property (turn t.le c.out u) rfl i x)

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
