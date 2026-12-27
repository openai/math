module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Dye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LC.LCDefs

/-!
# Orthogonal tables

A bin of orthogonal projectors (not necessarily summing to 1)
can be used as a dye on any lawful spine. Tagging the projectors by
a separate index type also gives a dye. `Dyad`: two bins and an
additional mask along a bridge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open Swatch P4.Hol

variable {p : Nat.Primes} {O : Ops p} {M : Type*} [Ring M] {s : Log.Shape}
  (S : Spine O M s)
  {α β : Type*}

namespace Swatch

def bind (x : Sec α) (y : α → Sec β) : Sec β :=
  ⟨fun γ => y (x γ) γ, (IsLocallyConstant.iff_eventually_eq _).2 fun γ => by
    filter_upwards [x.isLocallyConstant.eventually_eq γ,
      (y (x γ)).isLocallyConstant.eventually_eq γ] with z e f
    exact (congrArg (fun a => y a z) e).trans f⟩

def tag {K : Type*} [Ring K] (t : α → Sec β) : Cards β K →+* Cards α K where
  toFun x i := bind (t i) x
  map_zero' := by ext; rfl
  map_one' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma tag_apply {K : Type*} [Ring K] (t : α → Sec β) (x : Cards β K) (i γ) :
    tag t x i γ = x (t i γ) γ := rfl

end Swatch

namespace Spine

variable {S}

def Dye.tagged (d : S.Dye α) (t : α → Sec β) : S.Dye β where
  ink := d.ink.comp (tag t).toAddMonoidHom
  hue := d.hue.comp
    (show Cards β ℝ →ₗ[ℝ] Cards α ℝ from { (tag t).toAddMonoidHom with
      map_smul' := fun _ _ => by ext i γ : 2; rfl })
  agree x := d.agree (tag t x)

def Dye.sub (d e : S.Dye α) : S.Dye α where
  ink := d.ink - e.ink
  hue := d.hue - e.hue
  agree _ := by rw [AddMonoidHom.sub_apply,map_sub,Dye.agree,Dye.agree]; rfl

variable {I : Type*} {A B : I → Type*} {k : ℕ} {d e : ∀ i, S.Dye (A i)}

lemma Cool.tagged (h : S.Cool k d) (t : ∀ i, A i → Sec (B i)) :
    S.Cool k (fun i => (d i).tagged (t i)) :=
  ⟨h.bit.reindex fun x : Σ i, Bits (B i) ℤ => ⟨_, tag (t x.1) x.2.val, fun _ _ => x.2.property _ _⟩⟩

lemma Cool.sub [O.Laws] [O.Complete] [S.Laws] (h : S.Cool k d) (h' : S.Cool k e) :
    S.Cool k (fun i => (d i).sub (e i)) :=
  ⟨h.bit.sub h'.bit⟩

end Spine

/-- Sector-coloured single motion. -/
def daub (x : Sec ℤ) (m : M) : Sec M :=
  LocallyConstant.mapRingHom (Int.castRingHom M) x * LocallyConstant.const _ m

lemma daub_apply (x : Sec ℤ) (m : M) (γ) : daub x m γ = x γ • m :=
  (zsmul_eq_mul ..).symm


lemma Spine.mix_daub [S.Laws] (x : Sec ℤ) (m : M) :
    S.mix (daub x m) = S.theta (x.map Int.cast) * O.Rm (S.band m) :=
  (map_mul ..).trans (congrArg₂ _ (Spine.Laws.mix_int x) (Spine.Laws.mix_const _))

structure Bin (M α : Type*) [Ring M] [DecidableEq α] where
  at' : α → M
  mul (i j) : at' i * at' j = if i = j then at' i else 0

namespace Bin

variable [DecidableEq α] (a : Bin M α)
-- argument order S a for analytic operations

def restrict [DecidableEq β] (f : β → α) (hf : Function.Injective f) : Bin M β where
  at' i := a.at' (f i)
  mul i j := by rw [a.mul]; simp [hf.eq_iff]

def image {R : Type*} [Ring R] (φ : M →ₙ+* R) : Bin R α where
  at' i := φ (a.at' i)
  mul i j := by rw [← map_mul,a.mul,apply_ite φ,map_zero]

variable [Fintype α]

def paint {K : Type*} [Ring K] (ρ : K →ₙ+* M)
    (h : ∀ x i, Commute (ρ x) (a.at' i)) :
    (α → K) →ₙ+* M where
  toFun x := ∑ i, ρ (x i) * a.at' i
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_mul' x y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.mul_sum]
    simp only [(h _ i).symm.mul_mul_mul_comm, a.mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, _root_.ite_true, Pi.mul_apply, map_mul]

def ink : Cards α ℤ →ₙ+* Sec M :=
  (a.image LocallyConstant.constRingHom.toNonUnitalRingHom).paint
    (LocallyConstant.mapRingHom (Int.castRingHom M)).toNonUnitalRingHom
    (fun x i => by
      apply show _ = _ → Commute _ _ from id
      ext γ
      exact (Int.cast_commute (x γ) (a.at' i)).eq)

lemma ink_eq (x) : a.ink x = ∑ i, daub (x i) (a.at' i) := rfl

lemma ink_apply (x) (γ) : a.ink x γ = ∑ i, x i γ • a.at' i := by
  rw [ink_eq,LC.sum_apply]
  simp_rw [daub_apply]

lemma ink_one (h : ∑ i, a.at' i = 1) : a.ink 1 = 1 := by
  ext γ; simpa [ink_apply] using h

variable [S.Laws]

def hue : Cards α ℝ →ₙ+* Matrix s s O.R :=
  let φ := S.mix.comp LocallyConstant.constRingHom.toNonUnitalRingHom
  (a.image φ).paint (NonUnitalRingHomClass.toNonUnitalRingHom S.theta)
    (fun x _ => Spine.Laws.commute x _)

lemma hue_mix (x) : a.hue S x = ∑ i,
    S.theta (x i) * S.mix (.const _ (a.at' i)) := rfl

lemma hue_eq (x) : a.hue S x = ∑ i, S.theta (x i) * O.Rm (S.band (a.at' i)) := by
  simp_rw [hue_mix, Spine.Laws.mix_const]

lemma hue_scale (x) (z : Sec ℝ) :
    a.hue S (fun i => z * x i) = S.theta z * a.hue S x := by
  simp [hue_mix, mul_assoc,Finset.mul_sum]

lemma agree (x) : S.mix (a.ink x) = a.hue S (Swatch.cast x) := by
  rw [ink_eq,hue_eq,map_sum]
  simp only [Spine.mix_daub]

def dye : S.Dye α where
  ink := a.ink.toAddMonoidHom
  hue := {
    (a.hue S).toAddMonoidHom with
    map_smul' := fun r x => by
      change a.hue S _ = r • a.hue S x
      simp [hue_mix, Finset.smul_sum] }
  agree := a.agree S

section Restrict
open Function
variable [Fintype β] [DecidableEq β] (f : β → α) (hf : Injective f)

lemma ink_extend (x) : a.ink (extend f x 0) = (a.restrict f hf).ink x := by
  ext γ
  rw [ink_apply,ink_apply]
  refine (Fintype.sum_of_injective f hf _ _ ?_ ?_).symm
  · intro i hi; rw [extend_apply' _ _ _ hi]; simp
  · intro j; rw [hf.extend_apply]; rfl

lemma hue_extend (x) : a.hue S (extend f x 0) = (a.restrict f hf).hue S x := by
  rw [hue_mix,hue_mix]
  refine (Fintype.sum_of_injective f hf _ _ ?_ ?_).symm
  · intro i hi; rw [extend_apply' _ _ _ hi]; simp
  · intro j; rw [hf.extend_apply]; rfl


include hf in
omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
private lemma mul_extend {R : Type*} [Ring R] (x : α → R) (y : β → R) :
    x * extend f y 0 = extend f ((x ∘ f) * y) 0 := by
  funext i; rw [Pi.mul_apply]
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hi; rw [hf.extend_apply,hf.extend_apply]; rfl
  · rw [extend_apply' _ _ _ hi,extend_apply' _ _ _ hi]; simp

lemma ink_mul_restrict (x y) :
    a.ink x * (a.restrict f hf).ink y =
      (a.restrict f hf).ink ((x ∘ f) * y) := by
  rw [← ink_extend, ← map_mul, mul_extend f hf, ink_extend a f hf]

lemma ink_restrict_mul (x y) :
    (a.restrict f hf).ink x * a.ink y =
      (a.restrict f hf).ink (x * (y ∘ f)) := by
  rw [← ink_extend, ← map_mul, mul_comm, mul_extend f hf, ink_extend a f hf, mul_comm]

lemma hue_mul_restrict (x y) :
    a.hue S x * (a.restrict f hf).hue S y =
      (a.restrict f hf).hue S ((x ∘ f) * y) := by
  rw [← hue_extend, ← map_mul, mul_extend f hf, hue_extend S a f hf]

lemma hue_restrict_mul (x y) :
    (a.restrict f hf).hue S x * a.hue S y =
      (a.restrict f hf).hue S (x * (y ∘ f)) := by
  rw [← hue_extend, ← map_mul, mul_comm, mul_extend f hf, hue_extend S a f hf, mul_comm]

end Restrict
end Bin

structure Dyad (M : Type*) [Ring M] (L : Bridge) (σ : Bool) where
  a : Bin M (L.I σ)
  b : Bin M L.J
  sum_b : ∑ j, b.at' j = 1
  c : M

namespace Dyad

variable {L : Bridge} {σ : Bool} (e : Dyad M L σ)

abbrev eligible : Bin M (L.E σ) :=
  e.a.restrict (fun i : L.E σ => i.val) Subtype.val_injective

abbrev last : Sec M := .const _ e.c

variable [S.Laws]

def contrast {n} (v : L.Cloud n σ) : S.Dye v.tag :=
  ((e.a.dye S).tagged v.tagA).sub ((e.b.dye S).tagged v.tagB)

end Dyad

variable {S} {I : Type*} [S.Laws] {n : I → ℕ}

lemma Spine.Cool.restrict
    {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    {e : ∀ i, Bin M (A i)} {d} (h : S.Cool d (fun i => (e i).dye S))
    (f : ∀ i, B i → A i) (hf : ∀ i, Function.Injective (f i)) :
    S.Cool d (fun i => ((e i).restrict (f i) (hf i)).dye S) := by
  let g i (x : Bits (B i) ℤ) : Bits (A i) ℤ :=
    ⟨Function.extend (f i) x.val 0, fun a γ => by
      by_cases h : a ∈ Set.range (f i)
      · obtain ⟨b,rfl⟩ := h
        rw [(hf i).extend_apply]; exact x.property _ _
      · rw [Function.extend_apply' _ _ _ h]; exact .inl rfl⟩
  constructor
  exact (h.bit.reindex
    (fun x : Σ i, Bits (B i) ℤ => ⟨x.1, g x.1 x.2⟩)).eqn
      (fun x => (e x.1).ink_extend (f x.1) (hf x.1) x.2.val)

namespace Spine

variable {L : I → Bridge} {σ : Bool} (S)

structure Chill (v : ∀ i, (L i).Cloud (n i) σ)
    (e : ∀ i, Dyad M (L i) σ) : Prop where
  a : S.Cool 1 (fun i => (e i).a.dye S)
  b : S.Cool 1 (fun i => (e i).b.dye S)
  c : S.Pace 0 1 (fun i => (e i).last)
  bleak : S.Bleak n 1 (fun i => (e i).contrast S (v i))

variable {S} {v : ∀ i, (L i).Cloud (n i) σ} {e : ∀ i, Dyad M (L i) σ}

lemma Chill.eligible (h : S.Chill v e) :
    S.Cool 1 (fun i => (e i).eligible.dye S) :=
  h.a.restrict (e := fun i => (e i).a) (B := fun i => (L i).E σ)
    (fun _ x => x.val) (fun _ => Subtype.val_injective)

lemma Chill.reindex (h : S.Chill v e) {J : Type*} (r : J → I) :
    S.Chill (fun j => v (r j)) (fun j => e (r j)) :=
  ⟨h.a.reindex r, h.b.reindex r, h.c.reindex r, h.bleak.reindex r⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine
