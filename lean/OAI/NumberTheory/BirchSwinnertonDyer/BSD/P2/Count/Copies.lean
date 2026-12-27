module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Internal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Test
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


open _root_.CategoryTheory CategoryTheory Limits SharedCat Count CountCat Filter Topology
open scoped ENNReal

namespace Count

/-- Arithmetic-compatible repetition between scales. If factor=1, this is
the normalization specified in the section counts theorem. -/
structure Copies (σ τ : Scale) where
  blocks : Index
  factor : ℝ
  pos : 0 < factor
  same : τ.f = σ.f
  k : τ.k = σ.k
  limit : Tendsto (fun n => σ.s n * blocks.card n / τ.s n) τ.f (𝓝 factor)

namespace Copies

variable {σ τ : Scale} (C : Copies σ τ)

theorem resize {x : ℕ → ℝ} {L : ℝ}
    (hx : Tendsto (fun n => x n / σ.s n) σ.f (𝓝 L)) :
    Tendsto (fun n => x n * C.blocks.card n / τ.s n) τ.f (𝓝 (L * C.factor)) := by
  rw [← C.same] at hx
  apply (hx.mul C.limit).congr
  intro n
  rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (σ.s_pos n).ne']

theorem rate_pow {x : ℕ → ℕ} (hx : rate σ x ≠ ∞) :
    rate τ (fun n => x n ^ C.blocks.card n) = rate σ x * ENNReal.ofReal C.factor := by
  have h := C.resize (tendsto_rate_real hx)
  apply tendsto_nhds_unique (tendsto_rate ..)
  have ht := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx] at ht
  apply ht.congr
  intro n
  rw [Nat.cast_pow,Real.log_pow,mul_comm]

variable {A B : ℕ → Type}

/-- Repeat an internal function componentwise. -/
def many (f : ∀ n, A n → B n) : ∀ n, (C.blocks n → A n) → (C.blocks n → B n) :=
  fun n => Pi.map (fun _ => f n)

theorem cost_many {f : ∀ n, A n → B n} (hf : cost σ f ≠ ∞) :
    cost τ (C.many f) = cost σ f * ENNReal.ofReal C.factor := by
  unfold cost
  rw [← C.rate_pow hf]
  congr 1
  funext n
  rw [many,Set.range_piMap,← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.Set.univPi _),Nat.card_fun,Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]; rfl

theorem cost_many_zero {f : ∀ n, A n → B n} (hf : cost σ f = 0) :
    cost τ (C.many f) = 0 := by
  rw [C.cost_many (by simp [hf]),hf,zero_mul]

theorem almostAdd_many [∀ n, Finite (A n)] [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] {f : ∀ n, A n → B n} (hf : AlmostAdd σ f) :
    AlmostAdd τ (C.many f) := by
  let d n (x : A n × A n) := f n (x.1 + x.2) - (f n x.1 + f n x.2)
  apply le_antisymm _ zero_le
  rw [← C.cost_many_zero (f := d) hf]
  exact cost_reindex_le τ (C.many d) (fun n (z : (C.blocks n → A n) × (C.blocks n → A n)) b => (z.1 b,z.2 b))

theorem rate_card (X : CountCat σ) :
    rate τ (fun n => Nat.card (C.blocks n → X n)) = X.weight * ENNReal.ofReal C.factor := by
  rw [weight,← C.rate_pow X.bounded]
  congr 1
  funext n
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := C.blocks n)]
  rfl

def obj (X : CountCat σ) : CountCat τ where
  val n := C.blocks n → X n
  bounded := by
    rw [rate_card]
    exact ENNReal.mul_ne_top X.bounded ENNReal.ofReal_ne_top
  thin := by
    obtain ⟨I,m,hI,hm,he⟩ := X.thin
    let J : Index := ⟨fun n => C.blocks n × I n⟩
    refine ⟨J, fun n j => m n j.2, ?_, fun _ j => hm _ j.2, ?_⟩
    · have ht := C.resize hI
      rw [zero_mul] at ht
      apply ht.congr
      intro n
      simp [J,Index.card,mul_comm]
    · intro n
      refine ⟨(AddEquiv.piCongrRight (fun _ => (he n).some)).trans ?_⟩
      exact { toFun := fun f j => f j.1 j.2
              invFun := fun f i j => f (i,j)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl }

variable {X Y : CountCat σ}

def map (u : X ⟶ Y) : C.obj X ⟶ C.obj Y :=
  byRep _ _ (C.many (exists_rep u).choose)

theorem many_sub [∀ n, AddCommGroup (B n)] (f g : ∀ n, A n → B n) :
    C.many (f-g) = C.many f - C.many g := by
  funext n i j; rfl

theorem rep_map {u : X ⟶ Y} {f} (hf : Rep u f) : Rep (C.map u) (C.many f) := by
  let g := (exists_rep u).choose
  have hg : Rep u g := (exists_rep u).choose_spec
  have h : Rep (C.map u) (C.many g) := rep_byRep (C.almostAdd_many hg.almostAdd)
  apply h.congr
  have ht := C.cost_many_zero ((hg.eq_iff hf).mp rfl)
  rw [C.many_sub] at ht; exact ht

theorem map_eq {u : X ⟶ Y} {f} (hf : Rep u f)
    {v : C.obj X ⟶ C.obj Y} (hv : Rep v (C.many f)) : C.map u = v :=
  hom_ext_universal ((C.rep_map hf).trans hv.symm)

/-- The repetition functor. -/
def functor : CountCat σ ⥤ CountCat τ where
  obj := C.obj
  map := C.map
  map_id _ := C.map_eq Rep.id Rep.id
  map_comp u v := by
    obtain ⟨f,hf⟩ := exists_rep u
    obtain ⟨g,hg⟩ := exists_rep v
    exact C.map_eq (hf.comp hg) ((C.rep_map hf).comp (C.rep_map hg))

instance : C.functor.Additive where
  map_add {X Y} u v := by
    obtain ⟨f,hf⟩ := exists_rep u
    obtain ⟨g,hg⟩ := exists_rep v
    exact C.map_eq (hf.add hg) ((C.rep_map hf).add (C.rep_map hg))

theorem exact : PreservesFiniteLimits C.functor ∧ PreservesFiniteColimits C.functor := by
  apply (C.functor.exact_tfae.out 1 4).mp
  intro S hS
  have := hS.mono_f
  obtain ⟨r,hr⟩ := has_retraction S.f
  let e := ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g
  exact (e.map C.functor).shortExact

instance : PreservesFiniteLimits C.functor := C.exact.1
instance : PreservesFiniteColimits C.functor := C.exact.2

theorem len_obj (X : CountCat σ) : len (C.functor.obj X) = len X * C.factor := by
  rw [len_eq,len_eq]
  change (rate τ (fun n => Nat.card (C.blocks n → X n))).toReal = _
  rw [rate_card, ENNReal.toReal_mul, ENNReal.toReal_ofReal C.pos.le]

end Copies

/-- Exact-functor transfer between two objects matched by an identification.
For pinning (images) or jet tests (kernels), draw a commutative square. -/
structure Transfer {σ τ : Scale} (X : CountCat σ) (X' : CountCat τ) where
  func : CountCat σ ⥤ CountCat τ
  [additive : func.Additive]
  [lim : PreservesFiniteLimits func]
  [colim : PreservesFiniteColimits func]
  iso : func.obj X ≅ X'
  factor : ℝ
  pos : 0 < factor
  len_obj (Y) : len (func.obj Y) = len Y * factor

attribute [instance] Transfer.additive Transfer.lim Transfer.colim

variable {σ τ : Scale} {X Y : CountCat σ} {X' Y' : CountCat τ}

def Copies.transfer (C : Copies σ τ) (e : C.functor.obj X ≅ X') : Transfer X X' where
  func := C.functor
  iso := e
  factor := C.factor
  pos := C.pos
  len_obj := C.len_obj

namespace Transfer
open Subobject

variable (T : Transfer X X')

def cut (S : Subobject X) : Subobject X' :=
  (S.fmap T.func).push T.iso.hom

theorem size_cut (S) : size (T.cut S) = size S * T.factor := by
  rw [cut,size_push_of_mono,fmap_eq_mk,size_mk,T.len_obj]
  rfl

theorem cut_bot : T.cut ⊥ = ⊥ := by rw [cut,fmap_bot,push_bot]

theorem cut_top : T.cut ⊤ = ⊤ := by
  rw [cut,fmap_top,← pull_top T.iso.hom,push_pull_of_epi]

theorem cut_inf (S S') : T.cut (S ⊓ S') = T.cut S ⊓ T.cut S' := by
  simp only [cut,fmap_inf,push_inf]

theorem cut_sup (S S') : T.cut (S ⊔ S') = T.cut S ⊔ T.cut S' := by
  simp only [cut,fmap_sup,push_sup]

theorem monotone_cut : Monotone T.cut :=
  fun _ _ e => inf_eq_left.mp (by rw [← cut_inf,inf_eq_left.mpr e])

theorem continuous_cut : Continuous T.cut := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨T.factor,T.pos.le⟩) (fun S S' => ?_)).continuous
  rw [LengthLattice.dist_eq,LengthLattice.dist_eq,← cut_inf,← cut_sup,
      size_cut,size_cut,← sub_mul,mul_comm]
  exact le_rfl

theorem cut_image (f : Y ⟶ X) (f' : Y' ⟶ X') (a : T.func.obj Y ⟶ Y') [Epi a]
    (h : T.func.map f ≫ T.iso.hom = a ≫ f') :
    T.cut (imageSubobject f) = imageSubobject f' := by
  rw [cut,fmap_image,← image_comp,h,image_comp_epi]

theorem cut_kernel (f : X ⟶ Y) (f' : X' ⟶ Y') (a : T.func.obj Y ⟶ Y') [Mono a]
    (h : T.func.map f ≫ a = T.iso.hom ≫ f') :
    T.cut (kernelSubobject f) = kernelSubobject f' := by
  have he : kernelSubobject (T.func.map f ≫ a) = kernelSubobject (T.func.map f) := by
    rw [kernel_comp,kernel_eq_bot_iff.mpr inferInstance,pull_bot]
  rw [cut,fmap_kernel,← he,congrArg (fun u => kernelSubobject u) h,kernel_comp,push_pull_of_epi]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Transfer
