module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.LabelDefs

@[expose] public section

/-! Elementary calculus of labels and readability. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe u

namespace BSD.Probe.Stone

variable {P : Probe.{u}} (B : P.Stone)
variable {U V W : P.C} {A A' A'' : Type*} {M : Type*}

attribute [simp] fwd_id fwd_comp

@[simp]
theorem pull_apply (a : V ⟶ U) (x : B.L U A) (u) :
    B.pull a x u = x (B.fwd a u) := rfl

@[simp]
theorem pull_id (x : B.L U A) : B.pull (𝟙 _) x = x := by
  rw [pull, fwd_id]; rfl

@[simp]
theorem pull_comp (a : W ⟶ V) (b : V ⟶ U) (x : B.L U A) :
    B.pull (a ≫ b) x = B.pull a (B.pull b x) := by
  rw [pull, fwd_comp]; rfl

@[simp]
theorem pull_const (a : V ⟶ U) (x : A) :
    B.pull a (.const _ x) = .const _ x := rfl

@[simp]
theorem pull_map (a : V ⟶ U) (f : A → A') (x : B.L U A) :
    B.pull a (x.map f) = (B.pull a x).map f := rfl

@[simp] theorem pull_zero [Zero M] (a : V ⟶ U) : B.pull (A := M) a 0 = 0 := rfl
@[simp] theorem pull_add [Add M] (a : V ⟶ U) (x y : B.L U M) :
    B.pull a (x + y) = B.pull a x + B.pull a y := rfl
@[simp] theorem pull_neg [Neg M] (a : V ⟶ U) (x : B.L U M) :
    B.pull a (-x) = - B.pull a x := rfl
@[simp] theorem pull_sub [Sub M] (a : V ⟶ U) (x y : B.L U M) :
    B.pull a (x - y) = B.pull a x - B.pull a y := rfl

@[simps]
def zipWith (f : A → A' → A'') (x : B.L U A) (y : B.L U A') : B.L U A'' :=
  ⟨_, x.isLocallyConstant.comp₂ y.isLocallyConstant f⟩

@[simps!]
def pair (x : B.L U A) (y : B.L U A') : B.L U (A × A') :=
  B.zipWith Prod.mk x y

@[simp]
theorem pull_zipWith (a : V ⟶ U) (f : A → A' → A'') (x : B.L U A) (y : B.L U A') :
    B.pull a (B.zipWith f x y) = B.zipWith f (B.pull a x) (B.pull a y) := rfl

@[simp]
theorem pull_pair (a : V ⟶ U) (x : B.L U A) (y : B.L U A') :
    B.pull a (B.pair x y) = B.pair (B.pull a x) (B.pull a y) := rfl

section Family
variable {ι : Type*} {F : ι → Type*} [Finite ι]

@[simps]
def tuple (x : ∀ i, B.L U (F i)) : B.L U (∀ i, F i) where
  toFun u i := x i u
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    simp only [funext_iff, Filter.eventually_all]
    exact fun i => (x i).isLocallyConstant.eventually_eq u

@[simp] theorem pull_tuple (a : V ⟶ U) (x : ∀ i, B.L U (F i)) :
    B.pull a (B.tuple x) = B.tuple (fun i => B.pull a (x i)) := rfl
end Family

namespace Privacy

variable {B} (p q : B.Privacy)

theorem agree_refl (u : B.X U) : q.agree u u := fun _ _ => rfl

variable {p q}

theorem agree.symm {u v : B.X U} (h : q.agree u v) : q.agree v u :=
  fun g hg => (h g hg).symm

theorem agree.trans {u v w : B.X U} (h : q.agree u v) (k : q.agree v w) : q.agree u w :=
  fun g hg => (h g hg).trans (k g hg)

theorem agree.anti {u v : B.X U} (h : q.agree u v) (hpq : p ≤ q) : p.agree u v :=
  fun g hg => h g (hpq hg)

theorem agree.fwd {u v : B.X U} (h : q.agree u v) (a : U ⟶ V) :
    q.agree (B.fwd a u) (B.fwd a v) :=
  fun g hg => h (B.pull a g) (q.bit_pull a hg)

theorem bit_iff {x : B.L U Bool} : q.bit x ↔ q.read x :=
  ⟨fun h _ _ h' => h' x h, q.saturated x⟩

theorem read.mono {x : B.L U A} (hx : p.read x) (hpq : p ≤ q) : q.read x :=
  fun u v h => hx u v (h.anti hpq)

theorem read.pull {x : B.L U A} (hx : q.read x) (a : V ⟶ U) :
    q.read (B.pull a x) :=
  fun _ _ h => hx _ _ (h.fwd a)

theorem read.map {x : B.L U A} (hx : q.read x) (f : A → A') :
    q.read (x.map f) :=
  fun u v h => congrArg f (hx u v h)

theorem read_map_iff {x : B.L U A} {f : A → A'} (hf : Function.Injective f) :
    q.read (x.map f) ↔ q.read x :=
  ⟨fun h u v huv => hf (h u v huv), fun h => h.map f⟩

theorem read_iff_bits {x : B.L U A} :
    q.read x ↔ ∀ f : A → Bool, q.bit (x.map f) := by
  classical
  refine ⟨fun h f => bit_iff.mpr (h.map f), fun h u v huv => ?_⟩
  have := huv _ (h (fun a => decide (x u = a)))
  simpa using this

theorem read_quiet (q : B.Privacy) (hU : P.k.quiet U) (x : B.L U A) :
    q.read x := read_iff_bits.mpr fun _ => q.bit_quiet hU _

@[simp]
theorem read_const (q : B.Privacy) (a : A) :
    q.read (U := U) (.const _ a) := fun _ _ _ => rfl

theorem read.zipWith {x : B.L U A} {y : B.L U A'} (hx : q.read x) (hy : q.read y)
    (f : A → A' → A'') : q.read (B.zipWith f x y) :=
  fun u v h => congrArg₂ f (hx u v h) (hy u v h)

theorem read.pair {x : B.L U A} {y : B.L U A'} (hx : q.read x) (hy : q.read y) :
    q.read (B.pair x y) := hx.zipWith hy _

@[simp]
theorem read_pair {x : B.L U A} {y : B.L U A'} :
    q.read (B.pair x y) ↔ q.read x ∧ q.read y :=
  ⟨fun h => ⟨h.map Prod.fst, h.map Prod.snd⟩, fun h => h.1.pair h.2⟩

@[simp]
theorem read_tuple {ι : Type*} [Finite ι] {F : ι → Type*} (x : ∀ i, B.L U (F i)) :
    q.read (B.tuple x) ↔ ∀ i, q.read (x i) :=
  ⟨fun h i => h.map (fun v => v i), fun h u v huv => funext fun i => h i u v huv⟩

@[simp]
theorem read_zero (q : B.Privacy) [Zero M] :
    q.read (0 : B.L U M) := q.read_const 0

theorem read.add [Add M] {x y : B.L U M} (hx : q.read x) (hy : q.read y) :
    q.read (x + y) := hx.zipWith hy (· + ·)

theorem read.neg [Neg M] {x : B.L U M} (hx : q.read x) :
    q.read (-x) := hx.map (- ·)

theorem read.sub [Sub M] {x y : B.L U M} (hx : q.read x) (hy : q.read y) :
    q.read (x - y) := hx.zipWith hy (· - ·)

theorem le_iff :
    p ≤ q ↔ ∀ ⦃U⦄ ⦃x : B.L U Bool⦄, p.read x → q.read x :=
  ⟨fun h _ _ hx => hx.mono h, fun h _ _ hx => bit_iff.mpr (h (bit_iff.mp hx))⟩

@[simp]
theorem read_sInf (S : Set B.Privacy) (x : B.L U A) :
    (sInf S).read x ↔ ∀ p ∈ S, p.read x :=
  ⟨fun h _ hp => h.mono (sInf_le hp),
   fun h => read_iff_bits.mpr fun f p hp => read_iff_bits.mp (h p hp) f⟩

@[simp]
theorem read_iInf {ι : Sort*} (p : ι → B.Privacy) (x : B.L U A) :
    (⨅ i, p i).read x ↔ ∀ i, (p i).read x := by
  simp [iInf]

@[simp]
theorem read_inf (p q : B.Privacy) (x : B.L U A) :
    (p ⊓ q).read x ↔ p.read x ∧ q.read x := by
  rw [← sInf_pair, read_sInf]
  simp

@[simp]
theorem read_top (x : B.L U A) : (⊤ : B.Privacy).read x := by
  rw [← sInf_empty, read_sInf]
  simp

end Privacy
end BSD.Probe.Stone

end OAI.NumberTheory.BirchSwinnertonDyer
