module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Quotient

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
Cochains modulo locally zero.

`rZeroOn v a` means the ordinary cochain `a` vanishes on cubes supported
in `v`. `rZeroNear x` if this holds on some neighborhood of `x`.
Quotient out by cochains that are locally zero at every point to get `co`.
-/

open Topology Filter

namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z} {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

/-- Vanishing in a set. -/
def rZeroOn (v : Set X) (a : S.raw M) : Prop :=
  rPull (S.within_map v) M a = 0

variable {v : Set X} {a b : S.raw M}

theorem rZeroOn_iff : rZeroOn v a ↔
    ∀ n (c : S.Cube n), Set.range c ⊆ v → a c.gen = 0 := by
  constructor
  · intro h n c hc
    let d : (S.within v).Cube n := ⟨c,c.good,hc⟩
    have := DFunLike.congr_fun h d.gen
    rw [rPull_apply,mapCh_gen] at this
    exact this
  · intro h
    apply raw_ext
    intro n c
    rw [rPull_apply,mapCh_gen]
    exact h _ _ c.good.2

namespace rZeroOn

theorem gen (ha : rZeroOn v a) (c : S.Cube n) (hc : Set.range c ⊆ v) :
    a c.gen = 0 :=
  rZeroOn_iff.mp ha n c hc

theorem mono {w : Set X} (ha : rZeroOn v a) (h : w ⊆ v) :
    rZeroOn w a :=
  rZeroOn_iff.mpr fun _ c hc => ha.gen c (hc.trans h)

theorem pull (hf : S.Map T f) {w : Set Y} {a : T.raw M} (ha : rZeroOn w a) :
    rZeroOn (f ⁻¹' w) (rPull hf M a) := by
  refine rZeroOn_iff.mpr fun n c hc => ?_
  rw [rPull_apply,mapCh_gen]
  exact ha.gen _ (by rintro _ ⟨x,rfl⟩; exact hc (Set.mem_range_self x))

theorem add (ha : rZeroOn v a) (hb : rZeroOn v b) : rZeroOn v (a+b) := by
  unfold rZeroOn at *
  simp [ha,hb]

end rZeroOn

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Continuous map respecting cubes. -/
structure CMap (S : Shape X) (T : Shape Y) (f : X → Y) : Prop where
  continuous : Continuous f
  map : S.Map T f

protected theorem CMap.id : S.CMap S id := ⟨continuous_id,.id⟩

theorem CMap.comp (hg : T.CMap U g) (hf : S.CMap T f) : S.CMap U (g ∘ f) :=
  ⟨hg.continuous.comp hf.continuous, hg.map.comp hf.map⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.space_cMap (hf : Continuous f) :
    (space X).CMap (space Y) f :=
  ⟨hf, space_map hf⟩

def rZeroNear (x : X) (a : S.raw M) : Prop :=
  ∃ v ∈ 𝓝 x, rZeroOn v a

variable {x : X}

namespace rZeroNear

theorem eventually (ha : rZeroNear x a) : ∀ᶠ y in 𝓝 x, rZeroNear y a := by
  obtain ⟨v,hv,h⟩ := ha
  filter_upwards [eventually_eventually_nhds.mpr hv] with y hy using ⟨v,hy,h⟩

theorem pull (hf : S.CMap T f) {a : T.raw M} (ha : rZeroNear (f x) a) :
    rZeroNear x (rPull hf.map M a) := by
  obtain ⟨v,hv,h⟩ := ha
  exact ⟨_, hf.continuous.continuousAt hv, h.pull hf.map⟩

@[simp] theorem zero : rZeroNear x (0 : S.raw M) :=
  ⟨_, univ_mem, map_zero _⟩

theorem add (ha : rZeroNear x a) (hb : rZeroNear x b) : rZeroNear x (a+b) := by
  obtain ⟨v,hv,h⟩ := ha
  obtain ⟨w,hw,k⟩ := hb
  exact ⟨_, inter_mem hv hw, (h.mono Set.inter_subset_left).add (k.mono Set.inter_subset_right)⟩

theorem of_on {b : S.raw N} (ha : rZeroNear x a)
    (h : ∀ v, rPull (S.within_map v) M a = 0 → rPull (S.within_map v) N b = 0) :
    rZeroNear x b :=
  let ⟨v,hv,k⟩ := ha
  ⟨v,hv,h v k⟩

theorem neg (ha : rZeroNear x a) : rZeroNear x (-a) := ha.of_on (by simp)

theorem sub (ha : rZeroNear x a) (hb : rZeroNear x b) : rZeroNear x (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem d (ha : rZeroNear x a) : rZeroNear x ((S.raw M).d a) :=
  ha.of_on fun _ h => by rw [← DG.Hom.d_apply₀,h,map_zero]

theorem part (ha : rZeroNear x a) (i) : rZeroNear x ((S.raw M).part i a) :=
  ha.of_on fun _ h => by rw [← DG.Hom.part_apply₀,h,map_zero]

theorem coeff (ha : rZeroNear x a) (u : M →+ N) : rZeroNear x (rCoeff S u a) :=
  ha.of_on fun _ h => by rw [rPull_rCoeff,h,map_zero]

theorem smul [Module R M] (ha : rZeroNear x a) (r : R) : rZeroNear x (r • a) := by
  rw [← rCoeff_scale]
  exact ha.coeff _

theorem cupWith_left (ha : rZeroNear x a) (p : M →+ N →+ L) (c) :
    rZeroNear x (rCupWith S p a c) :=
  ha.of_on fun _ h => by simp only [rPull_rCupWith,h,map_zero,AddMonoidHom.zero_apply]

theorem cupWith_right (ha : rZeroNear x a) (p : N →+ M →+ L) (c) :
    rZeroNear x (rCupWith S p c a) :=
  ha.of_on fun _ h => by rw [rPull_rCupWith,h,map_zero]

end rZeroNear

/-- Subcomplex of locally zero cochains. -/
def localZero (S : Shape X) (M : Type) [AddCommGroup M] : (S.raw M).Sub where
  carrier := {a | ∀ x, rZeroNear x a}
  zero_mem' _ := .zero
  add_mem' ha hb x := .add (ha x) (hb x)
  neg_mem' ha x := .neg (ha x)
  d_mem' _ ha x := .d (ha x)
  part_mem' _ ha i x := .part (ha x) i

instance [Module R M] : (S.localZero M).Linear R := ⟨fun r _ ha x => .smul (ha x) r⟩

section Model
variable (S M)

structure CoModel where
  obj : DG
  q : (S.raw M).Hom obj
  onto : Function.Surjective q
  kernel (x : _) : q x = 0 ↔ ∀ t, rZeroNear t x
  mod (R : Type) [CommRing R] [Module R M] : Module R obj
  lin (R : Type) [CommRing R] [Module R M] :
    letI := mod R
    q.Linear R

theorem has_co_model : Nonempty (CoModel S M) :=
  ⟨{ obj := (S.localZero M).Quot
     q := (S.localZero M).mkQ
     onto := (S.localZero M).surjective_mkQ
     kernel := fun _ => (S.localZero M).mkQ_eq_zero
     mod := fun _ _ _ => inferInstance
     lin := fun _ _ _ => (S.localZero M).mkQ_linear _ }⟩

/-- Abstract model to control unfolding, as for DG.H. -/
def coModel := Classical.choice (has_co_model S M)

/-- Cubical cochains modulo locally zero. -/
@[instance_reducible]
def co : DG :=
  (S.coModel M).obj.rez ((S.coModel M).mod ℤ).smul (int_smul_eq_zsmul _)

def cq : (S.raw M).Hom (S.co M) where
  toAddMonoidHom := (S.coModel M).q.toAddMonoidHom
  map_deg _ _ h := (S.coModel M).q.deg h
  d_map x := (S.coModel M).q.d_apply₀ x

theorem cq_surjective : Function.Surjective (S.cq M) :=
  (S.coModel M).onto

theorem co_GE : (S.co M).GE 0 :=
  (S.raw_GE M).of_surjective (S.cq M) (S.cq_surjective M)

end Model

theorem cq_eq_zero : S.cq M a = 0 ↔ ∀ x, rZeroNear x a :=
  (S.coModel M).kernel a

theorem cq_eq : S.cq M a = S.cq M b ↔ ∀ x, rZeroNear x (a-b) := by
  rw [← sub_eq_zero, ← map_sub, cq_eq_zero]

instance [Module R M] : Module R (S.co M) := (S.coModel M).mod R

theorem cq_linear (S : Shape X) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (S.cq M).Linear R :=
  (S.coModel M).lin R

instance [Module R M] : (S.co M).Linear R :=
  .of_surjective (S.cq M) (S.cq_surjective M) (S.cq_linear M R)

@[simp] theorem cq_smul [Module R M] (r : R) (a : S.raw M) :
    S.cq M (r • a) = r • S.cq M a :=
  (S.cq_linear M R).map_smul ..

@[elab_as_elim]
theorem co_induction {P : S.co M → Prop} (a : S.co M)
    (q : ∀ b, P (S.cq M b)) : P a :=
  (S.cq_surjective M).forall.mpr q a

/-- Vanishing near a point. -/
def cZeroNear (x : X) (a : S.co M) : Prop :=
  ∃ b, S.cq M b = a ∧ rZeroNear x b

@[simp] theorem cZeroNear_cq : cZeroNear x (S.cq M a) ↔ rZeroNear x a := by
  refine ⟨?_, fun h => ⟨a, rfl, h⟩⟩
  rintro ⟨b,e,h⟩
  simpa using (cq_eq.mp e.symm x).add h

namespace cZeroNear
variable {a b : S.co M}

@[simp] theorem zero : cZeroNear x (0 : S.co M) :=
  ⟨0,map_zero _,.zero⟩

theorem eventually (ha : cZeroNear x a) : ∀ᶠ y in 𝓝 x, cZeroNear y a :=
  let ⟨_,e,h⟩ := ha
  h.eventually.mono fun _ k => ⟨_,e,k⟩

theorem add (ha : cZeroNear x a) (hb : cZeroNear x b) : cZeroNear x (a+b) := by
  obtain ⟨_,rfl,h⟩ := ha
  obtain ⟨_,rfl,k⟩ := hb
  exact ⟨_,map_add _ _ _,h.add k⟩

theorem neg (ha : cZeroNear x a) : cZeroNear x (-a) := by
  obtain ⟨_,rfl,h⟩ := ha
  exact ⟨_,map_neg _ _,h.neg⟩

theorem sub (ha : cZeroNear x a) (hb : cZeroNear x b) : cZeroNear x (a-b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

theorem d (ha : cZeroNear x a) : cZeroNear x ((S.co M).d a) := by
  obtain ⟨_,rfl,h⟩ := ha
  rw [DG.Hom.d_apply₀,cZeroNear_cq]
  exact h.d

theorem part (ha : cZeroNear x a) (i) : cZeroNear x ((S.co M).part i a) := by
  obtain ⟨_,rfl,h⟩ := ha
  rw [DG.Hom.part_apply₀,cZeroNear_cq]
  exact h.part i

theorem smul [Module R M] (ha : cZeroNear x a) (r : R) : cZeroNear x (r • a) := by
  obtain ⟨_,rfl,h⟩ := ha
  exact ⟨_,cq_smul ..,h.smul r⟩

/-- Cochains vanishing near the point. -/
def subgroup (S : Shape X) (M : Type) [AddCommGroup M] (x : X) : (S.co M).Sub where
  carrier := {a | cZeroNear x a}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg
  d_mem' _ := d
  part_mem' _ := part

instance [Module R M] : (subgroup S M x).Linear R := ⟨fun r _ h => smul h r⟩

theorem odd (ha : cZeroNear x a) : cZeroNear x ((S.co M).odd a) :=
  (subgroup S M x).odd_mem ha

theorem par (ha : cZeroNear x a) (i) : cZeroNear x ((S.co M).par i a) :=
  (subgroup S M x).par_mem ha i

end cZeroNear

theorem isOpen_cZeroNear (a : S.co M) : IsOpen {x | cZeroNear x a} :=
  isOpen_iff_mem_nhds.mpr fun _ h => cZeroNear.eventually h

theorem forall_cZeroNear {a : S.co M} : (∀ x, cZeroNear x a) ↔ a = 0 := by
  induction a using co_induction
  simp [cq_eq_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape
