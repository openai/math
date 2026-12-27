module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Clear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Reading maps after clearance

Suppose homogeneous maps `η` and `θ` to copies of one diagram are given
(e.g. embedding an integral lattice in ordinary étale coordinates,
after allowing a clearance). We can read a Sat arrow as a matrix
if in those coordinates it agrees with that matrix, up to increasing
the **output of the arrow** by a clearing denominator in a fixed
monoid. Positive fees outside the monoid are not cancelled!
This gives basic criteria for checking equations via matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat

open CategoryTheory Limits QSlot
open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C]
variable {F G H L : T ⥤ C} {a b c d e : T} {p : Cut T}

namespace Refines

lemma eq_relax_of_reg {f : Sat F G d} {g : Sat F G e} (h : f.Refines g p)
    (hp : Reg G p) (hd : d ≤ a) (he : e ≤ a) :
    f.relax hd = g.relax he :=
  (h.relax hd).unique ((refl _ p).relax he) hp hp

variable [Preadditive C]

lemma zero (h : e ≤ d+p) :
    (0 : Sat F G d).Refines (0 : Sat _ _ e) p :=
  ctor h rfl

lemma add {f f' : Sat F G d} {g g' : Sat F G e} (h : f.Refines g p)
    (h' : f'.Refines g' p) :
    (f + f').Refines (g + g') p :=
  ctor h.le (congrArg₂ (· + ·) h.eq_relax h'.eq_relax)

lemma sum {ι : Type*} (s : Finset ι) {f : ι → Sat F G d} {g : ι → Sat F G e}
    (he : e ≤ d+p) (h : ∀ i ∈ s, (f i).Refines (g i) p) :
    (∑ i ∈ s, f i).Refines (∑ i ∈ s, g i) p := by
  refine ctor he ?_
  change relaxHom (le_add_of_nonneg_right p.2) _ = relaxHom he _
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i hi => (h i hi).eq_relax)

lemma zsmul {f : Sat F G d} {g : Sat F G e} (h : f.Refines g p) (z : ℤ) :
    (z • f).Refines (z • g) p :=
  ctor h.le (congrArg (z • ·) h.eq_relax)

lemma descend [HasCokernels C] {ps qs : List (Cut T)}
    {f : Sat (QSlot F ps) (QSlot G ps) d} {g : Sat (QSlot F ps) (QSlot G ps) e}
    (h : f.Refines g p) (hF : Restr F ps qs) (hG : Restr G ps qs) :
    (f.descend hF hG).Refines (g.descend hF hG) p := by
  refine ctor h.le ?_
  rw [← descend_relax, ← descend_relax, h.eq_relax]

end Refines

variable {ι κ ν : Type*}

/-- Joint monicity of a Sat family at the exact degree. -/
def Separates (η : ι → Sat F L a) : Prop :=
  ∀ (x : T) {K : C} (f g : K ⟶ F.obj x),
    (∀ i, f ≫ (η i).app x _ le_rfl = g ≫ (η i).app x _ le_rfl) → f = g

lemma Separates.ext {η : ι → Sat F L a} (h : Separates η)
    {f g : Sat G F d} (he : ∀ i, f.comp (η i) = g.comp (η i)) :
    f = g := by
  apply Sat.ext'
  intro x
  apply h
  intro i
  exact congrArg (fun k => k.app x (x+d+a) (add_assoc ..).ge) (he i)

variable [Preadditive C] [Fintype ι]

lemma separates_of_back (η : ι → Sat F L a) (ξ : ι → Sat L F b)
    (hcost : 0 ≤ a+b) (hreg : Reg F ⟨a+b, hcost⟩)
    (he : ∑ i, (η i).comp (ξ i) = (Sat.id F).relax hcost) :
    Separates η := by
  intro x K f g h
  let k := (Sat.id F).relax hcost
  have : Mono (k.app x _ le_rfl) := hreg.mono_map _ le_rfl
  rw [← cancel_mono (k.app x _ le_rfl)]
  dsimp only [k]
  rw [← he, sum_app, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_app', ← Category.assoc, h, Category.assoc]

/-- In coordinates η (source) and θ (target), the arrow has matrix
`M`, after a denominator belonging to D. -/
def Reads (D : AddSubmonoid (Cut T)) (f : Sat F G d)
    (η : ι → Sat F L a) (θ : κ → Sat G L b) (M : Matrix κ ι ℤ) : Prop :=
  ∃ p ∈ D, a ≤ d + b + (p : T) ∧
    ∀ j, (f.comp (θ j)).Refines (∑ i, M j i • η i) p

variable {D : AddSubmonoid (Cut T)} {η : ι → Sat F L a} {θ : κ → Sat G L b}
variable {f f' : Sat F G d} {M M' : Matrix κ ι ℤ}

namespace Reads

lemma eq_of_reg (hf : Reads D f η θ M) (h : ∀ p ∈ D, Reg L p)
    (hd : d+b ≤ c) (ha : a ≤ c) (j : κ) :
    (f.comp (θ j)).relax hd = (∑ i, M j i • η i).relax ha := by
  obtain ⟨p,hp,_,he⟩ := hf
  exact (he j).eq_relax_of_reg (h p hp) hd ha

lemma unique (hf : Reads D f η θ M) (hf' : Reads D f' η θ M)
    (h : ∀ p ∈ D, Reg L p) (hθ : Separates θ) : f = f' := by
  obtain ⟨p,hp,_,he⟩ := hf
  obtain ⟨q,hq,_,he'⟩ := hf'
  exact hθ.ext fun j => (he j).unique (he' j) (h p hp) (h q hq)

lemma relax (hf : Reads D f η θ M) (hd : d ≤ e) : Reads D (f.relax hd) η θ M := by
  obtain ⟨p,hp,hb,he⟩ := hf
  refine ⟨p,hp,hb.trans (add_le_add_left (add_le_add_left hd _) _),fun j => ?_⟩
  rw [relax_comp_left]
  exact (he j).relax _

lemma zero (hp : p ∈ D) (hc : a ≤ d + b + p) :
    Reads D (0 : Sat F G d) η θ 0 := by
  refine ⟨p,hp,hc,fun j => ?_⟩
  rw [Sat.zero_comp]
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero]
  exact Refines.zero hc

lemma add (hf : Reads D f η θ M) (hf' : Reads D f' η θ M') :
    Reads D (f + f') η θ (M + M') := by
  obtain ⟨p,hp,hb,he⟩ := hf
  obtain ⟨q,hq,_,he'⟩ := hf'
  refine ⟨p+q, D.add_mem hp hq,
    hb.trans (add_le_add_right (le_add_of_nonneg_right q.2) _), fun j => ?_⟩
  rw [Sat.add_comp]
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  exact ((he j).mono le_self_add).add ((he' j).mono le_add_self)

lemma zsmul (hf : Reads D f η θ M) (z : ℤ) :
    Reads D (z • f) η θ (z • M) := by
  obtain ⟨p,hp,hb,he⟩ := hf
  refine ⟨p,hp,hb, fun j => ?_⟩
  simpa only [← postcomp_apply, map_zsmul, Matrix.smul_apply, zsmul_eq_mul,
    Int.cast_id, mul_smul, ← Finset.smul_sum] using (he j).zsmul z

lemma sum {α : Type*} (s : Finset α)
    {f : α → Sat F G d} {M : α → Matrix κ ι ℤ}
    (h : ∀ i ∈ s, Reads D (f i) η θ (M i)) (hp : p ∈ D) (hc : a ≤ d+b+p) :
    Reads D (∑ i ∈ s, f i) η θ (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact zero hp hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma id [DecidableEq ι] : Reads D (Sat.id F) η η 1 := by
  refine ⟨0, D.zero_mem, by simp, fun j => ?_⟩
  rw [Sat.id_comp]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, _root_.ite_true]
  exact (Refines.refl _ _).relax _

lemma comp [Fintype κ] {g : Sat G H e} {ξ : ν → Sat H L c} {N : Matrix ν κ ℤ}
    (hf : Reads D f η θ M) (hg : Reads D g θ ξ N) :
    Reads D (f.comp g) η ξ (N*M) := by
  obtain ⟨p,hp,hf₁,hf₂⟩ := hf
  obtain ⟨q,hq,hg₁,hg₂⟩ := hg
  refine ⟨q+p, D.add_mem hq hp, ?_, fun j => ?_⟩
  · simpa only [add_assoc] using!
      hf₁.trans (add_le_add_left (add_le_add_right hg₁ d) p)
  · have h := (Refines.refl f 0).comp (hg₂ j)
    rw [zero_add] at h
    rw [Sat.assoc]
    refine (h.relax _).trans ?_
    change Refines (f.precomp _) _ _
    rw [map_sum]
    simp only [map_zsmul, Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm (f := fun i k => N j k • M k i • η i)]
    simp_rw [← Finset.smul_sum]
    exact Refines.sum _ hf₁ fun k _ => (hf₂ k).zsmul _

lemma source {η' : ι → Sat F L c}
    (hf : Reads D f η θ M) (hp : p ∈ D) (hc : c ≤ a + p)
    (he : ∀ i, (η i).Refines (η' i) p) :
    Reads D f η' θ M := by
  obtain ⟨q,hq,hb,hr⟩ := hf
  refine ⟨q+p, D.add_mem hq hp, ?_,fun j => (hr j).trans ?_⟩
  · simpa only [add_assoc] using! hc.trans (add_le_add_left hb p)
  · exact Refines.sum _ hc fun i _ => (he i).zsmul _

lemma target {θ' : κ → Sat G L c}
    (hf : Reads D f η θ M) (hp : p ∈ D) (hc : b ≤ c + p)
    (he : ∀ i, (θ' i).Refines (θ i) p) :
    Reads D f η θ' M := by
  obtain ⟨q,hq,hb,hr⟩ := hf
  refine ⟨p+q, D.add_mem hp hq, ?_,fun j => Refines.trans ?_ (hr j)⟩
  · simpa only [add_assoc] using! hb.trans (add_le_add_left (add_le_add_right hc d) q)
  · simpa only [zero_add] using (Refines.refl f 0).comp (he j)

lemma descend [HasCokernels C] {ps qs : List (Cut T)}
    {η : ι → Sat (QSlot F ps) (QSlot L ps) a}
    {θ : κ → Sat (QSlot G ps) (QSlot L ps) b}
    {f : Sat (QSlot F ps) (QSlot G ps) d}
    (hf : Reads D f η θ M) (hF : Restr F ps qs) (hG : Restr G ps qs)
    (hL : Restr L ps qs) :
    Reads D (f.descend hF hG)
      (fun i => (η i).descend hF hL) (fun j => (θ j).descend hG hL) M := by
  obtain ⟨p,hp,hb,he⟩ := hf
  refine ⟨p,hp,hb,fun j => ?_⟩
  rw [← descend_comp]
  simpa only [descend_sum, descend_zsmul] using (he j).descend hF hL

end Reads

/-- Finite precision matrix reading, via some integral lift. If the source coordinates
are annihilated by the modulus, this is equivalent to any lift. -/
def ReadsMod (D : AddSubmonoid (Cut T)) (f : Sat F G d)
    (η : ι → Sat F L a) (θ : κ → Sat G L b) {n : ℕ}
    (M : Matrix κ ι (ZMod n)) : Prop :=
  ∃ N : Matrix κ ι ℤ, N.map (Int.castRingHom _) = M ∧ Reads D f η θ N

namespace ReadsMod

variable {n : ℕ} {M M' : Matrix κ ι (ZMod n)}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.zsmul_eq_of_cast {A : Type*} [AddCommGroup A] {a b : ℤ}
    (h : (a : ZMod n) = b) {x : A} (hx : n • x = 0) : a • x = b • x := by
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp h.symm)
  rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, natCast_zsmul, hx, smul_zero]

lemma lift (hf : ReadsMod D f η θ M) (N : Matrix κ ι ℤ)
    (hN : N.map (Int.castRingHom _) = M) (h : ∀ i, n • η i = 0) :
    Reads D f η θ N := by
  obtain ⟨N',hN',p,hp,hb,he⟩ := hf
  refine ⟨p,hp,hb,fun j => ?_⟩
  have hh (i : ι) : (N j i : ZMod n) = (N' j i : ℤ) :=
    congrArg (fun k => k j i) (hN.trans hN'.symm)
  simp_rw [fun i => zsmul_eq_of_cast (hh i) (h i)]
  exact he j

lemma unique (hf : ReadsMod D f η θ M) (hf' : ReadsMod D f' η θ M)
    (hn : ∀ i, n • η i = 0) (h : ∀ p ∈ D, Reg L p)
    (hθ : Separates θ) : f = f' := by
  obtain ⟨N,hN,hf⟩ := hf
  exact hf.unique (hf'.lift N hN hn) h hθ

lemma relax (hf : ReadsMod D f η θ M) (hd : d ≤ e) :
    ReadsMod D (f.relax hd) η θ M := by
  obtain ⟨N,hN,hf⟩ := hf
  exact ⟨N,hN,hf.relax hd⟩

lemma source {η' : ι → Sat F L c}
    (hf : ReadsMod D f η θ M) (hp : p ∈ D) (hc : c ≤ a + p)
    (he : ∀ i, (η i).Refines (η' i) p) :
    ReadsMod D f η' θ M := by
  obtain ⟨N,hN,hf⟩ := hf
  exact ⟨N,hN,hf.source hp hc he⟩

lemma target {θ' : κ → Sat G L c}
    (hf : ReadsMod D f η θ M) (hp : p ∈ D) (hc : b ≤ c + p)
    (he : ∀ i, (θ' i).Refines (θ i) p) :
    ReadsMod D f η θ' M := by
  obtain ⟨N,hN,hf⟩ := hf
  exact ⟨N,hN,hf.target hp hc he⟩

lemma id [DecidableEq ι] : ReadsMod D (Sat.id F) η η (n := n) 1 :=
  ⟨1,Matrix.map_one _ (map_zero _) (map_one _),Reads.id⟩

lemma comp [Fintype κ] {g : Sat G H e} {ξ : ν → Sat H L c}
    {N : Matrix ν κ (ZMod n)}
    (hf : ReadsMod D f η θ M) (hg : ReadsMod D g θ ξ N) :
    ReadsMod D (f.comp g) η ξ (N*M) := by
  obtain ⟨M,rfl,hf⟩ := hf
  obtain ⟨N,rfl,hg⟩ := hg
  exact ⟨N*M,Matrix.map_mul,hf.comp hg⟩

lemma zero (hp : p ∈ D) (hc : a ≤ d + b + p) :
    ReadsMod D (0 : Sat F G d) η θ (n := n) 0 :=
  ⟨0,by ext; simp,Reads.zero hp hc⟩

lemma add (hf : ReadsMod D f η θ M) (hf' : ReadsMod D f' η θ M') :
    ReadsMod D (f + f') η θ (M + M') := by
  obtain ⟨N,rfl,hf⟩ := hf
  obtain ⟨N',rfl,hf'⟩ := hf'
  exact ⟨N+N',by ext; simp,hf.add hf'⟩

lemma zsmul (hf : ReadsMod D f η θ M) (z : ℤ) :
    ReadsMod D (z • f) η θ (z • M) := by
  obtain ⟨N,rfl,hf⟩ := hf
  exact ⟨z • N,by ext; simp,hf.zsmul z⟩

lemma eq_zero (hf : ReadsMod D f η θ (n := n) 0)
    (hn : ∀ i, n • η i = 0) (h : ∀ p ∈ D, Reg L p)
    (hθ : Separates θ) : f = 0 := by
  have h0 : ReadsMod D (0 : Sat F G d) η θ (n := n) 0 := by
    obtain ⟨_,_,_,hp,hc,_⟩ := hf
    exact zero hp hc
  exact hf.unique h0 hn h hθ

lemma sum {α : Type*} (s : Finset α)
    {f : α → Sat F G d} {M : α → Matrix κ ι (ZMod n)}
    (h : ∀ i ∈ s, ReadsMod D (f i) η θ (M i)) (hp : p ∈ D) (hc : a ≤ d+b+p) :
    ReadsMod D (∑ i ∈ s, f i) η θ (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact zero hp hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma descend [HasCokernels C] {ps qs : List (Cut T)}
    {η : ι → Sat (QSlot F ps) (QSlot L ps) a}
    {θ : κ → Sat (QSlot G ps) (QSlot L ps) b}
    {f : Sat (QSlot F ps) (QSlot G ps) d}
    (hf : ReadsMod D f η θ M) (hF : Restr F ps qs) (hG : Restr G ps qs)
    (hL : Restr L ps qs) :
    ReadsMod D (f.descend hF hG)
      (fun i => (η i).descend hF hL) (fun j => (θ j).descend hG hL) M := by
  obtain ⟨N,hN,hf⟩ := hf
  exact ⟨N,hN,hf.descend hF hG hL⟩

end ReadsMod
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat
