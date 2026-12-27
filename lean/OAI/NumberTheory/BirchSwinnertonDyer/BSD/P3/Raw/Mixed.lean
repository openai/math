module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.ShapiroRoutes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc


@[expose] public section
noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits

structure Parcel (S : Finset Nat.Primes) where
  H : Type
  [group : Group H]
  [top : TopologicalSpace H]
  φ : H →ₜ* GalS ℚ S
  openφ : Topology.IsOpenEmbedding φ
  M : FRep H

namespace Parcel

attribute [instance] group top

variable {S : Finset Nat.Primes} (p : Parcel S)

abbrev B := p.M.coind p.φ p.openφ
abbrev A := p.B.ab
abbrev ev (g : GalS ℚ S) : p.A ⟶ p.M.ab := p.M.coindEv p.φ p.openφ g

/-- Index cosets as g⁻¹φ(H), for evaluation at g. Left action. -/
abbrev Cos := GalS ℚ S ⧸ p.φ.range

def slot (g : GalS ℚ S) : p.Cos := ↑g⁻¹
abbrev o := p.slot 1

lemma finite : Finite p.Cos := p.φ.range.quotient_finite_of_isOpen p.openφ.isOpen_range
lemma discrete : DiscreteTopology p.Cos := QuotientGroup.discreteTopology p.openφ.isOpen_range

@[reassoc] lemma spin_ev (x g) : p.B.spin x ≫ p.ev g = p.ev (g * x) := rfl

lemma ev_ext {N : FAb} {f g : N ⟶ p.A} (h : ∀ x, f ≫ p.ev x = g ≫ p.ev x) :
    f = g :=
  FAb.hom_ext fun v => Subtype.ext (funext fun x => congrArg (fun k => k.hom v) (h x))

lemma slot_φ (a : p.H) (g) : p.slot (p.φ a * g) = p.slot g :=
  QuotientGroup.eq.mpr ⟨a, by simp⟩

lemma slot_mul (g x) : x • p.slot (g * x) = p.slot g := by
  change (↑(x * (g * x)⁻¹) : p.Cos) = ↑g⁻¹
  simp

lemma slot_o (g) : p.slot g = p.o ↔ g ∈ p.φ.range := by
  simp only [o, slot, QuotientGroup.eq, inv_one, inv_inv, mul_one]

lemma smul_o (g : GalS ℚ S) : g • p.o = p.o ↔ g ∈ p.φ.range := by
  have e : g • p.o = p.slot g⁻¹ := by simpa using p.slot_mul g⁻¹ g
  rw [e, slot_o, Subgroup.inv_mem_iff]

open Classical in
def cutLin (P : p.Cos → Prop) {R : Type} [CommRing R] (N : CRep R p.H) :
    let V := ModuleCat.of R (N.coind p.φ p.openφ)
    V ⟶ V := ModuleCat.ofHom {
  toFun v := ⟨fun g => if P (p.slot g) then v.val g else 0, fun a g => by
    dsimp only; erw [p.slot_φ a g]; split
    · exact v.property a g
    · exact (map_zero _).symm⟩
  map_add' v w := Subtype.ext <| funext fun g => by
    change (if _ then v.val g + w.val g else 0) = (if _ then _ else _) + if _ then _ else _
    split <;> simp
  map_smul' z v := Subtype.ext <| funext fun g => by
    change (if _ then z • v.val g else 0) = z • (if P (p.slot g) then v.val g else 0)
    split
    · rfl
    · exact (smul_zero _).symm
}

def cut (P : p.Cos → Prop) : p.A ⟶ p.A := ⟨p.cutLin P p.M.obj⟩

lemma cut_ev {P : p.Cos → Prop} {g} (h : P (p.slot g)) :
    p.cut P ≫ p.ev g = p.ev g := FAb.hom_ext fun _ => ite_eq_left h

lemma cut_zero {P : p.Cos → Prop} {g} (h : ¬P (p.slot g)) :
    p.cut P ≫ p.ev g = 0 := FAb.hom_ext fun _ => ite_eq_right h

lemma cut_none {P : p.Cos → Prop} (h : ∀ i, ¬P i) : p.cut P = 0 :=
  p.ev_ext fun _ => by rw [cut_zero _ (h _), zero_comp]

lemma cut_absorb {P Q : p.Cos → Prop} (h : ∀ i, Q i → P i) :
    p.cut P ≫ p.cut Q = p.cut Q :=
  p.ev_ext fun g => by
    rw [Category.assoc]
    by_cases a : Q (p.slot g)
    · rw [cut_ev _ a, cut_ev _ (h _ a)]
    · rw [cut_zero _ a, comp_zero]

lemma cut_disjoint {P Q : p.Cos → Prop} (h : ∀ i, Q i → ¬P i) :
    p.cut P ≫ p.cut Q = 0 :=
  p.ev_ext fun g => by
    rw [Category.assoc, zero_comp]
    by_cases a : Q (p.slot g)
    · rw [cut_ev _ a, cut_zero _ (h _ a)]
    · rw [cut_zero _ a, comp_zero]

lemma cut_spin {x} {P Q : p.Cos → Prop} (h : ∀ i, Q (x • i) → P i) :
    p.cut P ≫ p.B.spin x ≫ p.cut Q = p.B.spin x ≫ p.cut Q := by
  refine p.ev_ext fun g => ?_
  rw [Category.assoc, Category.assoc]
  by_cases a : Q (p.slot g)
  · rw [cut_ev _ a, spin_ev]
    exact p.cut_ev (h _ (by rwa [slot_mul]))
  · rw [cut_zero _ a, comp_zero, comp_zero]

def incl : p.M.ab ⟶ p.A :=
  (FRep.forgetAb p.H).map
    (show p.M ⟶ p.B.res p.φ from ⟨p.M.obj.coindUnit p.φ p.openφ⟩)

lemma incl_ev_phi (x : p.H) : p.incl ≫ p.ev (p.φ x) = p.M.spin x :=
  FAb.hom_ext fun _ => CRep.coindUnit_apply ..

lemma incl_ev : p.incl ≫ p.ev 1 = 𝟙 _ := by simpa using p.incl_ev_phi 1
lemma incl_zero {g} (h : g ∉ p.φ.range) : p.incl ≫ p.ev g = 0 :=
  FAb.hom_ext fun _ => CRep.coindUnit_apply_of_notMem _ _ _ _ _ h

lemma ev_incl : p.ev 1 ≫ p.incl = p.cut (· = p.o) := by
  refine p.ev_ext fun g => ?_
  rw [Category.assoc]
  by_cases h : g ∈ p.φ.range
  · rw [cut_ev _ (P := (· = p.o)) ((p.slot_o _).mpr h)]
    obtain ⟨x, rfl⟩ : ∃ x, p.φ x = g := h
    rw [incl_ev_phi, ev, FRep.coindEv_spin, mul_one]
  · rw [cut_zero _ (P := (· = p.o)) ((p.slot_o _).not.mpr h), incl_zero _ h, comp_zero]

end Parcel

end BSD.P3.Raw

/-!
## Mixed
-/

namespace BSD.P3.Raw.Parcel

open Common _root_.CategoryTheory CategoryTheory Limits

variable {S : Finset Nat.Primes} (p : Parcel S) (σ : ℝ → p.Cos)
    {F F' : Finset ℝ} {i j : ℝ}

abbrev rel (S : Finset Nat.Primes) (x : Paint) (i j : ℝ) :=
  GalS.proj ℚ S (x j * (x i)⁻¹)

lemma rel_comp (x : Paint) (i j k) :
    rel S x j k * rel S x i j = rel S x i k := by
  rw [rel, rel, ← map_mul]
  simp [rel]

abbrev original : Transport (.glob S) := ((rational S).M p.B).transport

lemma spin_turn (hi : i ∈ F) (hj : j ∈ F) (x) :
    p.original.turn F i j x = p.B.spin (rel S x i j) :=
  rational.glob_turn _ hi hj x

lemma mark (hi : i ∈ F) (x) : p.original.turn F i i x = 𝟙 _ :=
  p.original.full_turn rfl hi x

def admits (F : Finset ℝ) (i : ℝ) (x : Paint) (s : p.Cos) : Prop :=
  ∀ k ∈ F, rel S x i k • s = σ k

lemma admits_move (e : F ⊆ F') {x s}
    (h : p.admits σ F' j x (rel S x i j • s)) :
    p.admits σ F i x s := by
  intro k hk
  rw [← rel_comp x i j k, mul_smul]
  exact h k (e hk)

lemma test (s t : p.Cos) :
    (Node.glob S).Hue (fun g => GalS.proj ℚ S g • s = t) where
  lc := by
    have := p.discrete
    exact ((IsLocallyConstant.iff_continuous _).mpr
      ((GalS.proj ℚ S).continuous.smul (continuous_const (y := s)))).comp (· = t)
  eq_of e := by rw [Node.Agree.glob_iff.mp e]

open Filter in
lemma label_admits (hi : i ∈ F) : (Node.glob S).Label F (p.admits σ F i) where
  lc := by
    have := p.finite
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have : ∀ᶠ y in nhds x, ∀ (s : p.Cos) (k : F),
        (rel S y i k • s = σ k) = (rel S x i k • s = σ k) :=
      eventually_all.mpr fun s => eventually_all.mpr fun k =>
        ((p.test s (σ k)).relative k.property hi).lc.eventually_eq x
    exact this.mono fun _ h => funext fun s => propext (forall₂_congr fun k hk =>
      (h s ⟨k, hk⟩).to_iff)
  eq_of e := funext fun s => propext (forall₂_congr fun k hk =>
    ((p.test s (σ k)).eq_of (e.relative hk hi)).to_iff)

abbrev stamp (F : Finset ℝ) (i : ℝ) (x : Paint) : p.A ⟶ p.A :=
  p.cut (p.admits σ F i x)

lemma label_stamp (hi : i ∈ F) : (Node.glob S).Label F (p.stamp σ F i) :=
  (p.label_admits σ hi).map _

lemma idem (F : Finset ℝ) (i x) :
    p.stamp σ F i x ≫ p.stamp σ F i x = p.stamp σ F i x :=
  p.cut_absorb fun _ => id

lemma absorb (e : F ⊆ F') (hi : i ∈ F) (hj : j ∈ F') (x) :
    p.stamp σ F i x ≫ p.original.turn F' i j x ≫ p.stamp σ F' j x =
      p.original.turn F' i j x ≫ p.stamp σ F' j x := by
  rw [p.spin_turn (e hi) hj]
  exact p.cut_spin fun _ => p.admits_move σ e

abbrev mixed : Transport (.glob S) where
  A := p.A
  turn F i j x := p.original.turn F i j x ≫ p.stamp σ F j x
  label hi hj := (p.original.label hi hj).zip (p.label_stamp σ hj) (· ≫ ·)
  comp e hi hj hk x := by
    rw [Category.assoc, p.absorb σ e hj hk, p.original.comp_assoc e hi hj hk]
  full := false
  full_turn h := by cases h

lemma fixed (hi : i ∈ F) (x) :
    (p.mixed σ).turn F i i x = p.stamp σ F i x := by
  change p.original.turn _ _ _ _ ≫ _ = _
  rw [p.mark hi, Category.id_comp]

abbrev select : p.original.Hom (p.mixed σ) where
  le := le_rfl
  coeff := p.stamp σ
  label := p.label_stamp σ
  right hi x := by rw [p.fixed σ hi, idem]
  natural e hi hj x := p.absorb σ e hi hj x

variable {Y : Transport (.glob S)} (f : p.original.Hom Y)

/-- If an arrow out of the full transport reads only on selected
cosets, it descends to the mixed one. -/
abbrev factor (h : ∀ (F : Finset ℝ) i, i ∈ F → ∀ x,
    p.stamp σ F i x ≫ f.coeff F i x = f.coeff F i x) :
    (p.mixed σ).Hom Y where
  le := le_rfl
  coeff := f.coeff
  label := f.label
  right := f.right
  natural e hi hj x := (f.natural e hi hj x).trans <| by
    change _ = (_ ≫ _) ≫ _
    rw [Category.assoc, h _ _ hj]

def tint (s : p.Cos) (i : ℝ) : ShardTint (.glob S) where
  ok g := GalS.proj ℚ S g • s = σ i
  hue := p.test _ _

lemma cost (s i) : (p.tint σ s i).Cost (Nat.card p.Cos) := by
  have := p.finite
  have get (c : p.Cos) : ∃ g, GalS.proj ℚ S g • c = (σ i) := by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (GalS ℚ S) c (σ i)
    obtain ⟨g, hg⟩ := (show Function.Surjective (GalS.proj ℚ S) from
      QuotientGroup.mk'_surjective _) a
    exact ⟨g, by rw [hg, ha]⟩
  choose u hu using get
  refine ShardTint.cost _ u fun g => ⟨GalS.proj ℚ S g • s, ?_, fun c e => ?_⟩
  · dsimp only [tint]
    rw [map_mul, mul_smul, hu]
  · dsimp only [tint] at e
    rw [map_mul, mul_smul] at e
    exact MulAction.injective _ ((hu c).trans e.symm)

lemma admits_root (hi : i ∈ F) {x s} (h : p.admits σ F i x s) : s = σ i := by
  simpa [rel] using h i hi

abbrev shard (hi : i ∈ F) : (p.mixed σ).Shard F i where
  d := p.stamp σ F i
  label := p.label_stamp σ hi
  idem _ := p.idem ..
  t := p.tint σ (σ i)
  lives e _ x h := by
    rw [p.fixed σ (Finset.mem_union_left _ hi)]
    refine p.cut_absorb fun t ht k hk => ?_
    obtain rfl := p.admits_root σ hi ht
    exact (Finset.mem_union.mp hk).elim (ht k) (h k)
  dies e _ x h k hk := by
    by_contra hn
    apply h
    rw [p.fixed σ (Finset.mem_union_left _ hi)]
    refine p.cut_disjoint fun t ht h0 => ?_
    obtain rfl := p.admits_root σ hi h0
    exact hn (ht k (Finset.mem_union_right _ hk))

theorem sharded : (p.mixed σ).Sharded (Nat.card p.Cos) := by
  intro F i hi
  refine ⟨Unit, inferInstance, fun _ => p.shard σ hi, fun x => ?_, fun _ => p.cost σ (σ i)⟩
  rw [p.fixed σ hi, Fintype.sum_unique]

end BSD.P3.Raw.Parcel

end OAI.NumberTheory.BirchSwinnertonDyer
