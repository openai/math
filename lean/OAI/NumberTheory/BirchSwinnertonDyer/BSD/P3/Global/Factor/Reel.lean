module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Period

/-!
# Folding at m
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter SharedCat.FM
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y : C} {A : Act σ X} {B : Act σ Y}
variable {S : Series σ} {a b : Block I} {t : Stats C}
variable {ι : Type}

namespace Factor

/-- A differential along ℤ and a commuting differential D. -/
structure Reel (σ : Supports I R) (C : Type*) [Category* C] [Abelian C]
    (b : Block I) (m : ℤ) where
  X : ℤ → C
  A (i) : Act σ (X i)
  valid (i) : (A i).Valid b.s
  d (i j) : X i ⟶ X j
  D (i) : X i ⟶ X i
  dv (i j) : (A i).Eqv (A j) b.s (d i j)
  Dv (i) : (A i).Eqv (A i) b.s (D i)
  dd (i j k x) : ap (d j k) (ap (d i j) x) = 0
  DD (i x) : ap (D i) (ap (D i) x) = 0
  dD (i j x) : ap (d i j) (ap (D i) x) = ap (D j) (ap (d i j) x)
  low {i} : i < 0 → ∀ x : El (X i), x = 0
  pos : 0 < m

lemma eqv_sum {s : Set I} (L : Finset ι) (f : ι → (X ⟶ Y))
    (h : ∀ i, A.Eqv B s (f i)) : A.Eqv B s (∑ i ∈ L, f i) := by
  classical
  induction L using Finset.induction_on with
  | empty => simpa using Act.Eqv.zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _).add ih

namespace Reel

variable {m i j k : ℤ} (F : Reel σ C b m)
local notation "Idx" => Set.Icc (0:ℤ) m

abbrev all := ⨁ (fun i : Idx => F.X i)
def raw : Act σ F.all :=
  ⟨fun r => biproduct.map (fun i => F.A i r)⟩
def read (i : ℤ) : F.all ⟶ F.X i :=
  if h : i ∈ Idx then biproduct.π (fun j : Idx => F.X j) ⟨i,h⟩ else 0

lemma readv (i) : F.raw.Eqv (F.A i) b.s (F.read i) := by
  unfold read
  split
  · exact ⟨Eventually.of_forall fun _ => by dsimp only [raw]; rw [biproduct.map_π]⟩
  · exact .zero

lemma raw_valid : F.raw.Valid b.s := by
  refine ⟨?_⟩
  have h : ∀ᶠ u in through b.s, ∀ i : Idx, (F.A i).Law u :=
    eventually_all.mpr fun i => (F.valid i).law
  filter_upwards [h] with u hu
  refine ⟨?_, ?_, ?_⟩
  · apply biproduct.hom_ext
    intro i
    dsimp only [raw]
    rw [biproduct.map_π, (hu i).one, Category.id_comp, Category.comp_id]
  · intro r t hr ht
    apply biproduct.hom_ext
    intro i
    dsimp only [raw]
    rw [biproduct.map_π, Preadditive.add_comp, biproduct.map_π, biproduct.map_π,
      (hu i).add hr ht, Preadditive.comp_add]
  · intro r t hr ht
    apply biproduct.hom_ext
    intro i
    dsimp only [raw]
    rw [biproduct.map_π, Category.assoc, biproduct.map_π, biproduct.map_π_assoc,
      (hu i).mul hr ht]

def fold := kernelSubobject (F.read m ≫ F.d m (m+1))
abbrev Z := (F.fold : C)
abbrev act := F.raw.sub F.fold
lemma inv : F.raw.Inv b.s F.fold :=
  ((F.readv _).comp (F.dv ..)).kernel

def slot (i) : F.Z ⟶ F.X i := F.fold.arrow ≫ F.read i
lemma slotv (i) : F.act.Eqv (F.A i) b.s (F.slot i) :=
  F.inv.arrow.comp (F.readv _)

lemma top (z) : ap (F.d m (m+1)) (ap (F.slot m) z) = 0 := by
  rw [slot, ap_comp, ← ap_comp]
  exact (mem_kernelSubobject ..).mp (arrow_mem F.fold z)

lemma high (h : m < i) (z) : ap (F.slot i) z = 0 := by
  rw [slot, read, _root_.dite_eq_right (fun w => h.not_ge w.2), ap_comp, ap_zero]

lemma ext {z w : El F.Z} (h : ∀ i, ap (F.slot i) z = ap (F.slot i) w) : z = w := by
  refine injective_ap F.fold.arrow (biproduct_ext fun i => ?_)
  simpa only [slot, ap_comp, read, _root_.dite_eq_left i.property] using h i

lemma via_slots {p : Y ⟶ F.Z}
    (h : ∀ i, B.Eqv (F.A i) b.s (p ≫ F.slot i)) :
    B.Eqv F.act b.s p := by
  constructor
  filter_upwards [eventually_all.mpr fun i : Idx => (h i).eqn,
    eventually_all.mpr fun i : Idx => (F.slotv i).eqn] with r e v
  apply (cancel_mono F.fold.arrow).mp
  refine biproduct.hom_ext _ _ fun i => ?_
  have z : (B r ≫ p) ≫ F.slot i = (p ≫ F.act r) ≫ F.slot i := by
    rw [Category.assoc, e, Category.assoc, Category.assoc, v]
  simpa only [slot, read, _root_.dite_eq_left i.property, ← Category.assoc] using z

lemma lift (f : ∀ i, Y ⟶ F.X i)
    (out : ∀ i, m < i → ∀ y, ap (f i) y = 0)
    (top : ∀ y, ap (F.d m (m+1)) (ap (f m) y) = 0) :
    ∃ p : Y ⟶ F.Z, ∀ i, p ≫ F.slot i = f i := by
  let q := biproduct.lift (fun i : Idx => f i)
  have see (i) : q ≫ F.read i = f i := by
    rw [read]
    split
    · simp [q]
    · rename_i hi
      rw [comp_zero]
      refine ap_ext fun y => (ap_zero _).trans ?_
      rcases lt_or_ge i 0 with h|h
      · exact (F.low h _).symm
      · exact (out i (lt_of_not_ge (fun he => hi ⟨h,he⟩)) y).symm
  obtain ⟨p,e⟩ := through_image F.fold q (fun y =>
    (mem_kernelSubobject ..).mpr (by rw [ap_comp, ← ap_comp q, see, top]))
  exact ⟨p, fun i => by rw [slot, ← Category.assoc, e, see]⟩

def Spike (i) (z : El F.Z) (x : El (F.X i)) : Prop :=
  ap (F.slot i) z = x ∧ ∀ j, j ≠ i → ap (F.slot j) z = 0

lemma place_map (i : ℤ) (f : Y ⟶ F.X i)
    (high : m < i → ∀ y, ap f y = 0)
    (top : i=m → ∀ y, ap (F.d i (i+1)) (ap f y) = 0) :
    ∃ p : Y ⟶ F.Z, ∀ y, F.Spike i (ap p y) (ap f y) := by
  obtain ⟨p,h⟩ := F.lift (Pi.single i f) (fun j hj y => by
    by_cases e : j=i
    · subst j; rw [Pi.single_eq_same,high hj]
    · simp [e]) (by
    by_cases e : m=i
    · subst i; simpa using top rfl
    · simp [e])
  exact ⟨p, fun y => ⟨by rw [← ap_comp, h, Pi.single_eq_same],
    fun j hj => by rw [← ap_comp, h, Pi.single_eq_of_ne hj, ap_zero]⟩⟩

lemma place (hi : i < m) (x) : ∃ z, F.Spike i z x := by
  obtain ⟨p,h⟩ := F.place_map i (𝟙 _) (by omega) (by omega)
  exact ⟨_,by simpa using h x⟩

def line (i) : F.Z ⟶ F.X i :=
  -alt i ((F.slot i ≫ F.D i) + (F.slot (i-1) ≫ F.d (i-1) i))

lemma beyond (h : m < i) (z) :
    ap (F.d (i-1) i) (ap (F.slot (i-1)) z) = 0 := by
  rcases lt_or_ge m (i-1) with e|e
  · rw [F.high e, map_zero]
  · rw [show i-1=m by omega, show i=m+1 by omega]
    exact F.top z

lemma has_diff : ∃ p : F.Z ⟶ F.Z, ∀ i, p ≫ F.slot i = F.line i := by
  refine F.lift _ ?_ ?_
  · intro i hi z
    simp [line,ap_alt, F.high hi, F.beyond hi]
  · intro z
    simp [line,ap_alt,map_alt, F.dd, F.dD, F.top]

def q := F.has_diff.choose

lemma slot_q (z) (i j : ℤ) (h : i+1=j) :
    ap (F.slot j) (ap F.q z) =
      -alt j (ap (F.D j) (ap (F.slot j) z) +
        ap (F.d i j) (ap (F.slot i) z)) := by
  rw [← ap_comp, q, F.has_diff.choose_spec, show i=j-1 by omega]
  simp [line,ap_alt]

/-- Fold the (smart-truncated) complex. -/
@[instance_reducible] def period : Period σ C b where
  Z := F.Z
  A := F.act
  valid := F.raw_valid.sub F.inv
  q := F.q
  eqv := by
    refine F.via_slots fun i => ?_
    have h := ((F.slotv i).comp (F.Dv i)).add ((F.slotv (i-1)).comp (F.dv ..))
    rw [q,F.has_diff.choose_spec,line,alt_eq]
    split
    · exact h.neg
    · exact h.neg.neg
  sq z := by
    refine F.ext fun i => ?_
    rw [F.slot_q _ (i-1) _ (by omega), F.slot_q _ (i-1) _ (by omega),
      F.slot_q _ (i-2) _ (by omega)]
    simp only [map_add,map_neg,map_alt,F.DD,F.dd,F.dD,map_zero,zero_add,add_zero,
      alt_step (show i-1+1=i by omega),alt_alt]
    abel

variable (e : ∀ i, F.X i ⟶ Y)

def pair : F.Z ⟶ Y := ∑ i ∈ Finset.Icc 0 m, F.slot i ≫ e i
lemma pairv (h : ∀ i, (F.A i).Eqv B b.s (e i)) :
    F.act.Eqv B b.s (F.pair e) :=
  eqv_sum _ _ (fun i => (F.slotv i).comp (h i))

lemma pair_spike {z x} (hz : F.Spike i z x) :
    ap (F.pair e) z = ap (e i) x := by
  rw [pair, ap_sum, Finset.sum_eq_single i, ap_comp, hz.1]
  · intro j _ hj
    rw [ap_comp, hz.2 _ hj, map_zero]
  · intro h
    rw [ap_comp]
    rw [Finset.mem_Icc] at h
    rcases le_or_gt 0 i with g|g
    · rw [F.high (by omega),map_zero]
    · rw [F.low g (ap _ z),map_zero]

lemma pair_q (h : ∀ i j, i+1=j → ∀ x,
    ap (e j) (ap (F.d i j) x) = ap (e i) (ap (F.D i) x)) (z) :
    ap (F.pair e) (ap F.q z) = 0 := by
  let f (i) := -alt i (ap (e i) (ap (F.D i) (ap (F.slot i) z)))
  have run (k : ℤ) (hk : 0 ≤ k) :
      ∑ i ∈ Finset.Icc 0 k, (f i - f (i-1)) = f k := by
    induction k, hk using Int.leInduction with
    | base =>
      have : f (0-1) = 0 := by
        unfold f
        rw [F.low (i := 0-1) (by decide) (ap _ z), map_zero, map_zero,map_zero,neg_zero]
      rw [Finset.Icc_self, Finset.sum_singleton, this, sub_zero]
    | succ k hk ih =>
      have e : Finset.Icc 0 (k+1) = insert (k+1) (Finset.Icc 0 k) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [e, Finset.sum_insert (by simp), ih, add_sub_cancel_right, sub_add_cancel]
  rw [pair, ap_sum]
  trans f m
  · rw [← run _ F.pos.le]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [ap_comp,F.slot_q _ (i-1) _ (by omega),map_neg,map_alt,map_add,
      h (i-1) i (by omega),map_add]
    simp only [alt_step (show i-1+1=i by omega)]
    abel
  · unfold f
    rw [← h _ _ rfl, F.top, map_zero,map_zero,neg_zero]

end Reel

end Factor

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
