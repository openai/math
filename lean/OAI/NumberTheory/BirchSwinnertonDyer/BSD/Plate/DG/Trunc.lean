module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Sub

/-!
# Truncations

Two ubiquitous filtrations of a complex.

* `A.tail i` (`≥ i`) brutal truncation.
* `A.tau i` (`≤ i`) canonical truncation.

Both functorial for maps with degree, compatible with pairings.
For cohomology lemmas including `A.tauProj i` see `DG.TruncH`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG

open Function
variable {A B C : DG} {i j k m n : ℤ} {s : A.Sub} {t : B.Sub} {x : A} {y : B}

/-- Filtration by subcomplexes of entries concentrated in high degrees. -/
def tail (A : DG) (i : ℤ) : A.Sub where
  carrier := {x | ∀ j < i, A.part j x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hx hy j h => by rw [map_add, hx j h, hy j h, add_zero]
  neg_mem' := fun hx j h => by rw [map_neg, hx j h, neg_zero]
  d_mem' := fun _ hx _ h => by rw [part_d, hx _ (by omega), map_zero]
  part_mem' := fun _ hx _ j h => by rw [part_part, hx j h, ite_self]

theorem mem_tail : x ∈ A.tail i ↔ ∀ j < i, A.part j x = 0 := Iff.rfl

theorem Deg.mem_tail (dx : A.Deg j x) (h : i ≤ j) : x ∈ A.tail i :=
  fun _ hk => dx.eq_zero (hk.trans_le h).ne

theorem Deg.eq_zero_of_tail (dx : A.Deg j x) (hx : x ∈ A.tail i) (h : j < i) : x = 0 :=
  dx.eq.symm.trans (hx _ h)

theorem tail_anti (A : DG) : Antitone A.tail :=
  fun _ _ h _ hx _ hj => hx _ (hj.trans_le h)

theorem tail_eq_top : A.tail i = ⊤ ↔ A.GE i := by
  rw [eq_top_iff]
  exact ⟨fun h _ hj _ dx => dx.eq_zero_of_tail (h Sub.mem_top) hj,
    fun h _ _ _ hj => (h hj).part _⟩

theorem tail_eq_bot : A.tail i = ⊥ ↔ A.LE (i-1) := by
  rw [eq_bot_iff]
  refine ⟨fun h _ hj _ dx => h (dx.mem_tail (by omega)), fun h x hx => ?_⟩
  change x = 0
  refine part_ext fun j => ?_
  rw [map_zero]
  by_cases b : j < i
  · exact hx _ b
  · exact (h (show i-1 < j by omega)).part _

theorem le_tail : s ≤ A.tail i ↔ s.dg.GE i := by
  refine ⟨fun h _ hj x dx =>
    Sub.dg_ext ((Sub.dg_deg.mp dx).eq_zero_of_tail (h x.prop) hj), ?_⟩
  intro h x hx j hj
  exact congrArg (fun y : s.dg => (y : A)) ((h hj).part ⟨x, hx⟩)

theorem ge_tail (A : DG) (i : ℤ) : (A.tail i).dg.GE i := le_tail.mp le_rfl

theorem Hom.mem_tail (f : A.Hom B k) (h : j ≤ i+k) (hx : x ∈ A.tail i) :
    f x ∈ B.tail j :=
  fun _ _ => by rw [f.part_apply, hx _ (by omega), map_zero]

instance {R : Type} [CommRing R] [Module R A] [A.Linear R] : (A.tail i).Linear R where
  smul_mem r _ hx := (A.scale R r).mem_tail (by simp) hx

theorem Hom.mem_tail₀ (f : A.Hom B) (hx : x ∈ A.tail i) : f x ∈ B.tail i :=
  f.mem_tail (by simp) hx

theorem Hom.mem_tail_iff (f : A.Hom B k) (h : i+k = j) (inj : Injective f) :
    f x ∈ B.tail j ↔ x ∈ A.tail i :=
  ⟨fun hy _ hm => inj (by rw [f.map_part, hy _ (by omega), map_zero]),
   f.mem_tail h.ge⟩

theorem Hom.mem_tail_iff₀ (f : A.Hom B) (inj : Injective f) :
    f x ∈ B.tail i ↔ x ∈ A.tail i :=
  f.mem_tail_iff (add_zero _) inj

@[simp] theorem Sub.comap_ι_tail (s : A.Sub) (i : ℤ) :
    (A.tail i).comap s.ι = s.dg.tail i :=
  Sub.ext fun _ => s.ι.mem_tail_iff₀ s.injective_ι

/-- To check containment it suffices to check homogeneous elements. -/
theorem Sub.le_of_grades {t : A.Sub}
    (h : ∀ i x, A.Deg i x → x ∈ s → x ∈ t) : s ≤ t :=
  fun _ hx => t.mem_of_parts fun _ => h _ _ (deg_part ..) (s.part_mem hx _)

/-- Reduce a statement about all elements of a subcomplex to homogeneous elements. -/
theorem Sub.by_grades (s : A.Sub) (P : A → Prop)
    (grade : ∀ i x, A.Deg i x → x ∈ s → P x)
    (add : ∀ x y, P x → P y → P (x+y))
    ⦃x : A⦄ (hx : x ∈ s) : P x :=
  of_parts P (grade 0 _ (deg_zero ..) s.zero_mem) add
    (fun _ => grade _ _ (deg_part ..) (s.part_mem hx _))

theorem Pair.mem_of_grades {u : C.Sub} (p : A.Pair B C)
    (h : ∀ i j x y, A.Deg i x → B.Deg j y → x ∈ s → y ∈ t → p x y ∈ u)
    (hx : x ∈ s) (hy : y ∈ t) : p x y ∈ u := by
  refine s.by_grades (fun x => p x y ∈ u) ?_ ?_ hx
  · intro i x dx hx
    refine t.by_grades (fun y => p x y ∈ u) (fun _ _ dy => h _ _ _ _ dx dy hx) ?_ hy
    intro _ _ h₁ h₂
    rw [map_add]; exact u.add_mem h₁ h₂
  · intro _ _ h₁ h₂
    rw [map_add, AddMonoidHom.add_apply]; exact u.add_mem h₁ h₂

theorem Hom.map_tail (f : A.Hom B k) (h : i+k = j) :
    (A.tail i).map f = f.range ⊓ B.tail j := by
  refine le_antisymm
    (Sub.map_le.mpr (fun x hx => ⟨⟨x, rfl⟩, f.mem_tail h.ge hx⟩))
    (Sub.le_of_grades ?_)
  intro n y dy hy
  by_cases hn : n < j
  · rw [dy.eq_zero_of_tail hy.2 hn]; exact Sub.zero_mem _
  · obtain ⟨x, dx, rfl⟩ := f.lift_deg dy hy.1
    exact ⟨x, dx.mem_tail (by omega), rfl⟩

theorem Hom.map_tail_surj (f : A.Hom B k) (h : i+k = j) (surj : Surjective f) :
    (A.tail i).map f = B.tail j := by
  rw [f.map_tail h, f.range_eq_top.mpr surj, top_inf_eq]

theorem Pair.mem_tail (p : A.Pair B C) (hx : x ∈ A.tail i) (hy : y ∈ B.tail j) :
    p x y ∈ C.tail (i+j) := by
  refine p.mem_of_grades ?_ hx hy
  intro m n x y dx dy hx hy
  by_cases hm : m < i
  · rw [dx.eq_zero_of_tail hx hm]; simp
  by_cases hn : n < j
  · rw [dy.eq_zero_of_tail hy hn]; simp
  exact (p.deg dx dy).mem_tail (by omega)

/-- Canonical truncation: subcomplex of entries concentrated, along with their
differential, in degrees ≤ i. -/
def tau (A : DG) (i : ℤ) : A.Sub where
  carrier := {x | ∀ j > i, A.part j x = 0 ∧ A.part j (A.d x) = 0}
  zero_mem' := by intro j _; simp
  add_mem' := fun hx hy j h => by
    rw [map_add, (hx j h).1, (hy j h).1, map_add, map_add, (hx j h).2, (hy j h).2]
    simp
  neg_mem' := fun hx j h => by
    rw [map_neg, (hx j h).1, map_neg, map_neg, (hx j h).2]
    simp
  d_mem' := fun _ hx j h => ⟨(hx j h).2, by simp⟩
  part_mem' := fun _ hx k j h => by
    rw [part_part, d_part, part_part, (hx j h).1, (hx j h).2]
    simp

theorem mem_tau : x ∈ A.tau i ↔ ∀ j > i, A.part j x = 0 ∧ A.part j (A.d x) = 0 := Iff.rfl

theorem cycle_part_of_tau (hx : x ∈ A.tau i) : A.Cycle (A.part i x) :=
  (A.d_part ..).trans (hx _ (by omega)).2

theorem mem_tau_iff : x ∈ A.tau i ↔ (∀ j > i, A.part j x = 0) ∧ A.Cycle (A.part i x) := by
  refine ⟨fun h => ⟨fun j hj => (h j hj).1, cycle_part_of_tau h⟩, fun h j hj => ⟨h.1 j hj, ?_⟩⟩
  rw [part_d]
  rcases eq_or_lt_of_le (show i ≤ j-1 by omega) with e | e
  · rw [← e]; exact h.2
  · rw [h.1 _ e, map_zero]

theorem Deg.mem_tau_lt (dx : A.Deg j x) (h : j < i) : x ∈ A.tau i :=
  fun _ _ => ⟨dx.eq_zero (by omega), dx.d.eq_zero (by omega)⟩

theorem Deg.mem_tau (dx : A.Deg j x) (h : j ≤ i) (cx : A.Cycle x) : x ∈ A.tau i :=
  fun _ _ => ⟨dx.eq_zero (by omega), by rw [cx.eq, map_zero]⟩

theorem Deg.cycle_of_tau (dx : A.Deg i x) (hx : x ∈ A.tau i) : A.Cycle x := by
  rw [← dx.eq]
  exact cycle_part_of_tau hx

theorem Deg.eq_zero_of_tau (dx : A.Deg j x) (hx : x ∈ A.tau i) (h : i < j) : x = 0 :=
  dx.eq.symm.trans (hx _ h).1

theorem tau_mono (A : DG) : Monotone A.tau :=
  fun _ _ h _ hx _ hj => hx _ (h.trans_lt hj)

theorem tau_eq_top : A.tau i = ⊤ ↔ A.LE i := by
  rw [eq_top_iff]
  exact ⟨fun h _ hj _ dx => dx.eq_zero_of_tau (h Sub.mem_top) hj,
    fun h _ _ _ hj => ⟨(h hj).part _, (h hj).part _⟩⟩

theorem tau_eq_bot (h : A.GE (i+1)) : A.tau i = ⊥ :=
  eq_bot_iff.mpr (Sub.le_of_grades (fun j _ dx hx =>
    if e : i < j then dx.eq_zero_of_tau hx e else h (by omega) dx))

theorem le_tau : s ≤ A.tau i ↔ s.dg.LE i := by
  refine ⟨fun h _ hj x dx =>
    Sub.dg_ext ((Sub.dg_deg.mp dx).eq_zero_of_tau (h x.prop) hj), ?_⟩
  intro h x hx j hj
  have e (z : s.dg) := congrArg (fun y : s.dg => (y : A)) ((h hj).part z)
  exact ⟨e ⟨x, hx⟩, e (s.dg.d ⟨x, hx⟩)⟩

theorem le_tau_dg (A : DG) (i : ℤ) : (A.tau i).dg.LE i := le_tau.mp le_rfl

theorem Hom.mem_tau (f : A.Hom B k) (h : i+k ≤ j) (hx : x ∈ A.tau i) :
    f x ∈ B.tau j :=
  fun _ _ => by
    rw [f.part_apply, f.d_apply, map_tw, f.part_apply, (hx _ (by omega)).1,
        (hx _ (by omega)).2, map_zero, tw_zero]
    exact ⟨rfl, rfl⟩

instance {R : Type} [CommRing R] [Module R A] [A.Linear R] : (A.tau i).Linear R where
  smul_mem r _ hx := (A.scale R r).mem_tau (by simp) hx

theorem Hom.mem_tau₀ (f : A.Hom B) (hx : x ∈ A.tau i) : f x ∈ B.tau i :=
  f.mem_tau (by simp) hx

theorem Hom.mem_tau_iff (f : A.Hom B k) (h : i+k = j) (inj : Injective f) :
    f x ∈ B.tau j ↔ x ∈ A.tau i := by
  refine ⟨fun hy m hm => ?_, f.mem_tau h.le⟩
  obtain ⟨h₁, h₂⟩ := hy (m+k) (by omega)
  constructor <;> apply inj
  · rw [f.map_part, h₁, map_zero]
  · rw [f.map_part, f.map_d, map_tw, h₂, tw_zero, map_zero]

theorem Hom.mem_tau_iff₀ (f : A.Hom B) (inj : Injective f) :
    f x ∈ B.tau i ↔ x ∈ A.tau i :=
  f.mem_tau_iff (add_zero _) inj

@[simp] theorem Sub.comap_ι_tau (s : A.Sub) (i : ℤ) :
    (A.tau i).comap s.ι = s.dg.tau i :=
  Sub.ext fun _ => s.ι.mem_tau_iff₀ s.injective_ι

theorem Pair.mem_tau (p : A.Pair B C) (hx : x ∈ A.tau i) (hy : y ∈ B.tau j) :
    p x y ∈ C.tau (i+j) := by
  refine p.mem_of_grades ?_ hx hy
  intro m n x y dx dy hx hy
  by_cases hm : i < m
  · rw [dx.eq_zero_of_tau hx hm]; simp
  by_cases hn : j < n
  · rw [dy.eq_zero_of_tau hy hn]; simp
  by_cases h : m+n < i+j
  · exact (p.deg dx dy).mem_tau_lt h
  obtain rfl : m = i := by omega
  obtain rfl : n = j := by omega
  exact (p.deg dx dy).mem_tau le_rfl (p.cycle (dx.cycle_of_tau hx) (dy.cycle_of_tau hy))

def Hom.tailMap (f : A.Hom B k) (i j : ℤ) (h : j ≤ i+k) :
    (A.tail i).dg.Hom (B.tail j).dg k :=
  f.restrict _ _ (fun _ => f.mem_tail h)

@[simp] theorem Hom.coe_tailMap (f : A.Hom B k) (i j h x) :
    (f.tailMap i j h x : B) = f x := rfl

def Hom.tail (f : A.Hom B) (i : ℤ) : (A.tail i).dg.Hom (B.tail i).dg :=
  f.tailMap _ _ (by simp)

@[simp] theorem Hom.coe_tail (f : A.Hom B) (i x) :
    (f.tail i x : B) = f x := rfl

def Pair.tail (p : A.Pair B C) (i j : ℤ) :
    (A.tail i).dg.Pair (B.tail j).dg (C.tail (i+j)).dg :=
  p.restrict _ _ _ (fun _ hx _ => p.mem_tail hx)

@[simp] theorem Pair.coe_tail (p : A.Pair B C) (i j x y) :
    (p.tail i j x y : C) = p x y := rfl

def Hom.tauMap (f : A.Hom B k) (i j : ℤ) (h : i+k ≤ j) :
    (A.tau i).dg.Hom (B.tau j).dg k :=
  f.restrict _ _ (fun _ => f.mem_tau h)

@[simp] theorem Hom.coe_tauMap (f : A.Hom B k) (i j h x) :
    (f.tauMap i j h x : B) = f x := rfl

def Hom.tau (f : A.Hom B) (i : ℤ) : (A.tau i).dg.Hom (B.tau i).dg :=
  f.tauMap _ _ (by simp)

@[simp] theorem Hom.coe_tau (f : A.Hom B) (i x) :
    (f.tau i x : B) = f x := rfl

def Pair.tau (p : A.Pair B C) (i j : ℤ) :
    (A.tau i).dg.Pair (B.tau j).dg (C.tau (i+j)).dg :=
  p.restrict _ _ _ (fun _ hx _ => p.mem_tau hx)

@[simp] theorem Pair.coe_tau (p : A.Pair B C) (i j x y) :
    (p.tau i j x y : C) = p x y := rfl

variable {R S : Type} [CommRing R] [CommRing S] [Module R A] [A.Linear R]

section
variable [Module S B] [B.Linear S] {σ : R →+* S}

theorem Hom.Semilinear.tailMap {f : A.Hom B k} (hf : f.Semilinear σ) (i j h) :
    (f.tailMap i j h).Semilinear σ :=
  fun r x => Sub.dg_ext (hf r x)

theorem Hom.Semilinear.tail {f : A.Hom B} (hf : f.Semilinear σ) (i) :
    (f.tail i).Semilinear σ :=
  fun r x => Sub.dg_ext (hf r x)

theorem Hom.Semilinear.tauMap {f : A.Hom B k} (hf : f.Semilinear σ) (i j h) :
    (f.tauMap i j h).Semilinear σ :=
  fun r x => Sub.dg_ext (hf r x)

theorem Hom.Semilinear.tau {f : A.Hom B} (hf : f.Semilinear σ) (i) :
    (f.tau i).Semilinear σ :=
  fun r x => Sub.dg_ext (hf r x)

end

variable [Module R B] [B.Linear R] [Module R C] [C.Linear R] {p : A.Pair B C}

theorem Pair.Bilinear.tail (hp : p.Bilinear R) (i j) :
    (p.tail i j).Bilinear R :=
  hp.restrict ..

theorem Pair.Bilinear.tau (hp : p.Bilinear R) (i j) :
    (p.tau i j).Bilinear R :=
  hp.restrict ..

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
