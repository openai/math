module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Sub

/-! # Subsheaves by presentations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre
open Filter Topology

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]

/-- Criteria for a subsheaf, given by narrowing the validity predicate. -/
structure IsSub (P : Pre X A) (H : A → X → Prop) : Prop where
  good {a x} : H a x → P.Good a x
  eventually {a x} : H a x → ∀ᶠ y in 𝓝 x, H a y
  nul {a x} : P.Null a x → H a x
  add {a b x} : H a x → H b x → H (a+b) x
  neg {a x} : H a x → H (-a) x
  part {a x} : H a x → ∀ i, H (P.part i a) x
  d {a x} : H a x → H (P.d a) x

variable {P : Pre X A} {H : A → X → Prop} {x : X} {a b : A}

namespace IsSub

variable (h : P.IsSub H)
include h

lemma zero (x) : H 0 x := h.nul (P.null_zero x)

lemma congr (ha : H a x) (e : P.Rel x a b) : H b x := by
  simpa [← sub_eq_add_neg] using h.add ha (h.neg (h.nul e))

/-- As a presentation in its own right. -/
@[instance_reducible]
def narrow : Pre X A where
  __ := P
  Good := H
  good_eventually := h.eventually
  good_add := h.add
  good_neg := h.neg
  good_part := h.part
  good_d := h.d
  good_of_null := h.nul
  d_d ha := P.d_d (h.good ha)
  sum_part ha := P.sum_part (h.good ha)
  bdd := by
    obtain ⟨i,b⟩ := P.bdd
    exact ⟨i,fun j e {a x} ha => b j e (h.good ha)⟩

lemma isMap : h.narrow.IsMap (.id X) P 0 id :=
  .mk₀ (fun _ _ => h.good) (fun _ _ ha => ha) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => Rel.refl _)

def forget : h.narrow.sheaf.Hom P.sheaf := h.isMap.map

lemma forget_germ (ha : H a x) :
    h.forget x (h.narrow.germ x a) = P.germ x a :=
  h.isMap.map_germ x ha

lemma forget_injective : h.forget.Injective := fun x =>
  h.isMap.map_injective x (fun _ _ k => k)

lemma exists_sub :
    ∃ s : P.sheaf.Sub, ∀ {a x}, P.Good a x → (P.germ x a ∈ s x ↔ H a x) := by
  refine ⟨h.forget.range, fun {a x} ha => ⟨?_, fun k => ⟨_,h.forget_germ k⟩⟩⟩
  rintro ⟨z,ez⟩
  obtain ⟨b,hb,rfl⟩ := h.narrow.exists_germ z
  apply h.congr hb
  rw [← P.germ_eq (h.good hb) ha, ← h.forget_germ hb]
  exact ez

/-- Subsheaf of the ambient sheaf. -/
def sub : P.sheaf.Sub := h.exists_sub.choose

lemma germ_mem (ha : P.Good a x) : P.germ x a ∈ h.sub x ↔ H a x :=
  h.exists_sub.choose_spec ha

lemma mem (ha : H a x) : P.germ x a ∈ h.sub x :=
  (h.germ_mem (h.good ha)).mpr ha

lemma exists_germ {z : P.sheaf.stalk x} (hz : z ∈ h.sub x) :
    ∃ a, H a x ∧ P.germ x a = z := by
  obtain ⟨a,ha,rfl⟩ := P.exists_germ z
  exact ⟨a,(h.germ_mem ha).mp hz,rfl⟩

lemma le_iff (s : P.sheaf.Sub) :
    h.sub ≤ s ↔ ∀ a x, H a x → P.germ x a ∈ s x := by
  refine ⟨fun e _ x ha => e x (h.mem ha),fun e x z hz => ?_⟩
  obtain ⟨a,ha,rfl⟩ := h.exists_germ hz
  exact e a x ha

lemma mono {K} (k : P.IsSub K) (f : ∀ a x, H a x → K a x) : h.sub ≤ k.sub :=
  (h.le_iff _).mpr fun a x ha => k.mem (f a x ha)

lemma maps_iff {Y : Type} [TopologicalSpace Y] {f : CMap Y X}
    {F : Sheaf Y} {i} (u : P.sheaf.Map f F i) (s : F.Sub) :
    u.Maps h.sub s ↔ ∀ y a, H a (f y) → u y (P.germ (f y) a) ∈ s y := by
  refine ⟨fun e y _ ha => e y _ (h.mem ha),fun e y z hz => ?_⟩
  obtain ⟨a,ha,rfl⟩ := h.exists_germ hz
  exact e y a ha

def compare : h.narrow.sheaf.Hom h.sub.sheaf :=
  h.forget.codRestrict _ (by
    intro x z
    obtain ⟨a,ha,rfl⟩ := h.narrow.exists_germ z
    rw [h.forget_germ ha]
    exact h.mem ha)

lemma compare_germ (ha : H a x) :
    (h.compare x (h.narrow.germ x a)).val = P.germ x a := h.forget_germ ha

lemma compare_bijective : h.compare.Bijective := by
  intro x
  constructor
  · intro a b e
    exact h.forget_injective x (congrArg Subtype.val e)
  · rintro ⟨z,hz⟩
    obtain ⟨a,ha,rfl⟩ := h.exists_germ hz
    exact ⟨_,Subtype.ext (h.compare_germ ha)⟩

section
variable {R : Type} [CommRing R] [Module R A] [P.Linear R]

lemma linear_iff : h.sub.Linear R ↔ ∀ (r : R) a x, H a x → H (r • a) x := by
  constructor
  · intro _ r a x ha
    rw [← h.germ_mem ((h.good ha).smul r), P.germ_smul (h.good ha)]
    exact (h.sub x).smul_mem r (h.mem ha)
  · intro k
    refine ⟨fun x => ⟨fun r z hz => ?_⟩⟩
    obtain ⟨a,ha,rfl⟩ := h.exists_germ hz
    rw [← P.germ_smul (h.good ha)]
    exact h.mem (k r a x ha)

lemma narrow_linear (k : ∀ (r : R) a x, H a x → H (r • a) x) : h.narrow.Linear R where
  good_smul ha r := k r _ _ ha
  null_smul := Linear.null_smul (P := P)
  part_smul := Linear.part_smul (P := P)
  d_smul ha := (h.good ha).d_smul

variable (R)

lemma forget_linear [h.narrow.Linear R] : h.forget.Linear R :=
  h.isMap.map_linear fun _ _ _ _ => Rel.refl _

lemma compare_linear [h.narrow.Linear R] [h.sub.Linear R] : h.compare.Linear R :=
  fun x r z => Subtype.ext (h.forget_linear R x r z)

end

end IsSub

lemma sub_le_iff {s t : P.sheaf.Sub} :
    s ≤ t ↔ ∀ a x, P.Good a x → P.germ x a ∈ s x → P.germ x a ∈ t x := by
  refine ⟨fun e _ x _ hz => e x hz,fun e x z hz => ?_⟩
  obtain ⟨a,ha,rfl⟩ := P.exists_germ z
  exact e a x ha hz

lemma sub_ext {s t : P.sheaf.Sub}
    (h : ∀ a x, P.Good a x → (P.germ x a ∈ s x ↔ P.germ x a ∈ t x)) :
    s = t :=
  le_antisymm (sub_le_iff.mpr fun a x ha => (h a x ha).mp)
    (sub_le_iff.mpr fun a x ha => (h a x ha).mpr)

lemma isSub (P : Pre X A) (s : P.sheaf.Sub) :
    P.IsSub (fun a x => P.Good a x ∧ P.germ x a ∈ s x) where
  good h := h.1
  eventually h := h.1.eventually.and (s.stable' h.1.germ h.2)
  nul h := ⟨h.good,by rw [h.germ]; exact (s _).zero_mem⟩
  add h k := ⟨h.1.add k.1,by rw [P.germ_add h.1 k.1]; exact (s _).add_mem h.2 k.2⟩
  neg h := ⟨h.1.neg,by rw [germ_neg]; exact (s _).neg_mem h.2⟩
  part h i := ⟨h.1.part i,by rw [← P.part_germ h.1]; exact (s _).part_mem h.2 i⟩
  d h := ⟨h.1.d,by rw [← P.d_germ h.1]; exact (s _).d_mem h.2⟩

lemma isSub_sub (P : Pre X A) (s : P.sheaf.Sub) : (P.isSub s).sub = s :=
  sub_ext fun _ _ ha => ((P.isSub s).germ_mem ha).trans (and_iff_right ha)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre
