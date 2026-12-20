module

public import Mathlib.Data.Finset.Preimage
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Addressing registers

Indefinitely many neutral registers, indexed by addresses, in countably many
copies of each needed kind; the bit registers form one of these kinds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14
open Function
universe u

/-- Address of a register. Color `none` denotes bit registers, `some s`
auxiliary registers (color `s`). -/
@[ext]
structure Addr (σ : Type u) where
  color : Option σ
  index : ℕ

variable {σ : Type u}

instance : DecidableEq (Addr σ) := Classical.typeDecidableEq _

namespace Addr
def bit (i : ℕ) : Addr σ := ⟨none, i⟩
def slot (s : σ) (i : ℕ) : Addr σ := ⟨some s, i⟩

@[elab_as_elim]
theorem cases_bit_slot {motive : Addr σ → Prop} (a : Addr σ)
    (bit : ∀ i, motive (.bit i)) (slot : ∀ s i, motive (.slot s i)) : motive a := by
  rcases a with ⟨_ | s, n⟩
  · exact bit n
  · exact slot s n

@[simp] theorem color_bit (i : ℕ) : (bit i : Addr σ).color = none := rfl
@[simp] theorem color_slot (s : σ) (i : ℕ) : (slot s i).color = some s := rfl
@[simp] theorem index_bit (i : ℕ) : (bit i : Addr σ).index = i := rfl
@[simp] theorem index_slot (s : σ) (i : ℕ) : (slot s i).index = i := rfl

@[simp] theorem bit_inj {i j : ℕ} : (bit i : Addr σ) = bit j ↔ i = j := by
  simp [bit]

@[simp] theorem slot_inj {s t : σ} {i j : ℕ} :
    slot s i = slot t j ↔ s = t ∧ i = j := by
  simp [slot]

@[simp] theorem bit_ne_slot (s : σ) (i j : ℕ) : bit i ≠ slot s j := by simp [bit, slot]
@[simp] theorem slot_ne_bit (s : σ) (i j : ℕ) : slot s i ≠ bit j := by simp [bit, slot]

theorem bit_injective : Injective (bit : ℕ → Addr σ) :=
  fun _ _ h => bit_inj.mp h

theorem slot_injective (s : σ) : Injective (slot s) :=
  fun _ _ h => (slot_inj.mp h).2

def bitEmb : ℕ ↪ Addr σ := ⟨bit, bit_injective⟩

@[simp] theorem bitEmb_apply (i : ℕ) : bitEmb i = (bit i : Addr σ) := rfl
end Addr

/-- Addresses of bit registers only. -/
def bits (s : Finset ℕ) : Finset (Addr σ) :=
  s.map Addr.bitEmb

@[simp] theorem bits_empty : bits ∅ = (∅ : Finset (Addr σ)) := Finset.map_empty _

@[simp] theorem bits_singleton (i : ℕ) : bits {i} = ({.bit i} : Finset (Addr σ)) := by
  simp [bits]

@[simp] theorem bit_mem_bits {i : ℕ} {s : Finset ℕ} :
    (.bit i : Addr σ) ∈ bits s ↔ i ∈ s := by
  simp [bits]

@[simp] theorem slot_notMem_bits (a : σ) (i : ℕ) (s : Finset ℕ) :
    .slot a i ∉ bits s := by simp [bits]

theorem mem_bits {a : Addr σ} {s : Finset ℕ} :
    a ∈ bits s ↔ ∃ i ∈ s, .bit i = a :=
  Finset.mem_map

@[simp, norm_cast] theorem coe_bits (s : Finset ℕ) :
    (↑(bits s : Finset (Addr σ)) : Set (Addr σ)) = Addr.bit '' ↑s :=
  Finset.coe_map Addr.bitEmb s

@[simp] theorem bits_union (s t : Finset ℕ) :
    (bits (s ∪ t) : Finset (Addr σ)) = bits s ∪ bits t :=
  Finset.map_union s t

@[simp] theorem bits_inter (s t : Finset ℕ) :
    (bits (s ∩ t) : Finset (Addr σ)) = bits s ∩ bits t :=
  Finset.map_inter s t

@[simp] theorem disjoint_bits {s t : Finset ℕ} :
    Disjoint (bits s) (bits t : Finset (Addr σ)) ↔ Disjoint s t := by
  simp [Finset.disjoint_left, mem_bits]

@[simp] theorem bits_subset_bits {s t : Finset ℕ} :
    (bits s : Finset (Addr σ)) ⊆ bits t ↔ s ⊆ t := by
  simp [Finset.subset_iff, mem_bits]

theorem bits_mono {s t : Finset ℕ} (h : s ⊆ t) :
    (bits s : Finset (Addr σ)) ⊆ bits t := bits_subset_bits.mpr h

/-- The bit indices in a support. -/
def bitPart (S : Finset (Addr σ)) : Finset ℕ :=
  S.preimage Addr.bit Addr.bit_injective.injOn

@[simp] theorem mem_bitPart {S : Finset (Addr σ)} {i : ℕ} :
    i ∈ bitPart S ↔ .bit i ∈ S :=
  Finset.mem_preimage

@[simp] theorem bitPart_bits (s : Finset ℕ) : bitPart (bits s : Finset (Addr σ)) = s :=
  Finset.ext fun _ => mem_bitPart.trans bit_mem_bits

theorem bits_bitPart (S : Finset (Addr σ)) : bits (bitPart S) ⊆ S := by
  intro a ha; obtain ⟨i, hi, rfl⟩ := mem_bits.mp ha; exact mem_bitPart.mp hi

theorem bits_subset {s : Finset ℕ} {S : Finset (Addr σ)} :
    bits s ⊆ S ↔ s ⊆ bitPart S := by
  simp [Finset.subset_iff, mem_bits]

theorem bits_disjoint {s : Finset ℕ} {S : Finset (Addr σ)} :
    Disjoint (bits s) S ↔ Disjoint s (bitPart S) := by
  simp [Finset.disjoint_left, mem_bits]

/-- Rename addresses by a permutation within each color. -/
structure Rename (σ : Type u) where
  atColor : Option σ → Equiv.Perm ℕ

namespace Rename
def apply (r : Rename σ) (a : Addr σ) : Addr σ := ⟨a.color, r.atColor a.color a.index⟩
instance : CoeFun (Rename σ) (fun _ => Addr σ → Addr σ) :=
  ⟨apply⟩

@[simp] theorem color_apply (r : Rename σ) (a : Addr σ) : (r a).color = a.color := rfl
theorem index_apply (r : Rename σ) (a : Addr σ) :
    (r a).index = r.atColor a.color a.index := rfl
theorem apply_mk (r : Rename σ) (s : Option σ) (i : ℕ) :
    r ⟨s, i⟩ = ⟨s, r.atColor s i⟩ := rfl

/-- Permutation of bit addresses. -/
def bit (r : Rename σ) : Equiv.Perm ℕ := r.atColor none

@[simp] theorem apply_bit (r : Rename σ) (i : ℕ) :
    r (.bit i) = .bit (r.bit i) := rfl
@[simp] theorem apply_slot (r : Rename σ) (s : σ) (i : ℕ) :
    r (.slot s i) = .slot s (r.atColor (some s) i) := rfl

@[ext] theorem ext {r s : Rename σ} (h : ∀ a, r a = s a) : r = s := by
  have he : r.atColor = s.atColor := funext fun c =>
    Equiv.ext fun i => congrArg Addr.index (h ⟨c, i⟩)
  cases r; cases s; congr

instance : Group (Rename σ) where
  one := ⟨1⟩
  mul r s := ⟨r.atColor * s.atColor⟩
  inv r := ⟨r.atColor⁻¹⟩
  mul_assoc _ _ _ := ext fun _ => rfl
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  inv_mul_cancel r := ext fun a =>
    Addr.ext rfl ((r.atColor a.color).symm_apply_apply a.index)

@[simp] theorem one_apply (a : Addr σ) : (1 : Rename σ) a = a := rfl

theorem mul_apply (r s : Rename σ) (a : Addr σ) : (r * s) a = r (s a) := rfl

@[simp] theorem one_bit : (1 : Rename σ).bit = 1 := rfl
@[simp] theorem mul_bit (r s : Rename σ) : (r * s).bit = r.bit * s.bit := rfl
@[simp] theorem inv_bit (r : Rename σ) : (r⁻¹).bit = (r.bit)⁻¹ := rfl

@[simp] theorem inv_apply_apply (r : Rename σ) (a : Addr σ) : r⁻¹ (r a) = a := by
  rw [← mul_apply, inv_mul_cancel]; rfl

@[simp] theorem apply_inv_apply (r : Rename σ) (a : Addr σ) : r (r⁻¹ a) = a := by
  rw [← mul_apply, mul_inv_cancel]; rfl

def perm (r : Rename σ) : Equiv.Perm (Addr σ) :=
  ⟨r, ⇑(r⁻¹), r.inv_apply_apply, r.apply_inv_apply⟩

@[simp] theorem perm_apply (r : Rename σ) (a : Addr σ) : r.perm a = r a := rfl
@[simp] theorem perm_symm_apply (r : Rename σ) (a : Addr σ) : r.perm.symm a = r⁻¹ a := rfl

theorem injective (r : Rename σ) : Injective r := r.perm.injective
theorem surjective (r : Rename σ) : Surjective r := r.perm.surjective

/-- Image on a finite set of addresses. -/
def map (r : Rename σ) (S : Finset (Addr σ)) : Finset (Addr σ) :=
  S.map r.perm.toEmbedding

variable {r s : Rename σ} {S T : Finset (Addr σ)} {a : Addr σ}

@[simp] theorem apply_mem_map : r a ∈ r.map S ↔ a ∈ S :=
  Finset.mem_map' r.perm.toEmbedding

theorem mem_map : a ∈ r.map S ↔ ∃ b ∈ S, r b = a := Finset.mem_map

theorem mem_map_iff : a ∈ r.map S ↔ r⁻¹ a ∈ S := by
  rw [← apply_mem_map (r := r) (S := S), apply_inv_apply]

@[simp, norm_cast] theorem coe_map (r : Rename σ) (S : Finset (Addr σ)) :
    (r.map S : Set (Addr σ)) = r '' S :=
  Finset.coe_map _ _

theorem map_mono (r : Rename σ) (h : S ⊆ T) : r.map S ⊆ r.map T :=
  fun _ ha => mem_map_iff.mpr (h (mem_map_iff.mp ha))

@[simp] theorem map_subset_map : r.map S ⊆ r.map T ↔ S ⊆ T :=
  ⟨fun h _ ha => apply_mem_map.mp (h (apply_mem_map.mpr ha)), map_mono r⟩

@[simp] theorem one_map (S : Finset (Addr σ)) : (1 : Rename σ).map S = S :=
  Finset.ext fun _ => mem_map_iff.trans Iff.rfl

theorem mul_map (r s : Rename σ) (S : Finset (Addr σ)) :
    (r * s).map S = r.map (s.map S) := by
  ext
  rw [mem_map_iff, mem_map_iff, mem_map_iff, mul_inv_rev, mul_apply]

@[simp] theorem inv_map_map (r : Rename σ) (S : Finset (Addr σ)) :
    (r⁻¹).map (r.map S) = S := by rw [← mul_map, inv_mul_cancel, one_map]

@[simp] theorem map_inv_map (r : Rename σ) (S : Finset (Addr σ)) :
    r.map ((r⁻¹).map S) = S := by rw [← mul_map, mul_inv_cancel, one_map]

@[simp] theorem map_empty (r : Rename σ) : r.map ∅ = ∅ := Finset.map_empty _

@[simp] theorem map_singleton (r : Rename σ) (a : Addr σ) : r.map {a} = {r a} := by
  ext; simp [mem_map]; exact eq_comm

@[simp] theorem map_union (r : Rename σ) (S T : Finset (Addr σ)) :
    r.map (S ∪ T) = r.map S ∪ r.map T :=
  Finset.map_union S T

@[simp] theorem map_inter (r : Rename σ) (S T : Finset (Addr σ)) :
    r.map (S ∩ T) = r.map S ∩ r.map T :=
  Finset.map_inter S T

@[simp] theorem map_disjoint : Disjoint (r.map S) (r.map T) ↔ Disjoint S T := by
  constructor
  · exact fun h => Finset.disjoint_left.mpr fun _ ha hb =>
      Finset.disjoint_left.mp h (apply_mem_map.mpr ha) (apply_mem_map.mpr hb)
  · exact fun h => Finset.disjoint_left.mpr fun _ ha hb =>
      Finset.disjoint_left.mp h (mem_map_iff.mp ha) (mem_map_iff.mp hb)

@[simp] theorem map_bits (r : Rename σ) (s : Finset ℕ) :
    r.map (bits s) = bits (s.map r.bit.toEmbedding) := by
  simp only [map, bits, Finset.map_map]; rfl

theorem map_congr (h : Set.EqOn r s S) : r.map S = s.map S :=
  Finset.coe_injective (by rw [coe_map, coe_map]; exact h.image_eq)

theorem map_eq_self (h : Set.EqOn r id S) : r.map S = S :=
  (map_congr (s := 1) h).trans (one_map _)

/-- Rename only bit addresses. -/
def ofBit (p : Equiv.Perm ℕ) : Rename σ :=
  ⟨fun s => s.elim p (fun _ => 1)⟩

@[simp] theorem bit_ofBit (p : Equiv.Perm ℕ) : (ofBit p : Rename σ).bit = p := rfl

@[simp] theorem atColor_ofBit_some (p : Equiv.Perm ℕ) (s : σ) :
    (ofBit p).atColor (some s) = 1 := rfl

/-! Freshness by finite moves -/

theorem exists_send (a b : Addr σ) (hc : a.color = b.color) :
    ∃ r : Rename σ, r a = b ∧ ∀ c : Addr σ, c ≠ a → c ≠ b → r c = c := by
  classical
  rcases a with ⟨s, i⟩; rcases b with ⟨t, j⟩
  change s = t at hc
  subst t
  let r : Rename σ := ⟨fun t => if t = s then Equiv.swap i j else 1⟩
  refine ⟨r, by simp [apply_mk, r], ?_⟩
  rintro ⟨t, k⟩ ha hb
  by_cases h : t = s
  · subst t
    simp only [ne_eq, Addr.mk.injEq, true_and] at ha hb
    simp [apply_mk, r, Equiv.swap_apply_of_ne_of_ne ha hb]
  · simp [apply_mk, r, h]

/-- Realize a prescribed bijection on two finite subsets of addresses. -/
theorem exists_extend {ι : Type*} (s : Finset ι) (u v : ι → Addr σ)
    (hu : Set.InjOn u s) (hv : Set.InjOn v s)
    (hc : ∀ i ∈ s, (u i).color = (v i).color)
    {I : Set (Addr σ)} (hu' : ∀ i ∈ s, u i ∉ I) (hv' : ∀ i ∈ s, v i ∉ I) :
    ∃ r : Rename σ, Set.EqOn r id I ∧ ∀ i ∈ s, r (u i) = v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun _ _ => rfl, by simp⟩
  | @insert i s hi ih =>
    have hs := Finset.subset_insert i s
    have hsi : i ∈ insert i s := Finset.mem_insert_self ..
    obtain ⟨r, hr, hr'⟩ := ih (hu.mono hs) (hv.mono hs) (fun j h => hc j (hs h))
      (fun j h => hu' j (hs h)) (fun j h => hv' j (hs h))
    obtain ⟨t, ht, ht'⟩ := exists_send (r (u i)) (v i) (hc i hsi)
    refine ⟨t * r, ?_, ?_⟩
    · intro a ha
      rw [mul_apply, hr ha]
      apply ht'
      · intro h
        have : a = u i := r.injective ((hr ha).trans h)
        exact hu' i hsi (this ▸ ha)
      · rintro (h : a = _)
        exact hv' i hsi (h ▸ ha)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact ht
      have hne : j ≠ i := fun h => hi (h ▸ hjs)
      rw [mul_apply, ht', hr' j hjs]
      · exact fun h => hne (hu hj hsi (r.injective h))
      · rw [hr' j hjs]
        exact fun h => hne (hv hj hsi h)

/-- Move a finite set of addresses to avoid any obstacle leaving infinite
room of each color. Doesn't move prescribed disjoint addresses in the
obstacle. -/
theorem exists_move {I J : Set (Addr σ)}
    (room : ∀ c, {a : Addr σ | a.color = c ∧ a ∈ J ∧ a ∉ I}.Infinite)
    (hd : Disjoint (↑S) I) :
    ∃ r : Rename σ, Set.EqOn r id I ∧ Set.MapsTo r S J := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ _ => rfl, by simp [Set.MapsTo]⟩
  | @insert a S ha ih =>
    obtain ⟨r, hr, hr'⟩ := ih (hd.mono_left (Finset.subset_insert _ _))
    obtain ⟨b, ⟨hc,hb,hbi⟩, hb'⟩ := (room a.color).exists_notMem_finset (r.map S)
    obtain ⟨t, ht, ht'⟩ := exists_send (r a) b hc.symm
    have hrai : r a ∉ I := by
      intro h
      have : a = r a := r.injective (hr h).symm
      exact Set.disjoint_left.mp hd (Finset.mem_insert_self ..) (this.symm ▸ h)
    refine ⟨t * r, ?_, ?_⟩
    · intro c hc
      rw [mul_apply, hr hc, id_eq]
      exact ht' c (fun h => hrai (h ▸ hc)) (fun h => hbi (h ▸ hc))
    · intro c hc
      rw [mul_apply]
      rcases Finset.mem_insert.mp hc with rfl | hc
      · rwa [ht]
      rw [ht']
      · exact hr' hc
      · exact fun h => ha ((r.injective h) ▸ hc)
      · exact fun h => hb' (h ▸ apply_mem_map.mpr hc)

theorem infinite_color (c : Option σ) : {a : Addr σ | a.color = c}.Infinite := by
  have : Injective (Addr.mk c) := fun _ _ h => (Addr.mk.inj h).2
  exact (Set.infinite_range_of_injective this).mono (by rintro _ ⟨_,rfl⟩; rfl)

theorem exists_fresh {P : Finset (Addr σ)} (hd : Disjoint S P)
    (T : Finset (Addr σ)) :
    ∃ r : Rename σ, Set.EqOn r id P ∧ Disjoint (r.map S) T := by
  obtain ⟨r, hr, hr'⟩ := exists_move (S := S) (I := P) (J := (↑T : Set (Addr σ))ᶜ)
    (fun c => (((infinite_color c).sdiff T.finite_toSet).sdiff P.finite_toSet).mono
      (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)) (by simpa)
  refine ⟨r, hr, Finset.disjoint_left.mpr ?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
  exact hr' hb

end Rename
end OAI.NumberTheory.BSD.C14
