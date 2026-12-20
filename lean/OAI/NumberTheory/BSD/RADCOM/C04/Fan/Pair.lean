module
import Mathlib.MeasureTheory.Order.Group.Lattice
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Defs
public import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Packet meets and partitions

Every packet (`IsFan.exists_pair`, needs ≥2 labels), and in fact every
packet meet (`IsFan.exists_packetMeet_pair`, infinitely many labels)
is a side of a FanPair. If total nonnegative depths reach the span
then the meet is bottom. A singleton and a packet meet on disjoint
labels whose combined depth is at most the span sum to top.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {L M : Type*} [Lattice L] [Lattice M]
  {lo hi x y z u v : L} {Λ Λ' Λ'' ι κ : Type*}
  {a b : ℝ} {P : Λ → ℝ → L} {Q : Λ' → ℝ → L}
  {s t : Finset Λ} {d e : Λ → ℝ}
  {C : Set ι} {w : ι → ℝ} {F : ι → Λ → ℝ → L} {i j : Λ}

@[simp] theorem le_packetMeet_iff : x ≤ packetMeet hi P s d ↔
    x ≤ hi ∧ ∀ g ∈ s, x ≤ P g (d g) :=
  le_fmeet_iff

theorem le_packetMeet (hx : x ≤ hi) (h : ∀ g ∈ s, x ≤ P g (d g)) :
    x ≤ packetMeet hi P s d := le_fmeet hx h

theorem packetMeet_congr (h : ∀ g ∈ s, d g = e g) :
    packetMeet hi P s d = packetMeet hi P s e :=
  fmeet_congr fun g hg => congrArg (P g) (h g hg)

theorem packetMeet_subset (h : s ⊆ t) : packetMeet hi P t d ≤ packetMeet hi P s d :=
  fmeet_subset h

variable (hi P s t d)

theorem packetMeet_le {s : Finset Λ} (h : i ∈ s) : packetMeet hi P s d ≤ P i (d i) :=
  fmeet_le _ _ h

@[simp] theorem packetMeet_le_hi : packetMeet hi P s d ≤ hi := fmeet_le_self ..

@[simp] theorem packetMeet_empty : packetMeet hi P ∅ d = hi := rfl

@[simp] theorem packetMeet_insert [DecidableEq Λ] (i : Λ) :
    packetMeet hi P (insert i s) d = P i (d i) ⊓ packetMeet hi P s d :=
  fmeet_insert ..

theorem packetMeet_union [DecidableEq Λ] :
    packetMeet hi P (s ∪ t) d = packetMeet hi P s d ⊓ packetMeet hi P t d :=
  fmeet_union ..

theorem packetMeet_image [DecidableEq Λ] (f : Λ' → Λ) (u : Finset Λ') :
    packetMeet hi P (u.image f) d = packetMeet hi (P ∘ f) u (d ∘ f) :=
  fmeet_image ..

theorem packetMeet_map (f : Λ' ↪ Λ) (u : Finset Λ') :
    packetMeet hi P (u.map f) d = packetMeet hi (P ∘ f) u (d ∘ f) :=
  fmeet_map ..

variable {hi P s t d}

-- Alternative induction principle with same depth function. Helpful for builders.
theorem fanPair_iff : FanPair hi a P x y ↔
    ∃ s t : Finset Λ, ∃ d : Λ → ℝ, Disjoint s t ∧
    (∀ i ∈ s, 0 ≤ d i) ∧ (∀ i ∈ t, 0 ≤ d i) ∧
    (∑ i ∈ s, d i) + (∑ i ∈ t, d i) = a ∧
    packetMeet hi P s d = x ∧ packetMeet hi P t d = y := by
  classical
  constructor
  · rintro ⟨s,t,d,e,hdj,hd,he,htot,rfl,rfl⟩
    let f i := if i ∈ s then d i else e i
    have hs : ∀ i ∈ s, f i = d i := fun i hi => ite_eq_left hi

    have ht : ∀ i ∈ t, f i = e i := fun i hi => ite_eq_right (Finset.disjoint_left.mp hdj.symm hi)
    refine ⟨s,t,f,hdj,fun i hi => (hd i hi).trans (hs i hi).ge,
      fun i hi => (he i hi).trans (ht i hi).ge,
      ?_,packetMeet_congr hs,packetMeet_congr ht⟩
    rwa [Finset.sum_congr rfl hs, Finset.sum_congr rfl ht]
  · rintro ⟨s,t,d,h⟩
    exact ⟨s,t,d,d,h⟩

namespace FanPair

theorem symm (h : FanPair hi a P x y) : FanPair hi a P y x := by
  rcases h with ⟨s,t,d,e,hdj,hd,he,htot,rfl,rfl⟩
  exact ⟨t,s,e,d,hdj.symm,he,hd,(add_comm ..).trans htot,rfl,rfl⟩

theorem mk (hdj : Disjoint s t) (hd : ∀ i ∈ s, 0 ≤ d i) (he : ∀ i ∈ t, 0 ≤ e i)
    (htot : s.sum d + t.sum e = a) :
    FanPair hi a P (packetMeet hi P s d) (packetMeet hi P t e) :=
  ⟨s,t,d,e,hdj,hd,he,htot,rfl,rfl⟩

theorem sdiff [DecidableEq Λ] (h : s ⊆ t) (hd : ∀ i ∈ t, 0 ≤ d i) (htot : t.sum d = a) :
    FanPair hi a P (packetMeet hi P s d) (packetMeet hi P (t \ s) d) :=
  mk Finset.disjoint_sdiff (fun i hi => hd i (h hi))
    (fun i hi => hd i (Finset.mem_sdiff.mp hi).1)
    ((add_comm ..).trans ((Finset.sum_sdiff h).trans htot))

/-- Reindex a system of packets by a function injective on the labels used. -/
theorem comp_mk [DecidableEq Λ'] {s t : Finset Λ'} {d : Λ' → ℝ} (f : Λ' → Λ)
    (hinj : InjOn f ↑(s ∪ t))
    (hdj : Disjoint s t) (hs : ∀ i ∈ s, 0 ≤ d i) (ht : ∀ i ∈ t, 0 ≤ d i)
    (htot : s.sum d + t.sum d = a) :
    FanPair hi a P (packetMeet hi (P ∘ f) s d) (packetMeet hi (P ∘ f) t d) := by
  classical
  have su : (s : Set Λ') ⊆ ↑(s ∪ t) := Finset.subset_union_left
  have tu : (t : Set Λ') ⊆ ↑(s ∪ t) := Finset.subset_union_right
  let u := (↑(s ∪ t) : Set Λ')
  let e := Function.extend (u.domRestrict f) (u.domRestrict d) (fun _ => 0)
  have h : ∀ i ∈ u, e (f i) = d i := fun i hi =>
    hinj.injective.extend_apply (u.domRestrict d) (fun _ => 0) ⟨i,hi⟩
  have hs' : ∀ i ∈ s, (e ∘ f) i = d i := fun i hi => h i (su hi)
  have ht' : ∀ i ∈ t, (e ∘ f) i = d i := fun i hi => h i (tu hi)
  rw [← packetMeet_congr hs', ← packetMeet_congr ht', ← packetMeet_image, ← packetMeet_image]
  apply mk
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp hy
    cases hinj (su hi) (tu hj) h.symm
    exact Finset.disjoint_left.mp hdj hi hj

  · exact Finset.forall_mem_image.mpr fun i hi => (hs i hi).trans (hs' i hi).ge
  · exact Finset.forall_mem_image.mpr fun i hi => (ht i hi).trans (ht' i hi).ge
  · rw [Finset.sum_image (hinj.mono su), Finset.sum_image (hinj.mono tu)]
    exact (congrArg₂ (· + ·) (Finset.sum_congr rfl hs') (Finset.sum_congr rfl ht')).trans htot

theorem of_comp {f : Λ' → Λ} (h : FanPair hi a (P ∘ f) x y)
    (hf : Function.Injective f) : FanPair hi a P x y := by
  classical
  obtain ⟨s,t,d,hdj,hs,ht,htot,rfl,rfl⟩ := fanPair_iff.mp h
  exact comp_mk f hf.injOn hdj hs ht htot

end FanPair

namespace IsFan

variable (h : IsFan lo hi a P)
include h

theorem lo_le (i t) : lo ≤ P i t := (h.mem i t).1
theorem le_hi (i t) : P i t ≤ hi := (h.mem i t).2

theorem of_nonpos (i) (hb : b ≤ 0) : P i b = hi :=
  (h.le_hi ..).antisymm ((h.zero i).ge.trans (h.anti i hb))

theorem of_full_le (i) (hb : a ≤ b) : P i b = lo :=
  ((h.anti i hb).trans (h.full i).le).antisymm (h.lo_le ..)

theorem posPart (i b) : P i (max b 0) = P i b := by
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb]
  · rw [max_eq_right hb, h.zero, h.of_nonpos i hb]

theorem min_span (i b) : P i (min b a) = P i b := by
  rcases le_total b a with hb | hb
  · rw [min_eq_left hb]
  · rw [min_eq_right hb, h.full, h.of_full_le i hb]

theorem clip (i b) : P i (min (max b 0) a) = P i b :=
  (h.min_span ..).trans (h.posPart ..)

theorem lo_le_packetMeet (s d) : lo ≤ packetMeet hi P s d :=
  le_packetMeet h.le fun _ _ => h.lo_le ..

theorem packetMeet_mem (s d) : packetMeet hi P s d ∈ Icc lo hi :=
  ⟨h.lo_le_packetMeet .., packetMeet_le_hi ..⟩

theorem packetMeet_singleton (i d) : packetMeet hi P {i} d = P i (d i) := by
  rw [packetMeet, fmeet_singleton, inf_eq_left.mpr (h.le_hi ..)]

theorem packetMeet_anti (hle : ∀ i ∈ s, d i ≤ e i) :
    packetMeet hi P s e ≤ packetMeet hi P s d :=
  fmeet_mono le_rfl fun i hi => h.anti i (hle i hi)

theorem packetMeet_posPart (s d) :
    packetMeet hi P s (fun i => max (d i) 0) = packetMeet hi P s d :=
  fmeet_congr fun _ _ => h.posPart ..

theorem pair_one (hi' : i ∉ s) (hb : 0 ≤ b) (hd : ∀ j ∈ s, 0 ≤ d j)
    (htot : b + s.sum d = a) :
    FanPair hi a P (P i b) (packetMeet hi P s d) :=
  ⟨{i},s,fun _ => b,d,Finset.disjoint_singleton_left.mpr hi',fun _ _ => hb,hd,
    by rwa [Finset.sum_singleton], h.packetMeet_singleton ..,rfl⟩

theorem pair_two {c : ℝ} (hne : i ≠ j) (hb : 0 ≤ b) (hc : 0 ≤ c) (htot : b + c = a) :
    FanPair hi a P (P i b) (P j c) := by
  rw [← h.packetMeet_singleton j (fun _ => c)]
  exact h.pair_one (by simpa) hb (fun _ _ => hc) (by rwa [Finset.sum_singleton])

theorem sup_packetMeet (hi' : i ∉ s) (hb : 0 ≤ b) (hd : ∀ j ∈ s, 0 ≤ d j)
    (htot : b + s.sum d ≤ a) :
    P i b ⊔ packetMeet hi P s d = hi := by
  have hc : b ≤ a - s.sum d := le_sub_iff_add_le.mpr htot
  have pair := h.pair_one hi' (hb.trans hc) hd (sub_add_cancel ..)
  exact (sup_le (h.le_hi ..) (packetMeet_le_hi ..)).antisymm
    ((h.compl pair).sup.ge.trans (sup_le_sup (h.anti i hc) le_rfl))

theorem exists_pair [Nontrivial Λ] (i b) :
    ∃ y, FanPair hi a P (P i b) y := by
  obtain ⟨j,hne⟩ := exists_ne i
  rw [← h.clip i b]
  exact ⟨_, h.pair_two hne.symm
    (le_min (le_max_right ..) h.pos.le) (sub_nonneg.mpr (min_le_right ..))
    (add_sub_cancel ..)⟩

theorem packetMeet_eq_lo (hd : ∀ j ∈ s, 0 ≤ d j) (htot : s.sum d = a) :
    packetMeet hi P s d = lo := by
  have hpair : FanPair hi a P (packetMeet hi P s d) hi :=
    ⟨s,∅,d,d,disjoint_bot_right,hd,by simp,by rw [htot, Finset.sum_empty, add_zero],rfl,rfl⟩
  exact (inf_eq_left.mpr (packetMeet_le_hi ..)).symm.trans (h.compl hpair).inf

theorem comp (f : Λ' → Λ) (hf : Function.Injective f) : IsFan lo hi a (P ∘ f) :=
  ⟨h.le,h.pos,fun _ => h.mem _,fun _ => h.anti _,fun _ => h.zero _,fun _ => h.full _,
    fun pair => h.compl (pair.of_comp hf)⟩

end IsFan

theorem trim_depth (ha : 0 < a) (hd : ∀ i ∈ s, 0 ≤ d i) (htot : a ≤ s.sum d) :
    ∃ e : Λ → ℝ, (∀ i ∈ s, 0 ≤ e i) ∧ (∀ i ∈ s, e i ≤ d i) ∧ s.sum e = a := by
  have hpos := ha.trans_le htot
  refine ⟨fun i => a / s.sum d * d i,
    fun i hi => mul_nonneg (div_nonneg ha.le hpos.le) (hd i hi),
    fun i hi => mul_le_of_le_one_left (hd i hi) ((div_le_one hpos).mpr htot), ?_⟩
  rw [← Finset.mul_sum, div_mul_cancel₀ _ hpos.ne']

namespace IsFan
variable (h : IsFan lo hi a P)
include h

theorem packetMeet_eq_lo_of_le (hd : ∀ i ∈ s, 0 ≤ d i) (htot : a ≤ s.sum d) :
    packetMeet hi P s d = lo := by
  obtain ⟨e,he,hle,hs⟩ := trim_depth h.pos hd htot
  exact le_antisymm ((h.packetMeet_anti hle).trans (h.packetMeet_eq_lo he hs).le)
    (h.lo_le_packetMeet ..)

/-- Replace any packet meet by a short one: depths nonnegative and total ≤ span. -/
theorem exists_short (s : Finset Λ) (d : Λ → ℝ) :
    ∃ e : Λ → ℝ, (∀ i ∈ s, 0 ≤ e i) ∧
      s.sum e = min (∑ i ∈ s, max (d i) 0) a ∧
      packetMeet hi P s d = packetMeet hi P s e := by
  rw [← h.packetMeet_posPart s d]
  let f i := max (d i) 0
  have hf : ∀ i ∈ s, 0 ≤ f i := fun _ _ => le_max_right ..
  rcases le_total (s.sum f) a with hf' | hf'
  · exact ⟨f,hf,(min_eq_left hf').symm,rfl⟩
  · obtain ⟨e,he,_,hs⟩ := trim_depth h.pos hf hf'
    exact ⟨e,he,hs.trans (min_eq_right hf').symm,
      (h.packetMeet_eq_lo_of_le hf hf').trans (h.packetMeet_eq_lo he hs).symm⟩

theorem pair_packetMeet (d : Λ → ℝ) (hi' : i ∉ s) :
    FanPair hi a P (packetMeet hi P s d) (P i (a - min (∑ j ∈ s, max (d j) 0) a)) := by
  obtain ⟨e,he,hs,heq⟩ := h.exists_short s d
  rw [heq]
  exact (h.pair_one hi' (sub_nonneg.mpr (min_le_right ..)) he
    (by rw [hs, sub_add_cancel])).symm

theorem exists_packetMeet_pair [Infinite Λ] (s d) :
    ∃ y, FanPair hi a P (packetMeet hi P s d) y := by
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset s
  exact ⟨_, h.pair_packetMeet d hi⟩

end IsFan
end OAI.NumberTheory.BSD.RADCOM
