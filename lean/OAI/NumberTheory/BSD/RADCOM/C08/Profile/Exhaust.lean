module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Chain
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Below
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Dense

/-!
# Exhausting lower semicontinuous profiles by bumps

This reusable ingredient is independent of pricing, formulated
for any layerable test class.
-/

public section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Profile
variable {G : QGroup}


/-- Witnesses increasing pointwise convergence through lsc profiles compactly below.
Hypothesis `P.Lsc` is automatic from these fields but is usually assumed in applications. -/
structure Exhausts (s : ℕ → Profile G) (P : Profile G) : Prop where
  lsc (n : ℕ) : (s n).Lsc
  below (n : ℕ) : s n ≪ₚ P
  mono : Monotone s
  pointwise (z) : Tendsto (fun n => s n z) atTop (𝓝 (P z))

variable {P Q : Profile G}

lemma Exhausts.tendsto {s : ℕ → Profile G} (h : Exhausts s P) : Tendsto s atTop (𝓝 P) :=
  tendsto_of_dominated P P (fun n => (h.below n).le) h.pointwise

lemma CompactlyBelow.eventually {s : ℕ → Profile G} (h : Q ≪ₚ P) (hl : ∀ n, (s n).Lsc)
    (hm : Monotone s) (ht : ∀ z, Tendsto (fun n => s n z) atTop (𝓝 (P z))) :
    ∀ᶠ n in atTop, Q ≪ₚ s n := by
  let U (n : ℕ) := {p : Z G × ℝ | p.2 < s n p.1}
  have hm' : Monotone U := by
    intro i j hij p hp
    exact lt_of_lt_of_le hp (hm hij p.1)
  have hc : closure Q.hypo ⊆ ⋃ n, U n := by
    intro p hp
    obtain ⟨n, hn⟩ := ((ht p.1).eventually (lt_mem_nhds (h hp).2)).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨n, hn⟩ := Q.isCompact_closure_hypo.elim_directed_cover U
    (fun n => (hl n).isOpen_under) hc hm'.directed_le
  filter_upwards [eventually_ge_atTop n] with m hnm p hp
  exact ⟨(h hp).1, hm' hnm (hn hp)⟩

lemma Exhausts.cofinal {s : ℕ → Profile G} (h : Exhausts s P) (hq : Q ≪ₚ P) :
    ∀ᶠ n in atTop, Q ≪ₚ s n := hq.eventually h.lsc h.mono h.pointwise

namespace Layerable
variable {test : Profile G → Prop}

lemma zero (ht : Layerable test) : test 0 := by
  obtain ⟨u, v, hu, hv, h₁, h₂, hd⟩ :=
    t2_separation (Z.isometry_tau (G := G) |>.injective.ne (zero_ne_one (α := ℝ)))
  obtain ⟨A, hA, -, hAu, -, -⟩ := ht.bump _ (hu.mem_nhds h₁) one_pos one_pos
  obtain ⟨B, hB, -, hBv, -, -⟩ := ht.bump _ (hv.mem_nhds h₂) one_pos one_pos
  have hd' : Disjoint A B := by
    rw [disjoint_iff_support_disjoint]
    exact hd.mono hAu hBv
  rw [show 0 = A ⊓ B from hd'.eq_bot.symm]
  exact ht.inf hA hB

lemma bump_below (ht : Layerable test) (hl : P.Lsc) {x : Z G} {t : ℝ}
    (hx : t < P x) (hx₀ : 0 ≤ t) :
    ∃ Q, test Q ∧ Q.Lsc ∧ Q ≪ₚ P ∧ t < Q x := by
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hx
  obtain ⟨U, hU, hU', hU''⟩ := exists_mem_nhds_isClosed_subset (hl x b hb₂)
  obtain ⟨a, ha₁, ha₂⟩ := exists_between hb₁
  obtain ⟨Q, hQ, hlQ, hsub, hht, hx⟩ :=
    ht.bump x hU (hx₀.trans_lt ha₁) (sub_pos.mpr ha₂)
  refine ⟨Q, hQ, hlQ, ?_, ha₁.trans hx⟩
  rw [add_sub_cancel] at hht
  have hi : Q.hypo ⊆ U ×ˢ Iic b := by
    intro p hp
    exact ⟨hsub (Q.mem_support.mpr (hp.1.trans_lt hp.2)),
      hp.2.le.trans ((Q.le_height _).trans hht)⟩
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := closure_minimal hi (hU'.prod isClosed_Iic) hp
  exact ⟨nonneg_of_mem_closure_hypo hp, lt_of_le_of_lt hp₂ (hU'' hp₁)⟩

lemma exhaust (ht : Layerable test) (hl : P.Lsc) :
    ∃ s, Exhausts s P ∧ ∀ n, test (s n) := by
  classical
  let T := {Q // test Q ∧ Q.Lsc ∧ Q ≪ₚ P}
  let U (Q : T) := {p : Z G × ℝ | p.2 < Q.val p.1}
  have ho (Q : T) : IsOpen (U Q) := Q.property.2.1.isOpen_under
  let Z₀ : T := ⟨0, ht.zero, lsc_zero, zero_compactlyBelow _⟩
  obtain ⟨S, hS, he⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  obtain ⟨f, he'⟩ := (hS.insert Z₀).exists_eq_range (insert_nonempty Z₀ S)
  let s n := (Finset.range n).sup fun i => (f i).val
  have hs (n) : test (s n) ∧ (s n).Lsc ∧ s n ≪ₚ P := by
    induction n with
    | zero =>
      dsimp only [s]
      rw [Finset.range_zero, Finset.sup_empty]
      exact Z₀.property
    | succ n ih =>
      dsimp only [s]
      rw [Finset.range_add_one, Finset.sup_insert]
      have hi := (f n).property
      exact ⟨ht.sup hi.1 ih.1, hi.2.1.sup ih.2.1, hi.2.2.sup_left ih.2.2⟩
  refine ⟨s, ⟨fun n => (hs n).2.1, fun n => (hs n).2.2, ?_, ?_⟩, fun n => (hs n).1⟩
  · exact fun i j hij => Finset.sup_mono (Finset.range_mono hij)
  intro z
  refine tendsto_order.mpr ⟨fun t hx => ?_, fun _ hx => .of_forall
    fun n => ((hs n).2.2.le z).trans_lt hx⟩
  rcases lt_or_ge t 0 with h | h
  · exact .of_forall (fun n => h.trans_le ((s n).nonneg _))
  obtain ⟨Q, hQ₁, hQ₂, hQ₃, hQ⟩ := ht.bump_below hl hx h
  have hi : (z,t) ∈ ⋃ q, U q :=
    mem_iUnion.mpr ⟨⟨Q, hQ₁, hQ₂, hQ₃⟩, hQ⟩
  rw [← he] at hi
  obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.mp hi
  obtain ⟨i, rfl⟩ : q ∈ range f := he' ▸ mem_insert_of_mem _ hq
  filter_upwards [eventually_gt_atTop i] with n hn
  have hle : (f i).val ≤ s n := Finset.le_sup (f := fun j => (f j).val)
    (Finset.mem_range.mpr hn)
  exact lt_of_lt_of_le hq' (hle z)

lemma dense (ht : Layerable test) : Dense {P | test P ∧ P.Lsc} := by
  intro P
  have hi : {Q : Profile G | Continuous Q} ⊆ closure {Q | test Q ∧ Q.Lsc} := by
    rintro Q (hQ : Continuous Q)
    obtain ⟨s, he, hs⟩ := ht.exhaust hQ.lowerSemicontinuous
    exact mem_closure_of_tendsto he.tendsto (.of_forall fun n => ⟨hs n, he.lsc n⟩)
  exact closure_minimal hi isClosed_closure (dense_continuous P)

end Layerable

lemma Lsc.exhaust (h : P.Lsc) : ∃ s, Exhausts s P :=
  (layerable_lsc.exhaust h).imp (fun _ => And.left)

end OAI.NumberTheory.BSD.RADCOM.Profile
