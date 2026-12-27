module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationShard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeOps

/-!
# Sector bandwidth

For insertion tests, inserted leaves at a station must be
charged on the trimmed part: colours in the seat subgroup. We give
the factor (the index), hence a standard bandwidth. Also a general
cost criterion used for the mixed sectors in geometric Shapiro.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Stars P4

variable {n : Node}

namespace ShardTint

/-- Cost condition on a tint, for single-profile spokes. -/
def Cost (t : ShardTint n) (k : ℝ) : Prop :=
  0 < k ∧ ∀ q : Window, Spoke.mass (fun _ => q) ≤ Spoke.mass (t.trim (fun _ => q)) * k

lemma Cost.mul_mono {t : ShardTint n} {k k' : ℝ} (h : t.Cost k) (e : k ≤ k') : t.Cost k' :=
  ⟨h.1.trans_le e, fun q => (h.2 q).trans <|
    mul_le_mul_of_nonneg_left e (Spoke.mass_nonneg _)⟩

lemma cost_all : (all n).Cost 1 := ⟨zero_lt_one, fun _ => by simp⟩

variable (t : ShardTint n)

lemma mass_trim_uniform {I : Type*} [Finite I] (u : I → G)
    (h : ∀ g, ∃! i, t.ok (u i * g)) (q : Window) :
    Spoke.mass (t.trim (fun _ => q)) * Nat.card I = Spoke.mass (fun _ => q) := by
  classical
  let := Fintype.ofFinite I
  let p : Spoke := t.trim (fun _ => q)
  obtain ⟨F,hF⟩ := lc_level t.hue.lc
  have hp : p.AtLevel F := by
    intro g g' e
    unfold p
    by_cases ok : t.ok g
    · rw [trim_pos _ ok, trim_pos _ ((hF e) ▸ ok)]
    · rw [trim_neg _ ok, trim_neg _ ((hF e) ▸ ok)]
  let f : F.G → ℝ := fun γ => (p.down F γ).mass
  have e (γ : F.G) : ∑ i, f (F.res (u i) * γ) = q.mass := by
    obtain ⟨g,rfl⟩ := F.surjective_res γ
    simp only [f, ← map_mul, hp.down_res]
    obtain ⟨i,hi,he⟩ := h g
    change t.ok _ at hi
    unfold p
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), trim_pos _ hi]
    intro j _ ne
    rw [trim_neg _ (show ¬t.ok _ from fun a => ne (he _ a)), Window.mass_zero]
  rw [Spoke.mass_uniform, hp.mass_formula, div_mul_eq_mul_div, div_eq_iff]
  · calc
      _ = ∑ _i : I, ∑ γ, f γ := by simp [f, Nat.card_eq_fintype_card, mul_comm]
      _ = ∑ i : I, ∑ γ, f (F.res (u i) * γ) :=
        Finset.sum_congr rfl fun i _ => (Equiv.sum_comp (Equiv.mulLeft _) f).symm
      _ = _ := by rw [Finset.sum_comm]; simp [e, Nat.card_eq_fintype_card, mul_comm]
  · rw [Nat.card_eq_fintype_card]; positivity

lemma cost {I : Type*} [Finite I] (u : I → G)
    (h : ∀ g, ∃! i, t.ok (u i * g)) : t.Cost (Nat.card I) := by
  have : Nonempty I := ⟨(h 1).exists.choose⟩
  exact ⟨Nat.cast_pos.mpr Nat.card_pos, fun q => (t.mass_trim_uniform u h q).ge⟩

end ShardTint

lemma plump_trimInsertion {live : Set ℝ} {J : Finset ℝ}
    (e : Insertion (n.Ok live) J)
    (t : ℝ → ShardTint n) {k : ℝ} {bw : ℝ → ℝ} {ℓ : ℝ}
    (ht : ∀ i ∈ J, (t i).Cost k)
    (he : e.Large ℓ (fun i => bw i * k)) :
    Plump bw (trimInsertion e t) := by
  intro i hi
  have h : bw i * k < Spoke.mass (e.w i) := Plump.of_Large he i hi
  change bw i < Spoke.mass ((t i).trim (e.w i))
  have w : e.w i = fun _ => e.w i 1 := funext fun _ => (he i hi).2 _ _
  rw [w] at h ⊢
  exact (mul_lt_mul_iff_of_pos_right (ht i hi).1).mp (h.trans_le ((ht i hi).2 _))

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q} (s : Seat n ι)

lemma tint_cost : s.tint.Cost s.K.index := by
  rw [Subgroup.index_eq_card]
  have : Finite (G ⧸ s.K) := s.K.quotient_finite_of_isOpen s.isOpen
  refine s.tint.cost (fun i => i.out⁻¹) ?_
  intro g
  have iff (i : G ⧸ s.K) : s.tint.ok (i.out⁻¹ * g) ↔ i = g :=
    QuotientGroup.eq.symm.trans (by rw [QuotientGroup.out_eq'])
  exact ⟨g,(iff g).mpr rfl,fun i => (iff i).mp⟩

lemma trim_full (hs : s.K = ⊤) (w : Spoke) : s.tint.trim w = w :=
  funext fun _ => s.tint.trim_pos (by change _ ∈ s.K; rw [hs]; trivial) _

end Seat

namespace Station

variable {C : Type*} [Category* C] [Abelian C] {live : Set ℝ}
    (X : Station n) (P : Venue live C n)
    (hs : Subdivision (P.plain X.A))
    {bw : ℝ → ℝ} (hp : PlumpTest (P.plain X.A) bw)

include hs hp

lemma insert_trim (ℓ : ℝ) :
    AcyclicInsert (X.transport.system P) ℓ (fun i => bw i * X.seat.K.index) :=
  fun _ e he m hm => X.exactAt_of_trim P hs e m <|
    hp _ (plump_trimInsertion e _ (fun _ _ => X.seat.tint_cost) he) m hm

lemma plump_trim (hx : X.seat.K = ⊤) :
    PlumpTest (X.transport.system P) bw :=
  fun _ e he m hm => X.exactAt_of_trim P hs e m <|
    hp _ (fun i hi => by
      change _ < Spoke.mass (X.seat.tint.trim (e.w i))
      rw [X.seat.trim_full hx]
      exact he i hi) m hm

end Station

namespace Transport

/-- Partition by base summands, uniformly bounded tint costs. -/
def Sharded (X : Transport n) (k : ℝ) : Prop :=
  ∀ (B : Finset ℝ) r, r ∈ B →
    ∃ (I : Type) (_ : Fintype I) (d : I → X.Shard B r),
      (∀ x, ∑ i, (d i).d x = X.turn B r r x) ∧
      ∀ i j, ((d i).t j).Cost k

lemma Sharded.insert {C : Type*} [Category* C] [Abelian C] {live : Set ℝ}
    {X : Transport n} {k : ℝ} (h : X.Sharded k) (P : Venue live C n)
    (hs : Subdivision (P.plain X.A))
    {bw : ℝ → ℝ} (hp : PlumpTest (P.plain X.A) bw)
    (ℓ : ℝ) :
    AcyclicInsert (X.system P) ℓ (fun i => bw i * k) := by
  intro J e he m hm
  obtain ⟨I,f,d,hd,hc⟩ := h _ _ e.base.root_mem
  exact X.exactAt_of_shards P e d hd m hs fun i =>
    hp _ (plump_trimInsertion e _ (fun j _ => hc i j) he) m hm

end Transport

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
