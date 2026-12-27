module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Echo.Collar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Count.Simplex

/-!
Cost of mixed rounds; final price estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Real
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

open Finset
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound
universe v u

variable {Y : Yard} {m : Finset ℝ} {i r : ℝ}
variable {A B : Pack Y} {z w : Tile Y} {f : ℝ}

/-- An incurred charge. In particular: large spine and tight budget. -/
structure Invoice (f : ℝ) (m : Finset ℝ) (A : Pack Y) (z : Tile Y) : Prop where
  admissible : ∃ k : Dial Y, k.Good f ∧ (k A).B = 10 * Y.n ∧ Key k false A z
  basic : Basic m A z
  mark : m.card ≤ 1
  charged : Y.n ≤ (spine m A z).card + 6

lemma invoice {k : Dial Y} (ok : k.OK f m) (paid : (Y.kit f).paid m k)
    (hz : z ∈ keys m k A false) (charged : Y.n ≤ (spine m A z).card + 6) :
    Invoice f m A z :=
  let ⟨q, b⟩ := (keys_mem ok.toGood).mp hz
  ⟨⟨k, ok.toGood, ((Dial.paid_measured ok paid).tight A).1, q⟩, b, paid.1, charged⟩

namespace Invoice
variable (h : Invoice f m A z)
include h

lemma record (h' : Invoice f m B w) (q : A.q = B.q)
    (e : ∀ i ∈ Y.V.erase A.r, z i = w i) :
    A = B ∧ z = w := by
  obtain ⟨k, g, _, p⟩ := h.admissible
  obtain ⟨k', g', _, p'⟩ := h'.admissible
  have : z = w := by
    apply Tile.ext; funext i
    by_cases hi : i ∈ Y.V
    · obtain rfl | ne := eq_or_ne i A.r
      · exact p.play.root.trans (Pack.r_eq q ▸ p'.play.root).symm
      · exact e i (mem_erase.mpr ⟨ne, hi⟩)
    exact (p.play.onV i hi).trans (p'.play.onV i hi).symm
  subst w
  exact ⟨p.play.eq_pack p'.play g g' q, rfl⟩

lemma cost : ∑ i ∈ Y.V.erase A.r, (z i).lev * Y.σ ≤ 10 * Y.n := by
  obtain ⟨_, _, b, p⟩ := h.admissible
  exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ =>
    mul_nonneg (Nat.cast_nonneg _) Y.σ_pos.le)).trans (p.play.budget.trans_eq b)

lemma many :
    Y.n ≤ #({i ∈ Y.V.erase A.r | (z i).lev ≠ 0}) + 8 := by
  obtain ⟨_, g, _, p⟩ := h.admissible
  let S := {i ∈ Y.V.erase A.r | (z i).lev ≠ 0}
  have sub : spine m A z ⊆ insert A.r (S ∪ m) := by
    intro i hi
    rw [mem_insert, mem_union]
    by_cases root : i = A.r
    · exact .inl root
    right
    rcases mem_spine.mp hi with (packed | mark) | ⟨v, pos⟩
    · have hi := mem_erase.mpr ⟨root, A.sub packed⟩
      exact .inl (mem_filter.mpr ⟨hi, packed_positive g p hi packed⟩)
    · exact .inr mark
    · exact .inl (mem_filter.mpr ⟨mem_erase.mpr ⟨root, v⟩, pos⟩)
  change _ ≤ #S + _
  have := (card_le_card sub).trans (card_insert_le ..)
  have := card_union_le S m
  have := h.charged
  have := h.mark
  omega

lemma late (hi : i ∈ Y.V.erase A.r) :
    tsupport (z i).inc ⊆ Set.Ici 0 := by
  obtain ⟨_, g, _, p⟩ := h.admissible
  exact fun _ u => (p.play.lag g hi (Stamp.hit_inc u)).1.le

lemma zero_layer (hi : i ∈ Y.V.erase A.r)
    (l : (z i).lev = 0) (off : i ∉ m) : z i = Y.last :=
  let ⟨_, g, _, p⟩ := h.admissible
  h.basic i ((optional g p hi).mp ⟨l, off⟩)

end Invoice

lemma slip_bound (k : ℕ) (S : Finset (Stamp Y))
    (occurs : ∀ u ∈ S, ∃ A z, Invoice f m A z ∧ i ∈ Y.V.erase A.r ∧ z i = u)
    (lev : ∀ u ∈ S, u.lev = k) :
    ∑ u ∈ S, slip m i u ≤ if k ≠ 0 then Y.σ / Y.b else 1 := by
  by_cases free : k = 0 ∧ i ∉ m
  · have sub : S ⊆ {Y.last} := by
      intro u hu
      obtain ⟨_, _, h, p, rfl⟩ := occurs u hu
      exact mem_singleton.mpr (h.zero_layer p ((lev _ hu).trans free.1) free.2)
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => slip_nn)).trans ?_
    simp [slip, Y.last_lev, free.1, free.2]
  · have eq : ∑ u ∈ S, slip m i u = (∑ u ∈ S, u.mass) / Y.b := by
      rw [sum_div]
      exact sum_congr rfl fun u hu => by simp only [slip, lev u hu, _root_.ite_eq_right free]
    rw [eq]
    have bound := Y.layer_mass lev fun u hu => by
      obtain ⟨_, _, h, p, rfl⟩ := occurs u hu
      exact h.late p
    refine (div_le_div_of_nonneg_right bound Y.b_pos.le).trans ?_
    by_cases e : k = 0 <;> simp [e, Y.b_pos.ne']

variable {S : Finset (Σ _ : Pack Y, Tile Y)}

/-- Count only once at each q, regardless of how many packs, and
allowing mixed parameters for different invoices. -/
lemma mass_slice (q : ℕ) (iq : ∀ x ∈ S, x.1.q = q)
    (inv : ∀ x ∈ S, Invoice f m x.1 x.2) :
    ∑ x ∈ S, mass m x.1 x.2 ≤ Count.sliceCost Y.n Y.b := by
  obtain e | ⟨y, hy⟩ := S.eq_empty_or_nonempty
  · rw [e, sum_empty]
    have := Y.b_pos
    unfold Count.sliceCost
    positivity
  let I := Y.V.erase y.1.r
  have leaves (x) (h : x ∈ S) : I = Y.V.erase x.1.r :=
    congrArg (Y.V.erase ·) (Pack.r_eq ((iq y hy).trans (iq x h).symm))
  convert Count.many Y.σ_pos Y.b_pos Y.n I (card_le_card (erase_subset ..))
    S (fun i x => x.2 i) Stamp.lev (slip m) ?_ ?_ ?_ (fun _ _ _ => slip_nn) ?_ using 1
  · exact sum_congr rfl fun x hx => by rw [leaves x hx]; rfl
  · intro x hx w hw h
    rw [leaves x hx] at h
    obtain ⟨a, b⟩ := (inv x hx).record (inv w hw) ((iq x hx).trans (iq w hw).symm) h
    exact Sigma.ext a (heq_of_eq b)
  · intro x hx
    rw [leaves x hx]
    exact (inv x hx).cost
  · intro x hx
    rw [leaves x hx]
    exact (inv x hx).many
  · intro i hi k R occ
    apply slip_bound (f := f)
    intro u hu
    obtain ⟨x, hx, e⟩ := occ u hu
    exact ⟨_, _, inv x hx, leaves x hx ▸ hi, e⟩

lemma mass_total (inv : ∀ x ∈ S, Invoice f m x.1 x.2) :
    ∑ x ∈ S, mass m x.1 x.2 ≤ (Y.n : ℝ)^2 * Count.sliceCost Y.n Y.b := by
  have maps : ∀ x ∈ S, x.1.q ∈ Ioc 0 (Y.n ^ 2) :=
    fun x _ => mem_Ioc.mpr ⟨x.1.q_pos, x.1.q_le⟩
  rw [← sum_fiberwise_of_maps_to maps]
  refine (sum_le_card_nsmul _ _ (Count.sliceCost Y.n Y.b) (fun q _ =>
    mass_slice q (fun _ h => (mem_filter.mp h).2)
      (fun x h => inv x (mem_filter.mp h).1))).trans ?_
  simp

lemma allows {C : Type*} [Category* C] [Abelian C] [PartialLength C]
    (a : Arena C (Y.fielding f)) {cost : ℝ}
    (h : a.volume * (Y.start f * f) * ((Y.n : ℝ)^2 * Count.sliceCost Y.n Y.b) ≤ cost) :
    Y.Allows f ((rack a).price Y.V) cost := by
  intro m k ok paid
  let L (A : Pack Y) := (keys m (k A) A false).filter
    (fun z => Y.n ≤ (spine m A z).card + 6)
  have inv : ∀ x ∈ univ.sigma L, Invoice f m x.1 x.2 := by
    intro x hx
    obtain ⟨j, r⟩ := mem_filter.mp (mem_sigma.mp hx).2
    exact invoice (ok x.1) (paid x.1) j r
  have hf : 1 ≤ f := a.basic.one_fee
  have nn := mul_nonneg a.basic.volume_pos.le
    (mul_nonneg (zero_le_one.trans (Y.start_one hf)) (zero_le_one.trans hf))
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_left (mass_total inv) nn).trans h)
  rw [mul_sum, sum_sigma]
  refine sum_congr rfl fun A _ => ?_
  unfold L
  rw [sum_filter]
  rfl

/-- Total mixed-round price fits the desired exponential budget, uniformly. -/
theorem price_uniform (P : Profile) (fee : Growth) :
    ∃ cost : Growth, ∀ Y : Yard, Y.toProfile = P → ∀ f : ℝ, f ≤ fee Y.n →
      ∀ {C : Type u} [Category.{v} C] [Abelian C] [PartialLength C]
        (a : Arena C (Y.fielding f)),
        Y.Allows f ((rack a).price Y.V)
          (cost Y.n * (10 * exp 1 / Y.b)^Y.n * a.volume) := by
  obtain ⟨s, hs⟩ := Sweep.start_uniform P fee
  refine ⟨s * fee * Growth.id^2 * Growth.const 9 * (Growth.id + 1)^8 * Growth.const ((1+P.b/10)^8),
    fun Y e f hf C _ _ _ a => allows a ?_⟩
  have n : 0 ≤ (Y.n : ℝ) := by positivity
  have b := Y.b_pos
  have slice : 0 ≤ Count.sliceCost Y.n Y.b := by unfold Count.sliceCost; positivity
  have unit := mul_le_mul (hs Y e f hf) hf
    (zero_le_one.trans a.basic.one_fee) (s.nonneg _)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left unit a.basic.volume_pos.le)
    (mul_nonneg (sq_nonneg _) slice)).trans ?_
  simp only [Growth.mul_apply, Growth.add_apply, Growth.one_apply, Growth.pow_apply,
    Growth.id_apply, Growth.const_apply, abs_of_nonneg (show (0:ℝ) ≤ 9 by norm_num),
    max_eq_right n, ← e, abs_of_nonneg (show 0 ≤ (1 + Y.b / 10)^8 by positivity),
    Count.sliceCost]
  apply le_of_eq
  rw [mul_comm _ a.volume]
  simp only [mul_assoc]

end Echo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
