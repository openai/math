module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Splits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.MDS.CornerMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Chart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-!
# Passive length identity on windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open Filter
open scoped Ac Topology

namespace Pane

open Langlands

variable {K : WordKit} {X H : Word} {a : Mat}

section
variable {Y : Word} {g : K.Height}
variable (W : Pane g) (f : X.Ar H) (k : Y.Ar H) (sep : ∀ i j, f i ≠ k j)
variable (x : (W.w X).dst.pred a)

def drift (b : (K.sys Y).pred Mat.one) : ℝ :=
  (W.w H).dst.len (W.extCyl f x ⊓ W.post k a b) - (W.w X).dst.len x * (K.sys Y).len b

theorem drift_bound (b) : |W.drift f k x b| ≤ (W.w X).dst.len x := by
  have t := (W.w H).dst.mono (inf_le_left (a := W.extCyl f x) (b := W.post k a b))
  rw [W.ext_len] at t
  rw [drift, abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_left ((K.sys Y).mono (le_top (a := b)))
      ((W.w X).dst.mono.nonneg x)
    rw [(K.sys Y).len_one, mul_one] at h
    linarith only [h, (W.w H).dst.mono.nonneg (W.extCyl f x ⊓ W.post k a b)]
  · exact (sub_le_self _ (mul_nonneg ((W.w X).dst.mono.nonneg x)
      ((K.sys Y).mono.nonneg b))).trans t

theorem drift_top : W.drift f k x ⊤ = 0 := by
  rw [drift, (K.sys Y).len_one, W.post_top, inf_top_eq, W.ext_len, mul_one, sub_self]

include sep

variable {b c d : (K.sys Y).pred Mat.one}
  (hb : g Y b = 0) (hc : g Y c = 0) (hd : g Y d = 0)
include hb hc

include hd in
private theorem add (e : IsCompl b d) (p : c ≤ d) :
    W.drift f k x (b ⊔ c) = W.drift f k x b + W.drift f k x c := by
  have dis := (W.post_compl (a := a) k hb hd e).disjoint
  have le := W.post_le (a := a) k p
  unfold drift
  rw [add_disj (e.disjoint.mono_right p), W.post_sup k hb hc,
    (W.splits f k sep hb hd e x).partial dis le,
    add_disj (dis.mono inf_le_right (inf_le_right.trans le))]
  ring

theorem cancel (e : IsCompl b c) : W.drift f k x b + W.drift f k x c = 0 := by
  rw [← W.add f k sep x hb hc hc e le_rfl, e.sup_eq_top, drift_top]

include hd in
theorem drift_add (h : Disjoint b c) (e : IsCompl (b ⊔ c) d) :
    W.drift f k x (b ⊔ c) = W.drift f k x b + W.drift f k x c := by
  rw [sup_comm b c] at e
  exact W.add f k sep x hb hc (flat_add hd hc)
    (h.symm.isCompl_sup_left_of_isCompl_sup_right e.symm).symm le_sup_right

end

open Set Langlands.TimeGroup Station
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι]

variable [NoMinOrder ι] [T2Space G]
variable {A : Station G ι K} {j : ι} (W : Pane (A.gauge j)) (h : A.MDS)
variable (f : X.Ar H) {n : ℕ} (k : (stationWord n).Ar H) (sep : ∀ i j, f i ≠ k j)
variable (x : (W.w X).dst.pred a)

include h sep

local notation "size" => stationSize n
local notation "slot" => A.slot n
local notation "cost" => A.gauge j (stationWord n)
local notation "dr" => W.drift f k x

private theorem twice_small (p : MP G ι) (hp : cost (slot p) = 0)
    (s : p.mass + p.mass ≤ size) :
    ∃ q : MP G ι, cost (slot q) = 0 ∧ q.mass ≤ size ∧
      dr (slot q) = dr (slot p) + dr (slot p) := by
  obtain ⟨r, e, m, t, _⟩ := Station.MDS.reserve j p p (MP.mass_nonneg p)
  have hr := h.flat n j r e
  obtain ⟨z, hz, cz, cz'⟩ := h.complement n j p r m.symm
    ((le_add_of_nonneg_right (MP.mass_nonneg p)).trans s)

  have eq : dr (slot p) = dr (slot r) := by
    exact add_right_cancel ((W.cancel f k sep x hp hz cz).trans
      (W.cancel f k sep x hr hz cz').symm)
  have m' : p.mass + r.mass ≤ size := by rwa [m]
  have big : (p + r).mass ≤ size := by rwa [MP.mass_add]
  obtain ⟨w, hw, cw, _⟩ := h.complement n j (p + r) (p + r) rfl big
  have add : slot (p + r) = slot p ⊔ slot r := by rw [t, h.sup]
  refine ⟨p + r, add.symm ▸ flat_add hp hr, big, ?_⟩
  rw [add] at cw ⊢
  rw [W.drift_add f k sep x hp hr hw (h.disj n t m') cw, eq]

private theorem twice (p : MP G ι) (hp : cost (slot p) = 0) (s : p.mass ≤ size) :
    ∃ q : MP G ι, cost (slot q) = 0 ∧ q.mass ≤ size ∧
      |dr (slot q)| = 2 * |dr (slot p)| := by
  by_cases small : p.mass + p.mass ≤ size
  · obtain ⟨q, a, b, c⟩ := W.twice_small h f k sep x p hp small
    exact ⟨q, a, b, by rw [c, ← two_mul, abs_mul, abs_of_pos zero_lt_two]⟩
  obtain ⟨r, e, m, t, _⟩ := Station.MDS.reserve j p p (sub_nonneg.mpr s)
  have hr := h.flat n j r e
  have mr : p.mass + r.mass = size := by rw [m, add_sub_cancel]
  have c : IsCompl (slot p) (slot r) := by
    refine ⟨h.disj n t mr.le, ?_⟩
    rw [codisjoint_iff, ← h.sup, ← t, h.full n ((MP.mass_add ..).trans mr)]
  obtain ⟨q, a, b, u⟩ := W.twice_small h f k sep x r hr (by linarith only [small, mr])
  exact ⟨q, a, b, by rw [u, ← two_mul, abs_mul, abs_of_pos zero_lt_two,
    eq_neg_of_add_eq_zero_left (W.cancel f k sep x hp hr c), abs_neg]⟩

private theorem zero_small (p : MP G ι) (hp : cost (slot p) = 0) (s : p.mass ≤ size) :
    dr (slot p) = 0 := by
  let E : Set ℝ := {z | ∃ q : MP G ι, cost (slot q) = 0 ∧ q.mass ≤ size ∧ |dr (slot q)| = z}
  have pE : |dr (slot p)| ∈ E := ⟨p, hp, s, rfl⟩
  have b : BddAbove E := by
    refine ⟨(W.w X).dst.len x, ?_⟩
    rintro _ ⟨q, _, _, rfl⟩
    exact W.drift_bound ..
  have v : sSup E ≤ sSup E / 2 := by
    apply csSup_le ⟨_, pE⟩
    rintro _ ⟨q, a, c, rfl⟩
    have t : 2 * |dr (slot q)| ∈ E := W.twice h f k sep x q a c
    linarith only [le_csSup b t]
  exact abs_nonpos_iff.mp (by linarith only [v, le_csSup b pE])

theorem zero_drift (p : MP G ι) (hp : cost (slot p) = 0) :
    dr (slot p) = 0 := by
  rcases le_total p.mass size with s|s
  · exact W.zero_small h f k sep x p hp s
  suffices slot p = ⊤ by rw [this, W.drift_top]
  apply (K.sys _).strict.eq_of_le le_top
  refine le_of_mul_le_mul_left ?_ (stationSize_pos n)
  rw [(K.sys _).len_one, h.len, mul_one, min_eq_left s]

end Pane

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
