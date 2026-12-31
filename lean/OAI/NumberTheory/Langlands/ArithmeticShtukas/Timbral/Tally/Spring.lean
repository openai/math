module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally.Lineups
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trammel

/-! Quantitative transfer in one year. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally

open LatticeModifications Capsule Filter

private lemma select {I Y : Type} (U : UFrame I) (P : I → Pannier Y → Prop)
    {p c : ℝ} (hp : 0 < p) (h : ∀ᶠ i in U.f, ∃ b, P i b ∧ b.n*p ≤ c) :
    ∃ b : Pannier (I → Y), ∀ᶠ i in U.f, P i (b.map (· i)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (c/p)
  have pick : ∃ n : Fin m, ∀ᶠ i in U.f, ∃ x, P i ⟨n,x⟩ := by
    by_contra hh
    have bad : ∀ᶠ i in U.f, ∀ n : Fin m, ¬∃ x, P i ⟨n,x⟩ :=
      eventually_all.mpr fun n => U.ultra.eventually_not.mpr (not_exists.mp hh n)
    obtain ⟨i,⟨b,hb,cost⟩,bad⟩ := (h.and bad).exists
    exact bad ⟨b.n,by exact_mod_cast ((le_div_iff₀ hp).mpr cost).trans_lt hm⟩ ⟨b.x,hb⟩
  obtain ⟨n,h⟩ := pick
  have : Nonempty (Fin n.val → Y) := by
    obtain ⟨_,x,_⟩ := h.exists
    exact ⟨x⟩
  rw [U.eventually_exists] at h
  obtain ⟨x,hx⟩ := h
  exact ⟨⟨n,fun j i => x i j⟩,hx⟩

private lemma lost {n : ℕ} {r δ p d B : ℝ} (hr : r ≤ δ*p) (hδ : 0 < δ)
    (h : n*p ≤ B*d) : n*r ≤ δ*B*d := by
  calc
    _ ≤ n * (δ*p) := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_left_comm, mul_assoc]; exact mul_le_mul_of_nonneg_left h hδ.le

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac
open Capsule
open Ordinary

structure Fair (a : t.Tally l y) (ε δ P D : ℝ) : Prop extends a.OK ε where
  slack : 0 < δ
  mass : 0 < P
  unit : 0 < D
  cost : a.loss ε ≤ δ*P

namespace Fair

variable {a : t.Tally l y} {ε δ P D : ℝ} (s : a.Fair ε δ P D) {m : Cabin} {C r : ℝ}
include s

lemma ascend (z : a.v.a.Ends m.J)
    (h : ∀ᶠ j in m.V.f, Wins P D C r (a.raw (a.v.inc (z j)))) :
    Wins P D C (r-δ*C) (a.lineup m) := by
  obtain ⟨b,hb⟩ := select m.V
    (fun i (b : Pannier a.Seat) =>
      b.Good P D C a.Listens ∧ r*D ≤ a.receipt b (a.v.inc (z i)))
    s.mass (c := C*D) <| by
      filter_upwards [h] with i hi
      obtain ⟨b,g,r⟩ := wins_image.mp hi
      exact ⟨b,⟨g,r⟩,g.2⟩
  have buy : a.Bought (m := m) b := fun j =>
    (a.takes_iff m _).mpr (hb.mono fun _ h => h.1.1 j)
  have spend : b.n * P ≤ C * D := by
    obtain ⟨_,g,_⟩ := hb.exists
    exact g.2
  have coll : r*D ≤ a.collected (m := m) a.v.inside b z :=
    ge_of_tendsto (a.receipt_lim (m := m) a.v.inside b z) (hb.mono fun _ h => h.2)
  refine wins_image.mpr ⟨b,⟨buy,spend⟩,?_⟩
  change _ ≤ a.invoice (m := m) a.v.inside b
  rw [sub_mul]
  exact sub_le_comm.mp ((sub_le_sub_right coll _).trans
    ((s.toOK.lower a.v.inside (m := m) (b := b) buy z).trans (lost s.cost s.slack spend)))

lemma descend {R : Vesper.Rack p} (hr : R.Latches ε) (hc : 0 < C)
    (h : Wins P D C r (a.lineup m)) :
    ∃ z : a.v.a.Ends m.J, (∀ᶠ j in m.V.f, (z j).val ∈ R.set a.v.a a.v.b) ∧
      ∀ᶠ j in m.V.f, Wins P D C (r-5*(δ*C)) (a.raw (a.v.inc (z j))) := by
  obtain ⟨b,⟨buy,spend⟩,fee⟩ := wins_image.mp h
  obtain ⟨z,hz,cmp⟩ := s.toOK.trapped (m := m) (b := b) buy hr s.glitter.bound
  have strict : (r-5*(δ*C))*D < a.collected (m := m) a.v.inside b z := by
    change _ ≤ a.invoice (m := m) a.v.inside b at fee
    linarith only [fee,cmp,lost s.cost s.slack spend,mul_pos (mul_pos s.slack hc) s.unit]
  have listens : ∀ᶠ i in m.V.f, ∀ j, a.Listens (b.x j i) :=
    eventually_all.mpr fun j => (a.takes_iff _ _).mp (buy j)
  refine ⟨z,hz,?_⟩
  filter_upwards [listens,a.receipt_lim (m := m) a.v.inside b z (lt_mem_nhds strict)] with i hi e
  exact wins_image.mpr ⟨a.openAt b i,⟨hi,spend⟩,le_of_lt e⟩

end Fair
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally
