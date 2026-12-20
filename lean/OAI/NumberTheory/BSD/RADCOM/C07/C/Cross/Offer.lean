module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Pay
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Access
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Tensor
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Charge

/-!
# Pricing nodes

An offer supplies access (on specified tiles) with bounded charge.
Transport pair-link offers through the tensor product with passive wires.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open scoped Quaternion
open Sheet MeasureTheory Filter

variable [EvalTheory] {T : Tower} {W : Coh} [W.Strict] [W.C.Linear KB] {J : Type}
    {v : W.Place} {ω : v.Ev} {d : ℝ} {Y : Tests T W.C} {c : Widths}

namespace Wire

section
variable (X : Wire T W.C J) (d : ℝ) (ω : v.Ev) (Y : Tests T W.C)
  (S : Finset ℕ) (b : ℚ) (c : Widths)

/-- A single node offer. -/
def Offer (D : Set Tile) (row : QRow ℕ) (fee : ℝ) : Prop :=
  ∃ M : Cable T W.C, M.Sound (v.Flat d) S b ∧ X.Via b D (Wire.all M) ∧
    M.charge ω.len Y S b c row ≤ fee

/-- A family of cheap offers at a given marginal, with fixed constants. -/
def Cheap (j : Fin 4) (row : ℍ → QRow ℕ) : Prop :=
  ∃ μ : Measure ℍ, IsFiniteMeasure μ ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ ⦃M : Mask⦄, MeasurableSet M → ∀ q ∈ qRatH, ∀ ε : ℝ, 0 < ε →
      (∀ t ∈ M, dist q t ≤ ε) →
      X.Offer d ω Y S b c {m | (m j).1 = M} (row q) (K * μ.real M * ε^2)
end

theorem offers_of_linked {y z : ℕ} {L : Shuttle T W.C J} {H : Rail T W.C J}
    {π : Masks → Mask} (link : Linked d ω Y y z L H π)
    (l : L.Valid d ω y) (h : H.Valid d ω z) (j : Fin 4)
    {P : Tile → Masks} (hp : ∀ m, Borel (P m))
    (hj : ∀ m : Tile, π (P m) = (m j).1) :
    ∀ᶠ b in atTop, ∀ c, Above b c →
      (l.wire hp * h.wire).Cheap d ω Y {y,z} b c j (pairRow y z) := by
  filter_upwards [eventually_ge_atTop (1:ℚ), link] with b hb hk
  obtain ⟨port,valid,cost,factor⟩ := hk
  intro c hc
  obtain ⟨μ,hμ,K,hK,bound⟩ := cost.bound hc
  refine ⟨μ,hμ,K,hK,?_⟩
  intro M hM q hq ε he near
  refine ⟨_, (valid M hM).tgt, (Via.node hb).mpr ⟨_, (valid M hM).q, ?_⟩, bound hM q hq ε he near⟩
  intro c' hc' m hm k
  have hm' : π (P m) = M := (hj m).trans hm
  rw [← hm']
  exact factor hc' (hp m) k

variable {X Z U : Wire T W.C J} {S R : Finset ℕ} {b : ℚ}
variable (e : Engine d ω Y) (hb : 1 ≤ b) (hc : Above b c)
include e hb hc

private lemma factor_nonneg (z : Z.Sound v d R) :
    0 ≤ ω.len.obj (Z.src.obj c) / d :=
  div_nonneg (ω.len.nonneg (ω.local_full ⟨_, (z.src.all (hc.mono hb)).killed⟩)) e.pos.le

variable [EvalFlatTheory] [Pen.Laws] [T.Laws] [W.C.Compatible KB]

theorem Offer.transport {D r fee} (h : X.Offer d ω Y S b c D r fee)
    (z : Z.Sound v d R) (hd : Disjoint S R)
    (reord : U.Via b D (X * Z)) (cols : r.Cols S) :
    U.Offer d ω Y (S ∪ R) b c D r (fee * (ω.len.obj (Z.src.obj c) / d)) := by
  obtain ⟨M,hM,enc,cost⟩ := h
  have hz := z.src.mono hb
  refine ⟨_, hM.mul hz e.pos.le hd, reord.trans enc.add_spectator, ?_⟩
  rw [e.charge_mul hM hz hd hc cols]
  exact mul_le_mul_of_nonneg_right cost (factor_nonneg e hb hc z)

theorem Cheap.transport {j y z} (h : X.Cheap d ω Y {y,z} b c j (pairRow y z))
    (hz : Z.Sound v d R)
    (reord : ∀ D, U.Via b D (X * Z))
    (hd : Disjoint {y,z} R) (eq : {y,z} ∪ R = S) :
    U.Cheap d ω Y S b c j (pairRow y z) := by
  subst S
  obtain ⟨μ,hμ,K,hK,bound⟩ := h
  refine ⟨μ,hμ,_, mul_nonneg hK (factor_nonneg e hb hc hz), ?_⟩
  intro M hM q hq ε he near
  rw [mul_right_comm K, mul_right_comm _ (_ / d)]
  exact (bound hM q hq ε he near).transport e hb hc hz hd (reord _)
    (pairLabel (by simp) (by simp) hq).cols

end Wire

/-- All edge offers on one large tail, at a given baseline width. -/
structure Quotes (X : Wire T W.C J) (d : ℝ) (ω : v.Ev) (Y : Tests T W.C)
    (x : Axes) (a p : ℤ) (b : ℚ) (c : Widths) : Prop where
  pair (j) : X.Cheap d ω Y x.supp b c j (x.beam j)
  bar : X.Offer d ω Y x.supp b c Set.univ (x.bar a p) 0

namespace Bench.Valid

variable [EvalFlatTheory] [Pen.Laws] [T.Laws] [W.C.Compatible KB]
variable {F : Bench T W.C J} (h : F.Valid d ω)
    (e : Engine d ω Y) {a p : ℤ} (links : F.Links d ω Y a p)
include h e links

open Wire

private theorem bar :
    ∀ᶠ b in atTop, ∀ c, Above b c →
      h.wire.Offer d ω Y F.x.supp b c Set.univ (F.x.bar a p) 0 := by
  filter_upwards [eventually_ge_atTop (1:ℚ), links.abc] with b hb hk
  obtain ⟨P,hP,good⟩ := hk
  intro c hc
  have offer : (h.a.wire * h.b.wire * h.c.wire).Offer d ω Y
      {F.x.z0,F.x.z1,F.x.z2} b c Set.univ (F.x.bar a p) 0 := by
    exact ⟨_, hP.tgt, (Via.node hb).mpr ⟨_, hP.q, fun _ hc' _ _ j => (good hc').2 j⟩, (good hc).1.le⟩
  have hn := h.axes.nodup
  simp at hn
  have z := (h.left.sound Tile.bleft).mul (h.right.sound Tile.bright) e.pos.le (by simp; grind only)
  have eq : F.x.supp = {F.x.z0,F.x.z1,F.x.z2} ∪ ({F.x.y} ∪ {F.x.w}) := by
    ext; simp only [Axes.supp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
  rw [eq]
  simpa only [wire, zero_mul] using
    offer.transport e hb hc z (by simp; grind only) Via.swap
      (tripleLabel (by simp) (by simp) (by simp)).cols

theorem quotes :
    ∀ᶠ b in atTop, ∀ c, Above b c → Quotes h.wire d ω Y F.x a p b c := by
  have la := offers_of_linked links.la h.left h.a 0 Tile.bleft (fun _ => rfl)
  have lb := offers_of_linked links.lb h.left h.b 1 Tile.bleft (fun _ => rfl)
  have rb := offers_of_linked links.rb h.right h.b 2 Tile.bright (fun _ => rfl)
  have rc := offers_of_linked links.rc h.right h.c 3 Tile.bright (fun _ => rfl)
  filter_upwards [eventually_ge_atTop (1:ℚ), la, lb, rb, rc, bar h e links]
    with b hb la lb rb rc bar
  intro c hc
  refine ⟨?_, bar c hc⟩
  have l := h.left.sound Tile.bleft
  have r := h.right.sound Tile.bright
  have A := h.a.sound
  have B := h.b.sound
  have C := h.c.sound
  have d0 := e.pos.le
  have hn := h.axes.nodup
  simp at hn
  intro j
  fin_cases j
  · refine (la c hc).transport e hb hc (r.mul (B.mul C d0 ?_) d0 ?_)
      (fun _ => Via.arrange Via.refl Via.assoc) ?_ (by clear * -; ext; simp [Axes.supp]; grind only)
    all_goals clear * - hn; simp; grind only
  · refine (lb c hc).transport e hb hc (r.mul (A.mul C d0 ?_) d0 ?_)
      (fun _ => Via.arrange Via.refl Via.middle) ?_ (by clear * -; ext; simp [Axes.supp]; grind only)
    all_goals clear * - hn; simp; grind only
  · refine (rb c hc).transport e hb hc (l.mul (A.mul C d0 ?_) d0 ?_)
      (fun _ => Via.arrange Via.swap Via.middle) ?_ (by clear * -; ext; simp [Axes.supp]; grind only)
    all_goals clear * - hn; simp; grind only
  · refine (rc c hc).transport e hb hc (l.mul (A.mul B d0 ?_) d0 ?_)
      (fun _ => Via.arrange Via.swap Via.swap) ?_ (by clear * -; ext; simp [Axes.supp]; grind only)
    all_goals clear * - hn; simp; grind only

end Bench.Valid
end OAI.NumberTheory.BSD.RADCOM.Braid
