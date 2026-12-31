module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Transfer
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Making calibrated scalar arrows, simultaneously in two performances

First realize the numerical deficiency of incidence as cost of a
rectangular arrow (using charts); then compress to square and
normalize the source using a whisker of reciprocal rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

section
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} (G : Stock K S)

theorem rank_unit : G.rank (tUnit K) = 1 := G.port.rank_unit

theorem rank_tensor (X Y : K) : G.rank (X ⊗ₒ Y) = G.rank X * G.rank Y :=
  G.port.rank_tensor ..

end

namespace Performance

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}
  [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F} (π : Performance P w)

variable [G.Sound] {a b ε : ℝ}

theorem deficiency {p q : Sb (G.F X)} (c : P.Column p) (r : P.Row q) (d) :
    π.cost (c.e ≫ₐ r.d) d =
      (len B.C).sb (w.cut d p) - (len B.C).sb (w.cut d p ⊓ w.cut d q) := by
  rw [cost, eval_seq, ← π.column c, ← π.row r, eq_sub_iff_add_eq]
  exact (len B.C).rk_seq_add ..

variable [H.Sound]

theorem square (h : P.Charted) (f : P.arr X Y) :
    ∃ g : P.arr X X, ∀ {B : Cloud} {F : TFun K B.N} {w : Weather G H B F}
      (π : Performance P w) d, π.cost g d = π.cost f d := by
  obtain ⟨c⟩ := h.column (P.ink.map f).range
  have hr : G.rank c.R ≤ G.rank X := by
    rw [← c.len_range, ← G.len_eq]
    exact (len G.C).rk_le_src _
  obtain ⟨i, hi⟩ := P.embed hr
  refine ⟨(f ≫ₐ c.b) ≫ₐ i, fun π d => ?_⟩
  rw [cost_seq_split _ _ hi, ← cost_seq_split _ _ (show c.e.SplitMono from ⟨_, c.split⟩),
    Mor.seq_assoc, c.project f le_rfl]

theorem scalar (h : P.Charted) (f : P.arr X Y) (hx : 0 < G.rank X) :
    ∃ g : P.arr (tUnit K) (tUnit K),
      ∀ {B : Cloud} {F : TFun K B.N} {w : Weather G H B F}
        (π : Performance P w) d, π.cost g d = π.cost f d / G.rank X := by
  obtain ⟨j, hj⟩ := square h f
  obtain ⟨Z, hz⟩ := Stock.Sound.avail (W := G) _ (inv_nonneg.mpr hx.le)
  have e : G.rank (tUnit K) = G.rank (X ⊗ₒ Z) := by
    rw [rank_unit, rank_tensor, hz, mul_inv_cancel₀ hx.ne']
  obtain ⟨i⟩ := P.iso e
  refine ⟨i.hom ≫ₐ P.A.wr j Z ≫ₐ i.symm.hom, fun π d => ?_⟩
  rw [cost_iso_seq, cost_seq_iso, cost_wr, hj, hz, div_eq_mul_inv]

def Calibrated (f : P.arr (tUnit K) (tUnit K)) (a b ε : ℝ) : Prop :=
  π.cost f a = 0 ∧ b-a-ε ≤ π.cost f b

theorem exists_calibrated (h : P.Charted) {p q : Sb (G.F X)} (hp : 0 < (len G.C).sb p)
    (a b ε : ℝ) :
    ∃ f : P.arr (tUnit K) (tUnit K),
      ∀ {B : Cloud} {F : TFun K B.N} {w : Weather G H B F}
        (π : Performance P w), w.Caliber p q a b ε → π.Calibrated f a b ε := by
  obtain ⟨c⟩ := h.column p
  obtain ⟨r⟩ := h.row q
  rw [c.len_range] at hp
  obtain ⟨f, hf⟩ := scalar h (c.e ≫ₐ r.d) hp
  refine ⟨f, fun π hcal => ⟨?_, ?_⟩⟩
  · rw [hf, deficiency, inf_eq_left.mpr hcal.1, sub_self, zero_div]
  · rw [hf, deficiency, le_div_iff₀ hp, ← c.len_range]
    exact hcal.2

theorem calibrated_pair {B' : Cloud} {F' : TFun K B'.N} {w' : Weather G H B' F'}
    (π' : Performance P w') (h : P.Charted) (cal : w.Vouched w')
    (ha : 0 < a) (hab : a < b) (he : 0 < ε) :
    ∃ f : P.arr (tUnit K) (tUnit K), π.Calibrated f a b ε ∧ π'.Calibrated f a b ε := by
  obtain ⟨_, p, q, hp, h₁, h₂⟩ := cal ha hab he
  obtain ⟨f, hf⟩ := exists_calibrated (q := q) h hp a b ε
  exact ⟨f, hf π h₁, hf π' h₂⟩

end Performance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
