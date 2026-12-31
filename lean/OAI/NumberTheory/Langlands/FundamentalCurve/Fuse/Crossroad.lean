module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Road
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Square pullback on B-radices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}

lemma square_lift {S H K T U : R.C}
    {i : Mor S H} {j : Mor S K} {f : Mor H T} {g : Mor K T}
    (sq : Tile i g j f) (hi : i.Monic) (hf : f.Monic) (hg : g.Monic)
    (he : f.range ⊔ g.range = ⊤) (hr : R.rk S = R.rk T)
    (hd : R.deg S + R.deg T = R.deg H + R.deg K)
    {x : Mor U H} {y : Mor U K} (h : Tile x g y f) :
    ∃ a, a ≫ₐ i = x := by
  have mo := hi.seq hf
  have eq : (i ≫ₐ f).range = f.range ⊓ g.range := by
    have le := le_inf (i.range_seq_le f) (sq.eq.symm ▸ j.range_seq_le g)
    apply R.eq_of_le_of_deg le
    · refine le_antisymm (R.rk_mono le) ?_
      rw [R.rk_range_of_monic mo,hr]
      exact R.rk_le _
    · have e := R.deg_sup_add_deg_inf f.range g.range
      rw [he,R.deg_top,R.deg_range_of_monic hf,R.deg_range_of_monic hg] at e
      rw [R.deg_range_of_monic mo]
      linarith only [hd,e]
  have le : (x ≫ₐ f).range ≤ (i ≫ₐ f).range := by
    rw [eq]
    exact le_inf (Mor.range_seq_le ..) (by rw [h.eq]; exact Mor.range_seq_le ..)
  obtain ⟨a,h⟩ := mo.exists_lift _ le
  exact ⟨a,hf.cancel.mp (by rw [Mor.seq_assoc,h])⟩

variable {A B : Tape P L} {D E : Box L}

open Jet

namespace Pad

variable [Ambient R] (ha : Pad A)
include ha
variable (hb : Pad B)
include hb
local notation:max "Sh" => sheet A B
local notation:max "Q₀" => Q A B D
local notation:max "ep" => q A B D
local notation:max "J" => wall A B D
local notation:max "r₀" => m B D

local notation:max "ra" => radA A B D
local notation:max "rb" => radB A B D
local notation:max "mx" => mix A B D
local notation:max "mw" => mixWide A B D
local notation:max "S" X:arg u:arg => Bundle.obj (A.S X u)
local notation:max "T" v:arg => Bundle.obj (B.T v)
local notation:max "SZ" Z:arg v:arg => Bundle.obj (B.S Z v)

variable {r : Nat.Primes} {z : ℝ}

omit ha in
lemma jointly_rT (ne : p ≠ r) (hv : 0 ≤ v) (hw : v ≤ w) (hz : z = 2*w-v) :
    (B.radT p w z).range ⊔ (B.radT r w z).range = ⊤ := by
  have hz' : w ≤ z := by linarith
  have hd := hb.valid.twoPrime (hb.use p) (hb.use r) ne (hv.trans hw)
    (sub_nonneg.mpr hz') (show w+(z-w) = z by ring)
  apply top_unique
  calc ⊤ = _ := hd.epic.range.symm
       _ ≤ _ := by
        rw [bip.range_desc, ← hb.valid.radT_trans (hb.use r) (sub_nonneg.mpr hz') (by linarith) hz']
        exact sup_le_sup le_rfl (Mor.range_seq_le ..)

lemma jointly (ne : p ≠ r) (X u) (hv : D.mass < v) (hw : v ≤ w) (hz : z = 2*w-v) :
    (rb p X u w z).range ⊔ (rb r X u w z).range = ⊤ := by
  have wz : w ≤ z := by linarith
  have right := (R.exact_right (S X u)).rightExact
  have sup : (B.radT p w z ▷ₐ S X u).range ⊔ (B.radT r w z ▷ₐ S X u).range = ⊤ := by
    change ((tRight _).map _).range ⊔ ((tRight _).map _).range = _
    rw [← right.sub_range, ← right.sub_range, ← right.sub_sup,
      hb.jointly_rT ne (D.mass_pos.trans hv).le hw hz, AF.sub_top]

  have e := (ha.proj hb X u (hv.trans_le (hw.trans wz))).epic.range
  rw [← Mor.push_top, ← sup, Mor.push_sup, ← Mor.range_seq, ← Mor.range_seq,
    ← ha.q_radB hb p X u (hv.trans_le hw) wz, ← ha.q_radB hb r X u (hv.trans_le hw) wz] at e
  exact top_unique (e ▸ sup_le_sup (Mor.range_seq_le ..) (Mor.range_seq_le ..))


variable [CostsAPI]

lemma lift_one (ne : p ≠ r) (hv : D.mass < v) (hw : v ≤ w) (hz : z = 2*w-v)
    {U} {x y : Mor U (Q₀ X u w).obj}
    (h : Tile x (rb p X u w z) y (rb r X u w z)) :
    ∃ a, a ≫ₐ rb p X u v w = x := by
  have wz : w ≤ z := by linarith
  have dw := hv.trans_le hw
  have dz := dw.trans_le wz
  refine square_lift (ha.bb hb p r X u hv hw hw (by linarith))
    (ha.bmono hb _ _ _ hv hw) (ha.bmono hb _ _ _ dw wz) (ha.bmono hb _ _ _ dw wz)
    (ha.jointly hb ne.symm X u hv hw hz) ?_ ?_ h
  · rw [← Bundle.rank_eq_rk, ← Bundle.rank_eq_rk, ha.rank hb X u hv, ha.rank hb X u dz]
  · change (Q₀ X u v).deg + (Q₀ X u z).deg = (Q₀ X u w).deg + (Q₀ X u w).deg
    have aff (v) : (B.S D v).deg = _ := hb.valid.runsAt_deg D v
    rw [ha.deg hb X u hv, ha.deg hb X u dz, ha.deg hb X u dw, aff v, aff z, aff w,hz]
    ring

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
