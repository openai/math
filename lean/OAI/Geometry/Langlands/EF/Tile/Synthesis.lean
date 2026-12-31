module

public import OAI.Geometry.Langlands.EF.Tile.Setup
import OAI.Geometry.Langlands.EF.Tile.Setup.CutTV
import OAI.Geometry.Langlands.EF.Tile.Setup.Expand
import OAI.Geometry.Langlands.EF.Tile.Setup.Price
import OAI.Geometry.Langlands.EF.Tile.Setup.Frame
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The Tile stage assembled
-/


public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile

open Currency.Param

open Filter

private def closeK (f : Fixed) (V K : ℕ) :=
  max (f.D ^ 100 * V * (1+K) * 2^K) K

namespace Setup

variable (c : Setup)

private lemma tv_log :
    1 + c.v.log2 ≤ 2 * (1 + c.u.log2) := by
  have h : 2^(c.K+c.v.log2) < 2^((c.u.log2+1)*2) :=
    c.tight.trans_lt (by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_log2_self) (by decide))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  omega

private lemma tv_final :
    c.fullTV 100 ≤
      closeK c.toFixed c.V c.K * c.u * 2 ^ c.u * (1+c.u.log2) ^ (closeK c.toFixed c.V c.K) := by
  simp only [fullTV, mon, pow_one, mult]
  calc
    _ ≤ c.D^100 * c.u * c.V * ((1+c.K) * (2*(1+c.u.log2))^c.K) * c.m := by
      gcongr; exact c.tv_log
    _ = (c.D^100 * c.V * (1+c.K) * 2^c.K) * c.u * 2^c.u * (1+c.u.log2)^c.K := by
      unfold m
      rw [mul_pow]
      ring
    _ ≤ _ := by unfold closeK; gcongr <;> omega


private lemma result :
    Nonempty ((c.tile c.V).Stage c.P (closeK c.toFixed c.V c.K) c.u) := by
  have h : (c.tile c.V).M * c.u * 2 ^ c.u = c.total 200 := by
    simp only [Fixed.tile, total, mon, m]
    ring
  exact ⟨{
    leaf := c.leaf
    expand := fun x => h.symm ▸ c.expand x
    cheap := c.cheap
    cut := c.cut
    plug := c.plug
    tv := c.tv_cut.mono c.tv_final
    height := fun a => by rw [h]; exact c.tall_cut a
    load := c.cut_load
  }⟩

end Setup

private lemma cubic (n : ℕ) (hn : 10 ≤ n) : n^3 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    ring_nf
    omega

private lemma tight (V K u : ℕ) (hV : 0 < V) (hu : 0 < u) (h : 2^K*V ≤ u) :
    2^(K+(V*u).log2) ≤ u^2 := by
  calc
    _ ≤ 2^K * (V*u) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.mul_pos hV hu).ne')
    _ ≤ _ := by rw [pow_two, ←mul_assoc]; exact Nat.mul_le_mul_right u h


theorem synthesis {k : ℕ} (h : CurrencyExists k) (cp : Compactor) : Tile.Exists k := by
  intro Z hZ
  obtain ⟨p,hp⟩ := h Z hZ
  let f : Fixed := ⟨k,Z,p,cp⟩
  let A := 2 * (k : ℝ) * ((f.D^200 : ℕ) : ℝ)
  obtain ⟨N,hN⟩ := exists_nat_gt (A / p.δ)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (f.D^200),
    eventually_gt_atTop 0] with V hV hlarge hpos
  have covers : A ≤ p.δ * V :=
    (div_le_iff₀' p.δ_pos).mp (hN.le.trans (Nat.cast_le.mpr hV))
  refine ⟨f.tile V, fun P hP => ?_⟩
  obtain ⟨K,hK⟩ := hp P hP
  obtain ⟨n,hn⟩ := eventually_atTop.mp hK
  use closeK f V K
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 10,
    eventually_ge_atTop (2^K*V), eventually_gt_atTop (f.D^200)] with u hun hu ht hs
  have up : 0 < u := by omega
  obtain ⟨stage⟩ := hn (V*u) (hun.trans (Nat.le_mul_of_pos_left _ hpos))
  have space : f.D^200 * u^2 < 2^u := by
    refine lt_of_lt_of_le ?_ (cubic u hu)
    rw [pow_succ' u 2]
    exact Nat.mul_lt_mul_of_pos_right hs (pow_pos up _)
  exact Setup.result ⟨f,V,hlarge,covers,P,K,u,up,tight V K u hpos up ht,space,stage⟩

end OAI.Geometry.Langlands.EF.Tile
