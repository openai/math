module

public import OAI.NumberTheory.EllipticRank.Geo.Price
public import OAI.NumberTheory.EllipticRank.Housing.Ratio

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open Hue Housing

namespace Stage

variable (p : Stage)

/-- Terminal fog-zero shape. -/
def clear : Shape p where
  n := Function.update p.full fog 0
  le := by intro i; by_cases hi : i = fog <;> simp [hi]
  hit := ⟨red, by decide, rfl⟩

def unit := p.clear.price

theorem unit_pos : 0 < p.unit := p.clear.price_pos

/-- Discrepancy signal. -/
def signal := (Real.log 2)^3 / (2*p.N^40)

theorem signal_pos : 0 < p.signal := by grows unfold [signal]

/-- Anchor for absolute mass bound. -/
def base : Shape p where
  n i := if i = red then p.w else 0
  le := by
    intro i
    by_cases hi : i = red <;> simp [hi,full]
  hit := ⟨red,by decide,rfl⟩

end Stage

namespace Shape

open scoped Stage
variable {p : Stage} {s t : Shape p}

private theorem near {a : ℝ} {i : Hue} {k : ℕ} (h : s.Move t i k)
    (ha : 0 ≤ a) (hl : 2*a ≤ 1) (he : 1 - t.price / s.price ≤ a) :
    Close (2*a) s.price t.price := by
  apply Close.symm
  apply Close.of_abs s.price_pos.le (by cash only [ha]) hl
  have hc : 1-a ≤ t.price / s.price := by cash only [he]
  have hr := (le_div_iff₀ s.price_pos).mp hc
  cash only [hr,h.price_le]

variable (s)

theorem near_clear (h₀ : s.n fog = 0) :
    Close (1/p.N^58) s.price p.unit := by
  have hf (r : Shape p) (i) (hi : i ≠ fog) (hr : r.n fog = 0) :
      Close (2*(1/p.N^59)) r.price (r.finish i).price :=
    near (r.finish_move i) (by grows) (by grows) ((r.finish_move i).clear_loss hi hr)
  have he : p.clear = ((s.finish red).finish blue).finish mark := by
    ext i; cases i <;> simp [Stage.clear,finish,h₀]
  rw [Stage.unit,he]
  exact (((hf s red (by decide) h₀).trans (hf _ blue (by decide) h₀)).trans
    (hf _ mark (by decide) h₀)).widen (by grows)

theorem near_unit : Close (10^6/p.N^40) s.price p.unit := by
  have hc := near s.fog_move (by grows) (by grows) (s.fog_move.fog_loss rfl)
  exact (hc.symm.trans ((s.erase fog).near_clear s.erase_fog)).widen (by
    have hm : 1/p.N^58 ≤ 1/p.N^40 := by grows
    cash only [hm])

private theorem base_price (p : Stage) : p.base.price ≤ 1 := by
  have hl : p.base.lanes = 2^(4*p.cat) := by simp [lanes,bits,Stage.base,Hue.sum]
  have hk : 4*p.cat ≤ p.spec := by grows
  have hq : 2*p.q (4*p.cat) ≤ p.base.P := by
    have hm := (p.x_rule (4*p.cat)).2.resolve_left (not_lt.mpr hk)
    have hχ : p.path (4*p.cat) = 4*p.path p.cat := by
      rw [Stage.path,Stage.path]
      push_cast; ring
    cash only [hm,hχ,p.path_nn p.cat,(p.q_x (4*p.cat)).1,p.base.P_rise]
  rw [price, div_le_one (pow_pos p.base.P_pos _), hl, Nat.cast_pow, Nat.cast_ofNat,
    ← p.q_pow, ←mul_pow]
  apply le_trans (b:=p.base.P^p.e.d)
  · apply pow_le_pow_left₀ (mul_nonneg (p.q_pos _).le p.base.B_pos.le)
    exact (mul_le_mul_of_nonneg_left p.base.B_le (p.q_pos _).le).trans (by rwa [mul_comm])
  · exact pow_le_pow_right₀ (by cash only [p.base.P_ge]) (by omega)

theorem price_le : s.price ≤ 2 := by
  have h := s.near_unit.trans p.base.near_unit.symm
  simpa [one_add_one_eq_two] using (h.up.trans_le (base_price p)).upper (b:=1) zero_le_one le_rfl (by grows)

/-- Inventory estimate for later laser assigner. -/
theorem lanes_load : (s.lanes : ℝ) * (s.B / s.P)^p.e.d ≤ 100000 := by
  have he : (s.lanes : ℝ) * (s.B/s.P)^p.e.d = s.price * s.P^8 := by
    unfold price
    rw [div_pow,pow_add]
    field_simp [s.P_pos.ne']
  rw [he]
  calc
    _ ≤ 2*(5/2:ℝ)^8 :=
      mul_le_mul s.price_le (pow_le_pow_left₀ s.P_pos.le s.P_rule.2 _)
        (pow_nonneg s.P_pos.le _) (by norm_num)
    _ ≤ _ := by norm_num

/-- Fog signal coefficient. -/
def count : ℝ :=
  1 + (((s.n red : ℝ) + s.n blue - p.w)/p.w) * ((s.n mark : ℝ)/p.marker)

theorem count_erase : (s.erase fog).count = s.count := by
  simp [count,erase_off]

theorem signal_eq :
    p.e.d * (p.path p.spec * s.pair / 4) = p.signal * s.count := by
  simp only [pair,drift,count,Stage.signal,Stage.path,Stage.chip,p.cast_w,p.cast_marker,
    p.cast_spec,p.cast_d]
  field_simp [p.N_pos.ne']
  ring

/-- Full-fog discrepancy calibrated to the incidence pattern. -/
theorem lead_fog (hf : s.n fog = p.spec) :
    |1 - s.price / p.unit - p.signal * s.count| ≤ 1/p.N^43 := by
  have hh := s.fog_move.fog_lead rfl
  rw [hf,signal_eq,count_erase,count_erase] at hh
  have hc := (s.erase fog).near_clear s.erase_fog
  have he := hc.abs (b:=1/p.N^57) (by grows) (by grows) (by grows)
  have hd : |(s.erase fog).price / p.unit - 1| ≤ 1/p.N^57 := by
    rw [div_sub_one p.unit_pos.ne', abs_div, abs_of_pos p.unit_pos]
    exact (div_le_iff₀ p.unit_pos).mpr he
  have hr : |s.price / (s.erase fog).price| ≤ 1 := by
    rw [abs_of_pos (div_pos s.price_pos (s.erase fog).price_pos)]
    exact (div_le_one (s.erase fog).price_pos).mpr s.fog_move.price_le
  rw [show s.price / p.unit = s.price / (s.erase fog).price * ((s.erase fog).price / p.unit) by
      field_simp [(s.erase fog).price_pos.ne'],
    ← sub_add_cancel ((s.erase fog).price / p.unit) 1, mul_add,mul_one,
    add_comm (_ * _),←sub_sub,sub_right_comm]
  grows [hr,hd,hh]

end Shape
end OAI.NumberTheory.EllipticRank.Geo
