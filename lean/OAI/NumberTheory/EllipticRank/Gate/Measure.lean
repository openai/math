module
public import OAI.NumberTheory.EllipticRank.Gate.FSum
public import OAI.NumberTheory.EllipticRank.Gate.Theater
public import OAI.NumberTheory.EllipticRank.Gate.Hop.Mass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Housing Wind Gems
open scoped Classical

theorem Dial.klog (d : Dial) :
    d.k * Real.log 2 = d.width * d.n :=
  (div_mul_cancel₀ _ (by cash [d.n_large])).symm

namespace Stage
variable (t : Stage)

theorem sizeRow : (Nat.card t.Row : ℝ) = 2*t.N := by simp [Row]
theorem sizeLab (r : Shard) :
    (Nat.card (t.RowLabel r) : ℝ) = Nat.card r.label * (2*t.N) := by
  rw [← t.sizeRow, Nat.card_prod, Nat.cast_mul]

theorem rows_mass (c : t.stock.C) :
    ∑ᶠ i, (t.site i c).mass = 2*t.N * t.ω c := by
  rw [ω,finsum_eq_sum_of_fintype,mul_div_cancel₀ _ (by cash [t.N_large])]

theorem ω_upper (c) : t.ω c ≤ t.dens₀ * t.eps^6 := by
  have h := FSum.upper _ (fun i => t.site_upper i c)
  rw [rows_mass,sizeRow] at h
  exact le_of_mul_le_mul_left h (by cash [t.N_large])

theorem ω_lower (c) : t.eps^100 ≤ t.ω c := by
  have h := FSum.lower _ (fun i => t.site_lower i c)
  rw [rows_mass,sizeRow] at h
  exact le_of_mul_le_mul_left h (by cash [t.N_large])

theorem site_two (i j c) : (t.site i c).mass ≤ 2*(t.site j c).mass := by
  let a := t.toEnv.factor * (t.stock.cell c).payload
  have h (k) : |(t.site k c).mass - a| ≤ t.s^490*a := (t.goodNode k c).mass t.valid
  have small : t.s^490 ≤ 1/10 := by gpay geometry t
  cash only [h i,h j,small,pow_pos t.s_pos 490]

theorem site_le (i c) : (t.site i c).mass ≤ 2*t.ω c := by
  have h := FSum.lower _ (fun j => t.site_two i j c)
  rw [← mul_finsum,rows_mass,sizeRow,mul_left_comm 2 _ (t.ω c)] at h
  exact le_of_mul_le_mul_left h (by cash [t.N_large])

theorem W_upper : t.W ≤ t.dens₀ * t.eps^5 := by
  unfold W
  refine (div_le_self (finsum_nonneg fun _ => (t.ω_pos _).le) t.ratio_ge).trans ?_
  refine (FSum.upper _ (fun _ => t.ω_upper _)).trans ?_
  rw [Nat.card_prod]
  gpay geometry t [t.card,t.fits.count_slot,show 0 < t.dens₀ from normalizer_pos _]

theorem W_fuel (i) : t.W ≤ t.eps * (t.fuelSite i).mass := by
  gpay geometry t [t.W_upper,t.fuel_lower i]

theorem W_le : t.W ≤ t.eps := by
  refine (t.W_fuel 0).trans (mul_le_of_le_one_right t.eps_pos.le (Sector.mass_le _))

theorem W_lower : t.eps^101 ≤ t.W := by
  unfold W
  rw [le_div_iff₀ t.ratio_pos]
  refine le_trans ?_ (FSum.lower _ (fun _ => t.ω_lower _))
  gpay both t [t.ratio_le,Nat.card_pos (α := t.stock.slot × t.D)]

theorem labs_mass (r : Shard) (c) :
    (∑ᶠ i : t.RowLabel r, (t.site i.2 c).mass) =
      Nat.card (t.RowLabel r) * t.ω c := by
  rw [FSum.prod]
  simp only [rows_mass, FSum.const,sizeLab,mul_assoc]

variable {r : Shard} (a : Shape (t.g r))

/-- Raw angular weight per representative-shard and representative-row. -/
def mu := ∑ᶠ z : a.slot, t.ω (a.cell z)

theorem mu_eq : t.mu a = a.vol * t.W / t.width := by
  rw [eq_div_iff t.width_pos.ne',mu,finsum_mul, Shape.vol,finsum_mul]
  exact finsum_congr fun _ => (div_mul_cancel₀ _ t.W_pos.ne').symm

theorem mu_nn : 0 ≤ t.mu a := finsum_nonneg fun _ => (t.ω_pos _).le

theorem mass_single (i) :
    ∑ᶠ z : a.slot, (t.site i (a.cell z)).mass ≤ 2*t.mu a := by
  rw [mu,mul_finsum]
  exact FSum.le fun z => t.site_le _ _

/-- All physical wires of a shape, repeats included. -/
abbrev Wire := t.RowLabel r × a.slot

abbrev air (x : t.Wire a) := t.site x.1.2 (a.cell x.2)
abbrev focus (x : t.Wire a) := t.trimSite x.1.2 (a.cell x.2)

/-- Equivalence with coordinates. -/
def see : a.Label ≃+ (t.Wire a → t.R) where
  toFun v x := a.coord (v x.1) x.2
  invFun f i := a.coord.symm (fun z => f (i,z))
  left_inv v := by ext; simp
  right_inv f := by ext; simp
  map_add' v w := by ext; simp

theorem mass_total :
    ∑ᶠ x, (t.air a x).mass = Nat.card (t.RowLabel r) * t.mu a := by
  rw [FSum.prod,FSum.comm,mu,mul_finsum]
  exact finsum_congr fun z => t.labs_mass r (a.cell z)

theorem mass_vol :
    (∑ᶠ x, (t.air a x).mass) * (t.k * Real.log 2) = t.E r * a.vol := by
  rw [t.mass_total,t.klog,E,t.mu_eq]
  field_simp [t.width_pos.ne']

/-- Conversion for the cost of physical symbols. -/
theorem log_ring : Real.log (Nat.card t.R) = t.k * Real.log 2 := by
  simp [R,Nat.card_eq_fintype_card,ZMod.card,Real.log_pow]

/-- Wire capacity in this sector, in entropy units. -/
def cap (r : Shard) (K : Sector (Axis t.d)) :=
  K.mass * Real.log (Nat.card t.R) / t.E r

theorem caps :
    ∑ᶠ x, t.cap r (t.air a x) = a.vol := by
  unfold cap
  rw [FSum.div,← finsum_mul,t.log_ring,t.mass_vol,
    mul_div_cancel_left₀ _ (t.E_pos r).ne']

theorem cap_row (i) :
    ∑ᶠ x : t.Wire a, (if x.1.2 = i then t.cap r (t.air a x) else 0)
    ≤ a.vol / t.N := by
  let row j := ∑ᶠ z, t.cap r (t.site j (a.cell z))
  have h (l : t.RowLabel r) :
      (∑ᶠ z, if l.2 = i then t.cap r (t.air a (l,z)) else 0) =
      if l.2 = i then row l.2 else 0 := by
    split
    · subst i; simp [air,row]
    · simp [*]
  rw [FSum.prod,finsum_congr h,FSum.prod]
  change (∑ᶠ _ : r.label, ∑ᶠ j, if j = i then row j else 0) ≤ _
  rw [FSum.const,finsum_eq_sum_of_fintype]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold row cap
  rw [FSum.div, ← finsum_mul,t.log_ring,t.klog]
  calc
    _ ≤ Nat.card r.label * ((2*t.mu a)*(t.width*t.n) / t.E r) := by
      have := t.width_pos; have := t.E_pos r
      gcongr
      exact t.mass_single ..
    _ = _ := by
      have hn : (Nat.card r.label : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
      rw [t.mu_eq,E,t.sizeLab]
      field_simp [hn,t.n_pos.ne',t.width_pos.ne',t.W_pos.ne']
