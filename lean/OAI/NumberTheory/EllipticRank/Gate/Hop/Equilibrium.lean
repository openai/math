module
public import OAI.NumberTheory.EllipticRank.Gate.Hop.Basic
public import OAI.NumberTheory.EllipticRank.Housing.Pin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Wind Housing
open scoped Classical

namespace Stage
variable (t : Stage)

abbrev tags (i : t.Row) : Tags := fun k => t.hop i (.inr k)

theorem ride {i q} (h : q ∈ (t.fuelSite i).cone) :
    Ride t.toEnv q (t.tags i) (q none / t.v) where
  low := Sector.nonneg h
  nonneg := (t.fuel_cone h).1
  high := by gpay geometry t [Sector.nonneg h]
  tags k := ((t.fuel_cone h).2 (.inr k)).trans (by
    gpay geometry t [(t.fuel_cone h).1])

theorem far_H (i) : t.eps / t.s^3 ≤ |t.tags i 0| := by
  change _ ≤ |t.hop i t.Haxis|
  rw [hop,ite_eq_left rfl]; gpay geometry t [t.offset_abs i]

theorem shift_H (i c d) :
    (t.node i d).tag 0 - (t.node (t.prev i) c).tag 0 = t.tags i 0 := by
  change t.cen _ _ t.Haxis - t.cen _ _ t.Haxis = _
  rw [cen_H,cen_H,offset_prev]
  change _ = t.hop i t.Haxis
  rw [hop,ite_eq_left rfl]; ring

theorem site_cellCone {i c p} (h : p ∈ (t.site i c).cone) :
    CellCone t.toEnv (t.node i c) p := ((t.goodNode i c).cone t.valid).mp h

/-- Relative share accuracy. -/
theorem hop_range {p q} {i c}
    (hp : p ∈ (t.site (t.prev i) c).cone)
    (hq : q ∈ (t.fuelSite i).cone)
    (hz : p+q ∈ (t.site i c).cone)
    (h : (p+q) none = 1) :
    |q none / t.v - 1| ≤ t.s^40 := by
  have a := (pin_one t.valid (t.goodNode ..)
    (t.site_cellCone hp) (t.site_cellCone hz) rfl h (t.ride hq)
    (t.far_H i) (t.shift_H ..)).2
  change _ * |t.hop i t.Haxis| ≤ _ at a
  rw [hop, ite_eq_left rfl] at a
  gpay geometry t [a,t.offset_abs i]

/-- Fuel sector for gate waves (not translator). -/
abbrev burner (b : t.stock.Y) := brickSector t.toEnv (t.stock.brick b)

/-- Geometric crossover: splice endpoints from opposite rows. -/
private theorem splice {i j k : t.Row} {c d : t.stock.C}
    {x y p q r}
    (hx : x ∈ (t.trimSite j c).cone) (hy : y ∈ (t.trimSite k d).cone)
    (hxv : |x none - 1| ≤ t.eps) (hyv : |y none - 1| ≤ t.eps)
    (hq : q ∈ (t.fuelSite i).cone) (hv : q none / t.v ≤ 2)
    {a s} (burn : Ride t.toEnv r a s) (hi : a 0 = 0) (hw : s ≤ 2)
    (adjx : x + q = p ∨ p + q = x)
    (adjy : y + r = p ∨ p + r = y)
    (hn : 0 ≤ p none) :
    p ∈ (t.site k c).cone := by
  rw [Sector.cone_rect (t.site_rect ..)]
  refine ⟨hn, ?_⟩
  intro m
  rw [mul_div_assoc]
  by_cases hm : m = t.Haxis
  · rw [hm, span_H, cen_H, ← t.cen_H k d]
    exact (burn.transferTag t.valid hw hyv (t.trim_tag _ _ _ hy)
      adjy hi ((t.goodNode k d).tag_bdd _)).le
  rw [t.cen_off k j c hm]
  have span := t.span_bdd c m
  have h := ((Sector.cone_rect (t.trim_rect ..)).mp hx).2 m
  rw [mul_div_assoc] at h
  refine ((t.ride hq).transfer t.valid hv
    (t.eps_pos.trans_le span.1) _ ?_ hxv h adjx).le
  have b := (t.fuel_cone hq).2 m
  simp [hop,hm] at b
  gpay geometry t [hv,span,b,t.cen_bdd j c m,Sector.nonneg hq]

private theorem active_mark {i} {G : t.stock.Table} (hg : Gate t.stock G)
    {L R b} (ne : G R L b ≠ 0) :
    Mark t.toEnv (t.node (t.prev i) (t.stock.color L))
      (t.node i (t.stock.color R)) (t.stock.brick b).shift (t.tags i)
      (t.stock.brick b).active := by
  have h := t.fits.bricks b
  have off : (t.stock.brick b).active ≠ 0 := by
    intro e; have a := h.step
    rw [e,t.fits.shift_h] at a
    norm_num at a
  refine ⟨h.far_step t.valid, ?_, ?_⟩
  · simp [node,off]
    exact hg.tags ne _
  · simp [tags,hop,Haxis,off]

/-- Both intermediate cones cover all paths for a hop and gate term between
trimmed cores. -/
theorem intermediate {G : t.stock.Table} (hg : Gate t.stock G)
    {L R b} (ne : G R L b ≠ 0)
    {i p q r}
    (hp : p ∈ (t.trimSite (t.prev i) (t.stock.color L)).cone)
    (hq : q ∈ (t.fuelSite i).cone)
    (hr : r ∈ (t.burner b).cone)
    (hz : p+q+r ∈ (t.trimSite i (t.stock.color R)).cone)
    (hu : (p+q+r) none = 1) :
    p+q ∈ (t.site i (t.stock.color L)).cone ∧
    p+r ∈ (t.site (t.prev i) (t.stock.color R)).cone := by
  have h : Bridge t.toEnv
      (t.node (t.prev i) (t.stock.color L))
      (t.node i (t.stock.color R)) p q r (p+q+r) :=
    ⟨(t.goodNode ..).tag_bdd,
      t.site_cellCone (Sector.cone_mono (t.trim_le ..) hp),
      t.site_cellCone (Sector.cone_mono (t.trim_le ..) hz), rfl, hu⟩
  have hop := t.ride hq
  have good := t.fits.bricks b
  have burn := ((good.cone t.valid).mp hr).ride t.valid good
  have hh := t.fits.shift_h b
  obtain ⟨v,w⟩ := pin_two t.valid h hop burn
    ⟨t.far_H i,t.shift_H _ _ _,hh⟩ (t.active_mark hg ne)
  have h1 := hop.end_height₂ burn t.valid v.1 w.1 hu
  have h2 : |(p+q+r) none - 1| ≤ t.eps := by rw [hu,sub_self,abs_zero]; exact t.eps_pos.le
  exact ⟨splice t hp hz h1 h2 hq v.1 burn hh w.1 (.inl rfl) (.inr rfl)
      (add_nonneg (Sector.nonneg hp) hop.low),
    splice t hz hp h2 h1 hq v.1 burn hh w.1 (.inr <| add_right_comm ..) (.inl rfl)
      (add_nonneg (Sector.nonneg hp) burn.low)⟩
