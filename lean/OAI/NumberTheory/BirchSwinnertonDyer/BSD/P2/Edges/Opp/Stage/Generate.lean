module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lsc

/-!
# Generating triangles by small phase rectangles

We use this to verify compatibility or horizontal projection on the triangles,
by verifying it first for slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology Set

namespace BSD.P2.Edges.Opp.Stage

open SharedCat

open MeasureTheory

/-- Open interval pulse in one color (written allowing right translation for
manifest stability). -/
def Cell (p : Profile) :=
  ∃ (c : TimeCell) (h : ℝ) (z : TimeAxis), p = (h • c.openProfile).right z

lemma Cell.right {p : Profile} (h : Cell p) (z : TimeAxis) : Cell (p.right z) := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact ⟨_,_,_,Profile.right_right ..⟩

variable {O : H.Arith} (S : Stage O)

/-- A small rectangle common to all widths (as a prescription). -/
structure Panel (p : Profile) (r : ℝ) where
  f : Profile
  g : Profile
  hf : f.Phase S.F
  hg : g.Phase S.F
  small_f : f.mu < r
  small_g : g.mu < r
  left_cell : Cell f
  right_cell : Cell g
  slack : ∃ q : Profile, q.Lsc ∧ q ≤ p ∧ q =ᵐ[volume] p ∧ q.StrictPair f g

def panel (a b : ℝ) {p : Profile} {r : ℝ} (m : S.Panel p r) :
    Cut (S.T a ⧓ S.T b) := S.slot a m.f ⊠ S.slot b m.g

def Panel.right {S : Stage O} {p : Profile} {r : ℝ}
    (m : S.Panel p r) (z : TimeAxis) : S.Panel p r where
  f := m.f.right z
  g := m.g.right z
  hf := m.hf.right z
  hg := m.hg.right z
  small_f := by simpa using m.small_f
  small_g := by simpa using m.small_g
  left_cell := m.left_cell.right z
  right_cell := m.right_cell.right z
  slack := by
    obtain ⟨q,h,e,g,s⟩ := m.slack
    refine ⟨q,h,e,g,fun x y hx hy => ?_⟩
    have k := s (x*z⁻¹) (y*z⁻¹) hx hy
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right,
      TimeType.mul_R,TimeType.mul_R] at k
    apply lt_of_mul_lt_mul_left _ (TimeType.R_pos z⁻¹).le
    rw [Profile.right_apply,Profile.right_apply]
    linear_combination k

variable [S.Laws]

variable {S} in
lemma Panel.le {p : Profile} {r : ℝ} (m : S.Panel p r) (a b : ℝ) :
    S.slot a m.f ⊠ S.slot b m.g ≤ S.tri a b p := by
  obtain ⟨q,h,e,g,s⟩ := m.slack
  rw [← S.tri_congr _ _ h.nonneg (h.nonneg.trans e) g]
  exact S.rect_le_tri _ _ h m.hf.basic m.hg.basic s.testPair

theorem shift_panel {p : Profile} {r : ℝ}
    (a b : ℝ) (m : S.Panel p r) (z : TimeAxis) :
    S.Shift z (S.panel a b m) (S.panel a b (m.right z)) :=
  (S.shift_slot z a m.hf).rect (S.shift_slot z b m.hg)

private structure Tiny (U : Set S.F.Time) (h r : ℝ) (f : Profile) : Prop where
  phase : f.Phase S.F
  cell : Cell f
  small : f.mu < r
  region (z : TimeAxis) : 0 < f z → f z = h ∧ S.F.resTime z ∈ U

omit [S.Laws] in
private theorem tiny_near {U : Set S.F.Time} (ho : IsOpen U) {x : TimeAxis}
    (hx : S.F.resTime x ∈ U) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    ∃ f, Tiny S U h r f ∧ ∀ᶠ z in 𝓝 x, f z = h := by
  let g := S.F.res x.g
  have hm : {t : ℝ | (⟨t,g⟩ : S.F.Time) ∈ U} ∈ 𝓝 x.t :=
    (ho.preimage (TimeType.continuous_mk continuous_id' continuous_const)).mem_nhds hx
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hm
  have hD : (0:ℝ) < S.F.degree := Nat.cast_pos.mpr S.F.degree_pos
  obtain ⟨e,he,he'⟩ := exists_between (lt_min hδ (show 0 < r*S.F.degree/(2*h) by positivity))
  let c : TimeCell := ⟨S.F, g, x.t-e, x.t+e, by linarith only [he]⟩
  have hc : c.openProfile.Phase S.F :=
    ⟨c.openProfile_nonneg, c.compact_openProfile, c.atLevel_openProfile, c.bv_openProfile⟩
  refine ⟨h • c.openProfile, ⟨hc.smul hh.le, ⟨c,h,1,by simp⟩, ?_, ?_⟩, ?_⟩
  · rw [Profile.mu_smul, c.mu_openProfile]
    change h * ((x.t+e - (x.t-e)) / _) < r
    rw [← mul_div_assoc, div_lt_iff₀ hD]
    have := (lt_div_iff₀ (mul_pos (by norm_num) hh)).mp (lt_min_iff.mp he').2
    linarith only [this]
  · intro z
    rw [Profile.smul_apply, c.openProfile_apply]
    by_cases hz : z ∈ interior c.set
    · rw [indicator_of_mem hz, Pi.one_apply, mul_one]
      rw [c.interior_set] at hz
      obtain ⟨⟨ha,hb⟩,hg⟩ : (x.t-e < z.t ∧ z.t < x.t+e) ∧ S.F.res z.g = g := hz
      have ht : z.t ∈ Metric.ball x.t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [(lt_min_iff.mp he').1]
      exact fun _ => ⟨rfl, (show S.F.resTime z = ⟨z.t,g⟩ from
        TimeType.ext rfl hg).symm ▸ (show (⟨z.t,g⟩ : S.F.Time) ∈ U from hδ' ht)⟩
    · rw [indicator_of_notMem hz, mul_zero]
      exact fun h => (lt_irrefl _ h).elim
  · have hx : x ∈ interior c.set := by
      rw [c.interior_set]
      exact ⟨⟨sub_lt_self _ he, lt_add_of_pos_right _ he⟩,rfl⟩
    filter_upwards [isOpen_interior.mem_nhds hx] with z hz
    rw [Profile.smul_apply, c.openProfile_apply_of_mem hz, mul_one]

private theorem tiny_induction {f : Profile} (hf : f.IsPacket)
    {h : ℝ} (hh : 0 < h) (he : ∀ z, f z ≠ 0 → f z = h)
    {U : Set S.F.Time} (ho : IsOpen U) (hs : S.F.resTime '' {z | f z ≠ 0} ⊆ U)
    {r : ℝ} (hr : 0 < r) (a : ℝ) (P : Cut (S.T a) → Prop)
    (bot : P ⊥) (mono : ∀ ⦃x y⦄, x ≤ y → P y → P x)
    (sup : ∀ ⦃x y⦄, P x → P y → P (x ⊔ y))
    (tiny : ∀ g, Tiny S U h r g → P (S.slot a g)) : P (S.slot a f) := by
  let Q (s : Set TimeAxis) : Prop := ∃ p : Profile, 0 ≤ p ∧ P (S.slot a p) ∧ ∀ z ∈ s, h ≤ p z
  suffices hall : Q {z | f z ≠ 0} by
    obtain ⟨p,hp,hP,h⟩ := hall
    refine mono (S.slot_mono _ hf.basic.nonneg ?_) hP
    intro z
    by_cases hz : f z = 0
    · rw [hz]; exact hp _
    · rw [he _ hz]; exact h _ hz
  refine hf.compact.induction_on (p := Q) ?_ ?_ ?_ ?_
  · exact ⟨0,le_rfl, by rwa [S.slot_zero], by simp⟩
  · rintro _ _ k ⟨p,hp,hP,h⟩
    exact ⟨p,hp,hP, fun _ hz => h _ (k hz)⟩
  · rintro _ _ ⟨p,hp,hP,h⟩ ⟨q,hq,hQ,k⟩
    refine ⟨p ⊔ q, hp.trans le_sup_left, ?_, ?_⟩
    · rw [S.slot_sup _ hp hq]
      exact sup hP hQ
    · rintro z (hz|hz)
      · exact (h _ hz).trans (le_max_left _ _)
      · exact (k _ hz).trans (le_max_right _ _)
  · intro z hz
    obtain ⟨p,hp,he⟩ := tiny_near S ho (hs (mem_image_of_mem _ hz)) hh hr
    exact ⟨_, mem_nhdsWithin_of_mem_nhds he, p, hp.phase.nonneg, tiny p hp, fun _ h => h.ge⟩

/-- Panel generation at any width, with either side of arbitrarily small mass. -/
theorem panel_gen {p : Profile} (hp : p.Phase S.F) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    (⨆ m : S.Panel p r, S.panel a b m) = S.tri a b p := by
  refine le_antisymm (iSup_le fun m => m.le a b) ?_
  obtain ⟨q,hq,hF,qp,he⟩ := hp.exists_lower
  have he' (a b : ℝ) := S.tri_congr a b hq.nonneg hp.nonneg he
  rw [← he' a b]
  refine S.tri_gen hq hF ?_
  intro f g _ _ hf hg h
  obtain ⟨c,hc,ef⟩ := hf.height
  obtain ⟨d,hd,eg⟩ := hg.height
  let fn (xy : S.F.Time × S.F.Time) :=
    -(xy.1.R*c + xy.2.R*d) + xy.2.R * q.down S.F (xy.2 * xy.1⁻¹)
  have hfn : LowerSemicontinuous fn :=
    Continuous.lowerSemicontinuous (by fun_prop) |>.add
      (Profile.lsc_mul_left (by fun_prop) (fun _ => TimeType.R_pos _)
        ((hq.down _).comp (continuous_snd.mul continuous_fst.inv)))
  have iff (x y : TimeAxis) :
      (S.F.resTime x, S.F.resTime y) ∈ fn ⁻¹' Ioi 0 ↔
      x.R * c + y.R * d < y.R * q (y*x⁻¹) := by
    rw [mem_preimage, mem_Ioi]
    dsimp only [fn]
    rw [← map_inv, ← map_mul, hF.down_resTime, Level.resTime_R, Level.resTime_R,
      ← sub_eq_neg_add, sub_pos]
  have ht : (S.F.resTime '' {z | f z ≠ 0}) ×ˢ (S.F.resTime '' {z | g z ≠ 0}) ⊆
      fn ⁻¹' Ioi 0 := by
    rintro ⟨_,_⟩ ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩
    rw [iff, ← ef x hx, ← eg y hy]
    exact h x y (by rwa [ef x hx]) (by rwa [eg y hy])
  obtain ⟨U,V,hU,hV,hs,ht,k⟩ := generalized_tube_lemma
    (hf.compact.image S.F.continuous_resTime) (hg.compact.image S.F.continuous_resTime)
    (hfn.isOpen_preimage 0) ht
  let z := ⨆ m : S.Panel p r, S.panel a b m
  refine S.tiny_induction hf hc ef hU hs hr a (fun x => x ⊠ S.slot b g ≤ z)
    (by simp) (fun _ _ h => le_trans (rect_mono h le_rfl)) ?_ ?_
  · intro _ _ h i; rw [sup_rect]; exact sup_le h i
  intro f hf
  refine S.tiny_induction hg hd eg hV ht hr b (fun y => S.slot a f ⊠ y ≤ z)
    (by simp) (fun _ _ h => le_trans (rect_mono le_rfl h)) ?_ ?_
  · intro _ _ h i; rw [rect_sup]; exact sup_le h i
  intro g hg
  refine le_iSup (S.panel a b) ⟨f,g,hf.phase,hg.phase,hf.small,hg.small,
    hf.cell,hg.cell,⟨q,hq,qp,he,?_⟩⟩
  intro x y hx hy
  rw [(hf.region _ hx).1, (hg.region _ hy).1]
  exact (iff x y).mp (k ⟨(hf.region _ hx).2,(hg.region _ hy).2⟩)

end BSD.P2.Edges.Opp.Stage

end OAI.NumberTheory.BirchSwinnertonDyer
