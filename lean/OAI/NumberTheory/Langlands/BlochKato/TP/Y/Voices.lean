module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Float
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Algebra

/-!
# The elliptic voice map

Associate to each vector a point on the cap line, additively, fixed
under substitutions, with degree costs and pairings controlled by
its weight. Also the variants used in the two roles:

* Cheap wall-credit tickets (Y5).
* Shifts and focus tickets (Y7).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Cap

private theorem stamp_cache {U : Type} [AddCommGroup U] [Lattice U]
    {R : Type} [CommRing R] {B : Budget R U} {E : Point} [Module E.R R]
    {a : U} {x : R} (h : Stamp B E a x) : x ∈ cache B a :=
  mem_cache.mpr ⟨h.1,h.2.2⟩

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [AddCommGroup V] {h : V → ℝ} {w : Widths}

variable [Division] [TorsionData]

variable (W : World (Chart.little K) w h)

theorem mark_ticket (x : ℕ) (p : V) (v : Place ℚ) {r : ℝ} (hr : 0 ≤ r) (wide : 4*h p < r) :
    Ticket W.B (W.m x p) (h p • (Chart.little K).unit (.inl x))
      (r • tack K x v) where
  regular := W.scroll.regular x p
  paid d g := by
    rw [Chart.unit,← map_smul,← map_smul,← mul_smul]
    exact stamp_cache (W.scroll.eval x p d g)
  pair := by
    obtain ⟨s,t,e,hs,ht⟩ := W.scroll.pair x p (badge K v r)
      (badge_nonneg _ _ hr) (by simpa only [Chart.little_width,width_badge] using wide)
    rw [Chart.unit,← poi_badge,← map_smul,← map_smul,← mul_smul,← map_sub]
    exact ⟨s,t,e,stamp_cache hs,stamp_cache ht⟩

omit [Division] [TorsionData] in
private theorem wide (s : ℝ) : ∃ r, 0 ≤ r ∧ 4*s < r :=
  ⟨_, le_max_left 0 (4*s+1), lt_of_lt_of_le (lt_add_one _) (le_max_right ..)⟩

theorem mark_active (x p) : Active (W.m x p) := by
  obtain ⟨r,hr,lt⟩ := wide (h p)
  exact (mark_ticket W x p (dock false) hr lt).active

variable [Code.Phases] [Quartic] [Package] [ActorLaws]

def song (x : ℕ) : V →+ Line W.R where
  toFun p := loc (W.m x p)
  map_zero' := by rw [W.scroll.zero,ActorLaws.loc_zero]
  map_add' p q := ActorLaws.add (mark_active W x p) (mark_active W x q)
    (mark_active W x (p+q)) (W.scroll.sniff x p q)

def hum (x : ℕ) : V →+ Line W.B.Trunc :=
  (map W.B.truncateAlg).comp (song W x)

theorem song_fixed [SMulCommClass K0 W.E.R W.R] (x p) (g : W.E.M) :
    map (W.B.actAlg W.E g) (song W x p) = song W x p :=
  fixed_loc (mark_active W x p) _ (fun f => (W.scroll.eval x p 4 f).2.1 g)

theorem hum_fixed [SMulCommClass K0 W.E.R W.R] (x p) (g : W.E.M) :
    map (W.B.onTrunc.actAlg W.E g) (hum W x p) = hum W x p := by
  have comp : (W.B.onTrunc.actAlg W.E g).comp W.B.truncateAlg =
      W.B.truncateAlg.comp (W.B.actAlg W.E g) := by
    ext r : 1
    exact Spectrum.Trunc.ext (W.B.cut_smul W.E 1 (W.E.of g) r).symm
  rw [hum,AddMonoidHom.comp_apply,← map_comp,comp,map_comp,song_fixed]

theorem hum_focus (x p) (t) :
    Focus W.B.inside (hum W x p + tor _ t) ((4*h p) • (Chart.little K).unit (.inl x)) := by
  obtain ⟨r,hr,lt⟩ := wide (h p)
  have disj : (5:ℝ) • (r • tack K x (dock false)) ⊓ (5:ℝ) • (r • tack K x (dock true)) = 0 := by
    rw [← mul_smul,← mul_smul,← poi_badge,← poi_badge,← poi_inf,
      badge_inf K (dock_inj.ne (by decide)) (by positivity) (by positivity),map_zero]
  rw [mul_smul,hum,AddMonoidHom.comp_apply,← map_tor W.B.truncateAlg t,← map_add]
  exact ((mark_ticket W x p _ hr lt).focus (mark_ticket W x p _ hr lt) disj t).truncate

theorem mark_sailed (x p) {a : Costs K} (v : Place ℚ) (ha : tack K x v ≤ a) :
    Sailed W.B a (W.m x p) := by
  obtain ⟨r,hr,lt⟩ := wide (h p)
  exact (mark_ticket W x p v hr lt).sailed hr ha

omit [Code.Phases] [Quartic] [Package] [ActorLaws] in
theorem spare_ticket (x p) (v : Place ℚ) {m : ℝ} (hm : 0 < m) (fee : h p = 1/m^2) :
    ∃ f, Ticket W.B (W.m x p) f ((8/m^2) • tack K x v) := by
  refine ⟨_, mark_ticket W x p v (by positivity) ?_⟩
  rw [fee, ← mul_div_assoc]
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
