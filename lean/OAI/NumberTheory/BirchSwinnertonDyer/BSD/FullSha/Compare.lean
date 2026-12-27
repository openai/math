module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Pieces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby.Links.PerLink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap

/-!
# Two comparisons

* Two branches in link. Then both arrows epi. Use the exact formula
for size of a join and the midpoint of the two echo scores on the
link. One d₁ error term with this midpoint, which climbs.
* Any link where one branch movement is valid. Using feed, change
all G pieces by this one movement, not affecting gain. Comparing
pieces on the image of each branch arrow yields a d₁ error term per
branch.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Limits
open P2 P2.H SharedCat P2.SimpleScore
open Classical

variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k}
variable {K₀ K K' : Level} {h : K₀ ≤ K} {h' : K ≤ K'} {p : Nat.Primes}
variable {V M : A.C} [Neutral V] [Neutral M]
variable {Q : Pins K p → SimpleScore (Cut V)} {d : Drum s p K'}
variable {U : d.Point → Gate V M} {Y : SimpleScore (Cut M)}
variable (L : Loaded s Q h h' d U Y)
variable {c : Cubby s h} {T : Tape A} [T.Base]
variable (q : c.Links T h') (l : Link h h') (σ : Branch h)

variable (τ : Branch h)

namespace Loaded

open Cubby MeasureTheory

def delta : ℝ := q.share l (L.F c T) - q.share l (L.G c T)

lemma delta_eq :
    L.delta q l = ∫ t in Set.Ioc (0:ℝ) (4*s.L),
      size (q.basin l (L.F c T) t) - size (q.basin l (L.G c T) t) :=
  (integral_sub (q.basin_integrable l _ (L.rational_F c T))
    (q.basin_integrable l _ (L.rational_G c T))).symm

include L in
lemma mass_pair : mass (V ⊗ M) = 1 := by rw [mass_tensor, L.massV, L.massM, mul_one]

lemma delta_le : L.delta q l ≤ 4*s.L * deg (q.obj l) :=
  (sub_le_self _ (q.share_nonneg ..)).trans (q.share_le l _ (L.rational_F c T) L.mass_pair)

section pair

private lemma delta_whole :
    L.delta q l = ∫ t, size (q.basin l (L.F c T) t) - size (q.basin l (L.G c T) t) := by
  rw [delta_eq]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have he (σ) : (L.F c T σ).level t = (L.G c T σ).level t := by
    rcases le_or_gt t 0 with ha|ha
    · rw [level_top_of_const_le _ (L.F_bounds c T σ).1 ha,
        level_top_of_const_le _ (L.G_bounds c T σ).1 ha]
    · have hb : 4*s.L < t := not_le.mp (fun hn => ht ⟨ha,hn⟩)
      rw [level_bot_of_le_const _ (L.F_bounds c T σ).2 hb,
        level_bot_of_le_const _ (L.G_bounds c T σ).2 hb]
  simp only [Links.basin, Links.piece, he, sub_self]

variable {C : A.C} [Torsion C] (a b : SimpleScore (Subobject C))

lemma trace_beside : (L.beside σ a).trace = (L.over a).trace := by
  simp only [beside, over, trace_box, shade, RIso.trace_act]

lemma d₁_beside : (L.beside σ a).d₁ (L.beside σ b) = a.d₁ b := by
  simp only [beside, d₁_box_right, L.mass_pair, one_mul]

lemma d₁_over : (L.over a).d₁ (L.over b) = a.d₁ b := by
  simp only [over, d₁_box_right, L.mass_pair, one_mul]

private lemma trace_shift :
    (L.beside σ a ⊔ L.beside τ b).trace - (L.over a ⊔ L.over b).trace ≤
      (L.beside σ (mid a b)).d₁ (L.beside τ (mid a b)) := by
  have h1 := d₁_triangle (L.beside σ a) (L.beside σ (mid a b)) (L.beside τ b)
  rw [d₁_beside, d₁_mid, d₁_trace_sup, trace_beside, trace_beside] at h1
  have h2 := d₁_triangle (L.beside σ (mid a b)) (L.beside τ (mid a b)) (L.beside τ b)
  rw [d₁_beside, d₁_mid'] at h2
  have h3 := d₁_trace_sup (L.over a) (L.over b)
  rw [d₁_over] at h3
  linarith only [h1, h2, h3, d₁_nonneg (L.beside σ (mid a b)) (L.beside τ (mid a b))]

variable [Epi (q.arrow l σ)]

lemma piece_F_epi (t) :
    q.piece l σ (L.F c T σ) t = (L.beside σ (q.echo l σ)).level t := by
  rw [L.piece_F q l σ (q.arrow l σ) (𝟙 _) (q.kill l) (Category.comp_id _)]
  simp
  rfl

lemma piece_G_epi (t) :
    q.piece l σ (L.G c T σ) t = (L.over (q.echo l σ)).level t := by
  rw [L.piece_G q l σ (q.arrow l σ) (𝟙 _) (q.kill l) (Category.comp_id _)]
  simp
  rfl

lemma pair [Epi (q.arrow l τ)] (hp : l.cell = {σ,τ}) :
    L.delta q l ≤
      (L.beside σ (mid (q.echo l σ) (q.echo l τ))).d₁
      (L.beside τ (mid (q.echo l σ) (q.echo l τ))) := by
  refine le_trans (le_of_eq ?_) (L.trace_shift σ τ (q.echo l σ) (q.echo l τ))
  rw [delta_whole, trace_sub]
  simp only [Links.basin, hp, Finset.sup_insert, Finset.sup_singleton, level_sup,
    L.piece_F_epi q l σ, L.piece_F_epi q l τ, L.piece_G_epi q l σ, L.piece_G_epi q l τ]

end pair

end Loaded

namespace Cubby.Links

abbrev im := imageSubobject (q.arrow l σ)

omit [T.Base] in
lemma kill_im : (l.depth s A).Kills (q.im l σ : A.C) :=
  (q.kill l).of_mono (q.im l σ).arrow

def glow : SimpleScore (Subobject (q.im l σ : A.C)) :=
  c.shimmer T σ (factorThruImageSubobject _)

end Cubby.Links

namespace Loaded

open Cubby MeasureTheory

private lemma piece_dist (hv : (L.move τ).Valid (l.depth s A).zone) (t : ℝ) :
    dist (q.piece l σ (L.F c T σ) t)
      ((q.piece l σ (L.G c T σ) t).push ((L.move τ).hom.feed _)) ≤
    dist ((L.beside σ (q.glow l σ)).level t)
      ((L.beside τ (q.glow l σ)).level t) := by
  have he : factorThruImageSubobject (q.arrow l σ) ≫ (q.im l σ).arrow = q.arrow l σ := by
    simp [Links.im]
  rw [L.piece_G_feed q l σ _ _ (q.kill_im l σ) he τ hv,
    L.piece_F q l σ _ _ (q.kill_im l σ) he]
  exact Torsion.dist_push_le ..

private lemma rough_bound (hv : (L.move τ).Valid (l.depth s A).zone) (t : ℝ) :
    size (q.basin l (L.F c T) t) - size (q.basin l (L.G c T) t) ≤
      ∑ σ ∈ l.cell, dist ((L.beside σ (q.glow l σ)).level t)
        ((L.beside τ (q.glow l σ)).level t) := by
  let e := (L.move τ).feed _ _ (q.kill l) hv
  have he :
      size ((q.basin l (L.G c T) t).push e.hom) = size (q.basin l (L.G c T) t) :=
    subdeg_push_mono ..
  rw [← he]
  refine (size_sub_le_dist ..).trans ?_
  rw [Links.basin, Links.basin, Subobject.push_finset_sup]
  exact (dist_finset_sup_le ..).trans (Finset.sum_le_sum fun σ _ =>
    L.piece_dist q l σ τ hv t)

lemma rough (hv : (L.move τ).Valid (l.depth s A).zone) :
    L.delta q l ≤
      ∑ σ ∈ l.cell, (L.beside σ (q.glow l σ)).d₁ (L.beside τ (q.glow l σ)) := by
  let f (σ : Branch h) (t : ℝ) := dist ((L.beside σ (q.glow l σ)).level t)
    ((L.beside τ (q.glow l σ)).level t)
  have hi (σ) : Integrable (f σ) := integrable_d₁ ..
  rw [delta_eq]
  calc
    _ ≤ ∫ t in Set.Ioc (0:ℝ) (4*s.L), ∑ σ ∈ l.cell, f σ t :=
      integral_mono ((q.basin_integrable l _ (L.rational_F c T)).sub
        (q.basin_integrable l _ (L.rational_G c T)))
        (integrable_finsetSum _ (fun σ _ => (hi σ).integrableOn))
        (L.rough_bound q l τ hv)
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun σ _ => (hi σ).integrableOn)]
      exact Finset.sum_le_sum fun σ _ =>
        setIntegral_le_integral (hi σ) (Filter.Eventually.of_forall fun _ => dist_nonneg)

end Loaded
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
