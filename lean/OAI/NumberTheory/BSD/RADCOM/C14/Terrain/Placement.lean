module
public import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Climb
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Primitive
import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Veil
import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Basic
import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Basic

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Terrain

open Sheet Coh Arr Ob Cut OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open scoped BigOperators

variable {W : Coh} {Λ R : Type} [AddCommGroup Λ] [Fintype R] [AddCommGroup R] {p : Param}
variable (L : Lodge W R) (V : Vt W p Λ) (H : Hz W p Λ) (a : R →+ Sites p Λ)

/-- The ridge uses this tile mesh for tiers. -/
structure Mesh [W.Here] (w : ℝ) (m : ℕ) (Z : Ridge W R) : Prop where
  good : Z.Good V.D L.rel
  pos : 0 < m
  tier (r s B u) : Z.tier r s B u = (tiles p w m s).sup
    (fun j => V.rect (a r) (face p w j) B u)

namespace Route
variable {L V H a} {w c e : ℝ} [BackAPI] [W.Here] (rte : Route L V H a w c e)
include rte
variable {m : ℕ} {Z : Ridge W R} {B : Box}

theorem lift (mesh : Mesh L V a w m Z) (hb : B ≤ active p c)
    {t gain} (boost : Boost p w c e m B t gain) (r s) :
    Z.tier r s B 0 * layer H L.K a (a r) t ≤
      veil L V H a c e B 0 ⊔ Z.tier r (s+gain) B 0 * (W.H L.U).full := by
  obtain ⟨d,hd,hgain,margin⟩ := boost
  have hv := rte.cliff.toGood
  have hh := rte.site.toGood
  -- Vertical tile × horizontal generator.
  rw [mesh.tier r s, finset_sup_mul]
  refine Finset.sup_le fun j hj => ?_
  refine ((layer_spans hh (K_le rte.lg) a _ _).mulLeft _).le ?_
  intro r' y hy hy'
  rw [← rte.rect (hv.rect_le ..) (hh.le ..)]
  refine through (W.H (V.D.S B 0 * H.E)).full fun U hu =>
    (rte.summit.advances r' B hb).drop (a r)
      (fun i => (face_pos rte.width j i).le) hy hd
      (fun i => (face_le rte.width j i).trans (grain_small p rte.width))
      (fun _ hx => (add_le_add hy' le_rfl).trans_lt (margin _ hx))
      U ?_ ?_
  · exact hu _ (Duo.cone_le_full hv hh ..)
      (le_sup_of_le_left ((veil_spans ..).gens r'))
  intro z hz hz' drop
  refine hu _ ?_ (le_sup_of_le_right ?_)
  · rw [W.H_mul]
    exact mul_le_full (hv.rect_le ..) le_rfl
  -- Lowered vertical depth promotes to the higher tier.
  rw [rte.rect (hv.rect_le ..) le_rfl]
  obtain ⟨k,hk,le⟩ := tile_drop mesh.pos rte.width hgain hj hz hz' drop
  refine mul_le_mul' ?_ ?_
  · rw [mesh.tier]
    exact Finset.le_sup_of_le hk (hv.mono _ le B 0)
  · rw [rte.site.U_eq, W.H_mul]
    exact mul_le_full (K_le rte.lg _) le_rfl

theorem lift_age [DrumAPI] [Duo.API] (mesh : Mesh L V a w m Z) (hb : B ≤ active p c)
    {n j} (hj : age B n j ≤ B) {t gain} (boost : Boost p w c e m (age B n j) t gain) (r s) :
    Z.inAge V.D B n j r s * layer H L.K a (a r) t ≤
      veil L V H a c e B 0 ⊔ Z.inAge V.D B n j r (s+gain) * (W.H L.U).full := by
  have q (s Y) (hy : Y ≤ (W.H L.U).full) :
      ((V.D.extend L.U).up (age B n j) B 0).map (Z.tier r s (age B n j) 0 * Y)
      = Z.inAge V.D B n j r s * Y := by
    rw [Drum.up_extend, Ridge.inAge, map_mul_id _ hy]
    rw [rte.cliff.drum.src_up]
    exact (((mesh.good.stitched r s).stable _).regular _).le
  rw [← q s _ (rte.site.layer_bdd rte.lg ..)]
  refine (map_mono _ (rte.lift mesh (hj.trans hb) boost r s)).trans ?_
  rw [map_sup, q _ _ le_rfl]
  exact sup_le_sup_right (rte.sheet.up hj 0) _

end Route

/-- Uniform vertical increments and decreasing horizontal factor.
Only need an upper bound. -/
theorem staircase {C : Sheet} [C.Length] [C.Ranked]
    [C.Tensor] [C.Rectangle] [C.ProductLength]
    (X Y : ℕ → C.Cut) (n : ℕ) (dx : ℝ)
    (inc : ∀ j < n, X j ≤ X (j+1)) (anti : Antitone Y)
    (mass : ∀ j ≤ n, len (X j) = j * dx) :
    len ((Finset.range n).sup fun j => X (j+1) * Y j) ≤
      dx * ∑ j ∈ Finset.range n, len (Y j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev : X n * Y n ≤ (Finset.range n).sup (fun j => X (j+1) * Y j) := by
      cases n with
      | zero =>
        have zero : ⊥ = X 0 := eq_of_len_eq bot_le (by rw [mass 0 (by omega)]; simp)
        rw [← zero, bot_mul_cut]; exact bot_le
      | succ n =>
        exact Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_self n))
          (mul_le_mul' le_rfl (anti (Nat.le_succ n)))
    have h := (gap_anti_right (X (n+1) * Y n) prev).trans (gap_mul_right_le ..)
    rw [gap_eq_sup, gap_eq_sup, sup_of_le_left (inc _ (by omega)),
      mass _ le_rfl, mass n (by omega), Nat.cast_add, add_mul, Nat.cast_one, one_mul,
      add_sub_cancel_left, sub_le_iff_le_add'] at h
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.sup_insert, mul_add]
    exact h.trans (add_le_add (ih (fun _ h => inc _ (by omega))
      (fun _ h => mass _ (by omega))) le_rfl)

theorem len_join_bounded {C : Sheet} [C.Length] {ι : Type*} (s : Finset ι) (U : ι → C.Cut)
    {b : ℝ} (h : ∀ i, len (U i) ≤ b) : len (s.sup U) ≤ s.card * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm]
    exact (len_sup_le ..).trans (add_le_add (h i) ih)

/-- Vertical packet at an age. -/
def stepCut (B : Box) (n : ℕ) (t : Sites p Λ) (δ : ℝ) (j : ℕ) :=
  V.raised t (fun _ => δ) (age B n j) B 0

/-- One staircase at a mesh label. -/
def stairs (B : Box) (n : ℕ) (e δ : ℝ) (t : Sites p Λ) :=
  (Finset.range n).sup fun j =>
    stepCut V B n t δ (j+1) * layer H L.K a t (over p n e j)

namespace Route
variable {L V H a} {w c e : ℝ} [BackAPI] [W.Here] (rte : Route L V H a w c e)
include rte
variable {m n : ℕ} {B : Box} {h δ : ℝ}

theorem cover (hb : FullBox p c B) (fine : Fine p w c h n m) (S : Finset Λ)
    (net : Netting p w c n S.card δ) :
    veil L V H a c e B 0 ≤
      (Fintype.piFinset (fun _ => S)).sup (stairs L V H a B n e δ) := by
  refine (veil_spans ..).le fun r => ?_
  refine through (W.H (V.D.S B 0) * W.H H.E).full fun U hu => ?_
  refine (rte.summit.advances r B hb.1).cover S δ (tick p n) net.pos net.le
    (fun _ => net.full hb.1) ?_ ?_ U ?_
  · intro t ht
    linarith only [net.small hb.1 ht, tick_pos p fine.steps]
  · intro t ht
    linarith only [fine.small hb.1 ht, tick_pos p fine.steps, tick_small p fine.steps]
  -- Promote both factors to an age step.
  intro A t y hab ht hy hy'
  have hv := rte.cliff.toGood
  have hh := rte.site.toGood
  refine hu _ (mul_le_full (hv.raised_le ..) (hh.le ..)) ?_
  rw [rte.rect (hv.raised_le ..) (hh.le ..)]
  obtain ⟨j,haj,hw⟩ := slab fine.steps fine.weight hb hab e
  refine Finset.le_sup_of_le (Fintype.mem_piFinset.mpr ht) ?_
  unfold stairs
  exact Finset.le_sup_of_le (Finset.mem_range.mpr j.isLt) (mul_le_mul'
    (hv.raised_mono haj (age_le B fine.steps j.isLt) ..)
    ((layer_spans hh (K_le rte.lg) ..).gens _ _ hy (hy'.trans hw)))

variable [DrumAPI]

theorem stair_len (B : Box) (t : Sites p Λ) (hn : 0 < n) (δ : ℝ) (hd : δ ∈ Set.Icc 0 w) :
    len (stairs L V H a B n e δ t) ≤ W.r (V.D.S B 0 * L.U) * (δ / w)^p.d *
      (𝔼 j : Fin n, beta L H a (over p n e j)) := by
  have hv := rte.cliff.toGood
  refine (staircase _ _ _ (W.r (V.D.S B 0) / n * (δ / w)^p.d) ?_ ?_ ?_).trans_eq ?_
  · intro j hj
    exact hv.raised_mono (age_mono B n (Nat.le_succ j)) (age_le B hn hj) ..
  · intro i j hij
    exact layer_mono rte.site.toGood (K_le rte.lg) a t (over_anti p hn hij)
  · intro j hj
    rw [stepCut, Duo.Vt.raised, (hv.drum.mono_up (age_le B hn hj) _).len_map,
      rte.cliff.mass _ _ _ _ hd, hv.drum.rank_S, hv.drum.rank_S, age_mass]
    · ring
    rw [hv.drum.src_up]
    exact hv.rect_le ..
  · simp_rw [rte.site.len_layer rte.lg]
    rw [← Finset.mul_sum, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun j => beta L H a (over p n e j)), W.r_mul]
    ring

theorem rank [Infinite Λ] (hb : FullBox p c B) (fine : Fine p w c h n m) :
    len (veil L V H a c e B 0) ≤ W.r (V.D.S B 0 * L.U) *
      ((𝔼 j : Fin n, beta L H a (pass p n e j)) + c / (height p w + h)) := by
  obtain ⟨k,_,δ,net⟩ := fine.netting
  obtain ⟨S,rfl⟩ := Finset.exists_card_eq (α := Λ) k
  refine (len_mono (rte.cover hb fine S net)).trans ?_
  refine (len_join_bounded _ _ (fun t =>
    rte.stair_len B t fine.steps δ ⟨net.pos.le,net.le⟩)).trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, mul_assoc (W.r _), mul_left_comm _ (W.r _), ← mul_assoc ((S.card : ℝ)^_),
    ← mul_pow, ← mul_div_assoc, net.mass]
  exact mul_le_mul_of_nonneg_left (fine.ratio e _ (rte.site.beta_mem rte.lg)) (W.r_nonneg _)

end Route

variable {L V H a}
theorem Route.place [W.Here] [BackAPI] [DrumAPI] [Duo.API] [Infinite Λ]
    {w c e h : ℝ} {m n : ℕ} (rte : Route L V H a w c e) {Z : Ridge W R}
    (mesh : Mesh L V a w m Z) (fine : Fine p w c h n m) :
    ∃ P : Placement W R, P.Good L p V.D Z c (height p w + h) := by
  let P : Placement W R :=
    { n := n
      B := fun r j => layer H L.K a (a r) (pass p n e j)
      k := fun j => beta L H a (pass p n e j)
      V := veil L V H a c e }
  have he := rte.summit.gate
  refine ⟨P, {
    pos := fine.steps
    le r j := rte.site.layer_bdd rte.lg _ _
    contains r j := rte.site.contains rte.lg r (pass_ok p he j.isLt).1
    len r j := rte.site.len_layer rte.lg _ _
    bound j := rte.site.beta_le rte.lg (pass_ok p he j.isLt).2
    splits := rte.splits
    cost := rte.cost.2
    tests := ?_
  }⟩
  intro I hi
  have hb := full_withBand hi
  refine ⟨rte.rank hb fine, ?_, ?_⟩
  · intro r j s
    obtain ⟨gain,pos,boost⟩ := fine.shallow e hb j.val
    exact ⟨s+gain, lt_add_of_pos_right _ pos,
      rte.lift_age mesh hb.1 (age_le _ fine.steps j.isLt) boost r s⟩
  · intro r j s
    have hj := age_le ((active p c).withBand I) fine.steps j.isLt
    exact (mul_le_mul' le_rfl (rte.site.contains rte.lg r le_rfl)).trans
      (rte.lift_age mesh hb.1 hj (fine.deep he (hj.trans hb.1)) r s)

public theorem climb [BackAPI] [DrumAPI] [Duo.API] : Climb := by
  constructor
  intro W _ Λ R _ _ _ _ p L pr lg lp H a site matched
  refine ⟨lg, lp, ?_⟩
  intro s hne hs h hh
  -- One wide width and one mesh.
  obtain ⟨u,hu⟩ := Filter.eventually_atTop.1 (fines p s hs hh)
  obtain ⟨w,hw⟩ := exists_rat_gt (max u 0)
  obtain ⟨n,m,fine⟩ := hu w ((le_max_left u 0).trans hw.le)
  have hw0 := (le_max_right u 0).trans_lt hw
  obtain ⟨c₀,h₀⟩ := hne
  have hm := (fine c₀ h₀).bins
  -- One drum and ridge.
  obtain ⟨V,cliff,all⟩ := matched w (by exact_mod_cast hw0)
  have hp := cliff.prime
  subst pr
  obtain ⟨Z,hZ,M,tier⟩ := cliff.ridge m hm
  refine ⟨V.D, Z, cliff.drum, rfl, hZ, ?_⟩
  -- Separate thresholds/placements.
  intro c hc
  obtain ⟨e,summit⟩ := all (fine c hc).toWide
  have rte : Route L V H a w c e := ⟨lg,site,cliff,summit,hw0⟩
  rw [M]
  exact rte.place ⟨hZ,hm,tier⟩ (fine c hc)

end OAI.NumberTheory.BSD.RADCOM.C14.Terrain
