module

public import OAI.NumberTheory.Langlands.BlochKato.Hedge.Trail

/-!
# Adding layers ever deeper

Given fitting tubes with tariffs tending to zero, recover the slab tilt:
add a part of each tube but starting deep enough to build a locally finite
supremum.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section Fam _root_.MeasureTheory Filter _root_.Topology Transverse Sheets
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {p : Nat.Primes}
  {R : Radar F} {M : F.Model} {L : Filter ℝ}
  {c s d : ℝ}
  {X Y Z : Strip F p}

def floor (M : F.Model) (p : Nat.Primes) (c s : ℝ) : Strip F p :=
  fun _ t => F.triangle p s (t+c) M.val

lemma floor_housed (M : F.Model) (p : Nat.Primes) (s : ℝ) (hc : 0 ≤ c) (z) :
    Housed M p s c (floor M p c s z) :=
  fun _ => ⟨le_rfl, F.triangle_anti p s (by linarith) _⟩

lemma rolls_floor (M : F.Model) (p : Nat.Primes) (c s z) :
    F.Rolls p s (floor M p c s z) := by
  rw [show floor M p c s z =
    roll (fun t => F.triangle p s t M.val) (-c) from by funext t; simp [roll,floor]]
  exact (F.rolls_triangle p s M.val).roll (-c)

section
variable (M) (c s)

private def gate (n : ℕ) (Y : Strip F p) : Strip F p :=
  fun z t => Y z t ⊓ F.triangle p s (t-c) M.val ⊓ F.triangle p s (n+c) M.val

private def layer (V : ℕ → Strip F p) : ℕ → Strip F p
  | 0 => floor M p c s
  | n+1 => layer V n ⊔ gate M c s n (V n)

variable (V : ℕ → Strip F p)

private def stagger : Strip F p := ⨆ n, layer M c s V n

private lemma layer_mono : Monotone (layer M c s V) :=
  monotone_nat_of_le_succ fun _ => by rw [layer]; exact le_sup_left

private lemma stagger_eq (z) {t : ℝ} {n : ℕ} (ht : t ≤ n) :
    stagger M c s V z t = layer M c s V n z t := by
  rw [stagger,iSup_apply,iSup_apply]
  refine (iSup_le fun m => ?_).antisymm (le_iSup (fun m => layer M c s V m z t) n)
  rcases le_total m n with mn|nm
  · exact layer_mono M c s V mn z t
  · induction m, nm using Nat.le_induction with
    | base => exact le_rfl
    | succ m nm ih =>
      rw [layer]
      refine sup_le ih ?_
      have le : t ≤ m := ht.trans (by exact_mod_cast nm)
      exact inf_le_right.trans ((F.triangle_anti p s (add_le_add le le_rfl) _).trans
        (layer_mono M c s V (Nat.zero_le n) z t))

private lemma below (z) (n : ℕ) {t} (ht : n + 2*c ≤ t) :
    V n z t ⊓ F.triangle p s (t-c) M.val ≤ stagger M c s V z t := by
  refine le_trans ?_ (le_iSup (layer M c s V) (n+1) z t)
  rw [layer]
  refine le_sup_of_le_right (le_inf le_rfl (inf_le_right.trans ?_))
  exact F.triangle_anti p s (by linarith) _

end

variable {V : ℕ → Strip F p} {w : ℕ → ℝ}

private lemma under_gate (c) (h : Path R M d s Y) (n) :
    Under R M (gate M c s n Y) :=
  ⟨fun t => ((h.soft t).inf (Soft.const _)).inf (Soft.const _),
    Eventually.of_forall fun _ _ => inf_le_right.trans (F.triangle_le ..)⟩

private lemma path_layer (hc : 0 ≤ c) (v : ∀ n, Path R M (w n) s (V n)) (n) :
    Path R M c s (layer M c s V n) := by
  induction n with
  | zero =>
    exact ⟨⟨fun _ => Soft.const _, Eventually.of_forall (floor_housed M p s hc)⟩,
      Eventually.of_forall (rolls_floor M p c s)⟩
  | succ n ih =>
    rw [layer]
    refine ⟨⟨fun t => (ih.soft t).sup ((under_gate c (v n) n).soft t), ?_⟩, ?_⟩
    · exact ih.housed.mono fun _ h t =>
        ⟨(h t).1.trans le_sup_left, sup_le (h t).2 (inf_le_left.trans inf_le_right)⟩
    · exact (ih.rolls.and (v n).rolls).mono fun _ ⟨a,b⟩ =>
        a.sup ((b.inf ((F.rolls_triangle p s _).roll c)).inf (.const _))

private lemma path_stagger (hc : 0 ≤ c)
    (v : ∀ n, Path R M (w n) s (V n)) :
    Path R M c s (stagger M c s V) := by
  refine ⟨⟨fun t => ?_, ?_⟩, ?_⟩
  · obtain ⟨n,h⟩ := exists_nat_ge t
    exact ((path_layer hc v n).soft t).congr
      (Eventually.of_forall fun z => (stagger_eq M c s V z h).symm)
  · filter_upwards [ae_all_iff.mpr (fun n => (path_layer hc v n).housed)] with z a t
    obtain ⟨n,h⟩ := exists_nat_ge t
    rw [stagger_eq M c s V z h]
    exact a n t
  · filter_upwards [ae_all_iff.mpr (fun n => (path_layer hc v n).rolls)] with z a
    constructor
    · intro t u le
      obtain ⟨n,h⟩ := exists_nat_ge u
      rw [stagger_eq M c s V z h, stagger_eq M c s V z (le.trans h)]
      exact (a n).anti le
    · intro t x y hx hy
      obtain ⟨n,h⟩ := exists_nat_ge (max t (t+(x+s*y)))
      rw [max_le_iff] at h
      rw [stagger_eq M c s V z h.1, stagger_eq M c s V z h.2]
      exact (a n).step t hx hy

/-- Stagger a sequence of paths whose total tariffs approach zero. -/
theorem stagger_paths (f : Here R M p s) [L.NeBot] (deep : L ≤ atTop) (hc : 0 ≤ c)
    (x : Level R M L c s X)
    (v : ∀ n, Path R M (w n) s (V n)) (fit : ∀ n, Fits R L s (V n) X)
    (h : Tendsto (fun n => ∫ z, tariff R M s (V n) z ∂legMeasure G p) atTop (𝓝 0)) :
    ∃ Y, Path R M c s Y ∧ Fits R L s X Y ∧ Fits R L s Y X ∧
      tariff R M s Y =ᵐ[legMeasure G p] 0 := by
  let Y := stagger M c s V
  have y : Path R M c s Y := path_stagger hc v
  -- Each added tube eventually contributes (at least) its part in the box;
  -- thus X fits into Y since the tubes approach zero total tariff.
  have xy : Fits R L s X Y := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · filter_upwards [(eventually_gt_atTop 0).filter_mono deep] with t ht
      exact hb.trans_le (integral_nonneg (gap_nonneg f.pos ht))
    obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hb)).exists
    have l := (v n).gap_lim f deep x (fit n) _ MeasurableSet.univ
    rw [Measure.restrict_univ] at l
    filter_upwards [l.eventually (gt_mem_nhds hn), (eventually_ge_atTop (n+2*c)).filter_mono deep,
      (eventually_gt_atTop 0).filter_mono deep] with t lt et ht
    refine lt_of_le_of_lt (integral_mono_ae (gap_int f x.toBox.under y.toBox _)
      (gap_int f x.toBox.under (v n).toBox _) ?_) lt
    filter_upwards [x.housed,(v n).housed] with z u a
    let g := R.j p z
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (bounded f z (u.le t) (a t).1)
      ((g.anti_right (below M c s V z n et)).trans_eq (g.trim_inf (u t).2 _)))
      (div_nonneg f.pos.le ht.le)
  -- To get the reverse inclusion, use the finite truncations:
  -- these fit in X, thus have nonnegative finite-depth charges.
  -- Y single-depth charges are inherited thanks to the stagger.
  have each (n) : Fits R L s (layer M c s V n) X := by
    induction n with
    | zero =>
      rw [layer]
      refine tendsto_const_nhds.congr fun t => ?_
      refine (integral_eq_zero_of_ae ?_).symm
      filter_upwards [x.housed] with z u
      change s/t * (R.j p z (F.triangle p s (t+c) M.val) (X z t)).toReal = 0
      rw [(R.j p z).zero (u t).1, ENNReal.toReal_zero, mul_zero]
    | succ n ih =>
      rw [layer]
      exact Fits.sup f deep (path_layer hc v n).toBox.under (under_gate c (v n) n) x.toBox ih
        ((fit n).smaller f deep (v n).toBox.under (under_gate c (v n) n) x.toBox
          (Eventually.of_forall fun _ _ => inf_le_left.trans inf_le_left))
  refine ⟨Y, y, xy, y.finish f deep x xy ?_⟩
  filter_upwards [ae_all_iff.mpr (fun n =>
    (path_layer hc v n).charge_nonneg f deep x (each n))] with z a t ht
  obtain ⟨n,e⟩ := exists_nat_ge t
  unfold Y charge
  rw [stagger_eq M c s V z e]
  exact a n t ht

end OAI.NumberTheory.Langlands.BlochKato.Hedge
