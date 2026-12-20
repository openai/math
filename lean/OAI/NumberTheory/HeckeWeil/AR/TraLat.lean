module

public import OAI.NumberTheory.HeckeWeil.AR.TraSlide

/-!
# The transverse lattice

The transverse space inherits WBT: good paths closed under shift,
meet and join (for meet and join use `Good.combo`). If starting with
BT, tightness follows from density of slid projections: both projection
and slides take tight points to tight points via `tight_map`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology unitInterval
namespace Tra

variable {X : Type*}

section
variable [Axial X] {D : Tits X} {a b : Tra D} {p q : ℝ → X}

lemma Good.shift (hp : Good D p) (u : ℝ) :
    Good D (fun t => shift (p t) u) :=
  fun _ hε => (hp _ hε).mono fun s h t ht => by
    rw [flow_shift, dist_shift]
    exact h t ht

instance : Region.ShiftClosed (carrier D) :=
  ⟨fun ⟨_, hp, hp'⟩ u => ⟨_, hp.shift u, hp'.shiftConst _⟩⟩

instance : Axial (Tra D) := inferInstanceAs (Axial (Region (carrier D)))

lemma rate_tra : rate (Tra D) = rate X := UL.rate_eq (o := D.path) (U := sky) fun _ => rfl

lemma Lim.shift (hp : Lim p a) (u : ℝ) :
    Lim (fun t => shift (p t) u) (shift a u) :=
  ⟨hp.good.shift u, hp.ultra.shiftConst _⟩

lemma proj_shift (D : Tits X) (x : X) (u : ℝ) :
    proj D (shift x u) = shift (proj D x) u :=
  (lim_proj ..).eq ((lim_proj ..).shift u) fun _ => flow_shift ..

lemma slide_shift (a : Tra D) (s u : ℝ) : slide (shift a u) s = shift (slide a s) u :=
  ((a.lim_rep.shift u).slide s).unique ((a.lim_rep.slide s).shift u)

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.len_diff_dist {Y : Type*} [Axial Y] (x y : Y) :
    len x - len y = (dist (shift x 1) y ^ 2 - dist (shift x (-1)) y ^ 2) / 4 := by
  rw [dist_sq_shift, dist_sq_shift]; ring

lemma Lim.len_diff (hp : Lim p a) (hq : Lim q b) :
    Tendsto (fun t => len (p t) - len (q t)) atTop (𝓝 (len a - len b)) := by
  simp_rw [len_diff_dist _ (q _), len_diff_dist a b]
  exact ((((hp.shift 1).dist hq).pow 2).sub (((hp.shift (-1)).dist hq).pow 2)).div_const _

lemma Lim.len_sub (hp : Lim p a) :
    Tendsto (fun t => len (p t) - len (D t)) atTop (𝓝 (len a)) := by
  simpa using hp.len_diff lim_zero

lemma proj_len (D : Tits X) (x : X) : len (proj D x) = len x := by
  -- Distance contraction at arbitrary shift forces equality.
  rw [← sub_eq_zero]
  apply slope_zero (b := size x ^ 2 / 2)
  intro s
  have h := pow_le_pow_left₀ dist_nonneg (dist_proj_le D (shift x s) 0) 2
  rw [proj_shift, proj_zero, dist_origin, dist_origin, size_sq_shift, size_sq_shift,
    rate_tra] at h
  linarith [sq_nonneg (size (proj D x))]

end

section
variable [WBT X] {D : Tits X} {a b : Tra D} {p q : ℝ → X}

lemma Good.inf (hp : Good D p) (hq : Good D q) :
    Good D (fun t => p t ⊓ q t) :=
  hp.combo hq (fun x y => x ⊓ y) dist_inf_le fun x y t =>
    (le_add_of_nonneg_right (sq_nonneg _)).trans
      (map_sort_slack (flow_mono D t) (fun _ _ => dist_flow_le ..) x y)

lemma Good.sup (hp : Good D p) (hq : Good D q) :
    Good D (fun t => p t ⊔ q t) :=
  hp.combo hq (fun x y => x ⊔ y) dist_sup_le fun x y t =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans
      (map_sort_slack (flow_mono D t) (fun _ _ => dist_flow_le ..) x y)

instance : Region.Lat (carrier D) where
  inf_mem := fun ⟨_, hp, hp'⟩ ⟨_, hq, hq'⟩ => ⟨_, hp.inf hq, hp'.inf hq'⟩
  sup_mem := fun ⟨_, hp, hp'⟩ ⟨_, hq, hq'⟩ => ⟨_, hp.sup hq, hp'.sup hq'⟩

instance : WBT (Tra D) := inferInstanceAs (WBT (Region (carrier D)))

lemma Lim.inf (hp : Lim p a) (hq : Lim q b) :
    Lim (fun t => p t ⊓ q t) (a ⊓ b) :=
  ⟨hp.good.inf hq.good, hp.ultra.inf hq.ultra⟩

lemma slide_inf (a b : Tra D) (s : ℝ) :
    slide (a ⊓ b) s = slide a s ⊓ slide b s :=
  ((a.lim_rep.inf b.lim_rep).slide s).unique ((a.lim_rep.slide s).inf (b.lim_rep.slide s))

lemma Lim.sup (hp : Lim p a) (hq : Lim q b) :
    Lim (fun t => p t ⊔ q t) (a ⊔ b) :=
  ⟨hp.good.sup hq.good, hp.ultra.sup hq.ultra⟩

lemma slide_sup (a b : Tra D) (s : ℝ) :
    slide (a ⊔ b) s = slide a s ⊔ slide b s :=
  ((a.lim_rep.sup b.lim_rep).slide s).unique ((a.lim_rep.slide s).sup (b.lim_rep.slide s))

lemma Lim.le (hp : Lim p a) (hq : Lim q b) (h : ∀ᶠ t in atTop, p t ≤ q t) :
    a ≤ b := hp.ultra.le hq.ultra (sky_le h)

lemma proj_mono (D : Tits X) : Monotone (proj D) :=
  fun _ _ h => (lim_proj ..).le (lim_proj ..) (.of_forall fun _ => flow_mono _ _ h)

lemma slide_mono (s : ℝ) : Monotone (fun a : Tra D => slide a s) :=
  fun a b h => inf_eq_left.mp (by rw [← slide_inf, inf_eq_left.mpr h])

lemma Lim.gap (hp : Lim p a) (hq : Lim q b) :
    Tendsto (fun t => gap (p t) (q t)) atTop (𝓝 (gap a b)) :=
  hp.len_diff (hp.inf hq)

lemma Lim.call (hp : Lim p a) (hq : Lim q b) (s : ℝ) :
    Tendsto (fun t => call (p t) (q t) s) atTop (𝓝 (call a b s)) :=
  hq.gap (hp.shift s)

end

end Tra

lemma relative_cap_closure {X : Type*} [WBT X] {x y : X} (hx : Tight x) (hy : Tight y) :
    y ∈ closure {z | ∃ a b, shift x a ≤ z ∧ z ≤ shift x b} := by
  refine closure_minimal (fun y hy => ?_) isClosed_closure hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp hx _ (half_pos hε)
  obtain ⟨a, b, hwy, hyw⟩ : ∃ a b, shift w a ≤ y ∧ y ≤ shift w b := by
    obtain ⟨a, b, h₁, h₂⟩ := Capped.common hw hy
    exact ⟨_, _, le_shift_iff.mp (h₁.le_shift h₂), h₂.le_shift h₁⟩
  refine ⟨y ⊓ shift x b ⊔ shift x a, ⟨a, max a b, le_sup_right,
    sup_le (inf_le_right.trans (monotone_shift x (le_max_right ..)))
      (monotone_shift x (le_max_left ..))⟩, ?_⟩
  have k := (dist_sup_le (y ⊓ shift w b) (shift w a) (y ⊓ shift x b) (shift x a)).trans
    (add_le_add (dist_inf_left_le ..) le_rfl)
  rw [inf_eq_left.mpr hyw, sup_eq_left.mpr hwy, dist_shift, dist_shift, dist_comm w] at k
  linarith

/-- To transfer tightness under a continuous monotone shift-equivariant
map, enough to test on one tight point x: approximate tight points by points
bounded between shifts of x. -/
lemma tight_map {X Y : Type*} [WBT X] [WBT Y] {f : X → Y}
    (hc : Continuous f) (hm : Monotone f)
    (hs : ∀ x t, f (shift x t) = shift (f x) t)
    {x y : X} (hx : Tight x) (hf : Tight (f x)) (hy : Tight y) :
    Tight (f y) := by
  apply closure_minimal _ (isClosed_tight.preimage hc) (relative_cap_closure hx hy)
  rintro z ⟨a, b, ha, hb⟩
  exact (hf.shift a).of_between (hf.shift b)
    ((hs ..).ge.trans (hm ha)) ((hm hb).trans (hs ..).le)

namespace Tra
variable {X : Type*} [WBT X] {D : Tits X}

lemma proj_tight (D : Tits X) {x : X} (hx : Tight x) : Tight (proj D x) :=
  tight_map continuous_proj (proj_mono D) (proj_shift D) tight_zero (by simp) hx

lemma slide_tight (hD : ∀ t, Tight (D t)) {a : Tra D} (ha : Tight a) (s : ℝ) :
    Tight (slide a s) := by
  have h (t : ℝ) (ht : 0 ≤ t) : Tight (slide (0 : Tra D) t) := by
    rw [← proj_zero D, ← proj_flow D 0 ht, flow_zero]
    exact proj_tight D (hD t)
  have hc : Continuous (fun a : Tra D => slide a s) :=
    (show LipschitzWith 1 _ from .of_dist_le_mul (fun x y => by simp)).continuous
  rcases le_total 0 s with hs | hs
  · exact tight_map hc (slide_mono s) (fun x => slide_shift x s)
      tight_zero (h s hs) ha
  · exact tight_map hc (slide_mono s) (fun x => slide_shift x s)
      (h (-s) (neg_nonneg.mpr hs)) (by simp [slide_slide]) ha

end Tra

instance {X : Type*} [BT X] {D : Tits X} : BT (Tra D) where
  tight a := a.induction isClosed_tight
    fun _ _ => Tra.slide_tight (fun _ => bt_tight _) (Tra.proj_tight D (bt_tight _)) _

end OAI.NumberTheory.HeckeWeil.AR
