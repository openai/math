module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Bounds
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay

/-! # Basic facts on small simplex shapes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

open Real OAI.NumberTheory.HeckeWeil.AR

structure Dimensions (B : Box) (x e h : ℝ) : Prop where
  lo : B.lo = x
  hi : B.hi = x + e
  ell : B.ell = e
  height : B.h = h

lemma dimensions_region (x : ℝ) {e h : ℝ} (he : e ∈ Set.Ioc 0 0.54) (hh : 0 ≤ h) :
    Dimensions (region x e h) x e h := by
  rw [region, dite_eq_left ⟨he.1, he.2⟩]
  exact ⟨rfl, rfl, Band.ell_ofEll x e he.1 he.2, Band.h_box_of_nonneg _ hh⟩

lemma Dimensions.mass {B x e h} (d : Dimensions B x e h) :
    B.mass = h * e := by rw [Box.mass, d.height, d.ell]

namespace Play
variable {E : Curve} {g : ℕ}

def span (s : Play E g) (x : ℝ) : Box := region x (2*s.radius) s.radius

namespace Ready
variable {s : Play E g} (h : s.Ready)
include h

lemma shape (c : Cluster E g) (r : ℝ) :
    Dimensions (s.shape c r).box (c.x + r*s.radius) s.radius s.radius :=
  dimensions_region _ (by pmoney h only) h.radp.le

lemma span (x : ℝ) : Dimensions (s.span x) x (2*s.radius) s.radius :=
  dimensions_region _ (by pmoney h only) h.radp.le

lemma span_mass (x : ℝ) : (s.span x).mass ≤ s.W := by
  rw [(h.span x).mass]
  pmoney h only

lemma span_pos (x : ℝ) : 0 < (s.span x).h := by
  rw [(h.span x).height]
  exact h.radp

lemma le_span (c : Cluster E g) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    (s.shape c r).box ≤ s.span c.x := by
  rw [Box.le_def, Band.le_def, (h.shape c r).lo, (h.shape c r).hi, (h.shape c r).height,
    (h.span _).lo, (h.span _).hi, (h.span _).height]
  money only [hr, h.radp]

lemma valid {c : Cluster E g} (hc : s.Legal c) (r : ℝ) :
    (s.shape c r).Valid s.W s.k where
  pos := by rw [(h.shape c r).height]; exact h.radp
  mass := by rw [(h.shape c r).mass]; pmoney h only
  depth := h.depth_le
  rational := hc
  coeff i := (inv_pos.mpr (h.vp i.succ)).le

lemma small_cap {c : Cluster E g} (hc : s.Legal c) (r : ℝ) :
    InCap 0 1 (s.small c r) := h.prices.sim_cap _ (h.valid hc r)

lemma off_unit (b : Fin s.n) (t : Fin (grids g s.n)) :
    off g s.n b t ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := off_mem' h.three b t
  exact ⟨h₁, h₂.trans_lt (sub_lt_self _ (one_div_pos.mpr h.np))⟩

end Ready

variable {s : Play E g} {deck : Finset (Cluster E g)}

lemma mem_pool {f : s.A.X} :
    f ∈ s.pool deck ↔
      ∃ c ∈ deck, ∃ (b : Fin s.n) (t : Fin (grids g s.n)), s.card c b t = f := by
  simp only [pool, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists, Fin.exists_iff, exists_prop]
  constructor
  · rintro ⟨c,b,t,⟨hc,hb,ht⟩,e⟩
    exact ⟨c,hc,b,hb,t,ht,e⟩
  · rintro ⟨c,hc,b,hb,t,ht,e⟩
    exact ⟨c,b,t,⟨hc,hb,ht⟩,e⟩

lemma card_mem {c} (hc : c ∈ deck) (b : Fin s.n) (t : Fin (grids g s.n)) :
    s.card c b t ∈ s.pool deck :=
  mem_pool.mpr ⟨_,hc,_,_,rfl⟩

lemma pool_card :
    (s.pool deck).card ≤ deck.card * (s.n * grids g s.n) := by
  classical
  unfold pool
  exact Finset.card_image_le.trans (by simp)

/-- A small-simplex flag (arbitrary offset). -/
def IsSmall (s : Play E g) (a : s.A.X) : Prop :=
  ∃ c, s.Legal c ∧ ∃ r, s.small c r = a

lemma Usable.isSmall {todo} (d : s.Usable todo deck) {a} (ha : a ∈ s.pool deck) :
    s.IsSmall a := by
  obtain ⟨c,hc,b,t,e⟩ := mem_pool.mp ha
  exact ⟨_, d.legal c hc, _, e⟩

lemma aperture (s : Play E g) (c : Cluster E g) (r : ℝ) (i : Fin g) :
    s.R / (s.shape c r).c i = s.R * v s.n s.j i.succ :=
  div_inv_eq_mul ..

/-- Deck-scale budget, ignoring frequency. -/
def principal (s : Play E g) (c : Cluster E g) : ℝ :=
  s.W + s.R * ∑ i, E.height (c.P i)

lemma Ready.budget (h : s.Ready) (c : Cluster E g) (r : ℝ) :
    (s.shape c r).budget s.R s.W s.C s.k ≤ s.principal c + slack s.n / 8 := by
  let d i := s.R / max ((s.shape c r).c i) 1
  let fee i := d i * (1 + log (s.R / d i))
  have term (i : Fin g) : |fee i| ≤ N s.n ^ (-0.8 : ℝ) := by
    have one : 1 ≤ (s.shape c r).c i := (one_le_inv₀ (h.vp _)).mpr (h.v_le_one _)
    dsimp only [fee, d]
    rw [max_eq_left one, aperture]
    pmoney h only
  have sum : |∑ i, fee i| ≤ g * N s.n ^ (-0.8 : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _ => term i)).trans ?_)
    simp
  refine add_le_add le_rfl ?_
  rw [(h.shape c r).height, (h.shape c r).ell]
  change _ * (_ + ∑ i, fee i) ≤ _
  pmoney h only [sum]

lemma Ready.rate (h : s.Ready) (c : Cluster E g) {P r : ℝ}
    (hp : 1 ≤ P) (hc : s.principal c ≤ P * (1 + slack s.n / 8))
    (hr : r ≤ 1) :
    (s.shape c r).box.nuHi * (s.shape c r).budget s.R s.W s.C s.k ≤
      exp c.x * P * (1 + slack s.n) := by
  have hs : 0 ≤ slack s.n := by unfold slack; exact rpow_nonneg h.Np.le _
  have hdr : exp (2*s.radius) ≤ 1 + slack s.n / 4 := by
    rw [← sub_le_iff_le_add']
    exact (le_abs_self _).trans ((abs_exp_sub_one_le (by pmoney h only)).trans (by pmoney h only))
  have hb : (s.shape c r).budget s.R s.W s.C s.k ≤ P * (1 + slack s.n / 4) := by
    refine (h.budget c r).trans ?_
    nlinarith only [hc, hp, hs]
  rw [Band.nuHi, (h.shape c r).hi, add_assoc, exp_add, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans ?_)
    (exp_pos _).le
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hp)
  have he : exp (r*s.radius+s.radius) ≤ 1 + slack s.n / 4 :=
    (exp_le_exp.mpr (by money only [hr, h.radp])).trans hdr
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  have hs' : slack s.n ≤ 1 := by pmoney h only
  nlinarith only [hs, hs']

end Play
end OAI.NumberTheory.BSD.RADCOM.Find
