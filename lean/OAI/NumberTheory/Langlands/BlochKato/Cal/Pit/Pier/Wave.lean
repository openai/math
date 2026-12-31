module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Peak

/-!
# Arc families

Wave: peak itinerary and width. Choose the side, and a fixed positive
constant factor for the aperture unit. Relative arcs (ridges), axis
pools and bands (poles). Also medium arcs at fixed centers.

Verifies hot-band budgets, geometry parameters, and the medium side
of reverse-transfer.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter Pump


abbrev small (k) := (EE 0.406 k)⁻¹
abbrev deep := EE 0.4049

lemma small_pos (k) : 0 < small k := inv_pos.mpr (EE_pos ..)
lemma deep_pos (k) : 0 < deep k := EE_pos ..

lemma deep_M : home.M 0.4049 deep := Run.M.self

structure Grain where
  val : ℝ
  pos : 0 < val

def ordinary : Grain := ⟨1,one_pos⟩

def grain (g : Grain) (k) := g.val * small k

lemma grain_pos (g k) : 0 < grain g k := mul_pos g.pos (small_pos _)
lemma grain_one (k) : grain ordinary k = small k := one_mul _

lemma grain_tiny (g) {q} (h : 0 < q) (b : q ≤ 0.405) : home.N q (grain g) :=
  (Run.M.const _).mn (.inv h (by linarith))

lemma grain_M (g) : home.M 0.407 (fun k => (grain g k)⁻¹) :=
  ((Run.M.self.weaken (by norm_num : (0.406:ℝ) ≤ 0.407)).mul (.const (g.val)⁻¹)).congr
    (.of_forall fun _ => by beta_reduce; rw [grain,mul_inv_rev,small, inv_inv]; rfl)

variable (μ : Mission)

lemma estimate : ∃ C, 0 < C ∧ ∀ k, (view μ k).Estimate μ.S (1/10) C :=
  let ⟨C,p,e⟩ := μ.budget.estimate _ (arch μ) (1/10)
  ⟨C,p,fun k => e _ _ (view_ready μ k)⟩

structure Wave where
  r : Width
  pk : Peak

variable {μ}

namespace Wave

variable (w : Wave) (μ : Mission)

/-- Width center (positive). -/
abbrev center := w.pk.center μ
abbrev turn := w.pk.turn
abbrev pool (k) := Pier.pool μ w.r (w.center μ k)
abbrev vol (k) := Real.exp (w.center μ k) * breadth μ w.r

lemma site : ∀ᶠ k in home.f, (w.pool μ k).At w.r (w.center μ k) :=
  at_pool ((w.pk.high μ).mono fun _ e => (le_add_of_nonneg_right zero_le_one).trans e)

lemma vol_pos (k) : 0 < w.vol μ k := mul_pos (Real.exp_pos _) (breadth_pos ..)

lemma huge (g) {q} (b : q ≤ 0.405) :
    ∀ᶠ k in home.f, 2 * yard q k 10000 ≤ grain g k * w.vol μ k := by
  have n : home.N 0.407 (fun k => (grain g k * w.vol μ k)⁻¹) :=
    (((Run.M.const (breadth μ w.r)⁻¹).mn (w.pk.immense μ)).nm (grain_M g)).congr
      (.of_forall fun _ => by beta_reduce; rw [vol,mul_inv_rev,mul_inv_rev])
  have m : home.M 0.407 (fun k => 2 * yard q k 10000) :=
    (Run.M.const _).mul ((Run.M.yardstick (p := home) (a := q) 10000).weaken (by linarith))
  exact m.covers (x := fun k => grain g k * w.vol μ k) n
    (.of_forall fun _ => mul_pos (grain_pos ..) (vol_pos ..))

variable (i : Bool) (g : Grain)

/-- Pole over the wave pool. -/
abbrev pole (k) : Pole μ k := ⟨i,w.pool μ k,grain g k,grain_pos ..⟩

/-- High relative arc. -/
abbrev ridge (k) : Arc μ k :=
  ⟨if i then .up else .down, w.r, outward i (w.center μ k), grain g k, grain_pos ..⟩

lemma pole_hot {q} (b : q ≤ 0.405) :
    ∀ᶠ k in home.f, (w.pole μ i g k).band.Hot (yard q k) i := by
  filter_upwards [w.site μ,w.huge μ g b] with k h l
  refine Pole.hot _ _ (le_trans ?_ (mul_le_mul_of_nonneg_left h.lower (grain_pos g k).le))
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (by norm_num)).mpr ((mul_comm ..).trans_le l)

lemma side (k) : (w.ridge μ i g k).i = i := by cases i <;> rfl

lemma falls (k) : (w.ridge μ i g k).falls = !i := by cases i <;> rfl

lemma center_eq (k) : (w.ridge μ i g k).center = w.center μ k := by
  cases i
  · exact neg_neg _
  · rfl

lemma outer :
    ∀ᶠ k in home.f, (w.ridge μ i g k).Outer := by
  filter_upwards [w.pk.ready μ] with k h
  refine ⟨?_,by rw [center_eq]; exact h.high,by rw [side,falls]; cases i <;> decide⟩
  change -(k:ℝ) ≤ outward i _ - w.r.w ∧ outward i _ + w.r.w ≤ k
  have p : 0 < w.center μ k := h.pos
  have t : w.center μ k + 1 ≤ k := h.fits
  unfold outward
  split <;> constructor <;> linarith [w.r.small]

lemma ridge_U (k) : (w.ridge μ i g k).U i = grain g k * Real.exp (w.center μ k) := by
  rw [Arc.U,Arc.curving (h := by rw [falls]; cases i <;> decide)]
  cases i
  · exact congrArg (fun z => grain g k * Real.exp z) (neg_neg _)
  · rfl

lemma ridge_U' (k) : (w.ridge μ i g k).U (!i) = grain g k := by
  rw [Arc.U, ← falls w μ i g k, Arc.same]

lemma ridge_T (k) : (w.ridge μ i g k).T = grain g k * w.vol μ k := by
  rw [Arc.T,Arc.mass,side,ridge_U,Arc.factor,falls,ite_eq_right (by cases i <;> decide),
    mul_assoc]

lemma ridge_leak (k) : (w.ridge μ i g k).mass (!i) = grain g k * flat μ w.r := by
  rw [Arc.mass,ridge_U',Arc.factor,falls,ite_eq_left rfl]

lemma flares {q} (p : 0 < q) (b : q ≤ 0.405) :
    ∀ᶠ k in home.f, (w.ridge μ i g k).Flares i (yard q k) := by
  obtain ⟨C,_,c⟩ := estimate μ
  have u := (grain_tiny g p b).nm (.const (flat μ w.r))
  have e := (((Run.M.const (8 * C)).mul ((Run.M.const 1).add (home.m_width p))).mn
    (grain_tiny g p b)).nm (.const (breadth μ w.r)⁻¹)
  filter_upwards [w.outer μ i g,w.huge μ g b,precise μ w.r p b,u.fits_yard (-10000),
    e.fits_yard (-10000)] with k h l d u e
  refine ⟨h,w.side ..,⟨h.frame.good,w.side ..,?_,?_,?_⟩,d⟩
  · rw [h.frame.T,ridge_T]
    exact (le_mul_of_one_le_left ((yard q k).nn _) (by norm_num : (1:ℝ) ≤ 2)).trans l
  · rw [h.frame.leak,side,ridge_leak]
    exact u
  · apply (h.frame.energy (c k)).trans
    rw [side,ridge_U,ridge_U',h.frame.T,ridge_T]
    apply le_trans _ (mul_le_mul_of_nonneg_left e
      (mul_pos (grain_pos ..) (vol_pos ..)).le)
    apply le_of_eq
    dsimp only [home,vol,id_eq]
    field_simp [(breadth_pos μ w.r).ne']

end Wave

structure Tile where
  r : Width
  x : ℝ

namespace Tile

variable (v : Tile) (μ : Mission)

abbrev arc (k) : Arc μ k := ⟨.mid,v.r,v.x,deep k,deep_pos k⟩

lemma U (k) : (v.arc μ k).U true = deep k := (v.arc μ k).same _

lemma U' (k) : (v.arc μ k).U false = deep k * Real.exp (-v.x) :=
  (v.arc μ k).curving _ (by change false ≠ true; decide) _

lemma T (k) : (v.arc μ k).T = deep k * flat μ v.r :=
  (v.arc μ k).mass_same

lemma leak (k) : (v.arc μ k).mass false =
    deep k * Real.exp (-v.x) * breadth μ v.r :=
  (v.arc μ k).mass_curving (by change false ≠ true; decide)

lemma framed : ∀ᶠ k in home.f, (v.arc μ k).Framed :=
  (home.grow.eventually (eventually_ge_atTop (|v.x| + v.r.w))).mono fun k l => by
    change -(k:ℝ) ≤ v.x - v.r.w ∧ v.x + v.r.w ≤ (k:ℝ)
    change |v.x| + v.r.w ≤ (k:ℝ) at l
    constructor
    · linarith [neg_le_abs v.x]
    · linarith [le_abs_self v.x]

lemma tall : ∀ᶠ k in home.f, 1 ≤ (v.arc μ k).T := by
  have d := (Real.tendsto_exp_atTop.comp
    (wave_top (by norm_num : (0:ℝ)<0.4049))).atTop_mul_const (flat_pos μ v.r)
  exact (d.eventually (eventually_ge_atTop 1)).mono fun k e => (v.T μ k).symm ▸ e

lemma reverse :
    ∀ᶠ k in home.f, ∀ a (w : Belt (v.arc μ k).band a),
      w.low = true → w.Reverse (yard 0.405 k) := by
  obtain ⟨C,p,e⟩ := estimate μ
  have g : (0:ℝ)<0.4049 := by norm_num
  have d : (0.4049:ℝ)<0.405 := by norm_num
  have m := deep_M.mul (.const (flat μ v.r))
  have r := deep_M.mul (.const (Real.exp (-v.x)))
  have l := r.mul (.const (breadth μ v.r))
  have t := (((Run.M.const (8*C)).mul ((Run.M.const 1).add (home.m_width g))).mul deep_M).mul r
  filter_upwards [v.framed μ,m.fits_yard g d,l.fits_yard g d,t.fits_yard g d] with k h m l t
  intro a w b
  have y : yard 0.405 k 1 ≤ yard 0.405 k 100 := (yard _ _).mono
  refine ⟨b,?_,?_,(h.energy (e k)).trans ?_⟩
  · rw [h.T,T]; exact m.trans y
  · rw [h.leak,show (!(v.arc μ k).i) = false by rfl, leak]; exact l.trans y
  · rw [show (v.arc μ k).i = true by rfl, U, Bool.not_true,U']
    exact t.trans y

lemma visible : ∀ᶠ k in home.f, ∀ z ∈ (v.arc μ k).zone, Visible μ 0 z := by
  filter_upwards [v.framed μ,
    (wave_top (show (0:ℝ)<0.5 by norm_num)).eventually
      (eventually_ge_atTop (v.r.w+|v.x|))] with k h g
  rintro z ⟨t,m⟩
  refine ⟨m,abs_le.mpr ⟨h.1.trans t.1.le,t.2.trans h.2⟩,?_⟩
  rw [slide,Int.cast_zero,zero_mul,add_zero,abs_neg]
  have d : |pitch μ z - v.x| ≤ v.r.w := v.r.diff t
  have e := abs_add_le (pitch μ z - v.x) v.x
  rw [sub_add_cancel] at e
  exact e.trans ((add_le_add d le_rfl).trans g)

end Tile

namespace Wave
variable (w : Wave) (μ : Mission)

lemma visible_ridge (i g) :
    ∀ᶠ k in home.f, ∀ z ∈ (w.ridge μ i g k).zone, Visible μ (w.turn i) z :=
  (w.pk.ready μ).mono fun _ h _ d => h.visible d.2 d.1

lemma visible_pool :
    ∀ᶠ k in home.f, ∀ p ∈ (w.pool μ k).s, ∀ z : PhaseAt μ k p,
      Visible μ w.pk.bias (μ.C.flag k z) := by
  filter_upwards [w.site μ, w.pk.ready μ] with k h g
  intro p m z
  exact g.visible (j := true) (μ.C.paint_flag k z ((w.pool μ k).split _ m)) (h.inside m)

end Wave

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
