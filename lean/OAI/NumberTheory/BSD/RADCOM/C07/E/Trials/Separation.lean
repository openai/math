module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Rate
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic

/-!
# Separation by score geometry in a thin band

Take trial size factor `M = 2/ℓ` for band length `ℓ`. At sufficiently
small band length the score can separate caps. This holds uniformly
in band position and height; there is a whole interval of thresholds of
length `ℓ` yielding separating profiles.
-/

open Filter Set
open scoped Topology Quaternion RealInnerProductSpace

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Trials

def shape (x y p : ℝ) :=
  (2+4*δ+δ^2)/8 * (x+y) + δ^2/16 * Real.sqrt (x*y) * p

lemma shape_pos {x y p} (hx : 0 < x) (hy : 0 < y) (hp : -1 ≤ p) : 0 < shape x y p := by
  have b : Real.sqrt (x*y) ≤ x+y := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  unfold shape δ
  nlinarith [mul_nonneg (Real.sqrt_nonneg (x*y)) (show 0 ≤ p + 1 by linarith)]

lemma shape_lt {x y p p'} (hx : 0 < x) (hy : 0 < y) (hp : p < p') :
    shape x y p < shape x y p' := by
  have := δ_pos
  unfold shape
  gcongr

lemma compare {x x' y p p'} (hy : 0 ≤ y)
    (hu : x ≤ x') (hp : p ≤ p') (hp' : 0 ≤ p') :
    shape x y p ≤ shape x' y p' := by
  have := δ_pos
  calc
    _ ≤ shape x y p' := by unfold shape; gcongr
    _ ≤ _ := by unfold shape; gcongr

namespace Width

variable (w : Width) {e p : ℝ}

def x (w : Width) (e t : ℝ) := e / (Real.exp t * w.a)

def y' (w : Width) (e : ℝ) := e / w.c

def peak (w : Width) (e t p : ℝ) := shape (w.x e t) (w.y' e) p

lemma x_pos (he : 0 < e) (t) : 0 < w.x e t := by
  have := w.a_pos'; unfold x; positivity

lemma y'_pos (he : 0 < e) : 0 < w.y' e := div_pos he w.c_pos'

lemma peak_pos (he : 0 < e) (t) (hp : -1 ≤ p) : 0 < w.peak e t p :=
  shape_pos (w.x_pos he t) (w.y'_pos he) hp

lemma peak_le {t u p p'} (he : 0 < e) (ht : t ≤ u) (hp : p ≤ p') (hp' : 0 ≤ p') :
    w.peak e u p ≤ w.peak e t p' := by
  apply compare (w.y'_pos he).le _ hp hp'
  have := w.a_pos'
  unfold x
  gcongr

lemma root (he : 0 < e) (t) :
    Real.sqrt (w.x e t * w.y' e) =
      Real.sqrt (Real.exp t) * e / (Real.exp t * w.y * w.z) := by
  have := w.y_pos'
  have := w.z_pos'
  rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg (w.x_pos he t).le (w.y'_pos he).le) (by positivity),
    div_pow, mul_pow, Real.sq_sqrt (Real.exp_pos t).le]
  unfold x y' a c
  push_cast
  field_simp

lemma formula (he : 0 < e) (l t u) (hp : -1 ≤ p) :
    score w e l t u p = max (e-l*u) 0 / e * w.peak e t p := by
  have := w.a_pos'
  have := w.c_pos'
  have := w.y_pos'
  have := w.z_pos'
  unfold score
  refine (congrArg (max · 0) ?_).trans (max_eq_left (mul_nonneg (by positivity) (w.peak_pos he t hp).le))
  unfold A b d D peak shape
  rw [w.root he]
  unfold x y'
  dsimp
  field_simp
  ring

def height (w : Width) (e l r t p : ℝ) :=
  (e - (r / w.peak e t p) * e) / l

lemma lt_iff {l r} (he : 0 < e) (hl : 0 < l) (hr : 0 ≤ r)
    (t u) (hp : -1 ≤ p) :
    r < score w e l t u p ↔ u < w.height e l r t p := by
  have pos := w.peak_pos he t hp
  rw [w.formula he l t u hp, ← div_lt_iff₀ pos, lt_div_iff₀ he, lt_max_iff,
    or_iff_left (not_lt_of_ge (by positivity)), height, lt_div_iff₀' hl, lt_sub_comm]

end Width

def region : Set ℝ := Icc (1/101) (2/100)

lemma region_pos {x} (hx : x ∈ region) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1

def Spread (s t ℓ : ℝ) : Prop :=
  ∀ x ∈ region, ∀ y ∈ region,
    shape x y s + ℓ < (1 - ℓ) * shape (x * Real.exp (-ℓ)) y t

lemma spread {s t} (h : s < t) : ∀ᶠ ℓ in 𝓝 (0 : ℝ), Spread s t ℓ := by
  have k : IsCompact region := isCompact_Icc
  have o : IsOpen {z : ℝ × (ℝ × ℝ) | shape z.2.1 z.2.2 s + z.1 <
      (1-z.1) * shape (z.2.1 * Real.exp (-z.1)) z.2.2 t} := by
    unfold shape
    exact isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨u,v,ou,-,hu,hv,b⟩ := generalized_tube_lemma
    (s := {(0 : ℝ)}) isCompact_singleton (k.prod k) o (by
      rintro ⟨_,x,y⟩ ⟨(rfl : _ = _),hx,hy⟩
      simpa using shape_lt (region_pos hx) (region_pos hy) h)
  filter_upwards [ou.mem_nhds (hu rfl)] with ℓ hℓ x hx y hy
  exact @b (ℓ,x,y) ⟨hℓ,hv ⟨hx,hy⟩⟩

variable {G : QGroup}

def cap (q : G) (s : ℝ) : Set G :=
  {g | s < ⟪(q : ℍ),(g : ℍ)⟫}

lemma open_cap (q : G) (s) : IsOpen (cap q s) :=
  isOpen_lt continuous_const (by fun_prop)

lemma clip {B : Box} {f : Z G → ℝ} (hf : Continuous f)
    {A D : Set G} (ha : MeasurableSet A) (hd : MeasurableSet D)
    (high : ∀ z ∈ B.strip, z.g ∈ A → B.h ≤ f z)
    (low : ∀ z ∈ B.strip, z.g ∉ D → f z ≤ 0) :
    ∃ Q : Profile G, Q.Lsc ∧ B.sector A ≤ Q ∧ Q ≤ B.sector D ∧
      ∀ z ∈ B.strip, ∀ u ∈ Ico 0 B.h, (u < Q z ↔ u < f z) := by
  let g z := min (B.profile z) (max (f z) 0)
  have nn z : 0 ≤ g z := le_min (B.profile.nonneg _) (le_max_right ..)
  have ls : LowerSemicontinuous g :=
    LowerSemicontinuous.inf B.lsc_profile (hf.max continuous_const).lowerSemicontinuous
  have le z : g z ≤ B.profile z := min_le_left ..
  have bd : BddAbove (range g) :=
    ⟨B.h,forall_mem_range.mpr fun z => (le z).trans (B.profile_le _)⟩
  have hs : HasCompactSupport g :=
    B.profile.hasCompactSupport.mono fun z hz =>
      (((nn z).lt_of_ne (Ne.symm hz)).trans_le (le z)).ne'
  refine ⟨⟨g,nn,ls.measurable,bd,hs⟩,ls,fun z => ?_,fun z => ?_,?_⟩
  · change B.sector A z ≤ g z
    rw [B.sector_apply ha]
    unfold indicator
    split
    · rename_i hz
      exact le_min (B.profile_of_mem hz.1).ge ((high z hz.1 hz.2).trans (le_max_left ..))
    exact nn _
  · change g z ≤ B.sector D z
    by_cases hz : z ∈ B.strip
    · rw [B.sector_apply hd]
      unfold indicator
      split
      · exact (le z).trans (B.profile_le _)
      · rename_i he
        exact (min_le_right ..).trans (max_le (low z hz (fun h => he ⟨hz,h⟩)) le_rfl)
    · exact (le z).trans ((B.profile_of_notMem hz).le.trans ((B.sector D).nonneg _))
  · intro z hz u hu
    change u < g z ↔ _
    rw [show g z = _ from rfl, lt_min_iff, B.profile_of_mem hz, lt_max_iff,
      and_iff_right hu.2, or_iff_left hu.1.not_gt]

structure Framed (w : Width) (e : ℝ) (B : Box) (s t : ℝ) : Prop where
  xpos : w.x e B.lo ∈ region
  ypos : w.y' e ∈ region
  bound : 2 * B.nuLo * B.h ≤ e * B.ell
  pos : 0 < e
  low : 0 ≤ s
  high : 0 ≤ t
  spread : Spread s t B.ell

namespace Framed

variable {w : Width} {e : ℝ} {B : Box} {s t : ℝ}

lemma of_size (hw : w.Sized B (2/B.ell)) (hb : 0 < B.h)
    (he : e ∈ Icc (2/B.ell * B.nuLo * B.h) (2 * (2/B.ell) * B.nuLo * B.h))
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : Spread s t B.ell) :
    Framed w e B s t := by
  have a := he.1
  have b := he.2
  refine ⟨?_,?_,?_,lt_of_lt_of_le (by positivity) a,hs,ht,h⟩
  · change e / (B.nuLo * w.a) ∈ region
    have p := mul_pos B.nuLo_pos w.a_pos'
    exact ⟨(le_div_iff₀ p).mpr (by
      linarith only [a, mul_le_mul_of_nonneg_left hw.1.2 B.nuLo_pos.le]),
      (div_le_iff₀ p).mpr (by
        linarith only [b, mul_le_mul_of_nonneg_left hw.1.1 B.nuLo_pos.le])⟩
  · exact ⟨(le_div_iff₀ w.c_pos').mpr (by linarith only [a,hw.2.2]),
      (div_le_iff₀ w.c_pos').mpr (by linarith only [b,hw.2.1])⟩
  · rw [← div_le_iff₀ B.ell_pos]
    convert a using 1; ring

variable (h : Framed w e B s t)
include h

lemma upper {z p : ℝ} (hz : B.lo ≤ z) (hp : -1 ≤ p) (hs : p ≤ s) :
    score w e (2 * B.nuLo) z 0 p ≤ w.peak e B.lo s := by
  rw [w.formula h.pos _ _ _ hp, mul_zero, sub_zero, max_eq_left h.pos.le,
    div_self h.pos.ne', one_mul]
  exact w.peak_le h.pos hz hs h.low

lemma lower {z p : ℝ} (hz : z ≤ B.hi) (ht : t ≤ p) :
    w.peak e B.lo s + B.ell < score w e (2 * B.nuLo) z B.h p := by
  have eq : w.x e B.lo * Real.exp (-B.ell) = w.x e B.hi := by
    rw [Band.ell, neg_sub, Real.exp_sub, Width.x, Width.x]
    have := w.a_pos'
    field_simp
  have hp := h.high.trans ht
  have a := h.spread _ h.xpos _ h.ypos
  rw [eq] at a
  rw [w.formula h.pos _ _ _ (by linarith : -1 ≤ p)]
  refine a.trans_le (mul_le_mul ?_ (w.peak_le h.pos hz ht hp)
    (w.peak_pos h.pos _ (by linarith [h.high])).le (by have := h.pos; positivity))
  rw [le_div_iff₀ h.pos]
  exact le_max_of_le_left (by linarith only [h.bound])

lemma profile (q : G) {r : ℝ} (hr : r ∈ Ico (w.peak e B.lo s) (w.peak e B.lo s + B.ell)) :
    ∃ Q : Profile G, Q.Lsc ∧ B.sector (cap q t) ≤ Q ∧ Q ≤ B.sector (cap q s) ∧
      ∀ z ∈ B.strip, ∀ u ∈ Ico 0 B.h,
        (r < score w e (2 * B.nuLo) z.t u ⟪(q : ℍ),(z.g : ℍ)⟫ ↔ u < Q z) := by
  have p z : -1 ≤ ⟪(q : ℍ),((z : Z G).g : ℍ)⟫ := by
    simpa [QGroup.norm_coe] using (abs_le.mp (abs_real_inner_le_norm (q : ℍ) (z.g : ℍ))).1
  let f (z : Z G) := w.height e (2 * B.nuLo) r z.t ⟪(q : ℍ),(z.g : ℍ)⟫
  have cf : Continuous f := by
    unfold f Width.height
    refine ((continuous_const.sub ((continuous_const.div ?_ (fun z =>
      (w.peak_pos h.pos _ (p z)).ne')).mul continuous_const)).div_const _)
    have := w.a_pos'
    unfold Width.peak shape Width.x
    fun_prop (disch := intro; positivity)
  have test (z : Z G) u :
      r < score w e (2 * B.nuLo) z.t u ⟪(q : ℍ),(z.g : ℍ)⟫ ↔ u < f z :=
    w.lt_iff h.pos (by positivity) ((w.peak_pos h.pos _ (by linarith [h.low])).le.trans hr.1)
      _ _ (p z)
  obtain ⟨Q,l,a,b,m⟩ := clip (B := B) cf
    (open_cap q t).measurableSet (open_cap q s).measurableSet
    (fun z hz hg => ((test z _).mp (hr.2.trans (h.lower hz.2.le (le_of_lt hg)))).le)
    (by
      intro z hz hg
      rw [← not_lt, ← test, not_lt]
      exact (h.upper hz.1.le (p z) (not_lt.mp hg)).trans hr.1)
  exact ⟨Q,l,a,b,fun z hz u hu => (test z u).trans (m z hz u hu).symm⟩

end Framed

open PhaseRF

variable {W : Coh} [W.Here] {P : GoodSet} {F : PhaseRF W P G}

/-- Pay at box-mass width. -/
def Helps (F : PhaseRF W P G) (U A : Set G) : Prop :=
  ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ B : Box, B.ell = ℓ → ∃ Q : Profile G, Q.Lsc ∧
      (∀ z ∈ B.strip, z.g ∈ A → B.h ≤ Q z) ∧ Q ≤ B.sector U ∧
      F.charge B B.mass Q ≤ ↑(C * B.nuLo * B.h^2 : ℝ)

namespace Helps
variable (h : F.Valid) {U A A' : Set G}

omit [W.Here] in
lemma mono (s : A' ⊆ A) (a : Helps F U A) : Helps F U A' := by
  filter_upwards [a] with ℓ hℓ
  obtain ⟨C,pos,sep⟩ := hℓ
  refine ⟨C,pos,fun B e => ?_⟩
  obtain ⟨Q,l,u,b,c⟩ := sep B e
  exact ⟨Q,l,fun z hz ha => u z hz (s ha),b,c⟩

include h
lemma empty [KernelTheory] : Helps F U ∅ := by
  refine .of_forall fun _ => ⟨1,one_pos,fun B _ =>
    ⟨0,lowerSemicontinuous_const,by simp,bot_le,?_⟩⟩
  rw [h.k.charge_zero, EReal.coe_nonneg]; positivity

lemma union [KernelTheory] (a : Helps F U A) (b : Helps F U A') :
    Helps F U (A ∪ A') := by
  filter_upwards [a,b] with ℓ ha hb
  obtain ⟨C,c,f⟩ := ha
  obtain ⟨D,d,g⟩ := hb
  refine ⟨C+D,add_pos c d,fun B e => ?_⟩
  obtain ⟨Q,l,x,y,z⟩ := f B e
  obtain ⟨R,m,x',y',z'⟩ := g B e
  refine ⟨Q ⊔ R,LowerSemicontinuous.sup l m,?_,sup_le y y',?_⟩
  · rintro t ht (u|u)
    · exact (x t ht u).trans (le_max_left ..)
    · exact (x' t ht u).trans (le_max_right ..)
  rw [add_mul, add_mul, EReal.coe_add]
  calc
    _ ≤ F.charge B B.mass Q + F.charge B B.mass R :=
      le_trans (le_add_of_nonneg_right (h.k.charge_nonneg le_rfl _)) (h.k.charge_submod ..)
    _ ≤ _ := add_le_add z z'

lemma bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ B : Box,
    W.d (F.fam.S B B.mass) / F.fam.ρ ≤ K * B.nuLo * B.h^2 := by
  obtain ⟨D,d,b⟩ := h.rf.bound_pos
  refine ⟨2*(1+D),by positivity,fun B => ?_⟩
  have p := h.ρ_pos
  have := B.allowance_nonneg
  rw [div_le_iff₀ p]
  apply (b B B.mass).trans
  calc
    _ ≤ F.fam.ρ * (2 * B.nuLo * B.mass) * (B.allowance + D * B.allowance) := by
      gcongr
      · exact B.vol_le_two_mul
      · exact B.mass_le_allowance
    _ = 2 * (1+D) * B.nuLo * B.h * (B.ell * B.allowance) * F.fam.ρ := by
      unfold Box.mass; ring
    _ ≤ _ := by
      rw [sq, ← mul_assoc _ B.h B.h]
      gcongr
      exact B.ell_mul_allowance_le

variable [KernelTheory] [SlotTheory]

lemma caps (hsup : Supply F) (q : G) {s t : ℝ} (hs : 0 ≤ s) (ht : s < t)
    (hu : IsOpen U) (sub : cap q s ⊆ U) :
    Helps F U (cap q t) := by
  obtain ⟨K,k,b⟩ := bound h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (spread ht), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 0.2 by norm_num))]
    with ℓ hspread hℓ sm
  change 0 < ℓ at hℓ
  change ℓ < 0.2 at sm
  obtain ⟨L,d⟩ := hsup (2/ℓ) ((le_div_iff₀ hℓ).mpr (by linarith)) ℓ hℓ (by linarith)
  refine ⟨(8 * (K + max L 0) + 1)/ℓ, by positivity, ?_⟩
  rintro B rfl
  rcases B.h_nonneg.eq_or_lt with hb|hb
  · refine ⟨0,lowerSemicontinuous_const,fun _ _ _ => hb.ge,bot_le,?_⟩
    rw [h.k.charge_zero, EReal.coe_nonneg]; positivity
  obtain ⟨c,label,turn,hr,hc⟩ := d B rfl hb
  obtain ⟨w,hw⟩ := Width.exists_sized (show 0 < 2/B.ell by positivity) hb
  obtain ⟨e,he,a⟩ := hr.offer h (by positivity) hb k (b B) hc hw (QGroup.norm_coe q)
  have f := Framed.of_size hw hb he hs (hs.trans ht.le) hspread
  have := hr.good.finite
  obtain ⟨r,m,cheap⟩ := (hr.cost h).cheap a
    (w.peak_pos f.pos B.lo (show -1 ≤ s by linarith)).le
    (show 0 ≤ (8 * (K + max L 0) + 1)/B.ell * B.nuLo * B.h^2 by positivity)
    (b := w.peak e B.lo s + B.ell) (by
      rw [add_sub_cancel_left]
      field_simp
      exact lt_add_one _)
  obtain ⟨Q,l,x,y,z⟩ := f.profile q m
  refine ⟨Q,l,fun g hg hq => le_trans ?_ (x g),
    y.trans (B.sector_mono (open_cap ..).measurableSet hu.measurableSet sub), ?_⟩
  · rw [B.sector_apply (open_cap ..).measurableSet, indicator_of_mem ?_]
    exact ⟨hg,hq⟩
  · refine hr.charge_bound h Q (a.seen r) ?_ (by positivity) cheap
    filter_upwards [hr.ae_coord,hr.ae_strip] with ω hω hg
    exact z _ hg _ hω.2

lemma compact (hsup : Supply F) (ha : IsCompact A) (hu : IsOpen U) (sub : A ⊆ U) :
    Helps F U A := by
  refine ha.induction_on (empty h) (fun _ _ => mono) (fun _ _ => union h) ?_
  intro q hq
  obtain ⟨r,hr,b⟩ := Metric.isOpen_iff.mp hu q (sub hq)
  let s := max (1-r^2/2) 0
  obtain ⟨t,ht,ht'⟩ := exists_between (show s < 1 from
    max_lt (sub_lt_self _ (by positivity)) zero_lt_one)
  have self : q ∈ cap q t := by
    change t < ⟪_,_⟫
    simpa [real_inner_self_eq_norm_sq, QGroup.norm_coe] using ht'
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((open_cap ..).mem_nhds self),
    caps h hsup q (le_max_right ..) ht hu ?_⟩
  intro g hg
  have hdot : 1-r^2/2 < ⟪(q : ℍ),(g : ℍ)⟫ := lt_of_le_of_lt (le_max_left ..) hg
  apply b
  rw [Metric.mem_ball, dist_comm]
  change dist (q : ℍ) (g : ℍ) < r
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_sub_sq_real,
    QGroup.norm_coe, QGroup.norm_coe]
  linarith only [hdot]

lemma separates [PrSlotTheory] (hsup : Supply F) : F.Separates := by
  intro A U ha hu sub
  filter_upwards [compact h hsup ha hu sub] with ℓ hℓ
  obtain ⟨C,c,b⟩ := hℓ
  refine ⟨C,c,fun B e => ?_⟩
  obtain ⟨Q,l,x,y,z⟩ := b B e
  refine ⟨Q,l,fun g => ?_,y,le_trans ?_ z⟩
  · rw [B.sector_apply ha.measurableSet]
    unfold indicator
    split
    · rename_i hg
      exact x _ hg.1 hg.2
    exact Q.nonneg _
  · have t := h.ps.charge_add B Q 0 B.mass
    rw [zero_add] at t
    change F.charge B 0 Q ≤ _
    rw [t]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr
      (mul_nonneg B.mass_nonneg (F.intensity.M_nonneg _)))

end Helps

public theorem separation [KernelTheory] [SlotTheory] [PrSlotTheory] : SeparatorThm where
  separates h := Helps.separates h

end OAI.NumberTheory.BSD.RADCOM.Trials
