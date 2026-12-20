module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Mask
import OAI.NumberTheory.RankCircuits.Aero.Rent

/-! # High-temperature bill estimates with asymptotic widths -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


section
variable {X Y : Type}

def Line.map (f : X → Y) (l : Line X) : Line Y := fun n => (l n).map f
def Web.map (f : X → Y) (w : Web X) : Web Y := fun n => (w n).map f
def Shape.map (f : X → Y) (s : Shape X) : Shape Y :=
  ⟨s.upper.map f, s.low.map f, s.good.imp_right (congrArg _)⟩
def Tool.map (f : X → Y) (t : Tool X) : Tool Y := fun n => (t n).map f

end

/-- Chart where price distance limits are known to be Euclidean. -/
def IsChart (c : E → S.Site) := ∀ x y, Scene.Step (c x) (c y) (dist x y)

omit [InnerProductSpace ℝ E] in
lemma IsChart.shift {c : E → S.Site} (hc : IsChart c) (x : E) :
    IsChart (fun y => c (x+y)) := fun y z => by simpa using hc (x+y) (x+z)

lemma frame_isChart (F : Spectrum.Frame S) : IsChart F.site :=
  fun x y => .apt F.apt x y

lemma chart_isChart (F : Spectrum.Frame S) (x : F.M) : IsChart (chart F x) :=
  (frame_isChart F).shift _

lemma row_mem {X : Type} (D : Book X) : D.row ∈ D.pairs := Aero.Inner.row_mem D

lemma profile_le {D : Book E} {l} (hl : l ∈ D.pairs) (q : E) :
    l.profile q ≤ D.profile q :=
  Finset.le_sup' (fun l => l.profile q) hl

lemma profile_fit {l m : Pair E} (h : l.Fits m) (q) : l.profile q ≤ m.profile q := by
  rw [Pair.profile, Pair.profile, h.1]; exact add_le_add_left h.2 _

lemma profile_mono {D D' : Book E} (h : D.Fits D') (q : E) :
    D.profile q ≤ D'.profile q := by
  refine Finset.sup'_le _ _ fun l hl => ?_
  obtain ⟨_,hm,h⟩ := h l hl
  exact (profile_fit h q).trans (profile_le hm q)

def tapFee (D : Book E) (l : Pair E) (q : E) :=
  max 0 (l.profile q - D.profile q)

def maskFee (D : Book E) (s : Shape E) (q : E) :=
  max 0 (min (s.upper.profile q) (s.low.profile q) - D.profile q)

/-- Normalization profile. -/
def rentGain (s : Shape E) (q : E) :=
  max (s.upper.profile q) (s.low.profile q) - s.upper.row.profile q

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Bill criterion: bounded fee profiles (at fixed steepness) and
limsup integral bound (as steepness grows). -/
structure Bill (f : ℕ → E → ℝ) (a : ℝ) : Prop where
  bounded : ∀ᶠ n in atTop, ∃ M, ∀ q, f n q ≤ M
  cheap (b : ℝ) : a < b → ∀ᶠ n in atTop, (∫ q, f n q ∂Λ E) < b



variable {c : E → S.Site} {u : Ultrafilter (Tick S p)}
  (hc : IsChart c) (hu : Fast u)

/-! ## Echo with fast width convergence -/

private def air (hu : Fast u) (hc : IsChart c) : Air (Tick S p) E (Cp p) S.Site where
  u := u
  site _ := c
  av := (self p).w
  width i := i.price.width
  price := (self p).price
  metric x y := hu.step (hc x y)

private def Resonates (hu : Fast u) (hc : IsChart c) (f : Tick S p → ℝ) (g : E → ℝ) :=
  ∃ (h : Tick S p → ℝ → ℝ) (w : Tick S p → ℝ) (d : ℝ),
    (air hu hc).Echo h w g ∧ (∀ i, h i i.t = f i) ∧ Tendsto w u (𝓝 d) ∧
    Tendsto (fun i => (w i - d) * Real.log i.t) u (𝓝 0)

namespace Resonates
variable {hc hu} {f f' : Tick S p → ℝ} {g g' : E → ℝ}

omit [BorelSpace E] in
private lemma sub (h : Resonates hu hc f g) (h' : Resonates hu hc f' g') :
    Resonates hu hc (f-f') (g-g') := by
  obtain ⟨_,_,_,e,r,t,l⟩ := h
  obtain ⟨_,_,_,e',r',t',l'⟩ := h'
  refine ⟨_,_,_,e.sub e',by simp [r,r'],t.sub t',?_⟩
  rw [← sub_self (0:ℝ)]
  exact (l.sub l').congr fun _ => by simp; ring


/-- Bounded profile forces limiting width combination zero.
(The difference fee need not have zero width at finite temperature.) -/
private lemma width_zero {h w d} (e : (air hu hc).Echo h w g)
    (hw : Tendsto w u (𝓝 d)) {M} (hb : ∀ q, |g q| ≤ M) : d = 0 := by
  obtain ⟨C,hC⟩ := e.doubles
  have h0 : |d * Real.log 2| ≤ 0 := by
    have t : Tendsto (fun T : ℝ => C/T + M/T + M/(2*T)) atTop (𝓝 0) := by
      have t : Tendsto (fun T : ℝ => 2*T) atTop atTop :=
        tendsto_id.const_mul_atTop zero_lt_two
      simpa using (((tendsto_id (α:=ℝ)).const_div_atTop C).add
        (tendsto_id.const_div_atTop M)).add (t.const_div_atTop M)
    refine ge_of_tendsto t ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have h2 : 0 < 2*T := by positivity
    have a := le_of_tendsto
      ((((e.fixed _ h2 tendsto_const_nhds).sub (e.fixed _ hT tendsto_const_nhds)).sub
        (hw.mul_const (Real.log 2))).abs)
      (.of_forall fun i => hC i _ hT)
    rw [abs_le] at a ⊢
    have b := abs_le.mp (e.defect_bound hb _ h2).2
    have c := abs_le.mp (e.defect_bound hb _ hT).2
    constructor <;> linarith
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp h0)).resolve_right (Real.log_pos one_lt_two).ne'


private lemma hot (h : Resonates hu hc f g) (hb : ∃ M, ∀ q, |g q| ≤ M) :
    Tendsto f u (𝓝 (∫ q, g q ∂Λ E)) := by
  obtain ⟨h,w,d,e,r,t,l⟩ := h
  obtain ⟨M,hb⟩ := hb
  have := width_zero e t hb
  subst d
  have correction : (air hu hc).Echo (fun i T => w i * Real.log T) w 0 := by
    refine ⟨⟨0,fun i T hT => ?_⟩,continuous_const,fun _ _ => integrable_zero .., ?_⟩
    · dsimp
      rw [Real.log_mul (by norm_num) hT.ne', mul_add, add_sub_cancel_right]
      simp
    intro T T' hT h
    simpa using! t.mul (h.log hT.ne')
  have hp := e.sub correction
  rw [sub_zero, sub_self] at hp
  have hp := (hp.hot ⟨M,hb⟩ (.of_forall fun _ => rfl)
    (tendsto_natCast_atTop_atTop.comp hu.temp)).2
  simpa [Function.comp_def, r] using! hp.add l

end Resonates

open scoped Aero.Inner in
private lemma thermal_res {l : Pair E} {P} (h : Good l P) :
    Resonates hu hc
      (fun i => thermal ((self p).price i) c i.t l P)
      (gain l P) := by
  obtain ⟨d,t,e⟩ := hu.width ((sites l P).image c) (by simp [sites])
  exact ⟨_,_,d,(air hu hc).echo (doubling _ _) h, fun _ => rfl,t,e⟩

private lemma riseBase_res (D : Book E) :
    Resonates hu hc
      (fun i => (self p).rent i (D.map c))
      (fun q => D.profile q - D.row.profile q) := by
  have h := thermal_res hc hu (Aero.Inner.cozy D)
  rw [show (fun q => D.profile q - D.row.profile q) = gain D.row D.pairs by
    ext; simp [gain_eq, row_mem, Book.profile]]
  simpa only [Aero.Inner.rent, thermal, Aero.Inner.pairs_map,
    Finset.image_image] using! h

private lemma riseUp_res (D : Book E) (l : Pair E)
    (hl : l.score < D.row.score ∨ l = D.row) :
    Resonates hu hc
      (fun i => (self p).rentUp i (D.map c) (l.map c))
      (fun q => max (D.profile q) (l.profile q) - D.row.profile q) := by
  have h : Good D.row (D.pairs ∪ {l}) := by
    intro m hm
    rcases Finset.mem_union.mp hm with h | h
    · exact Aero.Inner.cozy D m h
    rw [Finset.mem_singleton.mp h]; exact hl
  rw [show (fun q => max (D.profile q) (l.profile q) - D.row.profile q) =
    gain D.row (D.pairs ∪ {l}) by
      ext
      simp [gain_eq, row_mem, Finset.sup'_insert D.pairs_nonempty, Book.profile, max_comm]]
  simpa only [Aero.Inner.rentUp, thermal, Aero.Inner.pairs_map,
    Finset.image_union, Finset.image_singleton, Finset.image_image] using!
      thermal_res hc hu h


private lemma rise_res (D : Book E) (l : Pair E) (hl : l.score < D.row.score) :
    Resonates hu hc (fun i => (self p).rise i (D.map c) (l.map c)) (tapFee D l) := by
  have h := (riseUp_res hc hu D l (.inl hl)).sub (riseBase_res hc hu D)
  have e : (fun q => max (D.profile q) (l.profile q) - D.row.profile q) -
      (fun q => D.profile q - D.row.profile q) = tapFee D l := by
    ext; simp [tapFee]; grind
  rw [e] at h; exact h

/-! ## Dusk consequences -/

include hc

lemma rent_congr (p : Nat.Primes) (s t : Shape E) (h : rentGain s = rentGain t) :
    Tendsto (fun i => i.rent (s.map c) - i.rent (t.map c)) (dawn S p) (𝓝 0) := by
  refine tendsto_dawn _ _ (.of_forall fun n u hu => ?_)
  have res (l : Shape E) :
      Resonates hu hc (fun i => (State.mk n i).rent (l.map c)) (rentGain l) :=
    riseUp_res hc hu l.upper l.low l.good
  have res := (res s).sub (res t)
  rw [h, sub_self] at res
  simpa using! res.hot ⟨0, by simp⟩


variable (w : Web E) (x : A) {a : ℝ}

lemma tap_bill (l : Line E)
    (low : ∀ᶠ n in atTop, (l n).score < (w n).row.score)
    (bill : Bill (fun n => tapFee (w n) (l n)) a) :
    tap p (l.map c) x ≤ bank p (w.map c) x + cash a := by
  refine cash_close fun b hb => ?_
  rw [tap_pack, bank, ← pack_coin, ← pack_add]
  refine pack_mono ((eventually_dawn _ _).mpr ?_)
  filter_upwards [low, bill.bounded, bill.cheap b hb] with n hl bd cheap u hu
  obtain ⟨M,hM⟩ := bd
  have h := (rise_res hc hu (w n) (l n) hl).hot ⟨M, fun q => by
    rw [abs_of_nonneg (show 0 ≤ tapFee _ _ _ from le_max_left ..)]; exact hM q⟩
  filter_upwards [h.eventually_le_const cheap] with i hi
  exact ((self p).rise_pay i (A:= (w n).map c) (q:= (l n).map c) hl x).trans
    (add_le_add_right (Aero.coin_mono hi) _)


lemma mask_bill (t : Tool E)
    (fit : ∀ᶠ n in atTop, (w n).Fits (t n).upper)
    (low : ∀ᶠ n in atTop, (t n).low.score < (w n).row.score)
    (strict : ∀ᶠ n in atTop, (t n).low.score < (t n).upper.row.score)
    (bill : Bill (fun n => maskFee (w n) (t n)) a) :
    mask p (t.map c) x ≤ bank p (w.map c) x + cash a := by
  refine cash_close fun b hb => ?_
  rw [mask_pack, bank, ← pack_coin, ← pack_add]
  refine pack_mono ((eventually_dawn _ _).mpr ?_)
  filter_upwards [fit, low, strict, bill.bounded, bill.cheap b hb]
    with n hf hl hs bd cheap u hu
  obtain ⟨M,hM⟩ := bd
  have h := (rise_res hc hu _ _ hl).sub (rise_res hc hu _ _ hs)
  have e : tapFee (w n) (t n).low - tapFee (t n).upper (t n).low =
      maskFee (w n) (t n) := by
    ext q
    have := profile_mono hf q
    simp only [tapFee, maskFee, Pi.sub_apply]; grind
  rw [e] at h
  have g := h.hot ⟨M, fun q => by
    rw [abs_of_nonneg (show 0 ≤ maskFee _ _ _ from le_max_left ..)]; exact hM q⟩
  filter_upwards [g.eventually_le_const cheap] with i hi
  rw [State.mask_eq]
  exact ((self p).fold_pay i ⟨(t n).upper.map c, (t n).low.map c, hs⟩
    (Aero.Inner.fits_map hf c) hl x).trans
    (add_le_add_right (Aero.coin_mono hi) _)
