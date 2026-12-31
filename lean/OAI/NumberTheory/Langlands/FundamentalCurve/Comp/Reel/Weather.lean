module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit.Prism
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Crude
import OAI.NumberTheory.Langlands.Shutter.Curtain

/-!
# Weather for high-site experiments

Specify an arithmetic setting (located field F sufficient for one
experiment). Direct assumptions on the packets: prices, elementary
interpolation and two contact inequalities. Use sharpened contact
to deposit a high-site stamp under the pressure lattice.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Filter ArithmeticIntersections
open Arith (Excess Coherent Complete)


namespace Reel

section
variable {C : Ac} [Abel C] {X : C} {b : BaseGeo X} (r : Reel b Station)
open Toric Shutter

/-- Single-sample patch. -/
def spot (i : Strip) (u : ℝ) (P : Station) (y z) :=
  (b.band.bin i).lit ⊓ r.rect u ⟨P,y,z⟩

/-- Option: false uses P; true uses infinity. -/
def aim (P : Station) : Bool → Site
  | false => P.s
  | true => .infinity

def screen (i : Strip) (u : ℝ) (P : Station) : Bool → ℝ → ℝ → Sb X
  | false => r.spot i u P
  | true => fun y z =>
      (b.band.bin i).lit ⊓ (((r.v.pre P (r.v.span.hi-y)).dim ⊓
        (r.h.pre P (r.h.span.hi-z)).dim) ⊓ b.age u)
end
end Reel

namespace Reel
open Shutter Audit Toric

variable {B : Base} (A : B.R.Bundle) {b : BaseGeo A.gen}
  (r : Reel b Station) (F : LField)

/-- Arithmetic interpolation and contact rules over F. -/
structure Weather where
  ok : FinPlace F → Prop
  good : ∀ᶠ v in cofinite, ok v

  pixel {P : Station} : P.Over F → ∀ i j k, A.Rational (r.pixel P i j k)
  known {P : Station} : P.Over F → ∀ {i u}, i ≤ b.freq → 0 ≤ u → ∀ y z,
    A.Rational (r.spot i u P y z)
  mass {i u} : i ≤ b.freq → 0 ≤ u → ∃ d : ℝ, 0 ≤ d ∧
    ∀ P, ∀ y ∈ r.vdom, ∀ z ∈ r.hdom, rk (r.spot i u P y z) = y*z*d
  quote {i u y z} : i ≤ b.freq → 0 ≤ u → y ∈ r.vdom → z ∈ r.hdom →
    ∃ c, ∀ P : Station, P.Over F →
      charge A (r.spot i u P y z) ≤ c +
        P.height * ((i.hi*(r.v.span.hi-y)+(r.h.span.hi-z)) * rk (r.spot i u P y z))
  no_loss {v} : ok v → ∀ {P : Station}, P.Over F →
    ∀ {i u d}, i ≤ b.freq → 0 ≤ u → 0 ≤ d → ∀ y z y' z',
      loss A v d (r.spot i u P y z) (r.spot i u P y' z') = 0
  /-- Transfer into the coarse triangle (cost uses L for ages
  too), with modest scale loss. -/
  coarse {v} : ok v → ∀ {Q P : Station}, Q.Over F → P.Over F →
    let c := Site.contact v Q.s P.s
    0 < c → ∀ {i u y z e s V}, i ≤ b.freq → 0 ≤ u → 0 < s →
      u + (b.L*y + z) + s < e → r.Covered P e V →
      let d := (s/b.L*i.lo)*c
      sp A v d (r.spot i u Q y z) ≤ sp A v d V
  /-- Transfer while staying on the same band × age prefix,
  sharp local scale but fixed duration loss at each v. -/
  sharp {v} : ok v → ∀ {i u}, i ≤ b.freq → 0 ≤ u → ∃ C,
    ∀ {Q P : Station}, Q.Over F → P.Over F → ∀ a,
    let c := Site.contact v Q.s (aim P a)
    0 < c → ∀ {y z s V}, 0 < s →
      (∀ y' z', y ≤ y' → z ≤ z' → i.lo*(y'-y)+(z'-z) < s →
        r.screen i u P a y' z' ≤ V) →
      ∀ l d, l ≤ d → d-l < s*c - C →
        (pt B v).canSpec.sp l d A (r.spot i u Q y z) ≤ (pt B v).canSpec.sp l d A V

variable {A} [Coherent B.R]

def flag (P : Station) : Bool → ℝ → Sb A.gen
  | false => fun x => (r.weight P (r.range-x)).lit
  | true => fun x => (r.weight P x).dim

lemma flag_anti (P : Station) (a) : Antitone (r.flag P a) :=
  match a with
  | false => fun _ _ h => (r.weight_mono P (sub_le_sub_left h _)).1
  | true => fun _ _ h => (r.weight_mono P h).2

omit [Coherent B.R] in
def cap (i : Strip) : Bool → ℝ
  | false => r.range - i.width*r.v.span.hi
  | true => i.lo*r.v.span.hi + r.h.span.hi

lemma hit_flag {i} (hi : i ≤ b.freq) (u P a) {x y z} (hy : 0 ≤ y)
    (h : x < r.cap i a - i.lo*y - z) :
    r.screen i u P a y z ≤ r.flag P a x := by
  have nn := b.positive.le.trans hi.1
  cases a with
  | true =>
    refine le_trans ?_ (r.tail_dim P nn (y:=r.v.span.hi-y) (z:=r.h.span.hi-z) (by
      rw [cap] at h; linarith only [h]))
    exact le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)
  | false =>
    let w := min y r.v.span.hi
    have hw := le_min hy (r.v.lo.ge.trans r.v.span.ok)
    refine le_trans ?_ (r.head_weight P hw (x:=i.hi) (z:=z) ?_)
    · have yy : r.v.pkt P y ≤ r.v.pkt P w := by
        unfold w
        rcases le_total y r.v.span.hi with k|k
        · rw [min_eq_left k]
        · rw [min_eq_right k,r.v.pkt_top _ le_rfl]
          exact le_top

      exact le_inf ((inf_le_right.trans inf_le_left).trans (inf_le_inf yy le_rfl))
        (inf_le_left.trans inf_le_left)
    · rw [cap] at h
      have g := mul_le_mul_of_nonneg_left (min_le_left y r.v.span.hi) nn
      have k := mul_le_mul_of_nonneg_left (min_le_right y r.v.span.hi) i.width_nn
      unfold Strip.width at h k
      linarith only [h,g,k]

variable [Complete B.R] [∀ v : B.R.Place, v.canSpec.Good] [NeedleAPI]

namespace Weather
variable {F}

omit [Coherent B.R] in
private lemma lay (v : FinPlace F) {E : ℝ → A.Cut} (anti : Antitone E)
    (U : A.Cut) {H T t} (h : 0 ≤ H) (a : 0 ≤ t) (b : t ≤ T)
    {δ} (pos : 0 < δ)
    (g : ∀ x y, 0 ≤ x → x ≤ y → y ≤ t → y-x < δ →
      (pt B v).canSpec.sp (H*x) (H*t) A U ≤ (pt B v).canSpec.sp (H*x) (H*t) A (E y)) :
    needle (pt B v) A 0 (H*T) (H*t) ⊓ sp A v (H*T) U ≤ shade A v T H E := by
  let W := needle (pt B v) A 0 (H*T)
  let X := W (H*t) ⊓ sp A v (H*T) U
  have m := mul_le_mul_of_nonneg_left b h
  have k x y (l : 0 ≤ x) (r : x ≤ y) (s : y ≤ t) (d : y-x < δ) :
      X ≤ W (H*x) ⊔ sp A v (H*T) (E y) :=
    NeedleAPI.transfer _ _ _ (mul_nonneg h l) (mul_le_mul_of_nonneg_left (r.trans s) h)
      m (g _ _ l r s d)
  refine curtain (fun x => W (H*x)) (fun y => sp A v (H*T) (E y)) a ?_ ?_ pos k
    ?_ inf_le_left ?_
  · exact fun l r s => NeedleAPI.mono _ _ (mul_nonneg h l)
      (mul_le_mul_of_nonneg_left r h) ((mul_le_mul_of_nonneg_left s h).trans m)

  · exact fun _ r _ => Arith.Specialization.sp_mono _ _ _ _ (anti r)
  · simpa [W, NeedleAPI.bot _ _ (mul_nonneg h (a.trans b))]
      using k 0 0 le_rfl le_rfl a (by simpa)
  · exact fun x l r => le_iSup_of_le x (le_iSup_of_le l (le_iSup_of_le (r.trans b) le_rfl))

variable {r} (w : Weather A r F)

lemma deposit {P : Station} (o : P.Over F) {Q : ℕ → Station} (m : ∀ n, (Q n).Over F)
    {v} (good : w.ok v) {c}
    (reach : ∀ n, rise n ≤ Site.contact v (Q n).s (aim P c))
    {i u y z} (hi : i ≤ b.freq) (h : 0 ≤ u) (hy : 0 ≤ y)
    {t} (a : 0 ≤ t) (k : t ≤ r.range) (low : t < r.cap i c - i.lo*y - z) :
    ∀ᶠ n in atHigh,
      needle (pt B v) A 0 (rise n*r.range) (rise n*t) ⊓
        sp A v (rise n*r.range) (r.patch Q u i y z n)
      ≤ shade A v r.range (rise n) (r.flag P c) := by
  obtain ⟨C,sharp⟩ := w.sharp good hi h
  obtain ⟨δ,pos,slack⟩ : ∃ δ : ℝ, 0 < δ ∧ t + 2*δ < r.cap i c - i.lo*y-z :=
    ⟨(_-t)/3,by exact div_pos (sub_pos.mpr low) (by norm_num),by linarith only [low]⟩
  filter_upwards [rise_high.eventually (eventually_gt_atTop (C/δ))] with n hn
  apply lay v (r.flag_anti ..) _ (rise_pos n).le a k pos
  intro x j l xj jt d
  have xt := xj.trans jt
  have p : 0 < t-x + δ := add_pos_of_nonneg_of_pos (sub_nonneg.mpr xt) pos
  refine sharp (m n) o c ((rise_pos n).trans_le (reach n)) p ?_ _ _
    (mul_le_mul_of_nonneg_left xt (rise_pos n).le) ?_
  · intro y' z' yy zz st
    apply r.hit_flag hi u P c (hy.trans yy)
    linarith only [d,slack,st]
  · linarith only [(div_lt_iff₀ pos).mp hn,mul_le_mul_of_nonneg_left (reach n) p.le]

variable [B.Regular] [Excess B.R]

omit [NeedleAPI] [Complete B.R] in
lemma relay {P} {f : Fork F w.ok P} {Q} (k : f.High Q)
    {i u} (hi : i ≤ b.freq) (hu : 0 ≤ u)
    {y z y' z'} (yy : y < y') (zz : z < z')
    {V} (fin : A.Rational V)
    (small : bulk (r.patch Q u i y' z') ≤ bulk (r.patch Q u i y' z' ⊓ steady V)) :
    r.spot i u P y z ≤ V := by
  obtain ⟨v,vp⟩ : ∃ v : FinPlace F, v.p = f.p := by
    have e := FinPlace.sum_weight_placesOver F f.p
    by_contra! hn
    have : FinPlace.placesOver F f.p = ∅ := by ext; simp [FinPlace.mem_placesOver,hn]
    simp [this] at e
  obtain ⟨C,sharp⟩ := w.sharp (f.spec v (.inl vp)).1 hi hu
  let s := min (i.lo*(y'-y)) (z'-z)
  have ip := b.positive.trans_le hi.1
  have pos : 0 < s := lt_min (mul_pos ip (by linarith only [yy])) (by linarith only [zz])
  refine Audit.relay A (w.known f.over hi hu y z) fin v (half_pos pos) small ?_
  filter_upwards [rise_high.eventually (eventually_gt_atTop (C/(s/2)))] with n hn
  have l : rise n ≤ Site.contact v P.s (aim (Q n) false) :=
    (k.left v vp n).trans (Site.contact_comm ..).le
  refine sharp f.over (k.over n) false ((rise_pos n).trans_le l) pos ?_ _ _
    (mul_nonneg (rise_pos n).le (half_pos pos).le) ?_
  · intro g j gy jz low
    obtain ⟨a,d⟩ := lt_min_iff.mp low
    refine inf_le_inf le_rfl (r.rect_mono le_rfl ?_ ?_)
    · apply (mul_le_mul_iff_right₀ ip).mp
      linarith only [a,jz]
    · linarith only [d,mul_le_mul_of_nonneg_left gy ip.le]
  · linarith only [(div_lt_iff₀ (half_pos pos)).mp hn,mul_le_mul_of_nonneg_left l pos.le]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Weather
