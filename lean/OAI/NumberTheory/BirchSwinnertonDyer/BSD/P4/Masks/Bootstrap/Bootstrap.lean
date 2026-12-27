module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Part
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Bootstrap

open CategoryTheory BSD.Probe

variable {P : Probe} {U : P.C}

variable {p q : {V : P.C} → (V ⟶ U) → Prop} {a b : ℝ}

/-- Work with real-number allowances. -/
def Pay (a : ℝ) (p : {V : P.C} → (V ⟶ U) → Prop) : Prop :=
  0 ≤ a ∧ cost p ≤ ENNReal.ofReal a

lemma Pay.increase (h : Pay a p) (hab : a ≤ b) : Pay b p :=
  ⟨h.1.trans hab, h.2.trans (ENNReal.ofReal_le_ofReal hab)⟩

lemma Pay.map (h : Pay a p) (he : ∀ {V} (f : V ⟶ U), p f → q f) :
    Pay a q :=
  ⟨h.1,(cost_mono he).trans h.2⟩

lemma Pay.of_loc (h : Loc p) : Pay 0 p :=
  ⟨le_rfl, by rw [h.cost_zero]; exact zero_le⟩

lemma Pay.bind (h : Pay a p)
    (he : ∀ {V} (f : V ⟶ U), p f → Pay b (fun g => q (g ≫ f))) :
    Pay (a+b) q := by
  have hb : 0 ≤ b := by
    obtain ⟨_,f,hf,_⟩ := get_of_cost_lt (lt_of_le_of_lt h.2 ENNReal.ofReal_lt_top)
    exact (he f hf).1
  refine ⟨add_nonneg h.1 hb, ?_⟩
  rw [ENNReal.ofReal_add h.1 hb]
  exact (cost_bind p (fun f hf => (he f hf).2)).trans (add_le_add h.2 le_rfl)

variable {X Y : P.RAb} {F : X ⟶ Y} {A : X.Part} {B : ℝ → Y.Part}

def scale (t : ℝ) : ℝ := t * (1 + Real.log t)

def factor (t : ℝ) : ℝ := t^2 * scale t

def witness (s t : ℝ) : ℝ := s * t * scale t / 2

lemma le_scale {t : ℝ} (ht : 1 ≤ t) : t ≤ scale t :=
  le_mul_of_one_le_right (by linarith) (le_add_of_nonneg_right (Real.log_nonneg ht))

lemma scale_le {t : ℝ} (ht : 0 < t) : scale t ≤ t^2 := by
  unfold scale; rw [sq]
  gcongr
  linarith [Real.log_le_sub_one_of_pos ht]

lemma scale_mono {t u : ℝ} (ht : 1 ≤ t) (hu : t ≤ u) : scale t ≤ scale u := by
  have : 0 < t := by linarith
  have := Real.log_nonneg ht
  unfold scale
  gcongr; linarith

lemma one_factor {t : ℝ} (ht : 1 ≤ t) : 1 ≤ factor t :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (ht.trans (le_scale ht))

lemma factor_le {t : ℝ} (ht : 0 < t) : factor t ≤ t^4 :=
  le_trans (mul_le_mul_of_nonneg_left (scale_le ht) (sq_nonneg _)) (le_of_eq (by ring))

lemma le_witness {s t : ℝ} (hs : 0 < s) (ht : 4 ≤ t) : s*t ≤ witness s t := by
  have h := ht.trans (le_scale (by linarith))
  rw [witness, mul_div_assoc]
  exact le_mul_of_one_le_right (mul_nonneg hs.le (by linarith)) (by linarith)

structure Scheme (F : X ⟶ Y) (A : X.Part) (B : ℝ → Y.Part) (s D : ℝ) where
  pos : 0 < s
  nonneg : 0 ≤ D
  mono : Monotone B
  add : ∀ {r r'}, 0 ≤ r → 0 ≤ r' → B r + B r' ≤ B (r+r')
  estimate : ℝ → ∀ {U}, X U → Y U → Prop
  res {T : ℝ} {U V} (f : V ⟶ U) {x : X U} {y : Y U} :
    estimate T x y → estimate T (X.res f x) (Y.res f y)
  find {T : ℝ} (h : 4 ≤ T) {U} (x : X U) (hx : A x) :
    Pay (D/T) (fun f => ∃ y, estimate T (X.res f x) y ∧ B (witness s T*T) y)
  compare {T : ℝ} (h : 4 ≤ T) {U} (x : X U) (hx : A x)
      (y y' : Y U) (hy : estimate T x y) (hy' : estimate (2*T) x y') :
    Pay (D/T) (fun f => B (s/T) (Y.res f y' - Y.res f y))
  finish : ∃ t : ℝ, ∀ T : ℝ, t ≤ T → 4 ≤ T → ∀ {U} (x : X U), A x →
    Loc (fun f => estimate T (X.res f x) (F (X.res f x)))

namespace Scheme

variable {s D : ℝ} (S : Scheme F A B s D)

def Good (T : ℝ) : Prop :=
  ∀ ⦃U⦄ (x : X U) (_ : A x) (y : Y U), S.estimate T x y →
    Pay (3*(D/T)) (fun f => B (2*(s/T)) (F (X.res f x) - Y.res f y))

lemma step (T : ℝ) (h : 4 ≤ T) (ih : S.Good (2*T)) : S.Good T := by
  have hT : 0 < T := by linarith
  have hs := S.pos
  intro U x hx y hy
  rw [show 3*(D/T) = D/(2*T) + (D/T + 3*(D/(2*T))) by ring]
  apply (S.find (T := 2*T) (by linarith) x hx).bind
  rintro V f ⟨y',hy',_⟩
  apply (S.compare h _ (A.res f hx) _ y' (S.res f hy) hy').bind
  intro W g he
  apply (ih _ (A.res g (A.res f hx)) _ (S.res g hy')).map
  intro Z k hk
  have he' := (B _).res k he
  rw [Y.res_sub] at he'
  rw [show 2*(s/T) = 2*(s/(2*T)) + s/T by ring]
  apply S.add (by positivity) (by positivity)
  simpa using RAb.Part.mem_add hk he'

lemma good (T : ℝ) (h : 4 ≤ T) : S.Good T := by
  obtain ⟨t,ht⟩ := S.finish
  have hs := S.pos
  have hD := S.nonneg
  suffices ∀ (n : ℕ) (T : ℝ), 4 ≤ T → t ≤ 2^n*T → S.Good T by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/T) (show (1:ℝ) < 2 by norm_num)
    exact this n T h ((div_le_iff₀ (by linarith)).mp hn.le)
  intro n
  induction n with
  | zero =>
    intro T h ht'
    have hT : 0 < T := by linarith
    intro U x hx y hy
    refine Pay.increase (a := 0 + D/T) ?_ (by linarith [show 0 ≤ D/T by positivity])
    apply (Pay.of_loc (ht (2*T) (ht'.trans (by linarith))
      (by linarith) x hx)).bind
    intro V f hf
    apply (S.compare h _ (A.res f hx) _ _ (S.res f hy) hf).map
    intro W g hg
    apply S.mono (show s/T ≤ 2*(s/T) by linarith [show 0 ≤ s/T by positivity])
    simpa using hg
  | succ n ih =>
    intro T h ht'
    rw [pow_succ, mul_assoc] at ht'
    exact S.step T h (ih _ (by linarith) ht')

include S in
lemma final (T : ℝ) (h : 4 ≤ T) (x : X U) (hx : A x) :
    Pay (4*D/T) (fun f => B (s * factor T) (F (X.res f x))) := by
  have hT : 0 < T := by linarith
  have hs := S.pos
  rw [show 4*D/T = D/T + 3*(D/T) by ring]
  apply (S.find h x hx).bind
  rintro V f ⟨y,hy,hy'⟩
  apply (S.good T h _ (A.res f hx) y hy).map
  intro W g hg
  have hw : 0 < witness s T := (mul_pos hs hT).trans_le (le_witness hs h)
  have hh : 2*(s/T) + witness s T*T ≤ s * factor T := by
    have a : 2*(s/T) ≤ s/2 := by field_simp; linarith
    have b := one_factor (show 1 ≤ T by linarith)
    rw [show witness s T*T = s * factor T / 2 by unfold witness factor; ring]
    linarith [mul_le_mul_of_nonneg_left b hs.le]
  apply S.mono hh
  apply S.add (by positivity) (by positivity)
  simpa using RAb.Part.mem_add hg ((B _).res g hy')

end Scheme

/-- Input from the splitting estimates.

Typically `W T` is a wider wire, `Witness T x w` says `w` is the first
component in a split of the included `x`. `tighten` replaces the
difference between any two consecutive witnesses by a smaller one
for the **same slot image**. Its cost is controlled by the ambiguity
length and the box ratio.

`d` covers fixed multiples of base width and pole costs. No monotonicity
of boxes `ball` is needed. -/
structure Steps (F : X ⟶ Y) (A : X.Part) (B : ℝ → Y.Part) (s d : ℝ) where
  pos : 0 < s
  nonneg : 0 ≤ d
  mono : Monotone B
  add : ∀ {r r'}, 0 ≤ r → 0 ≤ r' → B r + B r' ≤ B (r+r')
  W (T : ℝ) : P.RAb
  π (T : ℝ) : W T ⟶ Y
  ball (T : ℝ) : ℝ → (W T).Part
  Witness (T : ℝ) {U} : X U → W T U → Prop
  res {T : ℝ} {U V} (f : V ⟶ U) {x : X U} {w : W T U} :
    Witness T x w → Witness T (X.res f x) ((W T).res f w)
  split {T H : ℝ} (hT : 4 ≤ T) (hH : 4*s ≤ H) {U} (x : X U) (hx : A x) :
    Pay (d*scale T * (s/H))
      (fun f => ∃ w, Witness T (X.res f x) w ∧ ball T H w)
  round {T r H : ℝ} (hT : 4 ≤ T) (hr : 0 < r) (hH : 4*r ≤ H)
      {U} (w : W T U) (hw : ball T r w) :
    Pay (d * (r/H)) (fun f => B H (Y.res f (π T w)))
  tighten {T r r' L : ℝ} (hT : 4 ≤ T) (hr : 0 < r) (hr' : 0 < r') (hL : 0 < L)
      {U} (x : X U) (hx : A x) (w : W T U) (w' : W (2*T) U)
      (hw : Witness T x w) (hw' : Witness (2*T) x w')
      (hb : ball T r w) (hb' : ball (2*T) r' w') :
    Pay (d/scale T * Real.log (1 + (r + r') / L))
      (fun f => ∃ u, ball (2*T) L u ∧ π (2*T) u = Y.res f (π (2*T) w' - π T w))
  exactRep {T : ℝ} (hT : 4 ≤ T) {U} (x : X U) (hx : A x) :
    Loc (fun f => ∃ w, Witness T (X.res f x) w ∧ π T w = F (X.res f x))
  pad {r H : ℝ} (hr : 0 < r) (hH : 0 < H) {U} (y : Y U) (hy : B r y) :
    Pay (d * Real.log (1+r/H)) (fun f => B H (Y.res f y))
  cap : ∃ m : ℝ, ∀ T L : ℝ, 4 ≤ T → m ≤ L → ball T L = ⊤

namespace Steps

variable {s d : ℝ} (S : Steps F A B s d)

def est (T : ℝ) (x : X U) (y : Y U) : Prop :=
  ∃ w, S.Witness T x w ∧ S.ball T (witness s T) w ∧ S.π T w = y

private lemma witness_pos {s T : ℝ} (hs : 0 < s) (hT : 4 ≤ T) :
    0 < witness s T :=
  (mul_pos hs (by linarith)).trans_le (le_witness hs hT)

private lemma rounding {r T v : ℝ} (hT : 4 ≤ T) (hv : 4 ≤ v)
    (hr : 0 < r) (w : S.W v U) (hw : S.ball v r w) :
    Pay (d/T) (fun f => B (r*T) (Y.res f (S.π v w))) := by
  have ht : 0 < T := by linarith
  rw [show d/T = d * (r/(r*T)) by field_simp]
  exact S.round hv hr (by rw [mul_comm]; gcongr) w hw

private lemma findEst {T : ℝ} (hT : 4 ≤ T) (x : X U) (hx : A x) :
    Pay (100*d/T) (fun f => ∃ y, S.est T (X.res f x) y ∧ B (witness s T*T) y) := by
  have hs := S.pos
  have hd := S.nonneg
  have ht : 0 < T := by linarith
  have hk : 0 < scale T := ht.trans_le (le_scale (by linarith))
  have hw : 4*s ≤ witness s T := le_trans (by rw [mul_comm]; gcongr) (le_witness hs hT)
  apply Pay.increase
  · apply (S.split hT hw x hx).bind
    rintro V f ⟨w,hw,hb⟩
    apply (S.rounding hT hT (witness_pos hs hT) w hb).map
    intro V' g hg
    refine ⟨_, ⟨_, ?_, (S.ball _ _).res g hb, rfl⟩, ?_⟩
    · simpa using S.res g hw
    · simpa using hg
  · unfold witness; field_simp; linarith

private lemma tightenPay {T : ℝ} (hd : 0 ≤ d) (hs : 0 < s) (hT : 4 ≤ T) :
    d/scale T * Real.log (1 + (witness s T + witness s (2*T))/(s/T^2)) ≤ 99*d/T := by
  have ht : 0 < T := by linarith
  have hk : 0 < scale T := ht.trans_le (le_scale (by linarith))
  have hl : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have w := witness_pos hs hT
  have w' := witness_pos hs (show 4 ≤ 2*T by linarith)
  have harg : 1 + (witness s T + witness s (2*T))/(s/T^2) ≤ 6*T^5 := by
    calc
      _ ≤ 1 + (s*T*T^2/2 + s*(2*T)*(2*T)^2/2)/(s/T^2) := by
        unfold witness
        gcongr <;> exact scale_le (by positivity)
      _ = 1 + 9/2*T^5 := by field_simp; ring
      _ ≤ _ := by linarith [show 1 ≤ T^5 from one_le_pow₀ (by linarith)]
  calc
    _ ≤ d/scale T * Real.log (6*T^5) := by gcongr
    _ ≤ d/scale T * (99*(1+Real.log T)) := by
      gcongr
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)]
    _ = _ := by unfold scale; field_simp

private lemma compareEst {T : ℝ} (hT : 4 ≤ T) (x : X U) (hx : A x)
    (y y' : Y U) (hy : S.est T x y) (hy' : S.est (2*T) x y') :
    Pay (100*d/T) (fun f => B (s/T) (Y.res f y' - Y.res f y)) := by
  have hs := S.pos
  have hd := S.nonneg
  have ht : 0 < T := by linarith
  have h2 : 4 ≤ 2*T := by linarith
  have hp : 0 < s/T^2 := by positivity
  obtain ⟨w,hw,hb,rfl⟩ := hy
  obtain ⟨w',hw',hb',rfl⟩ := hy'
  rw [show 100*d/T = 99*d/T + d/T by ring]
  apply ((S.tighten hT (witness_pos hs hT) (witness_pos hs h2) hp x hx w w' hw hw' hb hb').increase
    (tightenPay hd hs hT)).bind
  rintro V f ⟨u,hu,he⟩
  apply (S.rounding hT h2 hp u hu).map
  intro V' g hg
  rw [he, show s/T^2*T = s/T by field_simp] at hg
  simpa using hg

include S in
lemma output_large {T : ℝ} (hT : 4 ≤ T) (x : X U) (hx : A x) :
    Pay (400*d/T) (fun f => B (s * factor T) (F (X.res f x))) := by
  suffices Nonempty (Scheme F A B s (100*d)) by
    rw [show 400*d = 4*(100*d) by ring]
    exact this.some.final _ hT x hx
  have hs := S.pos
  have hd := S.nonneg
  refine ⟨⟨hs,by positivity,S.mono,S.add,(fun t => S.est t),?_,
    (fun h _ x => S.findEst h x), (fun h _ x => S.compareEst h x), ?_⟩⟩
  · rintro T U V f x y ⟨w,hw,hb,rfl⟩
    exact ⟨_, S.res f hw, (S.ball _ _).res f hb, by simp⟩
  · obtain ⟨m,hm⟩ := S.cap
    refine ⟨m/s, ?_⟩
    intro T ht hT U x hx
    apply (S.exactRep hT x hx).mono
    rintro V f ⟨w,hw,he⟩
    refine ⟨w,hw,?_,he⟩
    rw [hm _ _ hT]
    · trivial
    · exact ((div_le_iff₀' hs).mp ht).trans (le_witness hs hT)

include S in
lemma output {T : ℝ} (hT : 1 ≤ T) (x : X U) (hx : A x) :
    Pay (2000*d/T) (fun f => B (s * factor T) (F (X.res f x))) := by
  have hs := S.pos
  have hd := S.nonneg
  have ht : 0 < T := by linarith
  rcases le_total 4 T with h|h
  · exact (S.output_large h x hx).increase (by gcongr; norm_num)
  have h₁ := one_factor (show 1 ≤ (4:ℝ) by norm_num)
  have h₂ := factor_le (show 0 < (4:ℝ) by norm_num)
  apply Pay.increase
  · apply (S.output_large le_rfl x hx).bind
    intro V f hf
    apply (S.pad (mul_pos hs (by linarith)) hs _ hf).map
    intro W g hg
    apply S.mono (le_mul_of_one_le_right hs.le (one_factor hT))
    simpa using hg
  · rw [mul_div_cancel_left₀ _ hs.ne']
    calc
      _ ≤ 2000*d/4 := by
        have : Real.log (1 + factor 4) ≤ 4^4 :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        linarith [mul_le_mul_of_nonneg_left this hd]
      _ ≤ _ := by gcongr

end Steps
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Bootstrap
