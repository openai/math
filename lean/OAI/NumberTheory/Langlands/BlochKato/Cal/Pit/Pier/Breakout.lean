module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Path
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.SplitTab
public import OAI.NumberTheory.Langlands.BlochKato.Cal.LitDeck

/-!
# Breakout

Mean-square release to rel-leg readings from cell prices.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter Pump _root_.MeasureTheory Set EN Lab

lemma swaps {Y : Geo finiteKit} {A T : Bus} (x : Bag Y A) (y : Bag Y T)
    (h : x.Even) (f : A →+ T) :
    let a := tandem x.node y.node
    let b := sendBy (x.shear y f) a
    ∃ g, push g a = b ∧ push g b = a := by
  intro a b
  let n := (x.lift (Equiv.neg _)).prodCongr (Equiv.refl y.slots)
  let w := x.shear y f
  have fixed : sendBy n a = a := by
    unfold Bag.Even at h
    simp only [n,a,send_pair,send_refl]
    rw [h]
  have eq : w.trans (n.trans w) = n := by
    apply Equiv.ext
    rintro ⟨⟨i,k⟩,⟨j,l⟩⟩
    rw [Equiv.trans_apply,Equiv.trans_apply, x.shear_apply y f ((i,k),(j,l)),x.shear_apply]
    simp [n,Bag.lift]
  refine ⟨regate (n.trans w),?_,?_⟩
  · change sendBy (n.trans w) a = _
    rw [send_trans,fixed]
  · change sendBy (n.trans w) (sendBy w a) = a
    rw [← send_trans,eq,fixed]

abbrev allowance (k) := visor k 1

variable {μ : Mission} {k : ℕ}

namespace Arc

variable (b : Arc μ k)

abbrev window (s) := iris b.i (b.age s)
abbrev measure := b.window univ
abbrev lens := frame b.measure

structure Opens (t : ℝ) : Prop where
  frame : b.Framed
  pos : 0 < t
  age : ∀ z ∈ b.zone, 8 * allowance k * t ≤ b.depth (pitch μ z)

variable {b}

lemma Framed.window_eq (h : b.Framed) (s) :
    b.window s = b.measure.restrict (shoot μ ⁻¹' s) :=
  iris_restrict b.i (selection s) (h.restrict s)

lemma Framed.total (h : b.Framed) :
    b.measure univ = ENNReal.ofReal b.T :=
  (iris_mass _ (h.nn univ)).trans (congrArg _ (h.moment _))

lemma Framed.finite (h : b.Framed) : IsFiniteMeasure b.measure :=
  ⟨by rw [h.total]; exact ENNReal.ofReal_lt_top⟩

lemma Framed.prob (h : b.Framed) : IsProbabilityMeasure b.lens :=
  frame_prob h.total (b.mass_pos _)

lemma Framed.patch_ae (h : b.Framed) (s) :
    ∀ᵐ z ∂b.window s, z ∈ b.patch s :=
  (iris_ae b.i (b.age s)).mono fun z p => by
    by_contra e; exact p.ne' (h.zero e)

lemma Opens.deep {t} (h : b.Opens t) (s z) (p : 0 < b.age s z) :
    8 * allowance k * t ≤ b.age s z := by
  by_cases m : z ∈ b.patch s
  · rw [h.frame.hit m]
    exact h.age z m.1
  · exact (p.ne' (h.frame.zero m)).elim

end Arc

variable (K : Keyboard μ) {A T : Line}
    (x : Carton K.toKit.drum A) (y : Carton K.toKit.drum T)

/-- Node and move. -/
abbrev cart := duoSeat (nodes x) (nodes y)
abbrev board (k) := K.e k (cart K x y k)
abbrev swerve (f : A k →+ T k) := regate ((x k).shear (y k) f)


/-- Expense read by an actual fog. -/
abbrev fare (d : Fog (μ.g.G k)) (f : A k →+ T k) :=
  (K.toKit.rise x k).give (K.toKit.rise y k) d f

lemma fare_nn (d : Fog (μ.g.G k)) (f) : 0 ≤ fare K x y d f := cost_nn ..

lemma fare_eq (d : Fog (μ.g.G k)) (f) :
    fare K x y d f =
      d.gap (board K x y k) (push (swerve K x y f) (board K x y k)) := by
  unfold board cart duoSeat
  rw [embed_pair]
  rfl

lemma fare_sq {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {e : Eye (μ.g.G k) Ω} {J} (s : Sparkles e ν J) {t} (p : 0 < t) (z) (f) :
    fare K x y (sunFog e t z) f ^ 2 =
      blink e t (board K x y k) (push (swerve K x y f) (board K x y k)) z := by
  rw [fare_eq,s.sun p]
  rfl

structure Fit (k) : Prop where
  even : (x k).Even
  fine : (K.P k).Fine (cart K x y k) (allowance k)
  tiny : Tiny (μ.E k) (visor k) (board K x y k)

variable {K x y}

lemma fit (h : Prepared (K := K) x) (g : Prepared (K := K) y) :
    ∀ᶠ k in home.f, Fit K x y k := by
  have q := h.care.pair g.care
  filter_upwards [q.thin.fine (by norm_num : (0.4031:ℝ) < 0.4039),
    (K.toKit.lit q).band, μ.visor_tiny] with k a b c
  exact ⟨h.sign k,a,c b⟩

variable (K x y)

abbrev fog (t : ℝ) (z : Step μ k) := sunFog (μ.deck.rel k) t z

abbrev charge (t : ℝ) (f : Code μ k → A k →+ T k) (z : Step μ k) :=
  fare K x y (fog t z) (f (shoot μ z))

abbrev toll (b : Arc μ k) (c : Code μ k) (f) :=
  (x k).give (y k) ((K.P k).window b.band c) f

abbrev noise (b : Arc μ k) := hiss (K.P k) b.band (x k) (y k)

variable {K x y} (u : Fit K x y k) {b : Arc μ k} {t : ℝ} (h : b.Opens t)
    (f : Code μ k → A k →+ T k)
include u h

lemma charge_code (c : Code μ k) :
    Tab (b.window {c}) (4 * b.band.mass c * toll K x y b c (f c)^2)
      (fun z => charge K x y t f z ^ 2) := by
  obtain ⟨_,s⟩ := μ.rel_sparkles k
  let F := swerve K x y (f c)
  let Y := push F (cart K x y k)
  let w := blink (μ.deck.rel k) t (board K x y k) (K.e k Y)
  have e : w =ᵐ[b.window {c}] fun z => charge K x y t f z ^ 2 := by
    filter_upwards [h.frame.patch_ae {c}] with z hz
    unfold charge
    rw [show shoot μ z = c from hz.2, fare_sq _ _ _ s h.pos]
    have eq : (K.e k Y) = push F (board K x y k) := (K.e k).map_push ..
    unfold w
    rw [eq]
  have := h.frame.finite
  have : IsFiniteMeasure (b.window {c}) := by rw [h.frame.window_eq]; infer_instance
  refine replace_tab ⟨fun _ => sq_nonneg _,
    s.int_blink h.pos _ _ (iris_ac ..), ?_⟩ (fun _ => sq_nonneg _) e
  rw [integral_iris _ (h.frame.nn {c})]
  exact (K.reach k).release (h.frame.nn _) (h.frame.short _) b.i ((visor k).pos _)
    h.pos (h.deep _) u.fine ((K.reach k).perm F u.fine)
    (swaps (x k) (y k) u.even (f c))

lemma assessment :
    Tab b.measure ((2 * noise K x y b f)^2 * b.T)
      (fun z => charge K x y t f z ^ 2) := by
  have e (c : Code μ k) : Tab (b.measure.restrict (shoot μ ⁻¹' {c}))
      (4 * b.band.mass c * toll K x y b c (f c)^2) (fun z => charge K x y t f z ^ 2) := by
    rw [← h.frame.window_eq]; exact charge_code u h f c
  refine (split_tab _ (shoot_meas μ) (fun _ => sq_nonneg _) e).weaken (le_of_eq ?_)
  change _ = (2 * loud b.band.p (fun c => toll K x y b c (f c))) ^ 2 * b.T
  rw [mul_pow,loud_sq,FinLaw.expect_univ,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  erw [h.frame.good.law,h.frame.T]
  have p : 0 < b.T := b.mass_pos _
  field_simp
  ring


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
