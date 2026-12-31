module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.RelaySpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Halo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Reduction -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Halo -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.RelaySpec -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.RadBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord

-- internal

/-!
# Transverse compatibility estimates

Here we transfer the conclusions of the universal axial reduction
to the transverse setting. For a fixed power penalty, we get coarse
prices and compatibility to local physical accuracy, including the
thin-zone agreement needed for gluing.

See `RelaySpec` for `Prices`, `Compat`, `penalty` and `Works`. The proof
establishes sharp uniqueness on a thin zone, then works with uniform
(but noncomputable) loss constants, using the predicate `Has`. In particular
we don't cost out the axial decoder or certificates explicitly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false

noncomputable section

open Torus

-- begin internal

namespace Relay

open Filter

/-- One setting, including the center for local estimates. -/
structure Site where
  S : Strip
  c : ℝ
  M : ℋ Medium
  x : ℋ (X 4)
  ok : Medium.Ok S c M

namespace Site
variable (s : Site)

abbrev O : ℋ (Ops Signal) := s.M.ops
abbrev K := s.S.K
abbrev Band := s.S.Band
abbrev Zone := Axial.Zone s.S s.c s.x
abbrev Accurate := Axial.Accurate s.S s.c s.M s.x
abbrev At := Axial.Local s.S s.c s.x
abbrev m := s.S.m

lemma mpos : 0 < s.m := s.S.m_pos
lemma pos : 0 < s.c := s.ok.pos

def Trace (a : ℝ) (f : ℋ Signal) : Prop :=
  ∀ y : ℋ (X 4), s.Zone y → Ev (y 0 = s.x 0) → s.K.Bd a (f y)

variable {s}

/-! ## Sharp uniqueness on a thin slice

If the isolated block equation has small residual and trace,
then the unknown is small in the whole zone.
This uses the grammar to close an iteration. -/

variable {a : ℝ} {f : ℋ Signal}

def rate (s : Site) : ℝ := s.m + 2*s.c

def fee (s : Site) : Layer → ℝ
  | .w0 => 0
  | .w1 | .i1 => s.rate
  | _ => s.rate + s.rate

lemma c_le (s : Site) : s.c ≤ s.rate := by
  unfold rate; linarith only [s.mpos, s.pos]

lemma loc_tan (hf : s.Band f) (h : s.At a f) (i : Fin 4) (hi : i ≠ 0) :
    s.At (a+(s.m+s.c)) (Dop i f) := by
  cases i using frameCases with
  | d => contradiction
  | l =>
    exact (h.dop_t s.ok.width hf).mono
      (add_le_add le_rfl (le_add_of_nonneg_right s.pos.le))
  | e j =>
    exact (h.dop_y s.ok.width hf j).mono
      (add_le_add le_rfl (s.S.qw.trans s.ok.width))

lemma loc_E (hf : s.Band f) (h : s.At a f) (i : Fin 2) :
    s.At (a+s.rate) (s.O.E i f) := by
  simp only [O, Medium.E]
  refine Local.sum _ fun j => ?_
  apply ((Local.of_sup (s.ok.e i j).sup).mul
    (loc_tan hf h _ (by fin_cases j <;> decide))).mono
  unfold rate; linarith only

lemma loc_EE (hf : s.Band f) (h : s.At a f) (i j : Fin 2) :
    s.At (a+(s.rate+s.rate)) (s.O.E i (s.O.E j f)) := by
  rw [← add_assoc]
  exact loc_E (s.ok.closed.der _ hf) (loc_E hf h j) i

def mark (s : Site) : Flag → ℝ
  | .d => 0
  | _ => s.c

lemma mark_mul {k} {z : Coef} (hz : z.In k) (h : s.At a f) :
    s.At (s.mark k + a) (s.O.mul z f) := by
  refine (Local.of_sup (f := cx (s.M.coef z)) ?_).mul h
  cases k
  · exact s.ok.small hz
  all_goals exact s.ok.tagged hz

lemma fee_mul {k l l'} (r : Layer.Mul k l l') :
    s.mark k + (a+s.fee l) ≤ a+s.fee l' := by
  cases r <;> simp only [mark, fee, zero_add, le_refl]
    <;> linarith only [s.c_le, s.pos]

lemma fits {ι : Type} {q : ℋ (ι → Signal)} (hb : ∀ i, s.Band (q i))
    (h : ∀ i, s.At a (q i)) {l} {t : Circuit ι} (ht : Fits l t) :
    s.At (a+s.fee l) (s.O.eval q t) := by
  induction ht with
  | var i => simp only [Ops.eval_var, fee, add_zero]; exact h i
  | screen i j => simp only [Ops.eval_der, Ops.eval_var]; exact loc_E (hb _) (h _) i
  | screen2 i j k => simp only [Ops.eval_der, Ops.eval_var]; exact loc_EE (hb _) (h _) i j
  | zero => simp only [Ops.eval_zero]; exact Local.zero
  | add _ _ hf hg => simp only [Ops.eval_add]; exact hf.add hg
  | neg _ hf => simp only [Ops.eval_neg]; exact hf.neg
  | mul r hc _ hf => simp only [Ops.eval_mul]; exact (mark_mul hc hf).mono (fee_mul r)
  | sol r A _ i hf =>
    simp only [Ops.eval_sol]
    refine (s.ok.local_sol A (fun _ => s.ok.closed.eval hb _) hf i).mono ?_
    cases r <;> exact sub_le_self _ s.mpos.le

lemma loc_int (hf : s.Band f) (h : s.At (a+(s.rate+s.rate)) f) :
    s.At (a+s.m+4*s.c) (s.O.int f) := by
  refine (s.ok.local_sol 0 (fun _ => hf) (fun _ => h) (0 : Fin 1)).mono ?_
  change _ - s.m ≤ _
  unfold rate; linarith only

variable {n : ℕ} (B : Block n) {q : ℋ (Fin n → Signal)}

lemma rhs (hb : ∀ i, s.Band (q i)) (h : ∀ i, s.At a (q i)) (i) :
    s.At (a+s.m+4*s.c) (B.rhs s.O q i) := by
  have hc := s.ok.closed
  refine Local.add (loc_int (hc.sum _ fun _ => hc.der _ (hc.der _ (hb i)))
      (Local.sum _ fun _ => loc_EE (hb i) (h i) _ _))
    (Local.add (Local.sum _ fun j => (mark_mul (B.direct.good i j) (h j)).mono ?_)
      (loc_int ((hc.eval hb _).add (hc.eval hb _))
        ((fits hb h (B.fits_mild i)).add (fits (l := .tail) hb h (B.fits_tail i)))))
  simp only [mark]; linarith only [s.mpos, s.pos]

lemma loc_L (hb : ∀ i, s.Band (q i)) (h : ∀ i, s.At a (q i))
    (hr : ∀ i, s.At a (B.op s.O q i)) (i) :
    s.At (a+s.m+4*s.c) (s.O.L (q i)) := by
  have hle : a ≤ a+s.m+4*s.c := by linarith only [s.mpos, s.pos]
  have hd := ((hr i).mono hle).add (rhs B hb h i)
  simp only [Block.op, sub_add_cancel] at hd
  intro y hy
  apply (hd y hy).mono_left
  evt []
  rw [Pi.add_apply, ← two_mul, norm_mul, Complex.norm_ofNat]
  exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)

variable {e : ℝ}

lemma invert_lapse (ha : s.Accurate e) (h : s.At a (cx (s.M.l 0) * f)) :
    s.At (s.c+a) f := by
  obtain ⟨B, U, hu, hx⟩ := ha.patch
  intro y hy
  obtain ⟨hmem, hl, _⟩ := hx y hy
  refine (hl.smul (h y hy)).congr ?_
  evt [hu, hmem]
  simp only [Pi.mul_apply, cx, hu.l 0 hmem, ← Complex.real_smul]
  exact inv_smul_smul₀ (hu.valid.L_U _ (hu.sub hmem)).ne' _

lemma loc_U (ha : s.Accurate e) (hf : s.Band f) (h : s.At a f)
    (hl : s.At (a+s.m+4*s.c) (s.O.L f)) :
    s.At (a+s.m+5*s.c) (pd 0 f) := by
  suffices h0 : s.At (a+s.m+4*s.c) (cx (s.M.l 0) * Dop 0 f) by
    exact ((invert_lapse ha h0).mono (by linarith only)).congr
      ((pd_dop hf).mono fun he => (he _).symm)
  have ht : s.At (a+s.m+4*s.c) (∑ i : Fin 3, cx (s.M.l i.succ) * Dop i.succ f) :=
    Local.sum _ fun i =>
      ((Local.of_sup (s.ok.l _).sup).mul (loc_tan hf h _ (Fin.succ_ne_zero i))).mono
        (by linarith only [s.pos])
  refine (hl.sub ht).congr ?_
  evt []
  rw [O, Medium.L, Fin.sum_univ_succ, add_sub_cancel_right]

def width (s : Site) : ℝ := s.m+6*s.c

lemma zone_small {y z : ℋ (X 4)} (hy : s.Zone y)
    (hz : s.K.Bd (-s.width) (z-y)) : s.Zone z := by
  refine hy.trans ⟨hz.mono ?_, hz.mono_left (Ev.all (norm_le_pi_norm (z-y) 0))⟩
  unfold width m; linarith only [s.S.dpos, s.pos]

lemma trace_est (hf : s.Band f) (ht : s.Trace a f)
    (hd : s.At (a+s.width) (pd 0 f)) : s.At a f := by
  intro y hy
  let z : ℋ (X 4) := y - (y 0 - s.x 0) • axis _ 0
  have ez : Ev (z 0 = s.x 0) := by evt []; simp [z]
  have hz : s.K.Bd (-s.width) (z-y) := by
    simpa only [z, sub_sub_cancel_left, add_zero] using!
      (hy.2.smul (s.K.const_bd (axis (X 4) 0))).neg
  have dif : s.K.Bd a (f y - f z) := by
    apply Scale.Bd.of_dom
    apply Gauge.dom_segment'
    intro w hw
    have hw' : s.Zone w := zone_small hy (hz.segment_right hw)
    constructor
    · evt [hf.reg.contDiff 1] with h
      exact (h.differentiable (by simp)).differentiableAt
    simp only [z, sub_sub_cancel, map_smul]
    exact ((hy.2.smul (hd w hw')).mono
      (show -s.width + (a+s.width) ≤ a by linarith only)).dom
  exact (dif.add (ht z (zone_small hy hz) ez)).congr (by evt []; rw [sub_add_cancel])

lemma Trace.mono {b} (h : s.Trace a f) (le : a ≤ b) : s.Trace b f :=
  fun _ hy he => (h _ hy he).mono le

lemma unique (ha : s.Accurate e) (hb : ∀ i, s.Band (q i))
    (hr : ∀ i, s.At a (B.op s.O q i)) (ht : ∀ i, s.Trace a (q i)) :
    ∀ i, s.At a (q i) := by
  let r (n : ℕ) := a + n*s.c
  have le (n : ℕ) : a ≤ r n := le_add_of_nonneg_right (mul_nonneg (by positivity) s.pos.le)
  have init : ∀ᶠ n : ℕ in atTop, ∀ i, s.At (r n) (q i) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨b, hbb⟩ := (hb i).reg.exists_sup
    obtain ⟨m, hm⟩ := exists_nat_gt ((b-a)/s.c)
    filter_upwards [eventually_ge_atTop m] with n hn
    apply (Local.of_sup hbb).mono
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ s.pos).mp
      (hm.le.trans (Nat.cast_le.mpr hn)))
  obtain ⟨n, h⟩ := init.exists
  induction n with
  | zero => simpa only [r, Nat.cast_zero, zero_mul, add_zero] using h
  | succ n ih =>
    apply ih
    intro i
    apply trace_est (hb _) ((ht i).mono (le n))
    refine (loc_U ha (hb _) (h i)
      (loc_L B hb h (fun j => (hr j).mono (le _)) i)).mono ?_
    simp only [r, width, Nat.cast_add, Nat.cast_one]
    linarith only

/-! ## Coarse prices, uniform across sites -/

def loss (s : Site) (r : ℝ) := r*(s.m+s.c)

lemma loss_nonneg (s : Site) {r} (h : 0 ≤ r) : 0 ≤ s.loss r :=
  mul_nonneg h (add_pos s.mpos s.pos).le

lemma loss_sub (s : Site) (r b) : s.loss (r-b) = s.loss r - s.loss b := sub_mul ..

lemma bins (s : Site) : s.c ≤ s.loss 1 := by
  rw [loss, one_mul]; exact le_add_of_nonneg_left s.mpos.le

end Site

variable {α : Type}

/-!
For uniformity, work in families. Arrange that each signal is still
a sequence (so we can use `Closed`): on site t we read just one row
(reindex the sequence). Circuit operations are fiberwise, so reading
commutes with them. Reading needn't respect the ultrafilter: we
only compare actual sequences here. We'll fit any countable sequence
of sites/inputs into rows when extracting the universal estimates.
-/

abbrev read (r : Cur → Cur) {β : Type} (f : ℋ β) : ℋ β := fun [i : Cur] => @f (r i)

/-- The packed sequence here is the medium M since it acts in
circuits. The others (including the center x) can stay per-row. -/
structure Family (α : Type) where
  row : α → Cur → Cur
  S : α → Strip
  c : α → ℝ
  M : ℋ Medium
  x : α → ℋ (X 4)
  ok (t) : Medium.Ok (S t) (c t) (read (row t) M)

namespace Family
variable (F : Family α)

abbrev O : ℋ (Ops Signal) := F.M.ops
abbrev site (t : α) : Site := ⟨F.S t, F.c t, _, F.x t, F.ok t⟩

def Band (f : ℋ Signal) := ∀ t, (F.site t).Band (read (F.row t) f)
def At (a : α → ℝ) (f : ℋ Signal) := ∀ t, (F.site t).At (a t) (read (F.row t) f)
def loss (r : ℝ) (t) := (F.site t).loss r

/-- An estimate with a loss on each row, with a common loss
coefficient r for the whole family. So one can play e.g. with
sites of extreme prices, or move the baseline a up or down. -/
structure Has (a : α → ℝ) (f : ℋ Signal) : Prop where
  band : F.Band f
  est : ∀ᶠ r in atTop, F.At (a + F.loss r) f

variable {F} {a : α → ℝ} {f g : ℋ Signal} {k : Shape}

lemma Has.weaken (hb : F.Band f) (h : F.At a f) : F.Has a f := by
  refine ⟨hb, ?_⟩
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact fun t => (h t).mono (le_add_of_nonneg_right ((F.site t).loss_nonneg hr))

lemma Has.congr (h : F.Has a f) (e : ∀ [Cur], f = g) : F.Has a g :=
  (show @f = @g by funext i; exact e) ▸ h

lemma Has.pay (h : F.Has a f) (b : ℝ) : ∀ᶠ r in atTop, F.At (a + F.loss (r-b)) f := by
  simpa only [sub_eq_add_neg, id_eq] using
    (tendsto_atTop_add_const_right _ (-b) tendsto_id).eventually h.est

lemma factor {d : ℋ (X 4 → ℝ)} {c : α → ℝ}
    (hd : ∀ t, Factor (F.S t) (c t) (read (F.row t) d)) (b : ℝ)
    (hc : ∀ t, c t ≤ (F.site t).loss b) :
    Times (F.Has a) d := by
  intro f h
  refine ⟨fun t => (hd t).mult.mul (h.band t), ?_⟩
  filter_upwards [h.pay b] with r p
  intro t
  refine ((Local.of_sup (hd t).sup).mul (p t)).mono ?_
  rw [Pi.add_apply, Pi.add_apply, loss, loss, Site.loss_sub]
  linarith only [hc t]

lemma mild {d : ℋ (X 4 → ℝ)} (hd : ∀ t, Factor (F.S t) (F.c t) (read (F.row t) d)) :
    Times (F.Has a) d :=
  factor hd 1 (fun t => (F.site t).bins)

lemma closed (F : Family α) (a) : Closed F.M (F.Has a) where
  zero := .weaken (fun _ => Strip.In.zero) (fun _ => Local.zero)
  add h g := by
    refine ⟨fun t => (h.band t).add (g.band t), ?_⟩
    filter_upwards [h.est, g.est] with r p q
    exact fun t => (p t).add (q t)
  neg h := ⟨fun t => (h.band t).neg, h.est.mono fun _ p t => (p t).neg⟩
  dop i _ h := by
    refine ⟨fun t => (F.ok t).closed.dop _ (h.band t), ?_⟩
    filter_upwards [h.pay 6] with r p
    intro t
    refine ((p t).dop (F.ok t).width (h.band t) i).mono ?_
    simp only [Pi.add_apply, loss, Site.loss, Site.m]
    linarith only [(F.S t).m_pos, (Local.fee_range i (F.ok t).width).2.2]
  coef z := factor (fun t => (F.ok t).coef z) (z.cost+1) fun t =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (F.S t).m_pos.le) (by positivity)
  invJ _ _ := mild fun t => (F.ok t).reg _ _
  beta _ := mild fun t => (F.ok t).beta _
  l _ := mild fun t => (F.ok t).l _
  e _ _ := mild fun t => (F.ok t).e _ _
  sol A _ h i := by
    refine ⟨fun t => (F.ok t).closed.sol _ (fun j => (h j).band t) i, ?_⟩
    filter_upwards [eventually_all.mpr fun j => (h j).est] with r p
    exact fun t => ((F.ok t).local_sol A (fun j => (h j).band t)
      (fun j => p j t) i).mono (sub_le_self _ (F.S t).m_pos.le)

def Link (F : Family α) (A : ℋ (Wave.LinearEq k.Idx)) :=
  ∀ t, Axial.Link (F.S t) (F.c t) (read (F.row t) A)

lemma Link.linked {A : ℋ (Wave.LinearEq k.Idx)} (h : F.Link A) (a) :
    Linked (F.Has a) A :=
  fun z => mild fun t => h t z

end Family

variable {ι : Type} {k : Shape}

/-! ## Fault transfer -/

def Site.Patch (s : Site) : Prop :=
  ∃ B : ℋ Box, ∃ U : ℋ (Set (X 4)), Ev (s.M.Agrees B U) ∧
    ∀ y : ℋ (X 4), s.Zone y → Ev (y ∈ U)

lemma Site.localZero {s : Site} (h : s.Patch)
    {u : ℋ (ι → Signal)} (hb : ∀ i, s.Band (u i))
    {z : Circuit ι} (hz : LocalZero z) (a) : s.At a (s.O.eval u z) := by
  obtain ⟨B, U, hu, hy⟩ := h
  obtain ⟨l, hz⟩ := hz
  have hc : Ev (∀ w : l, COn 2 (s.O.eval u w.val) U) := by
    refine Ev.forall_finite.mpr fun w => ?_
    evt [(s.ok.closed.eval hb w.val).reg.contDiff 2] with hc
    exact fun _ _ => hc.contDiffAt
  intro y hym
  refine Scale.Bd.zero.congr ?_
  evt [hc, hu, hy y hym] with hc hu hy
  exact (hz hu.on u (fun w hw => hc ⟨w, hw⟩) hy).symm

lemma Site.defect {s : Site} {e} (ha : s.Accurate e) {c} (hc : c ∈ defects) :
    s.At e (cx (s.M.coef c)) := by
  obtain ⟨B, U, hu, hx⟩ := ha.patch
  obtain ⟨i, hi⟩ := hc
  intro y hy
  obtain ⟨hm, _, he⟩ := hx y hy
  apply he.mono_left
  evt [hu, hm]
  rw [cx, Complex.norm_real, hu.coef c hm, hi _ hu.valid (hu.sub hm)]
  exact norm_le_pi_norm _ _

variable {F : Family α} {a e : α → ℝ}

namespace Family

/-- Interpret `Fault` in `Has`. Hypotheses and defect multiples
at a given price suffice, with any losses uniform across the family.
The key is to prove this abstractly first — without e.g. fixing a
family of accurate media — to avoid carrying hypotheses through
the closure proof. -/
lemma transfer (hp : ∀ t, (F.site t).Patch)
    {u : ℋ (ι → Signal)} (hb : ∀ t i, (F.site t).Band (read (F.row t) u i))
    {d : Set Coef} {l : Set (Circuit ι)}
    (hd : ∀ c ∈ d, ∀ z, F.Has a (F.O.mul c (F.O.eval u z)))
    (hl : ∀ z ∈ l, F.Has a (F.O.eval u z))
    {z : Circuit ι} (hz : Fault d l z) :
    F.Has a (F.O.eval u z) := by
  have H := F.closed a
  have he := fun t => (F.ok t).closed.eval (hb t)
  induction hz with
  | hyp h => exact hl _ h
  | exact h => exact .weaken (fun t => he t _) (fun t => Site.localZero (hp t) (hb t) h _)
  | defect hc _ => simp only [Ops.eval_mul]; exact hd _ hc _
  | left A _ i =>
    refine .weaken (fun t => he t _) ?_
    simp only [Ops.eval_sub, Ops.eval_long, Ops.eval_sol]
    intro t y _
    exact (F.ok t).left A (fun _ => he t _) i y _
  | right A _ i =>
    refine .weaken (fun t => he t _) ?_
    simp only [Ops.eval_sub, Ops.eval_long, Ops.eval_sol]
    intro t y _
    exact (F.ok t).right A (fun _ => he t _) i y _
  | sub _ _ h g => simp only [Ops.eval_sub]; exact H.sub h g
  | mul i _ h =>
    simp only [Ops.eval_sub, Ops.eval_mul] at h ⊢
    exact (H.mul i h).congr ((F.M.linear.mul i).sub _ _)
  | reg i _ h =>
    simp only [Ops.eval_sub, Ops.eval_reg] at h ⊢
    exact (H.reg i h).congr ((F.M.linear.reg i).sub _ _)
  | der i _ h =>
    simp only [Ops.eval_sub, Ops.eval_der] at h ⊢
    exact (H.der i h).congr ((F.M.linear.der i).sub _ _)
  | sol A i _ h =>
    simp only [Ops.eval_sub, Ops.eval_sol] at h ⊢
    exact (H.sol A h i).congr (congrFun ((F.M.linear.sol A).sub _ _) i)

lemma naked {s : Site} (hp : s.Patch)
    {u : ℋ (ι → Signal)} (hb : ∀ i, s.Band (u i))
    {z : Circuit ι} (hz : Fault ∅ ∅ z) :
    s.K.Negl (s.O.eval u z s.x) := by
  -- Vary target price arbitrarily.
  let F : Family ℝ := ⟨fun _ => id, fun _ => s.S, fun _ => s.c, s.M, fun _ => s.x, fun _ => s.ok⟩
  have h := F.transfer (a := id) (u := u)
    (fun _ => hp) (fun _ => hb) (fun _ h => h.elim) (fun _ h => h.elim) hz
  obtain ⟨r, hr⟩ := h.est.exists
  intro b
  exact ((sub_add_cancel b (s.loss r)) ▸ (hr (b - s.loss r)).center)

def Accurate (F : Family α) (e : α → ℝ) := ∀ t, (F.site t).Accurate (e t)

lemma certified (ha : F.Accurate e) {u : ℋ (ι → Signal)}
    (hu : ∀ i, F.Has a (u i)) {l : Set (Circuit ι)}
    {z : Circuit ι} (hz : Fault defects l z)
    (hl : ∀ w ∈ l, F.Has (a+e) (F.O.eval u w)) :
    F.Has (a+e) (F.O.eval u z) := by
  refine transfer ?_ (fun t i => (hu i).band t) ?_ hl hz
  · intro t
    obtain ⟨_, _, hb, hx⟩ := (ha t).patch
    exact ⟨_, _, hb, fun y hy => (hx y hy).1⟩
  intro c hc w
  have h := (F.closed a).eval hu w
  refine ⟨fun t => (F.ok t).closed.mul c (h.band t), ?_⟩
  filter_upwards [h.est] with r p
  intro t
  rw [Pi.add_apply, Pi.add_apply, add_comm (a t), add_assoc]
  exact (Site.defect (ha t) hc).mul (p t)

/-! ## Single-copy compatibility -/

section Single

variable {p : Plan k} {u h : ℋ (Physical k Signal)} {q : ℋ (Ax k Signal)}

lemma backward (hp : p.Backward defects) (ha : F.Accurate e)
    (hu : ∀ i, F.Has a (u i))
    (hq : ∀ b i, F.Has a (q b i))
    (hr : ∀ b i, F.Has (a+e) (p.resid F.O u q b i))
    (i) : F.Has (a+e) (p.phys F.O (p.dec F.O u q) i - u i) := by
  have hi : ∀ j, F.Has a (inputs u q j) := by
    rintro (_|⟨_, _⟩)
    · exact hu _
    · exact hq _ _
  have hb := certified ha hi (hp.1 i)
  simp only [Ops.eval_sub, Ops.eval_phys, Ops.eval_dec, Ops.eval_var] at hb
  apply hb
  rintro _ ⟨b, j, rfl⟩
  simp only [Ops.eval_resid, Ops.eval_var]
  exact hr b j

def Trace (F : Family α) (a : α → ℝ) (f : ℋ Signal) :=
  ∀ t, (F.site t).Trace (a t) (read (F.row t) f)

lemma decode_small (p : Plan k) (ha : F.Accurate e)
    (hu : ∀ i, F.Has a (u i)) (hq : ∀ b i, F.Band (q b i))
    (hr : ∀ b i, F.Has a (p.resid F.O u q b i))
    (ht : ∀ b i, F.Trace a (q b i))
    (i) : F.Has a (p.dec F.O u q i) := by
  have H := F.closed a
  refine H.dec p hu ?_ i
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have ho (j) : F.Has a ((p.diag b).op F.O (q b) j) := by
      simpa only [Plan.resid, Pi.sub_apply, sub_add_cancel] using
        H.add (hr b j) (H.feed p hu ih j)
    intro j
    refine ⟨hq b j, ?_⟩
    filter_upwards [eventually_all.mpr (fun l => (ho l).est), eventually_ge_atTop 0]
      with r hop hn
    intro t
    exact Site.unique (p.diag b) (ha t) (fun l => hq b l t) (fun l => hop l t)
      (fun l => (ht b l t).mono (le_add_of_nonneg_right ((F.site t).loss_nonneg hn))) j

/-- Encode physical solution at its exact source and apply uniqueness
to the difference. -/
lemma glue (hp : p.Forward defects) (ha : F.Accurate e)
    (hh : ∀ i, F.Has a (h i))
    (hr : ∀ i, F.Has (a+e) (u i - p.phys F.O h i))
    (hq : ∀ b i, F.Band (q b i))
    (hs : ∀ b i, F.Has (a+e) (p.resid F.O u q b i))
    (ht : ∀ b i, F.Trace (a+e) (q b i - p.enc F.O h b i))
    (i) : F.Has (a+e) (p.dec F.O u q i - h i) := by
  have H := F.closed (a+e)
  let v : ℋ (Physical k Signal) := p.phys F.O h
  let z : ℋ (Ax k Signal) := p.enc F.O h
  have hf (b j) : F.Has (a+e) (p.resid F.O v z b j) := by
    simpa only [Ops.eval_resid, Ops.eval_phys, Ops.eval_enc, Ops.eval_var] using
      certified ha hh (hp.1 b j) (fun _ h => h.elim)
  have hg : F.Has (a+e) (p.dec F.O v z i - h i) := by
    simpa only [Ops.eval_sub, Ops.eval_dec, Ops.eval_phys, Ops.eval_enc, Ops.eval_var] using
      certified ha hh (hp.2 i) (fun _ h => h.elim)
  have hb (b j) : F.Band (q b j - z b j) :=
    fun t => (hq b j t).sub (((F.closed a).enc p hh b j).band t)
  have hs' (b j) : F.Has (a+e) (p.resid F.O (u-v) (q-z) b j) :=
    (H.sub (hs b j) (hf b j)).congr
      (congrFun (congrFun ((F.M.linear.resid p).sub (u, q) (v, z)).symm b) j)
  have hd : F.Has (a+e) (p.dec F.O u q i - p.dec F.O v z i) :=
    (decode_small p ha (u := u-v) (q := q-z) hr hb hs' ht i).congr
      (congrFun ((F.M.linear.dec p).sub (u, q) (v, z)) i)
  exact (H.add hd hg).congr (sub_add_sub_cancel ..)

end Single

/-! ## The twin system

With zero external source, the effective source in the second
copy couples the *decoded output* from the first copy. This is
why single-copy compatibility works here too. -/

section Twin
variable {p : Plan k} {A : ℋ (Wave.LinearEq k.Idx)} (ha : F.Accurate e) (hl : F.Link A)
  {q : ℋ (Ax2 k Signal)} {h : ℋ (Physical2 k Signal)}

local notation "T" => F.O.couple A

include ha hl

lemma backward2 (hp : p.Backward defects)
    (hq : ∀ b i, F.Has a (q b i))
    (hr : ∀ b i, F.Has (a+e) (p.resid2 F.O T 0 q b i)) :
    ∀ i, F.Has (a+e) (p.phys2 F.O T (p.dec2 F.O T 0 q) i) := by
  rintro ⟨b, i⟩
  have H := F.closed a
  have h := backward hp ha (u := p.src F.O T 0 q b) (q := axCopy q b)
    (H.src p (hl.linked a) (fun _ => H.zero) (fun _ _ => hq _))
    (fun d => hq (k.pair b d)) (fun d => hr (k.pair b d)) i
  apply h.congr
  intro
  cases b
  · exact sub_zero _
  · exact congrArg (_ - ·) (zero_add _)

lemma glue2 (hp : p.Forward defects)
    (hh : ∀ i, F.Has a (h i))
    (hr : ∀ i, F.Has (a+e) (p.phys2 F.O T h i))
    (hq : ∀ b i, F.Band (q b i))
    (hs : ∀ b i, F.Has (a+e) (p.resid2 F.O T 0 q b i))
    (ht : ∀ b i, F.Trace (a+e) (q b i - p.enc2 F.O h b i)) :
    ∀ i, F.Has (a+e) (p.dec2 F.O T 0 q i - h i) := by
  rintro ⟨b, i⟩
  induction b using WellFoundedLT.induction generalizing i with
  | ind b ih =>
    refine glue hp ha (u := p.src F.O T 0 q b) (h := physicalCopy h b)
      (q := axCopy q b) (fun _ => hh _) ?_
      (fun d => hq (k.pair b d)) (fun d => hs (k.pair b d)) (fun d => ht (k.pair b d)) i
    intro j
    have H := F.closed (a+e)
    cases b
    · exact H.sub H.zero (hr (false, j))
    let g : ℋ (Physical k Signal) := physicalCopy (p.dec2 F.O T 0 q) false
    have hc : F.Has (a+e) (T g j - T (physicalCopy h false) j) :=
      (H.couple (hl.linked _) (u := g - physicalCopy h false) (ih false (by decide)) j).congr
        (congrFun ((F.M.linear.couple A).sub _ _) j)
    refine (H.sub hc (hr (true, j))).congr ?_
    intro
    exact (sub_sub_sub_cancel_right ..).trans (congrArg (· - _) (zero_add _).symm)

end Twin

lemma Has.sample {F : Family ℕ} {a} {f} (h : F.Has a f) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) :
    ∀ᶠ n in atTop, (F.site n).At (a n + F.loss (r n) n) (read (F.row n) f) :=
  (hr.eventually h.est).mono fun n h => h n

end Family

/-! ## A universal penalty

If we failed to be uniform we'd have a sequence of failures indexed
by n : ℕ at penalties r(n) → ∞. We play this argument positively:

* `test`: to prove P holds with all sufficiently large penalties, it
  suffices to take any r and show ∃ n, P(r(n)).
* `pull`: such goals behave very well wrt universal quantifiers:
  instead of ∃ n, ∀ input, P(n, input), fix a sequence of inputs and
  prove ∃ n, P(n, input n).
* `pull_row`: when inputs are signal sequences etc., we can assume
  they're rows of one master sequence, just using pairing ℕ × ℕ ≃ ℕ.
* We get to estimate outputs on prescribed inputs, for some n. In our
  setting that's easy — `Has` in fact works for all large n!
-/

lemma test {P : ℝ → Prop} (h : ∀ r : ℕ → ℝ, Tendsto r atTop atTop → ∃ n, P (r n)) :
    ∀ᶠ r in atTop, P r := by
  apply not_not.mp
  rw [not_eventually, frequently_iff_seq_forall]
  push Not
  exact h

lemma pull {X : ℕ → Sort*} {P : ∀ n, X n → Prop} (h : ∀ x : ∀ n, X n, ∃ n, P n (x n)) :
    ∃ n, ∀ x, P n x := by
  by_contra! bad
  choose x hx using bad
  obtain ⟨n, hn⟩ := h x
  exact hx n hn

abbrev row (n : ℕ) (i : Cur) : Cur := ⟨Nat.pair n (@Cur.n i)⟩

lemma pull_row {P : ℕ → (ℋ α) → Prop}
    (h : ∀ x : ℋ α, ∃ n, P n (read (row n) x)) :
    ∃ n, ∀ y : ℋ α, P n @y := by
  refine pull fun y => ?_
  obtain ⟨n, hn⟩ := h (fun [Cur] => @y (Nat.unpair Cur.n).1 ⟨(Nat.unpair Cur.n).2⟩)
  use n
  apply Eq.mp _ hn
  congr 1
  funext i
  change @y (Nat.unpair (Nat.pair n Cur.n)).1 ⟨(Nat.unpair (Nat.pair n Cur.n)).2⟩ = _
  rw [Nat.unpair_pair]

-- Explicit '@' markers indicate inputs organized in rows.

local macro "picks" xs:(ppSpace term:max)* : tactic => do
  let ts ← xs.mapM fun x => do
    match x with
    | `(@$i:ident) => `(tactic| (apply pull_row; intro $i:ident))
    | `($i:ident) => `(tactic| (apply pull; intro $i:ident))
    | _ => Lean.Macro.throwUnsupported
  `(tactic| ($ts:tactic*))

lemma hit {ι : Type} [Finite ι] {P : ℕ → ι → Prop} (h : ∀ i, ∀ᶠ n in atTop, P n i) :
    ∃ n, ∀ i, P n i :=
  (eventually_all.mpr h).exists

lemma coarse (k : Shape) :
    ∀ᶠ r in atTop, ∀ S c M, Medium.Ok S c M →
      Prices S c M (design k) (r * (S.m + c)) := by
  simp only [prices_iff, forall_and, eventually_and]
  refine ⟨?_, ?_, ?_⟩
  · refine test fun r hr => ?_
    -- A sequence of sites, packed medium M, packed input u,
    -- band and local estimates in each row
    picks S c @M ok x a @u hb he
    let F : Family ℕ := ⟨row, S, c, M, x, ok⟩
    have hu i : F.Has a (u i) := .weaken (fun n => hb n i) (fun n => he n i)
    exact hit fun b => eventually_all.mpr fun i =>
      ((F.closed a).enc2 _ hu b i).sample hr
  · refine test fun r hr => ?_
    picks S c @M ok @A hl x a @q hb he
    let F : Family ℕ := ⟨row, S, c, M, x, ok⟩
    have H := F.closed a
    have hq b i : F.Has a (q b i) := .weaken (fun n => hb n b i) (fun n => he n b i)
    have h : F.Link A := hl
    exact hit fun i => (H.dec2 _ (h.linked _) (fun _ => H.zero) hq i).sample hr
  · -- bring block index to front
    simp only [forall_comm (β := k.Pair)]
    refine eventually_all.mpr fun b => ?_
    refine test fun r hr => ?_
    picks S c @M ok @A hl x a @q hb he
    let F : Family ℕ := ⟨row, S, c, M, x, ok⟩
    have H := F.closed a
    have hq d (hd : d < b) i : F.Has a (q d i) :=
      .weaken (fun n => hb n d hd i) (fun n => he n d hd i)
    have h : F.Link A := hl
    exact hit fun i => (H.feed2 _ (h.linked _) (fun _ => H.zero) hq i).sample hr

lemma compat (k : Shape) :
    ∀ᶠ r in atTop, ∀ S c M, Medium.Ok S c M →
      Compat S c M (design k) (r * (S.m + c)) := by
  simp only [compat_iff, forall_and, eventually_and]
  constructor
  · refine test fun r hr => ?_
    picks S c @M ok @A hl x a e ha @q hb hq hs
    let F : Family ℕ := ⟨row, S, c, M, x, ok⟩
    refine hit fun i => ?_
    exact (F.backward2 (A := A) (q := q) ha hl (reduction.backward k)
      (fun b j => .weaken (fun n => hb n b j) (fun n => hq n b j))
      (fun b j => .weaken
        (fun n => (ok n).closed.resid2 _ (hl n).linked (fun _ => .zero) (hb n) b j)
        (fun n => hs n b j)) i).sample hr
  · refine test fun r hr => ?_
    picks S c @M ok @A hl x a e ha @q @h hb hh he hs hp ht
    let F : Family ℕ := ⟨row, S, c, M, x, ok⟩
    refine hit fun i => ?_
    exact (F.glue2 (A := A) (q := q) (h := h) ha hl (reduction.forward k)
      (fun j => .weaken (fun n => hh n j) (fun n => he n j))
      (fun j => .weaken (fun n => (ok n).closed.phys2 _ (hl n).linked (hh n) j)
        (fun n => hp n j))
      (fun b j n => hb n b j)
      (fun b j => .weaken
        (fun n => (ok n).closed.resid2 _ (hl n).linked (fun _ => .zero) (hb n) b j)
        (fun n => hs n b j))
      (fun b j n y hy ey => ht n y hy ey b j)
      i).sample hr

lemma works : Works penalty := by
  apply Classical.epsilon_spec (p := fun r => Works (max 1 r))
  obtain ⟨r, hr, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    ((eventually_all.mpr coarse).and (eventually_all.mpr compat))).exists
  use r
  rw [max_eq_right hr]
  exact fun S c M ok k => ⟨h₁ k S c M ok, h₂ k S c M ok⟩

end Relay

-- end internal

public section

variable {S : Strip} {c : ℝ} {M : ℋ Medium}

namespace Medium.Ok

theorem prices (h : Medium.Ok S c M) {k : Shape} :
    Prices S c M (design k) (penalty * (S.m + c)) := /-impl-/
  (Relay.works S c M h k).1

theorem compat (h : Medium.Ok S c M) {k : Shape} :
    Compat S c M (design k) (penalty * (S.m + c)) := /-impl-/
  (Relay.works S c M h k).2

/-- Defect-independent identities: negligible errors regardless of
physical accuracy (useful for WKB readings). -/
theorem fault (h : Medium.Ok S c M) {B : ℋ Box} {U : ℋ (Set (X 4))}
    (hu : Ev (M.Agrees B U)) {x : ℋ (X 4)}
    (hx : ∀ y : ℋ (X 4), Zone S c x y → Ev (y ∈ U))
    {ι : Type} {f : ℋ (ι → Signal)} (hf : ∀ i, S.Band (f i))
    {z : Circuit ι} (hz : Fault ∅ ∅ z) :
    S.K.Negl (M.ops.eval f z x) := /-impl-/
  Relay.Family.naked (s := ⟨S, c, M, x, h⟩) ⟨B, U, hu, hx⟩ hf hz

end Medium.Ok

namespace Prices

variable {k : Shape} {P : Plan k} {loss : ℝ} (hp : Prices S c M P loss)
include hp

theorem enc_sup {a} {h : ℋ (Physical2 k Signal)}
    (hh : ∀ i, S.Band (h i)) (hs : ∀ i, S.K.SupT a (h i)) (b i) :
    S.K.SupT (a + loss) (P.enc2 M.ops h b i) :=
  fun x => (hp.enc hh (fun _ => .of_sup (hs _)) b i (x := x)).center

theorem dec_sup {A : ℋ (Wave.LinearEq k.Idx)} (ha : Link S c A)
    {a} {q : ℋ (Ax2 k Signal)}
    (hq : ∀ b i, S.Band (q b i)) (hs : ∀ b i, S.K.SupT a (q b i)) (i) :
    S.K.SupT (a + loss) (P.dec2 M.ops (M.ops.couple A) 0 q i) :=
  fun x => (hp.dec ha hq (fun _ _ => .of_sup (hs _ _)) i (x := x)).center

theorem feed_sup {A : ℋ (Wave.LinearEq k.Idx)} (ha : Link S c A)
    {a} {q : ℋ (Ax2 k Signal)} {b}
    (hq : ∀ d, d < b → ∀ i, S.Band (q d i))
    (hs : ∀ d, d < b → ∀ i, S.K.SupT a (q d i)) (i) :
    S.K.SupT (a + loss) (P.feed2 M.ops (M.ops.couple A) 0 q b i) :=
  fun x => (hp.feed ha hq (fun _ hl _ => .of_sup (hs _ hl _)) i (x := x)).center

end Prices

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
