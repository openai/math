module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Counting.Packet
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Windows

/-!
# Rules for changing fees

See `blend` (combine different directions of control) and `pare`
(reset budget using sup; the higher fees need to be dropped).

In both, effectively change fee on one mode at a time. Use
quadrature to read coefficients after globalization (Windows).
In `pare`, keep the **summed** fee control (`Packet`) for high fees.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Purify.Counting

open VortexLayer.Cell16 VortexLayer.Spec Metric Set
open scoped FastVector RealInnerProductSpace Pointwise Classical

variable {p : TierBudgets} {w : Weight} {A B : ℝ}

section

/-!
## Combining global bounds in different directions

All fields here have been complexified and globalized.
`Rough s f R`: has frequencies in `s`, up to sup error `R`.

We can scan at any one frequency, annihilating finitely many
others (finite quadrature). So on a line where the field is paid:

* scan norm is bounded by twice budget times exponential of
  minus fee (scan with a set large enough, including all low modes);
* reconstruct line data from scans, paying the original error
  plus that error again per low mode.

We can combine x and y estimates to a joint `Rough`: reconstruct
in x, and approximate each x-scan (a finite combination) using y.

Finally, for any joint `Rough` we can estimate a coefficient using
the gauge on lines. Scan along these lines to bound the polynomial
fibre (all frequencies with same projection onto them). Then
isolate the desired coefficient in a second scan.
-/

variable {s t : Finset R2} {k : R2} {a f g : R2 → C3}

def Tail (s : Finset R2) (a f : R2 → C3) (R : ℝ) :=
  ∀ x, ‖f x - poly s a x‖ ≤ R

def Rough (s : Finset R2) (f : R2 → C3) (R : ℝ) :=
  ∃ a, Tail s a f R

theorem hor_packet (h : (Hor w).Bounds f A) :
    ∃ a, Packet w a A ∧ Tail w.low a f (A * Real.exp (-w.cap)) := by
  obtain ⟨a, h, h'⟩ := packed (boundOn_univ.mpr h)
  exact ⟨a, h, fun x => h' ⟨x, trivial⟩⟩

theorem freq_add (k l x) : plane2 (k + l) x = plane2 k x * plane2 l x := by
  simp [plane2, inner_add_left, mul_add, Complex.exp_add]

namespace Rough

theorem of_hor (h : (Hor w).Bounds f A) :
    Rough w.low f (A * Real.exp (-w.cap)) := by
  obtain ⟨_, _, ht⟩ := hor_packet h
  exact ⟨_, ht⟩

theorem approx (hg : Rough s g B) (h : ∀ x, ‖f x - g x‖ ≤ A) :
    Rough s f (A + B) := by
  obtain ⟨a, ha⟩ := hg
  exact ⟨a, fun x => (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add (h x) (ha x))⟩

theorem mono (hf : Rough s f A) (h : A ≤ B) : Rough s f B := by
  obtain ⟨_, hh⟩ := hf
  exact ⟨_, fun x => (hh x).trans h⟩

theorem smul (hf : Rough s f A) (c : ℂ) :
    Rough s (fun x => c • f x) (‖c‖ * A) := by
  obtain ⟨a, h⟩ := hf
  have he (x) : poly s (c • a) x = c • poly s a x := by
    simp [poly, Finset.smul_sum, smul_comm _ c]
  refine ⟨c • a, fun x => ?_⟩
  rw [he, ← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg c)

theorem modulate (hf : Rough s f A) (hm : ∀ l ∈ s, k + l ∈ t) :
    Rough t (fun x => plane2 k x • f x) A := by
  obtain ⟨a, h⟩ := hf
  let b l := if l - k ∈ s then a (l - k) else 0
  have he (x) : plane2 k x • poly s a x = poly t b x := by
    rw [poly, Finset.smul_sum]
    refine Finset.sum_of_injOn (k + ·) (add_right_injective _).injOn (fun l => hm l) ?_ ?_
    · intro l _ hl
      have hn : l - k ∉ s := fun h => hl ⟨l - k, h, by simp⟩
      simp [b, hn]
    · intro l hl
      simp [b, hl, freq_add, smul_smul]
  refine ⟨b, fun x => ?_⟩
  rw [← he, ← smul_sub, norm_smul, plane_norm, one_mul]
  exact h x

theorem sum {I : Type} {F : I → R2 → C3} {c : I → ℝ} {t : Finset I}
    (h : ∀ i ∈ t, Rough s (F i) (c i)) :
    Rough s (fun x => ∑ i ∈ t, F i x) (∑ i ∈ t, c i) := by
  choose! a ha using h
  refine ⟨fun k => ∑ i ∈ t, a i k, fun x => ?_⟩
  simp only [poly, Finset.smul_sum]
  rw [Finset.sum_comm (s := s), ← Finset.sum_sub_distrib]
  exact norm_sum_le_of_le _ (fun i hi => ha i hi x)

end Rough

/-! ### Scan at k; annihilate the other modes in s -/

def shifts (k : R2) (s : Finset R2) :=
  Classical.choice (Quadrature.exists (s.image (-k + ·)))

def lens (k : R2) (s : Finset R2) (i : (shifts k s).Index) :=
  (Fintype.card (shifts k s).Index : ℂ)⁻¹ * plane2 (-k) ((shifts k s).pt i)

def scan (k : R2) (s : Finset R2) (f : R2 → C3) :=
  ∑ i, lens k s i • f ((shifts k s).pt i)

theorem sum_lens : ∑ i, ‖lens k s i‖ = 1 := by
  simp [lens, plane_norm, Fintype.card_ne_zero]

theorem scan_bound (h : ∀ x, ‖f x‖ ≤ A) : ‖scan k s f‖ ≤ A := by
  calc
    _ ≤ ∑ i, ‖lens k s i‖ * A := by
      refine norm_sum_le_of_le _ (fun i _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, sum_lens, one_mul]

theorem scan_close (h : ∀ x, ‖f x - g x‖ ≤ A) :
    ‖scan k s f - scan k s g‖ ≤ A := by
  simpa only [scan, smul_sub, Finset.sum_sub_distrib] using scan_bound (k := k) (s := s) h

theorem scan_sum {I : Type} (t : Finset I) (F : I → R2 → C3) :
    scan k s (fun x => ∑ i ∈ t, F i x) = ∑ i ∈ t, scan k s (F i) := by
  simp only [scan, Finset.smul_sum]
  rw [Finset.sum_comm]

private theorem annihilate (q : Quadrature s) (hk : k ∈ s) (h : k ≠ 0) :
    ∑ i, plane2 k (q.pt i) = 0 := by
  apply Complex.ext
  · simpa [plane2, Complex.exp_re, wave] using q.cancels k hk h 0
  · simpa [plane2, Complex.exp_im, wave, ← sub_eq_add_neg, Real.cos_sub_pi_div_two] using
      q.cancels k hk h (-(Real.pi / 2))

theorem scan_plane {l} (hl : l ∈ s) (v : C3) :
    scan k s (fun x => plane2 l x • v) = if l = k then v else 0 := by
  simp only [scan, smul_smul, lens, mul_assoc, ← freq_add,
    ← Finset.sum_smul, ← Finset.mul_sum]
  split_ifs with hlk
  · subst l
    simp [plane2, Fintype.card_ne_zero]
  · have h : -k + l ≠ 0 := by rw [add_comm, ← sub_eq_add_neg]; exact sub_ne_zero.mpr hlk
    rw [annihilate _ (Finset.mem_image_of_mem _ hl) h,
      mul_zero, zero_smul]

theorem scan_poly (h : t ⊆ s) :
    scan k s (poly t a) = if k ∈ t then a k else 0 := by
  unfold poly
  rw [scan_sum]
  exact (Finset.sum_congr rfl (fun l hl => scan_plane (h hl) _)).trans
    (Finset.sum_ite_eq' ..)

theorem Tail.coeff (h : Tail s a f A) (hB : ∀ x, ‖f x‖ ≤ B)
    (hk : k ∈ s) : ‖a k‖ ≤ B + A := by
  have he := scan_close (k := k) (s := s) h
  rw [scan_poly le_rfl, ite_eq_left hk] at he
  exact (norm_le_insert (scan k s f) _).trans (add_le_add (scan_bound hB) he)

theorem scan_pay (h : (Hor w).Bounds f A) (hs : w.low ⊆ s) :
    ‖scan k s f‖ ≤ 2 * (A * Real.exp (-w.cost k)) := by
  obtain ⟨a, hp, ht⟩ := hor_packet h
  rw [two_mul]
  refine (norm_le_insert' _ (scan k s (poly w.low a))).trans (add_le_add ?_ ?_)
  · rw [scan_poly hs]
    split
    · simpa using hp.tail (Finset.singleton_subset_iff.mpr ‹k ∈ w.low›)
        (t := w.cost k) (by simp)
    · rw [norm_zero]
      exact mul_nonneg h.nonneg (by positivity)
  · exact (scan_close ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (w.cost_le k))) h.nonneg)

theorem reconstruct (h : Rough s f A) :
    Tail s (fun k => scan k s f) f ((1 + s.card) * A) := by
  obtain ⟨a, ha⟩ := h
  intro x
  rw [add_mul, one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (poly s a x) _).trans (add_le_add (ha x) ?_)
  rw [poly, poly, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => A) ?_).trans_eq (by simp)
  intro k hk
  rw [← smul_sub, norm_smul, plane_norm, one_mul, norm_sub_rev]
  have he := scan_close (k := k) (s := s) ha
  rwa [scan_poly le_rfl, ite_eq_left hk] at he

/-! ### Read from lines; join two expansions -/

/-- Bound on every line. -/
def Lines (P : R2 → R2) (w : Weight) (f : R2 → C3) (A : ℝ) :=
  ∀ z, (Hor w).Bounds (fun x => f (z + P x)) A

theorem Tail.read (h : Tail s a f A) (hk : k ∈ s)
    {P : R2 → R2} (hp : ∀ k x, ⟪k, P x⟫ = ⟪P k, x⟫)
    (hb : Lines P w f B) :
    ‖a k‖ ≤ 2 * (B * Real.exp (-w.cost (P k))) + A := by
  let t := s.image P ∪ w.low
  let read (f : R2 → C3) (z) := scan (P k) t (fun x => f (z + P x))
  have hr (z) : ‖read f z‖ ≤ 2 * (B * Real.exp (-w.cost (P k))) :=
    scan_pay (hb z) Finset.subset_union_right
  let b l := if P l = P k then a l else 0
  have he (z) : read (poly s a) z = poly s b z := by
    unfold read poly
    rw [scan_sum]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have hm (x) : plane2 l (z + P x) = plane2 (P l) x * plane2 l z := by
      rw [plane2, inner_add_right, hp, add_comm, Complex.ofReal_add, mul_add, Complex.exp_add]
      rfl
    simp_rw [hm, mul_smul]
    rw [scan_plane (Finset.mem_union_left _ (Finset.mem_image_of_mem P hl))]
    simp [b, smul_ite]
  have ht : Tail s b (read f) A := fun z => by
    rw [← he]
    exact scan_close (fun x => h (z + P x))
  simpa [b] using ht.coeff hr hk

theorem scan_rough {F : R2 → R2 → C3}
    (h : ∀ x, Rough s (F x) A) :
    Rough s (fun y => scan k t (fun x => F x y)) A := by
  refine (Rough.sum (fun i _ => (h ((shifts k t).pt i)).smul (lens k t i))).mono ?_
  rw [← Finset.sum_mul, sum_lens, one_mul]

theorem join_rough {P Q : R2 → R2} (hp : ∀ x, Q x + P x = x)
    (hx : ∀ z, Rough s (fun x => f (z + P x)) A)
    (hy : ∀ z, Rough t (fun x => f (z + Q x)) B) :
    Rough (s + t) f ((1 + s.card) * A + s.card * B) := by
  let c k z := scan k s (fun x => f (Q z + P x))
  have hc (k) : Rough t (c k) B := by
    have hg (x) : Rough t (fun z => f (Q z + P x)) B := by
      simpa only [add_comm (P x)] using hy (P x)
    exact scan_rough (F := fun x z => f (Q z + P x)) hg
  have h := Rough.sum (fun k (hk : k ∈ s) =>
    (hc k).modulate (fun _ hl => Finset.add_mem_add hk hl))
  rw [Finset.sum_const, nsmul_eq_mul] at h
  refine h.approx (fun x => ?_)
  have hr := reconstruct (hx (Q x)) x
  rwa [hp] at hr

end

/-! ## From local to global estimates, compatible between directions -/

variable {m : Mark} {u : Weight}

theorem pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set R2} {f : R2 → E} (hf : BoundOn w s f A)
    {P L : R2 → R2} (hp : ∀ k x, ⟪k, P x⟫ = ⟪L k, x⟫)
    (hm : MapsTo P t s) {d} (h : Tweak u w L d) :
    BoundOn u t (fun x => f (P x)) (Real.exp d * A) :=
  SheetBound.pull hf hp (fun x => ⟨_, hm x.property⟩) (fun _ => rfl) h

def ray : Mark → R2 → R2
  | .x, z => !₂[z 0, 0]
  | .y, z => !₂[0, z 1]
  | .xy, z => z

theorem ray_adj (m k x) : ⟪k, ray m x⟫ = ⟪ray m k, x⟫ := by
  cases m <;> simp [ray, ← dot_eq_inner, dot, Fin.sum_univ_two]

theorem cube_ray {x} (hx : x ∈ cube2 2) (m) : ray m x ∈ cube2 2 := by
  cases m <;> constructor <;> simp [ray, hx.1, hx.2]

theorem ray_sum (x) : ray .y x + ray .x x = x := by
  ext i; fin_cases i <;> simp [ray]

theorem embed_x (x) : Mark.x.embed x = x 0 • unitVec 0 := rfl
theorem embed_y (x) : Mark.y.embed x = x 1 • unitVec 1 := rfl
theorem embed_xy (x) : Mark.xy.embed x = x 0 • unitVec 0 + x 1 • unitVec 1 := rfl

theorem embed_ray (m : Mark) (x) : Mark.xy.embed (ray m x) = m.embed x := by
  cases m <;> simp [ray, embed_xy, embed_x, embed_y]

theorem stripe_x {F : R3 → R3} {P : R3} (hf : Bound w .xy P F A)
    {d} (h : Tweak u w (ray .x) d) :
    Bound u .x P F (Real.exp d * A) := by
  refine (pull hf (ray_adj .x) (show MapsTo _ (cube2 2) _ from fun _ hk => cube_ray hk _)
    h).congr fun z => ?_
  simp only [plot, embed_ray]

theorem embed_same (m : Mark) (x) : m.embed (ray m x) = m.embed x := by
  cases m <;> simp [ray, embed_x, embed_y]

def side (m : Mark) (z) := Mark.xy.embed (wrap z) - m.embed (wrap z)

theorem side_ray (m z x) : side m (z + ray m x) = side m z := by
  unfold side
  cases m with
  | xy => simp
  | x =>
    rw [embed_xy, embed_xy, embed_x, embed_x, add_sub_cancel_left, add_sub_cancel_left]
    rw [wrap_congr (y := z) 1 (by simp [ray])]
  | y =>
    rw [embed_xy, embed_xy, embed_y, embed_y, add_sub_cancel_right, add_sub_cancel_right]
    rw [wrap_congr (y := z) 0 (by simp [ray])]

theorem side_norm (m z) : ‖side m z‖ ≤ 60 := by
  have h : ‖wrap z‖ ≤ 15 := by
    apply le_of_sq_le_sq _ (by norm_num)
    exact (norm_sq_le_of_mem_perBox (wrap_mem z)).trans (by norm_num)
  exact ((norm_sub_le ..).trans
      (add_le_add (Mark.norm_embed_apply ..) (Mark.norm_embed_apply ..))).trans
    (by linarith only [h])

def cplot (m : Mark) (X : R3) (f : R3 → R3) (z : R2) :=
  ofRealVec ℂ (plot m X f z)

variable {X : R3} {f : R3 → R3}

theorem from_patch (h : (Hor w).Bounds (patch (cplot m X f)) A) : Bound w m X f A :=
  complex_bound.mp ((boundOn_of_hor h).congr fun x => patch_core x.property)

theorem to_patch (hb : Beam p 1) (hw : Nice p w)
    (hf : ∀ a ∈ disk 6, Bound w m (X + m.embed a) f A) :
    (Hor w).Bounds (patch (cplot m X f)) (p.tierBudget 157000 * A) := by
  refine hb.atPlot hw fun a ha => ?_
  have h : BoundOn w (disk 1) (plot m (X + m.embed a) f) A :=
    restrict (hf a ha) (fun _ hx => cube_of ((mem_disk.mp hx).trans (by norm_num)))
  exact (complex_bound.mpr h).congr fun x => by simp [cplot, plot, add_assoc]

/-- Weights used as input to blending/sharp trade. -/
structure LeanFee (p : TierBudgets) (w : Weight) : Prop extends Nice p w where
  card : w.low.card ≤ p.tierBudget 228000

structure Lamp (p : TierBudgets) (m : Mark) (w : Weight) : Prop extends LeanFee p w where
  aim : Tweak w w (ray m) 0

theorem LeanFee.lamp (h : LeanFee p w) : Lamp p .xy w :=
  ⟨h, by simp, fun _ _ => by simp [ray]⟩

structure Source (p : TierBudgets) (m : Mark) (X : R3) (f : R3 → R3) (w : Weight) (A : ℝ) :
    Prop extends Lamp p m w where
  data (Y) : dist Y X ≤ 100 → Bound w m Y f A

/-- A shared window: for each row, this is also constructed by
patching an individual row's plot (still using a 2D cutoff). -/
def view (X : R3) (f : R3 → R3) := patch (cplot .xy X f)

theorem view_line (m X f z x) :
    view X f (z + ray m x) = patch (cplot m (X + side m z) f) (z + ray m x) := by
  rw [← side_ray m z x]
  simp [view, patch, cplot, plot, side, add_assoc]

theorem Source.line (hs : Source p m X f w A) (hb : Beam p 1) :
    Lines (ray m) w (view X f) (p.tierBudget 157000 * A) := by
  intro z
  have h := to_patch (X := X + side m z) hb hs.toNice (fun a ha => hs.data _ (by
    rw [add_assoc, dist_eq_norm_sub, add_sub_cancel_left]
    exact ((norm_add_le ..).trans (add_le_add (side_norm ..) (Mark.norm_embed_apply ..))).trans
      (by linarith only [mem_disk.mp ha])))
  have hg := pull (boundOn_univ.mpr (h.hor_shift z)) (ray_adj m)
    (mapsTo_univ _ univ) hs.aim
  rw [Real.exp_zero, one_mul] at hg
  refine (boundOn_univ.mp hg).congr fun x => ?_
  rw [view_line, add_comm z]

/-! ## Blending fees of several sources -/

/-- Enough sources to start a joint expansion at cap C. -/
inductive Ground (p : TierBudgets) (X : R3) (f : R3 → R3) (A C : ℝ) : Prop
  | joint {w : Weight} (h : Source p .xy X f w A) (hc : C ≤ w.cap)
  | split {w u : Weight} (h : Source p .x X f w A) (g : Source p .y X f u A)
      (hc : C ≤ w.cap) (hd : C ≤ u.cap)

theorem Source.nonneg (h : Source p m X f w A) : 0 ≤ A :=
  (h.data X (by norm_num)).nonneg

theorem Source.rough (hs : Source p m X f w A) (hb : Beam p 1) {C} (hc : C ≤ w.cap) (z) :
    Rough w.low (fun x => view X f (z + ray m x))
      (p.tierBudget 157000 * A * Real.exp (-C)) :=
  (Rough.of_hor (hs.line hb z)).mono (by payfund [hs.nonneg, Real.exp_le_exp.mpr (neg_le_neg hc)])

theorem Ground.rough {C} (h : Ground p X f A C) (hb : Beam p 1) :
    0 ≤ A ∧ ∃ s : Finset R2, s.card ≤ p.tierBudget 228100 ∧ (∀ k ∈ s, OnGrid k) ∧
    Rough s (view X f) (p.tierBudget 228100 * A * Real.exp (-C)) := by
  cases h with
  | @joint w hs hc =>
    have hr := hs.rough hb hc 0
    simp only [ray, zero_add] at hr
    exact ⟨hs.nonneg, _, by payfund [hs.card], fun _ hk => hs.lattice hk,
      hr.mono (by payfund [hs.nonneg])⟩
  | @split w u hs ht hc hd =>
    have hr := join_rough ray_sum (hs.rough hb hc) (ht.rough hb hd)
    refine ⟨hs.nonneg, w.low + u.low, ?_, ?_, hr.mono (by payfund [hs.nonneg, hs.card])⟩
    · calc
        _ ≤ (w.low.card : ℝ) * u.low.card := by exact_mod_cast Finset.card_add_le
        _ ≤ _ := by payfund [hs.card, ht.card]
    · intro k hk
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hk
      exact OnGrid.add (hs.lattice hx) (ht.lattice hy)

/-- Blend prices. For each lattice mode use any of the available sources;
it suffices that the starting estimates have adequate cap. -/
theorem blend (hb : Beam p 1) {d : ℝ} (hd : 0 ≤ d)
    (hg : Ground p X f A w.cap)
    (hc : ∀ k, OnGrid k → ∃ m u, Source p m X f u A ∧ w.cost k ≤ u.cost (ray m k) + d) :
    Bound w .xy X f (p.tierBudget 229000 * Real.exp d * A) := by
  obtain ⟨ha, s, hn, hs, a, h⟩ := hg.rough hb
  have he := Real.one_le_exp hd
  let K := p.tierBudget 228200 * Real.exp d * A
  have hp : ∑ k ∈ s, ‖a k‖ * Real.exp (w.cost k) ≤ (s.card : ℝ) * K := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk => pay_iff.mpr ?_
    obtain ⟨m, u, hu, hk'⟩ := hc k (hs k hk)
    refine (h.read hk (ray_adj m) (hu.line hb)).trans ?_
    have h1 := Real.exp_le_exp.mpr (neg_le_neg (w.cost_le k))
    have h2 : Real.exp (-u.cost (ray m k)) ≤ Real.exp d * Real.exp (-w.cost k) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hk']
    unfold K
    payfund [ha, he, h1, h2]
  exact (from_patch (bounds_series (k := id) hp h)).mono (by unfold K; payfund [ha, he, hn])

/-! ## Sharp trade -/

structure Drop (u w : Weight) (m : Mark) (d t : ℝ) : Prop where
  cap : u.cap ≤ w.cap - d
  cost (k) : k ∈ w.low → u.cost (ray m k) ≤ w.cost k - d ∨ u.cost (ray m k) ≤ t

private theorem reduced {d t H : ℝ} (h : Drop u w m d t)
    {a : R2 → C3} (ha : Packet w a A) (hs : 0 ≤ H)
    (hc : ∀ k ∈ w.low, ‖a k‖ ≤ H) :
    ∑ k ∈ w.low, ‖a k‖ * Real.exp (u.cost (ray m k)) ≤
      A * Real.exp (-d) + w.low.card * (H * Real.exp t) := by
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right ha.cost (Real.exp_pos (-d)).le) _)
  rw [debit, Finset.sum_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k hk => ?_)
  rcases h.cost k hk with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    rwa [← sub_eq_add_neg]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact mul_le_mul (hc k hk) (Real.exp_le_exp.mpr h) (by positivity) hs

/-- Pare the weight, cutting budget. The large expense of the number
of low modes applies only in the second term. -/
theorem pare (hb : Beam p 1) {d t H : ℝ} (hw : LeanFee p w)
    (h : Drop u w m d t)
    (hf : ∀ a ∈ disk 6, Bound w m (X + m.embed a) f A)
    (hc : ∀ a ∈ disk 6, ‖f (X + m.embed a)‖ ≤ H)
    (he : p.tierBudget 157000 * A ≤ H * Real.exp w.cap) :
    Bound u m X f
      (p.tierBudget 158000 * (A * Real.exp (-d)) + p.tierBudget 229000 * (H * Real.exp t)) := by
  have h0 : (0 : R2) ∈ disk 6 := mem_disk.mpr (by norm_num)
  have ha := (hf _ h0).nonneg
  have hs := (norm_nonneg _).trans (hc _ h0)
  obtain ⟨a, hp, ht⟩ := hor_packet (to_patch hb hw.toNice hf)
  let g := patch (cplot m X f)
  have hg (x) : ‖g x‖ ≤ H :=
    patch_bound (fun a ha => by rw [cplot, norm_ofRealVec]; exact hc a ha) x
  have hn k (hk : k ∈ w.low) : ‖a k‖ ≤ H + H := by
    refine (ht.coeff hg hk).trans (add_le_add_right ?_ _)
    rwa [pay_iff, neg_neg]
  let K := Real.exp (-d) * (p.tierBudget 157000 * A)
  have hr x : ‖g (ray m x) - ∑ k ∈ w.low, plane2 (ray m k) x • a k‖ ≤
      K * Real.exp (-u.cap) := by
    simp_rw [plane2, ← ray_adj m]
    exact (ht _).trans (slide_fee (mul_nonneg (p.pos _).le ha) (by
      simpa only [sub_eq_add_neg] using h.cap))
  have hl := bounds_series (f := fun x => g (ray m x))
    (reduced h hp (add_nonneg hs hs) hn) hr
  refine complex_bound.mp (((boundOn_of_hor hl).congr ?_).mono ?_)
  · intro z
    change g (ray m z) = _
    unfold g
    rw [patch_core (cube_ray z.property m), cplot, plot, embed_same]
    rfl
  · unfold K
    rw [mul_add, ← add_assoc]
    exact add_le_add (by payfund [ha]) (by payfund [hw.card, hs])

end VorticityPreparation.LayerGeneration.Purify.Counting

end

end OAI.MathematicalPhysics.NavierStokes
