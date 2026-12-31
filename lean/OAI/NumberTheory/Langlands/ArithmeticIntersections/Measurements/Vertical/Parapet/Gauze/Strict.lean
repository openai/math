module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Reel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Outer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyConvex

/-!
When strict, coarse yields steps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]
variable [Finite L] [Finite L']

open Assembly Bose _root_.MeasureTheory Topology

variable {D : Stage p N κ} {W : World D} {a : Apt N} {X : Raw p Ls}
variable {f g : Price} {q : ℚ≥0}

private def cost (f g : Price) (b : ℝ) := incrementPrice b g (fun _ : Unit => g) f

variable [NuAPI]

private lemma limit_cost (h : f.2 < g.2) :
    Tendsto (cost f g) (𝓝 0) (𝓝 0) := by
  refine (NuAPI.law Plane).tendsto_zero zero_lt_one ?_
  have i := (NuAPI.law Plane).integrable_call 1 (f.1-g.1) (sub_pos.mpr h)
  have k (z) : Bose.Scalar.peak g (fun _ : Unit => g) z = aff g z := by
    apply eq_of_forall_ge_iff
    simp [Scalar.peak_le_iff]
  convert i using 1
  ext z
  rw [k, inner_sub_left]
  unfold aff
  congr 1
  ring

variable [IncrementAPI] [Process] [Helpers]

omit [NuAPI] [Process] [Helpers] in
private lemma cheap (h : f.2 < g.2) (hg : W.Has (D.step (a.site g.1) X g.2 q)) (p : 0 < q) :
    W.Afford (D.step (a.site f.1) X f.2 q) (cost f g (q:ℝ)⁻¹) := by
  intro r e
  filter_upwards [hg _ (sub_pos.mpr e)] with n k
  let c := D.c n
  let u := power c.frame q (X n)
  let b := (q:ℝ)⁻¹
  have eq (z : Price) : Offer.affine (p := _) a u b z =
      Offer.step c.frame (a.site z.1) (X n) z.2 q := by
    simp [Offer.affine,u,b,Offer.step,div_eq_mul_inv,mul_comm]
  have j := Available.of_mem (P := D.bg n) k.target
    (a := Offer.affine a u b g) (.inr (by rw [eq]; exact rfl))
  have low := (IncrementAPI.increment a u
    (show 0 < b by unfold b; positivity)
    g (fun _ : Unit => g) f (fun _ => le_rfl) h j (fun _ => j)).reflect_add k
  rw [eq] at low
  exact low.mono (sub_add_cancel r (cost f g b)).le

theorem strict (hs : W.Read (a.site g.1) X g.2) (h : f.2 < g.2)
    (k : Coarse W (a.site f.1) X f.2) : W.Firm (a.site f.1) X f.2 := by
  intro q
  rcases eq_zero_or_pos q with rfl|pq
  · exact World.step_zero
  obtain ⟨d,l,e⟩ := exists_between h
  have lim : Tendsto (fun m : ℕ => (((q*m : ℚ≥0)) : ℝ)⁻¹) atTop (𝓝 0) := by
    push_cast
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop
      (show (0:ℝ) < q by positivity)).inv_tendsto_atTop
  intro r pr
  obtain ⟨m,p,s⟩ := ((eventually_gt_atTop 0).and
    (((limit_cost (f := f) (g := (g.1,d)) l).comp lim).eventually (gt_mem_nhds pr))).exists
  exact (k.all q).step p (cheap l (hs d e _) (by positivity)) r s


/-! Coarse convexity. -/

variable {x y : Plane} {r s b d : ℝ}
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {v : Waves c.s p L}
omit [NuAPI] [IncrementAPI]

private lemma ibar (x : Bool → Plane) (b : Bool → ℝ)
    (h : ∀ i, PriceTag c P K (a.site (x i)) (b i) v s) (w : Weight Bool) :
    PriceTag c P K (a.site (w.bary x)) (w.bary b) v s where
  good := (h true).good
  legal := (h true).legal
  bound g _ hg l _ ht :=
    (total_token_bary_le w a x b hg ht (v := v ∘ g)
      ((h true).context g hg l).proper).trans
      (iSup_le fun i => (h i).bound g hg l ht)

private lemma tag_interp (h : PriceTag c P K (a.site x) b v s)
    (k : PriceTag c P K (a.site y) d v s) (hr : r ∈ Set.Icc 0 1) :
    PriceTag c P K (a.site ((1-r) • x + r • y)) ((1-r)*b + r*d) v s := by
  simpa [Weight.pair_bary] using ibar (c := c) (P := P) (K := K) (a := a) (s := s) (v := v)
    (fun i => if i then y else x) (fun i => if i then d else b)
    (by rintro (_|_); exact h; exact k) (Weight.pair r hr)


lemma Coarse.interpolate (h : Coarse W (a.site x) X b)
    (k : Coarse W (a.site y) X d) (hr : r ∈ Set.Icc 0 1) :
    Coarse W (a.site ((1-r) • x + r • y)) X ((1-r)*b + r*d) := by
  refine ⟨h.openX,fun q ε e => ?_⟩
  filter_upwards [h.all q _ e,k.all q _ e] with _ h k
  rw [mul_add,mul_left_comm _ _ b,mul_left_comm _ _ d]
  exact tag_interp h k hr

lemma Coarse.slide (h : Coarse W (a.site x) X b)
    (k : ∀ t : ℝ, 0 ≤ t → Coarse W (a.site (x+t • y)) X (s+t*d)) :
    Coarse W (a.site (x+y)) X (b+d) := by
  refine coarse_of_lt fun z hz => ?_
  have lim : Tendsto (fun r => b+d+r*(s-b)) (𝓝[>] 0) (𝓝 (b+d)) := by
    have i : ContinuousAt (fun r => b+d+r*(s-b)) 0 := by fun_prop
    simpa using i.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨r,e,g,l⟩ := (eventually_mem_nhdsWithin.and
    (((ge_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      (lim.eventually (lt_mem_nhds hz)))).exists
  change 0 < r at e
  have p := h.interpolate (k r⁻¹ (by positivity)) ⟨e.le,g⟩
  rw [smul_add,smul_inv_smul₀ e.ne',sub_smul,one_smul,← add_assoc,
    sub_add_cancel,mul_add r,mul_inv_cancel_left₀ e.ne'] at p
  exact p.mono (by linarith)

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
