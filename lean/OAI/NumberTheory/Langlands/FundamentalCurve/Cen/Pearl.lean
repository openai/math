module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.ScaledQuotient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.AimRegular
public import OAI.NumberTheory.Langlands.LProfile.Shave

/-!
# Uniform focused projection

For a tiny profile F, its translated kernel cuts out a spot on x. In its quotient
the degree slopes, after scaling, concentrate at v≈width, uniformly in the translate.
This also works at a width varying as v+mass(F), needed for exact null invariance.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}
variable [T2Space G] [SecondCountableTopology G]

abbrev spotKernel (x : Slot s) (F : LProfile G) (z : TimeGroup G) :=
  x.kernel (F.right z)

structure Pearl (x : Slot s) (v ε : ℝ) (F : LProfile G) : Prop where
  pos : 0 < F.mass
  tiny : F.mass ≤ ε
  fits : F.mass ≤ x.w
  moment : |F.mass - F.moment| * x.w ≤ ε * F.mass
  rat (z : TimeGroup G) : x.space.Rational (spotKernel x F z)
  dev (z : TimeGroup G) :
    (rat z).quotBundle.dAbs (scale z * v) / scale z ≤ ε * (x.mu * F.mass)

variable [KernelAPI]

lemma Pearl.rank {x : Slot s} {v ε : ℝ} {F : LProfile G}
    (h : Pearl x v ε F) (z : TimeGroup G) :
    (h.rat z).quotBundle.rank = x.mu * F.mass := by
  rw [quotient_rank, x.rank, x.paid_eq (h.pos.le.trans h.fits), spotKernel,
    x.rk_kernel, LProfile.mass_right,
    max_eq_left (sub_nonneg.mpr h.fits)]
  ring

lemma Slot.spot_transport (hs : s.OptimizerLaws)
    (x : Slot s) (F : LProfile G) (h : x.space.Rational (x.kernel F))
    (v : ℝ) (z : TimeGroup G) :
    ∃ hz : x.space.Rational (spotKernel x F z),
      hz.quotBundle.dAbs (scale z * v) / scale z = h.quotBundle.dAbs v := by
  rw [spotKernel, ← x.act_kernel]
  refine ⟨rational_act hs (x.core_kernel F) h z, ?_⟩
  rw [quotient_dev_act hs (x.core_kernel F) h, mul_div_cancel_left₀ _ (scale_pos z).ne']

variable [FocusSlopeAPI]

/-- Slot pearl at width v + a·mass(F), arbitrary a. -/
lemma exists_pearl_aux (hs : s.OptimizerLaws)
    (M : Source s) {v ε : ℝ} (hv : 0 < v) (he : 0 < ε)
    (a : ℝ)
    {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 1) {c : ℝ} (hc : 0 < c) :
    ∃ F : LProfile G, F.Tiny U c ∧ Pearl ⟨M,v + a*F.mass⟩ v ε F := by
  let l := M.k.focusing v 1
  let : l.NeBot := KernelSource.CanFocus.neBot M.good.canFocus hv 1
  let w (f : Profile G) := v + a * f.mass
  have h := M.k.aims_focusing v 1
  have hw : Tendsto w l (𝓝 v) := by simpa [w] using ((h.mass.const_mul a).const_add v)
  have ha' : M.k.Aims l w 1 id :=
    h.change_width M.good.regular hv (.of_forall fun _ => le_rfl)
      (hw.eventually (ge_mem_nhds (show v < v+1 by linarith)))
  have hm : Tendsto (fun f => |1 - f.moment / f.mass| * w f) l (𝓝 0) := by
    simpa using ((ha'.moment_div_mass.const_sub 1).abs.mul hw)
  have hd := M.good.concentration ha' hv hw
  rw [scale_one, mul_one] at hd
  obtain ⟨f, hf, hr, hfε, hfit, hmom, hd⟩ :=
    ((ha' U hU c hc).and <|
      (ha'.rational M.good.toRankLaws hv hw).and <|
      (ha'.mass.eventually (ge_mem_nhds he)).and <|
      (ha'.mass_lt hw hv).and <|
      (hm.eventually (ge_mem_nhds he)).and
      (hd.eventually (ge_mem_nhds (mul_pos he M.mu_pos)))).exists
  simp only [id_eq] at hf hr hfε hfit hd
  let x : Slot s := ⟨M,w f⟩
  let F := LProfile.ofProfile f hf.lsc
  have cert : ∃ hk : x.space.Rational (x.kernel F),
      hk.quotBundle.dAbs v ≤ ε * (x.mu * f.mass) := by
    unfold Slot.space Slot.room Slot.kernel
    rw [M.t.kernel_ofProfile M.valid.ranks x.paid_nn f hf.lsc,
      x.paid_eq (hf.mass_pos.le.trans hfit.le)]
    refine ⟨hr, ?_⟩
    rw [KernelSource.residue_eq hr, div_le_iff₀ hf.mass_pos, mul_assoc] at hd
    exact hd
  obtain ⟨hk,hk'⟩ := cert
  choose hz hzeq using x.spot_transport hs F hk v
  refine ⟨F, fun t ht => ⟨hf.support ht.ne', hf.le t⟩,
    ⟨hf.mass_pos, hfε, hfit.le, ?_, hz, fun z => (hzeq z).le.trans hk'⟩⟩
  change |f.mass - f.moment| * w f ≤ ε * f.mass
  rwa [← div_le_iff₀ hf.mass_pos, mul_div_right_comm, ← abs_of_pos hf.mass_pos,
    ← abs_div, abs_of_pos hf.mass_pos, sub_div, div_self hf.mass_pos.ne']

lemma exists_pearl (hs : s.OptimizerLaws)
    (x : Slot s) (hx : 0 < x.w) {ε : ℝ} (he : 0 < ε)
    {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 1) {c : ℝ} (hc : 0 < c) :
    ∃ F : LProfile G, F.Tiny U c ∧ Pearl x x.w ε F := by
  simpa only [zero_mul, add_zero] using exists_pearl_aux hs x.M hx he 0 hU hc

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
