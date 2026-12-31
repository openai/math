module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Recovery
import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Averaging
import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Shift

/-!
# Global recovery theorem
-/

noncomputable section

/-!
## Distance estimate from independent copies
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Global

open Filter Topology

variable {P H F : Type*}
variable [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {θ : P →L[ℂ] H} {c : ℕ → P →ₗᵢ[ℂ] P}

theorem Independent.distance (h : Independent θ c) (f : P →ₗ[ℂ] F) (cf : Continuous f)
    {y x ε} (b : ∀ i, dist y (f (c i x)) ≤ ε) :
    dist y (f (θ.adjoint (θ x))) ≤ ε := by
  apply (isClosed_le (continuous_const.dist cf) continuous_const).mem_of_tendsto (h.tendsto x)
  filter_upwards [eventually_gt_atTop 0] with n hn
  change dist y (f _) ≤ ε
  rw [dist_eq_norm, map_smul, map_sum]
  have id : (n:ℂ)⁻¹ • ∑ _i ∈ Finset.range n, y = y := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ (by exact_mod_cast hn.ne')]
  rw [← id, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv,
    Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hn)]
  refine (norm_sum_le ..).trans ?_
  simpa using Finset.sum_le_card_nsmul (Finset.range n) _ ε
    (fun i _ => (dist_eq_norm _ _).symm.le.trans (b i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Global

/-!
## Definite representatives
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Global

open CategoryTheory Forms Filter Topology Via
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
  {d : Deco R} {X : Room d}
  {ι M : Type} [Fintype ι] [DecidableEq ι]
  {ρ : M → X.Move} {u : M → Gauge ι (Step R)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {θ : Col ι X.P →L[ℂ] H}

namespace Criterion

omit [Fintype ι] [DecidableEq ι] in
private def data (X : Room d) : Submodule ℂ (Col ι X.P) where
  carrier := {x | ∀ i, x i ∈ X.D}
  add_mem' hx hy i := X.D.add_mem (hx i) (hy i)
  zero_mem' _ := X.D.zero_mem
  smul_mem' c _ hx i := X.D.smul_mem c (hx i)

variable (h : Criterion ρ u θ)
include h

theorem copies : ∃ c : ℕ → M, Independent θ (fun i => twist ρ u (c i)) := by
  obtain ⟨c,hc⟩ := h.independent
  exact ⟨c,h.dense.mono (Set.image_subset_range ..), fun _ => h.natural _,
    fun ne => hc _ _ ne⟩

theorem inverse (b) : θ (θ.adjoint b) = b :=
  h.copies.choose_spec.right_inverse b

theorem fix (m b) : twist ρ u m (θ.adjoint b) = θ.adjoint b :=
  map_adjoint _ (h.natural m) b

theorem permute (m) {x γ} (r : Represents X x γ) :
    Represents X (twist ρ u m x) (mv₂ (stepAct d) (u m).val (cols (ρ m).good.omap γ)) :=
  (r.transfer (ρ m).toTransfer).gauge _ (h.regular m)

theorem saves {b γ} (r : Represents X (θ.adjoint b) γ) : Invariant ρ u γ := by
  intro m
  have a := h.permute m r
  rw [h.fix] at a
  exact a.unique r

theorem in_closure (b i) : θ.adjoint b i ∈ X.D.topologicalClosure := by
  obtain ⟨c,hc⟩ := h.copies
  let D := data (ι := ι) X
  have a : θ.adjoint b ∈ D.topologicalClosure := by
    apply hc.mem D.isClosed_topologicalClosure
    · intro j
      have f : Set.MapsTo (twist ρ u (c j)) (D : Set _) D := by
        intro x hx
        obtain ⟨_,r⟩ := Represents.iff_mem.mpr hx
        exact (h.permute _ r).mem
      intro x hx
      exact f.closure (twist ..).continuous hx
    · exact h.dense.mono (Set.image_mono D.le_topologicalClosure)
  have f : Set.MapsTo (fun x : Col ι X.P => x i) (D : Set _) X.D := fun _ hx => hx i
  exact f.closure (by fun_prop) a

theorem in_data_small {b : ℕ → H} (hb : Tendsto b atTop (𝓝 0)) (i) :
    ∃ y : ℕ → X.D, (∀ n, θ.adjoint (b n) i = y n) ∧ d.Small (fun n => X.raw (y n)) := by
  let f : H → X.P := fun x => θ.adjoint x i
  have c : Continuous f := by dsimp only [f]; fun_prop
  have t := (c.tendsto 0).comp hb
  have z : f 0 = 0 := by simp [f]
  rw [z] at t
  obtain ⟨a,y,e,s,p,hp,q,hq,k⟩ := h.merge _ (fun _ => h.in_closure _ i) t
  refine ⟨y,fun n => (Eq.trans ?_ (e n)),s⟩
  have j m (hm : u m = 1) : (ρ m).travel (f (b n)) = f (b n) := by
    have g := h.fix m (b n)
    rw [twist_apply, hm, Submonoid.coe_one, mv₂_one] at g
    exact congrArg (fun z => z i) g
  exact (j q hq).symm.trans (by rw [← k, j p hp])

theorem log (b) : ∃ γ, Represents X (θ.adjoint b) γ := by
  let s : ℕ → H := fun n => if n = 0 then b else 0
  have t : Tendsto s atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (ite_eq_right hn.ne').symm
  refine Represents.iff_mem.mpr (fun i => ?_)
  obtain ⟨y,e,_⟩ := h.in_data_small t i
  rw [← show s 0 = b from rfl, e]
  exact (y _).property

theorem small {b : ℕ → H} {γ : ℕ → Col ι d.O}
    (r : ∀ n, Represents X (θ.adjoint (b n)) (γ n))
    (t : Tendsto b atTop (𝓝 0)) (i) : d.Small (fun n => γ n i) := by
  obtain ⟨y,e,h⟩ := h.in_data_small t i
  have g (n) : X.raw (y n) = γ n i := by
    obtain ⟨_,a⟩ := r n i
    rw [← a]
    exact congrArg X.raw (Subtype.ext (e n).symm)
  simpa only [g] using h

end Criterion
end OAI.NumberTheory.Langlands.FundamentalCurve.Global

/-!
## Recovery theorem
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Global

open CategoryTheory Forms Filter Topology Via
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
  {d : Deco R} {X : Room d}
  {ι M : Type} [Fintype ι] [DecidableEq ι]
  {ρ : M → X.Move} {u : M → Gauge ι (Step R)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {θ : Col ι X.P →L[ℂ] H}

omit [Fintype ι] [DecidableEq ι] in
theorem Represents.view {x} {γ : Col ι d.O} (r : Represents X x γ) (o : X.Observer) :
    o.view γ = o.see x := by
  ext i
  obtain ⟨mem,e⟩ := r i
  change o.read (γ i) = _
  rw [← e, o.raw]
  rfl

namespace Criterion

variable {γ : Col ι d.O} (h : Criterion ρ u θ)
include h

/-- Approximate by images from the Hilbert space. -/
theorem approximate (inv : Invariant ρ u γ) {ε} (hε : 0 < ε) :
    ∃ b, ∀ o : X.Observer, dist (o.view γ) (o.see (θ.adjoint b)) ≤ ε := by
  obtain ⟨_,p⟩ := h.pinch
  obtain ⟨x,hx⟩ := p.approx inv.orbit hε
  obtain ⟨c,hc⟩ := h.copies
  refine ⟨θ x, fun o => hc.distance o.see ?_ ?_⟩
  · refine ((o.see (ι := ι)).mkContinuous 1 ?_).continuous
    intro x
    rw [one_mul]
    exact o.see_contract x
  · intro i
    rw [← inv (c i), twist_apply, o.dist_gauge]
    exact hx (o.pullback (ρ (c i)).toTransfer (fun x => ((ρ _).norm x).le))

omit h [DecidableEq ι] in
private theorem observe (o : X.Observer) (f : ∀ b, ‖o.see (θ.adjoint b)‖ = ‖b‖) :
    Isometry (fun b => o.see (θ.adjoint b)) :=
  (LinearIsometry.isometry ⟨o.see.comp θ.adjoint.toLinearMap, f⟩)

/-- Complete to exact readings for one observer, by pairing with an
observer seeing the Hilbert norm. -/
theorem exact_image (inv : Invariant ρ u γ) (m : X.Observer) :
    ∃ b, m.view γ = m.see (θ.adjoint b) := by
  obtain ⟨o,f⟩ := h.see h.inverse
  let i : H →ₗᵢ[ℂ] (Col ι o.M × Col ι m.M) :=
    ⟨(o.see.prod m.see).comp θ.adjoint.toLinearMap, fun b => by
      have e : ‖o.see (θ.adjoint b)‖ = ‖b‖ := f b
      rw [Prod.norm_def]
      exact (max_eq_left ((m.see_contract _).trans_eq
        ((h.copies.choose_spec.norm_adjoint b).trans e.symm))).trans e⟩
  have p : (o.view γ,m.view γ) ∈ closure (Set.range i) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b,hb⟩ := h.approximate inv (half_pos hε)
    exact ⟨i b,Set.mem_range_self _, (max_le (hb o) (hb m)).trans_lt (half_lt_self hε)⟩
  rw [i.isometry.isClosedEmbedding.isClosed_range.closure_eq] at p
  obtain ⟨b,hb⟩ := p
  exact ⟨b,congrArg Prod.snd hb.symm⟩

theorem recovers : Recovers ρ u θ where
  inverse := h.inverse
  log := h.log
  saves := h.saves
  lift {γ} inv := by
    obtain ⟨m,p⟩ := h.pinch
    obtain ⟨b,hb⟩ := h.exact_image inv m
    obtain ⟨δ,r⟩ := h.log b
    have eq : γ = δ := by
      apply sub_eq_zero.mp
      exact p.vanishes (inv.sub (h.saves r)).orbit (by rw [map_sub, hb, r.view, sub_self])
    subst δ
    obtain ⟨o,f⟩ := h.see h.inverse
    exact ⟨b,r,fun _ r' => (observe o f).injective ((r'.view o).symm.trans (r.view o))⟩
  small {b γ} r := by
    refine ⟨h.small r, fun s => ?_⟩
    obtain ⟨o,f⟩ := h.see h.inverse
    have t : Tendsto (fun n => (o.view (γ n)).ofLp) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr fun i => o.small (s i)
    have t' : Tendsto (fun n => o.view (γ n)) atTop (𝓝 0) :=
      ((PiLp.continuous_toLp _ _).tendsto 0).comp t
    rw [tendsto_zero_iff_norm_tendsto_zero] at t' ⊢
    exact t'.congr (fun n => by rw [(r n).view]; exact f _)

end Criterion
end OAI.NumberTheory.Langlands.FundamentalCurve.Global

/-!
## Scalar recovery and proof of Recovery
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Global

open CategoryTheory Forms Filter Topology Via
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
  {d : Deco R} {X : Room d}
  {M : Type} {ρ : M → X.Move}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {v : X.P →L[ℂ] H}

namespace ScalarCriterion

variable (v) in
def θ : Col Unit X.P →L[ℂ] H := v.comp (PiLp.proj _ _ ())

theorem adjoint (b : H) : (θ v).adjoint b () = v.adjoint b := by
  apply ext_inner_left ℂ
  intro x
  let y : Col Unit X.P := WithLp.toLp 2 fun _ => x
  have t := (θ v).adjoint_inner_right y b
  rw [PiLp.inner_apply, Fintype.sum_unique] at t
  exact t.trans (v.adjoint_inner_right x b).symm

theorem twist_one (m) (x : Col Unit X.P) :
    twist ρ 1 m x () = (ρ m).travel (x ()) := by
  rw [twist_apply, Pi.one_apply, Submonoid.coe_one, mv₂_one]
  rfl

theorem invariant (γ : Col Unit d.O) :
    Invariant ρ 1 γ ↔ ∀ m, (ρ m).good.omap (γ ()) = γ () := by
  simp only [Invariant, Pi.one_apply, Submonoid.coe_one, mv₂_one]
  exact ⟨fun h m => congrArg (fun x => x ()) (h m),fun h m => PiLp.ext fun _ => h m⟩

theorem represents (γ : Col Unit d.O) (b) :
    Represents X ((θ v).adjoint b) γ ↔ ∃ h, X.raw ⟨v.adjoint b,h⟩ = γ () := by
  unfold Represents
  rw [← adjoint]
  exact ⟨fun h => h (),fun h _ => h⟩

variable (h : ScalarCriterion ρ v)
include h

omit [CompleteSpace H] in
theorem natural' (m x) : θ v (twist ρ 1 m x) = θ v x := by
  change v (twist ρ 1 m x ()) = _
  rw [twist_one]
  exact h.natural m _

theorem criterion : Criterion ρ 1 (θ v) where
  regular m i j := by
    cases i; cases j
    rw [Pi.one_apply, Submonoid.coe_one, Matrix.one_apply_eq]
    have e : ∀ x : X.D, X.act 1 x = x := by simp
    refine ⟨fun x => by rw [e]; exact x.property, fun x => ?_⟩
    change _ = d.act 1 _
    rw [map_one d.act, Module.End.one_apply]
    exact congrArg X.raw (Subtype.ext (e x))
  natural := h.natural'
  dense := h.dense.mono (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨WithLp.toLp 2 (fun _ => x), fun _ => hx,rfl⟩)
  independent := by
    obtain ⟨c,hc⟩ := h.independent
    refine ⟨c,fun i j ne x y => ?_⟩
    rw [PiLp.inner_apply, Fintype.sum_unique, twist_one, twist_one]
    exact hc i j ne _ _
  merge := by simpa using h.merge
  pinch := h.pinch.imp (fun _ a => a.1)
  see inv := by
    obtain ⟨o,_,f⟩ := h.pinch
    refine ⟨o,fun b => ?_⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        Fintype.sum_unique, cols_apply, ← inner_self_eq_norm_sq (𝕜 := ℂ) b]
    change ‖o.μ ((θ v).adjoint b ())‖ ^ 2 = _
    rw [f, adjoint, ← inner_self_eq_norm_sq (𝕜 := ℂ), v.adjoint_inner_left, ← adjoint]
    · exact congrArg (fun z => RCLike.re ⟪b, z⟫_ℂ) (inv b)
    · intro m
      rw [← twist_one, map_adjoint _ (h.natural' m)]

theorem result : ScalarRecovers ρ v := by
  have g := h.criterion.recovers
  have mem b : v.adjoint b ∈ X.D := by
    rw [← adjoint]
    exact (g.log b).choose_spec.mem ()
  let log b : Col Unit d.O := WithLp.toLp 2 fun _ => X.raw ⟨_,mem b⟩
  have r b := (represents (v := v) (log b) b).mpr ⟨mem b,rfl⟩
  refine ⟨fun b => ?_,mem,fun b => (invariant _).mp (g.saves (r b)), ?_, ?_⟩
  · rw [← adjoint (v := v)]
    exact g.inverse _
  · intro γ j
    let δ : Col Unit d.O := WithLp.toLp 2 fun _ => γ
    obtain ⟨b,hb,u⟩ := g.lift ((invariant δ).mpr j)
    exact ⟨b, ((represents δ b).mp hb).choose_spec,
      fun c z => u c ((represents ..).mpr ⟨mem c,z⟩)⟩
  · intro b
    rw [g.small (fun n => r (b n))]
    exact ⟨fun a => a (),fun a _ => a⟩

end ScalarCriterion

public theorem recovery : Recovery :=
  ⟨Criterion.recovers,ScalarCriterion.result⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Global
