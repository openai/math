module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.TwistedProduct

/-!
# Inverting a stitch
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

open scoped RealApproximation Matrix.Norms.Operator

variable {G : QGrp} {A : G.Lever} {R K R' K' : Submodule ℝ G.lie} {S T : Subgroup G}

structure ProductInversion (A : G.Lever) (R K : Submodule ℝ G.lie) (S : Subgroup G) where
  cut : G → G.LiePair
  cont : ∀ᶠ g in 𝓝 1, ContinuousAt cut g
  parts (g) : cut g ∈ R.prod K
  left : ∀ᶠ p in 𝓝 0, p ∈ R.prod K → cut (stitch A p) = p
  right : ∀ᶠ g in 𝓝 1, g ∈ S → stitch A (cut g) = g

namespace ProductInversion

variable (s : ProductInversion A R K S)

lemma cut_one : s.cut 1 = 0 := stitch_zero A ▸ s.left.self_of_nhds (zero_mem _)

lemma tendsto : Tendsto s.cut (𝓝 1) (𝓝 0) := s.cut_one ▸ s.cont.self_of_nhds.tendsto

lemma restrict (t : ProductInversion A R' K' T) (hr : R' ≤ R) (hk : K' ≤ K) :
    ∀ᶠ g in 𝓝 1, g ∈ T → s.cut g ∈ R'.prod K' := by
  filter_upwards [t.tendsto.eventually s.left,t.right] with g h e hg
  rw [e hg] at h
  rw [h ⟨hr (t.parts g).1,hk (t.parts g).2⟩]
  exact t.parts _

variable {V : Submodule ℝ G.lie}

private lemma mk_reel (h : AnalyticSubgroup S V) (i : G.lie → G.LiePair)
    (a : AnalyticAt ℝ i 0)
    (b : ∀ y, i y ∈ R.prod K)
    (l : ∀ᶠ p in 𝓝 0, p ∈ R.prod K → i (G.ln (stitch A p)) = p)
    (r : ∀ᶠ y in 𝓝 0, y ∈ V → G.ln (stitch A (i y)) = y) :
    ∃ s : ProductInversion A R K S, s.cut = i ∘ G.ln := by
  have iz : i 0 = 0 := by simpa only [stitch_zero,ln_one] using l.self_of_nhds (zero_mem _)
  have t : Tendsto i (𝓝 0) (𝓝 0) := iz ▸ a.continuousAt.tendsto
  refine ⟨⟨i ∘ G.ln,?_,fun _ => b _,l,?_⟩,rfl⟩
  · filter_upwards [G.tendsto_ln.eventually a.eventually_analyticAt,
      (show Tendsto G.mat (𝓝 1) (𝓝 1) from G.continuous_mat.tendsto _).eventually
        G.analytic_lnM.eventually_analyticAt] with g u v
    exact u.continuousAt.comp (v.continuousAt.comp G.continuous_mat.continuousAt)
  · filter_upwards [G.ex_ln,h.ln,G.tendsto_ln.eventually r,
      ((tendsto_stitch A).comp (t.comp G.tendsto_ln)).eventually G.ex_ln] with g e v p q hg
    simp only [Function.comp_apply] at *
    rwa [p (v.mp hg),e,eq_comm] at q

lemma ex_reel (h : AnalyticSubgroup S V) (hr : R ≤ V) (hk : K ≤ V)
    (bij : BijOn (slope A) (R.prod K) V) : Nonempty (ProductInversion A R K S) := by
  have m : ∀ᶠ p in 𝓝 0, p ∈ R.prod K → G.ln (stitch A p) ∈ V := by
    filter_upwards [(tendsto_stitch A).eventually h.ln] with p e hp
    apply e.mp
    have u : A p.1 + p.2 ∈ V := bij.mapsTo hp
    have v : A p.1 ∈ V := by simpa using V.sub_mem u (hk hp.2)
    exact mul_mem (mul_mem (h.ex (hr hp.1)) (h.ex (hk hp.2))) (h.ex (V.sub_mem v (hr hp.1)))
  obtain ⟨i,a,b,l,r⟩ := reel ((analytic_stitch A).restrictScalars (𝕜 := ℝ))
    (by simp [stitch_zero]) ((deriv_stitch A).restrictScalars ℝ) (R.prod K) V bij m
  exact (mk_reel h i a b l r).nonempty

lemma bij_slope {k : Type} [DivisionRing k] [Module k G.lie]
    {P Q : Submodule k G.lie} (d : Disjoint P Q) (b : BijOn A P P) :
    BijOn (slope A) (P.prod Q) (SetLike.coe (P ⊔ Q)) := by
  refine ⟨fun _ h => Submodule.add_mem_sup (b.mapsTo h.1) h.2,?_,?_⟩
  · intro x hx y hy e
    change A x.1 + x.2 = A y.1 + y.2 at e
    have i := sub_eq_zero.mp (Submodule.disjoint_def'.mp d _
      (P.sub_mem (b.mapsTo hx.1) (b.mapsTo hy.1)) _ (Q.sub_mem hy.2 hx.2)
      (sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm ..))))
    exact Prod.ext (b.injOn hx.1 hy.1 i) (add_left_cancel (show A y.1 + x.2 = _ by rwa [i] at e))
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨u,hu,rfl⟩ := b.surjOn hx
    exact ⟨(u,y),⟨hu,hy⟩,rfl⟩

lemma real (h : AnalyticSubgroup S V) (d : Disjoint R K) (eq : R ⊔ K = V) (b : BijOn A R R) :
    Nonempty (ProductInversion A R K S) := by
  subst V
  exact ex_reel h le_sup_left le_sup_right (bij_slope d b)

lemma pair (h : AnalyticSubgroup S V) (d : Disjoint R K) (eq : R ⊔ K = V) :
    Nonempty (ProductInversion 1 R K S) :=
  real h d eq (bijOn_id _)

lemma complex {P Q : Submodule ℂ G.lie} (d : IsCompl P Q) :
    ∃ (s : ProductInversion 1 (P.restrictScalars ℝ) (Q.restrictScalars ℝ) ⊤) (i : G.Mat → G.LiePair),
      AnalyticAt ℂ i 1 ∧ s.cut = i ∘ G.mat := by
  have b := bij_slope (A := 1) d.disjoint (bijOn_id _)
  rw [d.sup_eq_top] at b
  obtain ⟨i,a,m,l,r⟩ := reel (analytic_stitch (G := G) 1)
    (by simp [stitch_zero]) (deriv_stitch _) (P.prod Q) ⊤ b
    (.of_forall fun _ _ => trivial)
  obtain ⟨s,e⟩ := mk_reel (R := P.restrictScalars ℝ) (K := Q.restrictScalars ℝ)
    AnalyticSubgroup.top i a.restrictScalars m l r
  have z : G.lnM 1 = 0 := G.ln_one
  exact ⟨s,i ∘ G.lnM,(show AnalyticAt ℂ i (G.lnM 1) by rwa [z]).comp G.analytic_lnM,e⟩
