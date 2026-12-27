module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen.Cusp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Spill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen.Vanes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PollenLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U.Odor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Dust
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky.SkyVolume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky.SkyMotion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good.Shade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs

/-!
# Assembling the requests
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen

open Plate Ad.Door Common.TruncPath Filter PowerSeries
open scoped TensorProduct

@[expose] public section

namespace Cusp

variable {n : ℕ} (b : BaseLeaf (2*n) Qbar)

/-- Feasibility for cusp expansion coefficients within families allowing
arbitrary finite-order modifications at the cusp. -/
def Feasible (G : (ℂ → ℂ ⊗[ℚ] U.B b.g) → Prop) : Prop :=
  ∀ P : Blueprint (2*n) Qbar → Prop, Allows P →
    ∃ p, P p ∧ p.atZero = b.square ∧
      ∀ g : ℂ → ℂ ⊗[ℚ] U.B b.g,
        Tracks high qexp g (fun k => U.top b.g (coeff k (ray b p))) → G g

lemma feasible_toric (h : U.top b.g (U.inv b.g) ≠ 0) :
    Feasible b (fun g => ∀ᶠ τ in high, g τ ≠ 0) := by
  intro P hp
  obtain ⟨p, hp, e⟩ := hp.cusp b.square
  refine ⟨p, hp, e, fun g hg => ?_⟩
  have := (U.realize b.g).finite
  apply hg.eventually_ne qexp_tendsto 0
  rwa [ray_zero e]

private lemma torsionFree (V : Type) [AddCommGroup V] [Module alg V] : IsAddTorsionFree V :=
  .of_isTorsionFree alg _

lemma select_top (hb : b.Potent) (P : Blueprint (2*n) Qbar → Prop) (hp : Allows P)
    (v w : (U.realize b.g).D) :
    ∃ p, P p ∧ p.atZero = b.square ∧
      U.top b.g (coeff 1 (ray b p)) = v ∧ U.top b.g (coeff 2 (ray b p)) = w := by
  let l : U.Reg b.g →+ (U.realize b.g).D :=
    { toFun x := ⟨_, U.top_mem b.g x⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' _ _ := Subtype.ext (map_add ..) }
  have := torsionFree (U.realize b.g).D
  obtain ⟨p, hp, e, hv, hw⟩ := select b P hp l (fun y => by
    obtain ⟨p, hp, e⟩ := hb.surj y y.prop
    exact ⟨p, hp, Subtype.ext e⟩) v w
  exact ⟨p, hp, e, congrArg Subtype.val hv, congrArg Subtype.val hw⟩

lemma feasible_wish (hb : b.Potent) (v) (hv : v ∈ (U.center b.g).D)
    (w) (hw : w ∈ (U.center b.g).D) :
    Feasible b (WishJet (U.center b.g) v w) := by
  have := (U.realize b.g).finite
  let r := Rzn.tpi ^ (n:ℤ)
  have hr : r ≠ 0 := zpow_ne_zero _ Rzn.tpi_ne_zero
  let l : Module.End ℂ (ℂ ⊗[ℚ] U.B b.g) := r⁻¹ • LinearMap.id
  intro P hp
  obtain ⟨p, hp, e, hv, hw⟩ := select_top b hb P hp ⟨r • v, hv⟩ ⟨r • w, hw⟩
  refine ⟨p, hp, e, ?_⟩
  intro g hg
  obtain ⟨c, dc, c0, d0, d, pl, near⟩ := column e (r⁻¹ • U.top b.g)
    (by intros; rw [LinearMap.smul_apply, U.top_diff, smul_zero])
    (by rw [LinearMap.smul_apply, hb.vanish, smul_zero]) (hg.map l)
  refine ⟨c, dc, ?_, ?_, d, ?_, ?_⟩
  · rw [c0, LinearMap.smul_apply, hv]; exact inv_smul_smul₀ hr _
  · rw [d0, LinearMap.smul_apply, hw]; exact inv_smul_smul₀ hr _
  · intro L hL
    refine pl L fun x => hL _ ?_
    change r • (r⁻¹ • U.top b.g x) ∈ (U.realize b.g).D
    rw [smul_inv_smul₀ hr]
    exact U.top_mem ..
  · filter_upwards [near] with τ e
    refine ⟨r * qexp τ, mul_ne_zero hr (qexp_ne τ), ?_⟩
    rw [mul_smul, ← e]
    exact (smul_inv_smul₀ hr _).symm

end Cusp
end

open _root_.Topology Topology Sing
open scoped Common.Analytic

/-! ### Convergence criterion for a period expansion

Given samples on arbitrarily large compacta, this pins down the
cohomology class itself.
-/

private theorem tracks_period {X : Type} [TopologicalSpace X]
    [Module.Finite ℂ (Betti X ℂ)]
    (M : Scene X) {dim : ℕ} (pure : ∀ x, M.cdim x = dim)
    (α : M.Form) (hα : ∀ x, M.Good α x)
    {R : Type} [CommRing R] {q : Polynomial R} {f : PowerSeries R} (h : IsRoot ↑q f)
    (ev : X → R →+* ℂ) (hc : ∀ u, Continuous fun x => ev x u)
    {l : Filter ℂ} {z : ℂ → ℂ} (hz : Tendsto z l (𝓝[≠] 0))
    (y : ℂ → Betti X ℂ) (a : ℕ → Betti X ℂ)
    (forms : ∀ n,
      let v := (fun x => ev x (coeff n f)) • α
      M.Holds v ∧ M.period v = a n)
    {d : ℕ}
    (samples : ∀ K, IsCompact K → ∀ᶠ t in l, ∃ (p : Specimen d ℂ) (g : p.Good),
      Sample M α K (fun x => branch (q.eval₂ (ev x) (z t))) g g.volClass (y t)) :
    Tracks l z y a := by
  apply tracks_of_controlled hz _ _ _ _ h ev hc
  intro L
  have pure : ∀ x, M.dim x = 2*dim := fun x => by rw [← Scene.two_cdim, pure]
  let o := M.orientation
  obtain ⟨w, hw, rep⟩ := o.exists_pd_period pure L
  obtain ⟨s, bd, cs, restr⟩ := o.controlled_graph hw.test hw.holds.d hα M.per L
    (fun b db => by rw [← M.period_val db, ← rep]; exact o.pd_period pure hw (M.holds_val db))
  refine ⟨s, ⟨_, hw.compact, bd⟩, ?_, ?_⟩
  · intro n
    obtain ⟨hv, e⟩ := forms n
    rw [← e, M.period_cl hv]
    exact cs _ _ _ rfl
  filter_upwards [samples _ hw.compact] with t ht
  obtain ⟨p, g, U, su, f', hf, pull, vol⟩ := ht
  obtain ⟨x, ex⟩ := M.per_bijective.2 (y t)
  rw [← ex]
  refine restr U su _ x _ (g.volume_holds.pull hf).cycle ?_ vol
  apply (M.toStage.cut U).per_bijective.1
  rw [Stage.per_dRPull, ex, ← Stage.period_cl _ (g.volume_holds.pull hf),
    Stage.period_pull _ _ g.volume_holds hf]
  exact pull

variable {n m : ℕ}
variable {L : Latch} {F : Flower L (2*n)}
  {t : Tip L.U} {a : Arc t.base L.one}

private lemma finite_betti {K : Type} [Field K] (X : QP K) (e : K →+* ℂ) :
    Module.Finite ℂ (Betti (X.pt e) ℂ) := (X.finiteType_pt e).finite_self ℂ

namespace Aux

attribute [local instance] ratAlg

variable (S : Sky F t a)

private def axisBasis {x : L.U} (p : Arc t.base x) :
    AntiBasis ℂ S.ι (bPull ((F.spec_good x).deck.pt (.id ℂ)).hom.continuous ℂ) :=
  S.basis ℂ p

private lemma move {x : L.U} (g : Path L.one x) v :
    F.Y.motion (axis L) ℂ g ((axisBasis S a).eval v) =
      (axisBasis S (a.trans (.mk g))).eval v := by
  have h := S.eval_motion ℂ a (.mk g) v
  rw [F.threaded.motionQ_mk] at h
  exact h

private lemma read (x : Univ t.base) :
    (axisBasis S x.q).eval (S.omega x) = (F.spec_good x.proj).volClass :=
  S.eval_omega x.q

/-- Sky vector reflected on the auxiliary cone. -/
private def prism := (reflect F).comp (axisBasis S a).eval

private lemma prism_injective : Function.Injective (prism S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply (axisBasis S a).injective
  rw [map_zero]
  exact (F.spec_good L.one).anti_inj ℂ ((axisBasis S a).anti v) hv

local notation "c" => mid F

/-- Auxiliary expansion, on the prism. -/
private lemma tracks :
    Tracks (𝓝[≠] 0) id (prism S ∘ (S.omega ∘ auxGerm a))
      (fun k => (mid F).snow (coeff k (spike (const c) (coord c) F.blue))) := by
  let Y := (mid F).T
  let e := RingHom.id ℂ
  have := finite_betti Y e
  apply tracks_period (d := 2*n) (Y.scene e) (mid F).T_dim.cdim
    (vol F) (mid F).mist_good (spike_root (normalized _ F.spec_one))
    Y.space.eval (fun u => Stage.Smooth.continuous (Y.smoothAt_inkFn e u)) tendsto_id
  · intro k
    exact ⟨(mid F).holds_snow _, rfl⟩
  · intro K hk
    filter_upwards [(sample_near F.threaded a (fun p => (axisBasis S p).eval)
      (move S) hk).filter_mono nhdsWithin_le_nhds] with z hz
    refine ⟨_, F.spec_good (auxGerm a z).proj, ?_⟩
    rw [← read S]
    exact hz _

private lemma jet {N}
    (hc : Colorful ℂ (const c) (coord c) (mid F).snow.toAddMonoidHom m N F.blue) :
    FullJet m N (S.omega ∘ auxGerm a) := by
  apply hc.fullJet (prism_injective S) _ (tracks S)
  rintro _ ⟨v, rfl⟩
  exact (F.spec_good L.one).span_snow ((axisBasis S a).anti v)

/-- An auxiliary finite jet forcing simultaneous sparsity and generation. -/
private theorem rich (hm : 0 < m) :
    ∃ N, ∃ P : Blueprint (2*n) Qbar → Prop, Allows P ∧
      ∀ (L : Latch) t a (F : Flower L (2*n)) (S : Sky F t a), P F.blue →
        FullJet m N (S.omega ∘ auxGerm a) := by
  let p := fermat (2*n) ℂ
  have := finite_betti p.T (.id ℂ)
  obtain ⟨N, -, P, hp, kc⟩ := exists_colorful ℂ (const p) (coord p)
    p.snow.toAddMonoidHom (normalized p rfl) m hm.ne'
  refine ⟨N, P, hp, fun L t a F S hs => jet S ?_⟩
  rw [mid, F.spec_one]
  exact kc _ hs

end Aux

private lemma Tracks.down {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (i : V →ₗ[ℂ] W) (hi : Function.Injective i)
    {y : ℂ → V} {e : ℕ → V} (h : Tracks high qexp (i ∘ y) (i ∘ e)) :
    Tracks high qexp y e := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have : Tracks high qexp (r.comp i ∘ y) (r.comp i ∘ e) := h.map r
  rw [hr] at this
  exact this

namespace Cusp

local notation "e₀" => qbarComplex.toRingHom

variable {d : ℕ} (b : BaseLeaf d Qbar)

/-- Embed the spilling target in complex Betti. -/
private def restore : ℂ ⊗[ℚ] U.B b.g →ₗ[ℂ] Betti (X b) ℂ :=
  ((Betti (X b) ℂ).sliceIn ℂ d).comp (Sing.inflateN (X b) ℂ d)

private lemma restore_injective : Function.Injective (restore b) :=
  fun _ _ h => inflateN_injective (X b) ℂ d (Subtype.ext h)

/-- Cusp expansion from compacta. -/
private lemma tracks (p : Blueprint d Qbar) (e : p.atZero = b.square)
    (y : ℂ → ℂ ⊗[ℚ] U.B b.g)
    (sample : ∀ K, IsCompact K → ∀ᶠ τ in high, ∃ (r : Specimen d ℂ) (g : r.Good),
      Sample (floor b) (vol b) K (multiplier b p (qexp τ))
        g g.volClass (restore b (y τ))) :
    Tracks high qexp y (fun k => U.top b.g (coeff k (ray b p))) := by
  let Z := U b.g
  have := finite_betti Z e₀
  have dim : Z.Dim d := by unfold QP.Dim; infer_instance
  apply Tracks.down (restore b) (restore_injective b)
  refine tracks_period (Z.scene e₀) dim.cdim
    (vol b) (U.good_form b.g e₀ _) (shadeSeries_root e)
    Z.space.eval (fun u => Stage.Smooth.continuous (Z.smoothAt_inkFn _ u)) qexp_tendsto
    _ _ ?_ sample
  intro k v
  have eq : v = U.form b.g e₀ (coeff k (ray b p)) := by
    unfold v
    funext x
    rw [Pi.smul_apply', vol, U.form, coeff_ray, map_mul, smul_smul, mul_comm]
  rw [eq]
  exact ⟨U.holds_form .., U.period_form ..⟩

/-- Applying compact specialization to the Sky column gives the cusp expansion. -/
private theorem follows
    {L : Latch} {F : Flower L (2*n)}
    {t : Tip L.U} {a : Arc t.base L.one}
    {bk : BaseLeaf (2*n) L.K} (sp : F.Splits bk) (S : Sky F t a) :
    let b := bk.bc L.K.val.toRingHom
    ∃ j : Spill S.seed (U.center b.g),
      Tracks high qexp (fun τ => spill j.sp (S.omega (t.mark τ)))
        (fun k => U.top b.g (coeff k (Cusp.ray b F.blue))) := by
  obtain ⟨f⟩ := sp.flask zero_lt_one
  obtain ⟨j, v⟩ := S.bubble f
  refine ⟨j, tracks (lift bk) _ ((F.splits_iff bk).mp sp) _ ?_⟩
  intro K hk
  filter_upwards [high_im t.floor, qexp_tendsto_zero.eventually (tube_sample f hk)] with τ hi h
  let x := t.mark τ
  refine ⟨_, F.spec_good x.proj, h x.proj (t.proj_mark hi).symm _ _ ?_⟩
  rw [← Aux.read S]
  exact v hi (p := x.q) rfl (S.omega x)

end Cusp

public theorem foster (hm : 0 < m)
    (b : BaseLeaf (2*n) Qbar)
    {G : (ℂ → ℂ ⊗[ℚ] U.B b.g) → Prop} (h : Cusp.Feasible b G) :
    ∃ N, ∃ p : Blueprint (2*n) Qbar, p.atZero = b.square ∧
      ∀ (L : Latch) t a (bk : BaseLeaf (2*n) L.K) (F : Flower L (2*n)), F.Splits bk →
        bk.bc L.K.val.toRingHom = b → F.blue = p → ∀ S : Sky F t a,
          FullJet m N (S.omega ∘ auxGerm a) ∧
          ∃ j : Spill S.seed (U.center b.g), G (fun τ => spill j.sp (S.omega (t.mark τ))) := by
  obtain ⟨N, P, hp, jet⟩ := Aux.rich (n := n) hm
  obtain ⟨p, hp, e, req⟩ := h P hp
  refine ⟨N, p, e, ?_⟩
  rintro L t a bk F sp rfl rfl S
  obtain ⟨j, hj⟩ := Cusp.follows sp S
  exact ⟨jet _ _ _ _ S hp, j, req _ hj⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen
