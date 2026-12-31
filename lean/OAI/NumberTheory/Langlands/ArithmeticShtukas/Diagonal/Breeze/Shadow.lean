module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Site
public import OAI.NumberTheory.Langlands.FundamentalCurve.LockTie
import OAI.NumberTheory.Langlands.WireSys.ULSpec
import OAI.NumberTheory.Langlands.WireSys.UL.ULHom

/-! # Short shadow from recoalescence on generators -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

open FundamentalCurve WireSys Filter Topology

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {K : Ac.{0}} [Tensor K] {S : Store.{0}} {C : ChartBook S}
    {M : PackOn C K} {P Q : WireSys K}

/-- At every width, passive specialization, faithful on parent. -/
@[expose] def Shadows (b : Breeze M P) (e : Q.Emb P) : Prop :=
  ∀ {d} (hd : 0 < d) {D} (u : WireSys.UL b.U (fun i => (b.site i).sys hd) D),
    ∃ σ : P.Spec D, ∃ h : Q.Emb D,
      (∀ {X} (p : P.pred X), σ.sp p = u.cls (fun i => (b.site i).view d p)) ∧
      (∀ {X} (p : Q.pred X), σ.sp (e p) = h p)

variable [RankQuotients.{0}]

private theorem silhouette {b : Breeze M P} {e : Q.Emb P} (s : b.Shadows e)
    (U : UFrame ℝ) (pos : ∀ᶠ d in U.f, 0 < d) :
    ∃ D, ∃ σ : P.Spec D, ∃ h : Q.Emb D,
      (∀ {X} (p : Q.pred X), σ.sp (e p) = h p) ∧
      (∀ {X} (p q : P.pred X),
        Tendsto (fun d => b.dif d p q / d) U.f (𝓝 (dist (σ.sp p) (σ.sp q)))) := by
  let δ (d : ℝ) := if 0 < d then d else 1
  have hδ d : 0 < δ d := by unfold δ; split <;> simp_all
  choose R hr using (fun d => b.exists_ul (hδ d))
  choose g h shape link using (fun d => s (hδ d) (hr d).some)
  obtain ⟨D,⟨u⟩⟩ := WireSys.exists_ul U R
    (fun X => ⟨Q.mass X, Eventually.of_forall fun d => ((h d).mass_eq X).ge⟩)
  refine ⟨D, u.liftSpec g, u.lift h, ?_, ?_⟩
  · intro X p
    rw [UL.liftSpec_sp, UL.lift_app]
    exact congrArg _ (funext fun d => link d p)
  · intro X p q
    refine (u.tendsto_dist _ _).congr' ?_
    filter_upwards [pos] with d hd
    have de : δ d = d := ite_eq_left hd
    have eq : b.dif d p q / d = b.dif (δ d) p q / (δ d) := by rw [de]
    rw [shape, shape, eq, dif_eq b (hr d).some, mul_div_cancel_right₀ _ (hδ d).ne']

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Lock}
    [T.ProductLaws] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveDiagFlat]
    {N : PackOn C B.R.N} {J J' : Type} [Finite J] [Finite J']

theorem reads_tie {b : Breeze N (L.prod J)} {x y : J} {i : J' ↪ J}
    {r : (L.prod J).Spec (L.prod J')} (hr : Hinge x y i r)
    (s : b.Shadows (L.reindex i))
    (short : ∀ {X} (p : L.unary.pred X),
      Tendsto (fun d => b.dif d (L.axis x p) (L.axis y p) / d) (𝓝[>] 0) (𝓝 0)) :
    b.Reads r (L.reindex i) := by
  refine ⟨s, ?_⟩
  obtain ⟨k,rfl⟩ := (hr.range x).mpr hr.ne
  intro X p
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨_,σ,h,e,a⟩ := silhouette s ⟨u⟩ (hu self_mem_nhdsWithin)
  have eq : h.spec.comp r = σ := by
    apply L.tie_ext i y hr.range k 1 h
    · intro j Y q
      rw [Spec.comp_sp, ← L.reindex_axis, hr.back]
      rfl
    · intro Y q
      rw [Spec.comp_sp, hr.turn k rfl, RightAct.act_one_app]
      rfl
    · intro j Y q
      rw [Spec.comp_sp, Emb.spec_sp]
      by_cases hy : j = y
      · rw [hy, hr.turn k rfl, ← e, L.reindex_axis]
        exact dist_eq_zero.mp (tendsto_nhds_unique (a _ _) ((short q).mono_left hu))
      · obtain ⟨j,rfl⟩ := (hr.range j).mpr hy
        rw [← L.reindex_axis, hr.back, e]
  specialize a p (L.reindex i (r.sp p))
  rw [e, ← eq, Spec.comp_sp, Emb.spec_sp, dist_self] at a
  exact a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
