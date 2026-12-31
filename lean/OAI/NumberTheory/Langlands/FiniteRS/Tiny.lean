module

public import OAI.NumberTheory.Langlands.FiniteRS.Convergence
public import OAI.RepresentationTheory.Langlands.Mirabolic.EmbeddingAPI
import OAI.NumberTheory.Langlands.MGL.LastRowTop
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.Topology.Langlands.TotallyDisconnected

/-! # Whittaker tests with small support -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open Filter _root_.Topology _root_.MeasureTheory BZ MGL RepresentationTheory.Langlands.Mirabolic
open scoped Pointwise

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ} {ψ : AddCharacter K}

/-- Whittaker function supported on small set, normalized on representatives. -/
def Tiny (F : MGL n K → ℂ) (P : MGL n K → Prop) : Prop :=
  ∀ g, F g ≠ 0 → ∃ u : unip n K, ∃ x, P x ∧ F x = 1 ∧ g = u * x


lemma compact_open {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] {x : X} {P : X → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ s, IsCompact s ∧ IsOpen s ∧ x ∈ s ∧ ∀ y ∈ s, P y := by
  obtain ⟨c,hc,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨s,hs,hxs,hsub⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp
    (inter_mem hx h)
  change IsClopen s at hs
  exact ⟨s,hc.of_isClosed_subset hs.isClosed (fun _ hy => (hsub hy).1),
    hs.isOpen,hxs,fun _ hy => (hsub hy).2⟩

variable [EmbeddingTheory]

lemma tiny_test (ψ : AddCharacter K) {P : MGL n K → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ f : Test ψ n, eval 1 f = 1 ∧ Tiny (fun g => eval g f) P := by
  obtain ⟨f,hf⟩ := EmbeddingTheory.exists_test ψ (1 : MGL n K)
  obtain ⟨s,hc,ho,h1,hs⟩ := compact_open (h.and ((eval_lc f).eventually_eq 1))
  let S := (unip n K : Set (MGL n K)) * s
  have hS : IsClopen S := ⟨isClosed_unip.mul_right_of_isCompact hc, ho.mul_left⟩
  have sub : s ⊆ S := fun _ hx => ⟨1,(unip n K).one_mem,_,hx,one_mul _⟩
  let F := S.indicator (fun g => eval g f)

  have hl : IsLocallyConstant F := (LocallyConstant.indicator
    ⟨_,eval_lc f⟩ hS).isLocallyConstant
  have mul (u : unip n K) {g} (hg : g ∈ S) : u.val * g ∈ S := by
    obtain ⟨v,hv,x,hx,rfl⟩ := hg
    exact ⟨_,(unip n K).mul_mem u.property hv,x,hx,mul_assoc ..⟩
  have hw : ψ.IsWhittaker F := by
    intro u g
    by_cases hg : g ∈ S
    · unfold F
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem (mul u hg)]
      exact eval_isWhittaker f u g
    · have : u.val * g ∉ S := fun hn => hg (by simpa using mul u⁻¹ hn)
      simp [F, hg, this]
  have hsupp (g) (hg : F g ≠ 0) : ∃ u : unip n K, ∃ x ∈ s, g = u * x := by
    have hmem : g ∈ S := by_contra fun hn => hg (Set.indicator_of_notMem hn _)
    obtain ⟨u,hu,x,hx,rfl⟩ := hmem
    exact ⟨⟨u,hu⟩,x,hx,rfl⟩
  have one (x) (hx : x ∈ s) : F x = 1 :=
    (Set.indicator_of_mem (sub hx) _).trans ((hs x hx).2.trans hf)
  refine ⟨testOf F hw hl ⟨s,hc,hsupp⟩, one 1 h1, fun g hg => ?_⟩
  obtain ⟨u,x,hx,e⟩ := hsupp g hg
  exact ⟨u,x,(hs x hx).1,one x hx,e⟩


variable {π : SmRep (MGL (n+1) K)}

def Layer (L : wh ψ π) (v : π) : Prop :=
  ∃ j, Lifts L j ∧ ∃ f, j f = v

theorem tiny_lift (hψ : ψ ≠ 1) {L : wh ψ π} (hL : L ≠ 0)
    {P : MGL n K → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ v, Layer L v ∧ whFn L v 1 = 1 ∧ Tiny (whFn L v ∘ ul 1) P := by
  obtain ⟨j,hj⟩ := EmbeddingTheory.lift hψ L hL
  obtain ⟨f,hf,hg⟩ := tiny_test ψ h
  have eq : whFn L (j f) ∘ ul 1 = fun g => eval g f := funext (hj.eval_wh f)
  exact ⟨_, ⟨j,hj,f,rfl⟩, by simpa using (congrFun eq 1).trans hf, eq.symm ▸ hg⟩


omit [EmbeddingTheory] [LocalFld K] [IsUltrametricDist K] in
lemma same_row {g k : MGL (n+1) K} (h : lastRow g = lastRow k) :
    ∃ u : unip (n+1) K, ∃ a : MGL n K, g = u.val * (ul 1 a * k) := by
  have hm : g * k⁻¹ ∈ mirab (n+1) K := by
    rw [mem_mirab, lastRow_mul, h, ← lastRow_mul, mul_inv_cancel, lastRow_one]
  let z : mirab (n+1) K := ⟨_,hm⟩
  exact ⟨⟨_,column_mem_unip (lastCol z.val)⟩, mirabProj z, by
    rw [← mul_assoc, ← mul_inv_eq_iff_eq_mul]; exact (mirab_decomp z).symm⟩


theorem tiny_row (hψ : ψ ≠ 1) {L : wh ψ π} (hL : L ≠ 0)
    {P : MGL (n+1) K → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ v, Layer L v ∧ whFn L v 1 = 1 ∧
      ∀ᶠ y in 𝓝 (eLast (n+1) K), ∀ g, lastRow g = y → whFn L v g ≠ 0 →
        ∃ u : unip (n+1) K, ∃ x, P x ∧ whFn L v x = 1 ∧ g = u.val * x := by
  have ht : Tendsto (fun z : MGL n K × MGL (n+1) K => ul 1 z.1 * z.2) (𝓝 (1,1)) (𝓝 1) := by
    simpa using! ((continuous_ul.comp continuous_fst).mul continuous_snd).tendsto
      ((1 : MGL n K),(1 : MGL (n+1) K))
  have e := ht.eventually h
  rw [nhds_prod_eq] at e
  obtain ⟨U,hU,V,hV,e⟩ := mem_prod_iff.mp e
  obtain ⟨v,hv,h1,hh⟩ := tiny_lift hψ hL (P := (· ∈ U)) hU
  let F := whFn L v
  have smooth : ∀ᶠ k in 𝓝 1, ∀ x, F (x * k) = F x := by
    filter_upwards [(Whittaker_right_lc (whFn_mem L v)).eventually_eq 1] with k hk x
    simpa using congrFun hk x
  refine ⟨v,hv,h1,?_⟩
  rw [← lastRow_one]
  filter_upwards [isOpenMap_lastRow.image_mem_nhds (inter_mem hV smooth)]
    with y hy g hgy hn

  obtain ⟨k,⟨hk,hs⟩,rfl⟩ := hy
  change ∀ x, F (x * k) = F x at hs
  obtain ⟨u,a,rfl⟩ := same_row hgy
  rw [Whittaker_isWhittaker (whFn_mem L v) u] at hn
  obtain ⟨u',x,hx,hfx,rfl⟩ := hh a ((hs _).symm.trans_ne (right_ne_zero_of_mul hn))
  refine ⟨⟨_, (unip _ _).mul_mem u.property
    (show ul 1 u'.val ∈ _ from (embedUL_mem_unip _ _).mpr u'.property)⟩, ul 1 x * k,
    e (a := (x,k)) ⟨hx,hk⟩, (hs _).trans hfx, ?_⟩
  simp only [map_mul,mul_assoc]


omit [LocalFld K] [IsUltrametricDist K] [EmbeddingTheory] in
lemma wh_one {σ : SmRep (MGL n K)} {L : wh ψ σ} (hL : L ≠ 0) :
    ∃ W ∈ Whittaker ψ σ, W 1 = 1 := by
  have : ∃ v, L.val v ≠ 0 := by
    by_contra! hn; exact hL (Subtype.ext (LinearMap.ext hn))
  obtain ⟨v,hv⟩ := this
  exact ⟨_, whFn_mem L ((L.val v)⁻¹ • v), by rw [whFn_one,map_smul,smul_eq_mul,inv_mul_cancel₀ hv]⟩

variable [MeasurableSpace K] [BorelSpace K]

omit [EmbeddingTheory] [IsUltrametricDist K] in
lemma normalize_test {μ : Measure (MGL n K)} (hm : IsMeasure μ)
    (f : ℂ → MGL n K → ℂ) (hc : Continuous (f 0)) (hi : LeftInv (f 0))
    (hn : f 0 1 = 1) {C} (hC : IsCompact C)
    (h : ∀ g, (∀ s, f s g = 0) ∨
      (∀ s, f s g = 1) ∧ g ∈ (unip n K : Set (MGL n K)) * C) :
    ∃ c : ℂ, ∀ s, Value μ (fun s g => c * f s g) 1 s := by
  have t := hm.integrable hc hi hC (fun g hg => ((h g).resolve_left (fun e => hg (e 0))).2)
  have hp : (∫ g, f 0 g ∂μ) ≠ 0 := by

    intro hz
    have hh (g) : 0 ≤ (f 0 g).re := by
      rcases h g with e|⟨e,_⟩ <;> simp [e]
    have he := hm.integral_re_pos hc hi t hh (x := 1) (by simp [hn])
    simp [hz] at he
  refine ⟨(∫ g, f 0 g ∂μ)⁻¹, fun s => ?_⟩
  have e : f s = f 0 := by
    funext g; rcases h g with u|⟨u,_⟩ <;> simp [u]
  refine ⟨?_,one_mem _,?_⟩
  · rw [e]; exact t.const_mul _
  · dsimp; rw [integral_const_mul,e,inv_mul_cancel₀ hp]


theorem primal_one {m d : ℕ} (hm : 0 < m) (hψ : ψ ≠ 1)
    {σ : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)}
    {L : wh ψ σ} (hL : L ≠ 0) {M : wh ψ⁻¹ τ} (hM : M ≠ 0)
    {μ : Measure (MGL m K)} (hμ : IsMeasure μ) :
    ∃ W W' Φ, Tests ψ σ τ W W' Φ ∧ primalZ μ W W' Φ = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨W,hW,h1⟩ := wh_one hL
  have near : ∀ᶠ x in 𝓝 (1 : MGL (m+1) K), W (ul d x) = 1 ∧ dg x = 0 := by
    filter_upwards [((Whittaker_locallyConstant hW).comp_continuous continuous_ul).eventually_eq 1,
      lc_dg.eventually_eq 1] with x hx hd
    simpa [h1,dg_one] using And.intro hx hd
  obtain ⟨C,hC,ho,hc,hx⟩ := compact_open near
  obtain ⟨v,_,hv,h⟩ := tiny_row (inv_ne_one.mpr hψ) hM (P := (· ∈ C)) (ho.mem_nhds hc)
  obtain ⟨S,hS,hs,he,hy⟩ := compact_open h
  let Φ := S.indicator (fun _ => (1 : ℂ))
  let V := whFn M v
  have t : Tests ψ σ τ W V Φ := ⟨hW,whFn_mem _ _,.indicator hs hS _⟩

  have p (g) : (∀ s, primal W V Φ s g = 0) ∨ (∀ s, primal W V Φ s g = 1) ∧
      g ∈ (unip (m+1) K : Set (MGL (m+1) K)) * C := by
    by_cases hg : V g = 0
    · left; simp [primal,hg]
    by_cases hr : lastRow g ∈ S
    swap
    · left; simp [primal,Φ,hr]
    obtain ⟨u,x,hxc,hv',rfl⟩ := hy _ hr g rfl hg
    right
    refine ⟨fun s => ?_, u.val,u.property,x,hxc,rfl⟩
    obtain ⟨hw,hd⟩ := hx x hxc
    rw [lastRow_mul_of_mem_unip u.property] at hr
    change V x = 1 at hv'
    rw [t.primal_inv _ u.property, primal, hv', show W (embedUL _ x) = 1 from hw, nu_dg, hd]
    simp [Φ,hr]
  obtain ⟨c,hc⟩ := normalize_test hμ _ (t.primal_lc _).continuous (t.primal_inv _)
    (by simp [primal,h1,V,hv,Φ,lastRow_one,he]) hC p
  refine ⟨W,V,c • Φ, ⟨hW,t.hw',t.sb.smul_ultra c⟩, cont_eq right_neBot (.of_forall ?_)⟩
  rw [show primal W V (c • Φ) = fun s g => c * primal W V Φ s g by
    funext s g; simp only [primal,Pi.smul_apply,smul_eq_mul]; ring]
  exact hc

end OAI.NumberTheory.Langlands.FiniteRS
