module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeLaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry

/-!
# Hook tolls

Charge for swapping positions of two window poles across a common seam.
Deletion makes this independent of the ambient width.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Filter Topology
open scoped NNReal Ac

variable {B : Base} [B.Valid] {T : Tower B}
  {q : LieQuotient T.K} (X Y : Deck q)

namespace Deck

/-- The swap pair at two priors. -/
def swapPair (a b : Pole T.K) := X.box Y a b ⊔ X.box Y b a

/-- Swap charge with common master `p`. -/
def toll (f : Profile T.K) (p u v : Pole T.K) :=
  gap (X.swapPair Y (p-u) (p-v)) (X.J Y f)

variable [T.Valid] [SecondCountableTopology T.K] [B.R.NeutralTensor] [PriorAPI]

lemma box_anti {a b a' b' : Pole T.K}
    (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    (ha' : Pole.Valid q a') (hb' : Pole.Valid q b')
    (h : a ≤ a') (k : b ≤ b') :
    X.box Y a' b' ≤ X.box Y a b :=
  Sb.tensor_mono (X.prior_anti hx ha ha' h) (Y.prior_anti hy hb hb' k)

lemma toll_mono {p u v u' : Pole T.K}
    (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w)
    (hp : Pole.Fits q p)
    (hu : Pole.Fits q u) (hv : Pole.Fits q v) (hu' : Pole.Fits q u')
    (h : u ≤ u') (iu : u' ≤ p) (iv : v ≤ p) (f : Profile T.K) :
    X.toll Y f p u v ≤ X.toll Y f p u' v := by
  have a := hp.diff hu (h.trans iu)
  have b := hp.diff hv iv
  have a' := hp.diff hu' iu
  exact gap_mono_left (sup_le_sup
    (X.box_anti Y hx hy a' b a b (by gcongr) le_rfl)
    (X.box_anti Y hx hy b a' b a le_rfl (by gcongr))) _

lemma toll_eq (tr : TransitLaw T) {f : Profile T.K}
    {p u v p' : Pole T.K} (X' Y' : Deck q)
    (hx : X.w = Pole.width p) (hy : Y.w = Pole.width p)
    (hx' : X'.w = Pole.width p') (hy' : Y'.w = Pole.width p')
    (hp : Pole.Fits q p)
    (hu : Pole.Fits q u) (hv : Pole.Fits q v) (hp' : Pole.Fits q p')
    (h : p ≤ p') (iu : u ≤ p) (iv : v ≤ p) (hp0 : 0 ≤ Pole.width p)
    (hf : GentleAt q f) :
    X.toll Y f p u v = X'.toll Y' f p' u v := by
  have hc := hp'.diff hp h
  have hx0 : 0 ≤ X.w := hx.symm ▸ hp0
  have hy0 : 0 ≤ Y.w := hy.symm ▸ hp0
  obtain ⟨s⟩ := tr.delete X' Y' X Y hc hc
    (by simp [free, hx', hx]) (by simp [free, hy', hy]) hx0 hy0
  have a := hp.diff hu iu
  have b := hp.diff hv iv
  have r := (s.box a b).sup (s.box b a)
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at r
  have le := (r.le s.whole).mpr le_top
  unfold toll swapPair
  rw [← r.gap_eq (s.only hf), Z_eq, gap, ← inf_assoc, inf_eq_left.mpr le]
  rfl

end Deck
namespace Toll

/-- Uniform toll bound at root width. -/
def Bound (q : LieQuotient T.K) (f : Profile T.K) (e g : Pole T.K) (r : ℝ) : Prop :=
  ∀ X Y : Deck q, X.w = Pole.width (e ⊔ g) → Y.w = Pole.width (e ⊔ g) →
    X.toll Y f (e ⊔ g) e g ≤ r

variable [T.Valid] [SecondCountableTopology T.K] [B.R.NeutralTensor] [PriorAPI]

lemma bound_mono (tr : TransitLaw T) {f : Profile T.K} (hf : GentleAt q f)
    {e e' g : Pole T.K} {r r' : ℝ}
    (he : Pole.Fits q e) (he' : Pole.Fits q e') (hg : Pole.Fits q g)
    (wg : 0 ≤ Pole.width g) (h : e ≤ e') (le : r' ≤ r)
    (hb : Bound q f e' g r') :
    Bound q f e g r := by
  intro X Y hx hy
  let w := Pole.width (e' ⊔ g)
  let X' := X.resize w
  let Y' := Y.resize w
  have h₁ := he.sup hg
  have h₂ := he'.sup hg
  have hw : 0 ≤ w := wg.trans (Pole.width_mono le_sup_right)
  rw [X.toll_eq Y tr X' Y' hx hy rfl rfl h₁ he hg h₂ (sup_le_sup h le_rfl)
    le_sup_left le_sup_right (wg.trans (Pole.width_mono le_sup_right)) hf]
  exact (X'.toll_mono Y' hw hw h₂ he hg he' h le_sup_left le_sup_right f).trans
    ((hb X' Y' rfl rfl).trans le)

section
omit [T.Valid] [SecondCountableTopology T.K] [B.R.NeutralTensor] [PriorAPI]

/-- Some support threshold, then eventually on every ray. -/
def Ray (q : LieQuotient T.K) (P : Profile T.K → Prop) : Prop :=
  ∃ V ∈ 𝓝 (1 : TimeGroup q.G), ∀ f : Profile T.K, GentleAt q f →
    Function.support (drop q f) ⊆ V →
    ∀ᶠ c in 𝓝[>] (0 : ℝ≥0), P (c • f)

omit [B.Valid] in
lemma ray_all {ι : Type*} (s : Finset ι) {P : ι → Profile T.K → Prop}
    (h : ∀ i ∈ s, Ray q (P i)) :
    Ray q (fun f => ∀ i ∈ s, P i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, univ_mem, fun _ _ _ ↦ by simp⟩
  | insert i s _ ih =>
    obtain ⟨a, ha, ka⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨b, hb, kb⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨_, inter_mem ha hb, fun f hf hs => ?_⟩
    filter_upwards [ka f hf (hs.trans Set.inter_subset_left),
      kb f hf (hs.trans Set.inter_subset_right)] with c hc hc'
    simpa only [Finset.forall_mem_insert] using And.intro hc hc'

lemma ray (hc : Coin T)
    {e g : Pole T.K} (he : Pole.Fits q e) (hg : Pole.Fits q g)
    (we : 0 < Pole.width e) (wg : 0 < Pole.width g) {η : ℝ} (hη : 0 < η) :
    Ray q (fun f ↦ Bound q f e g (f.mass * (Pole.width e + Pole.width g + η))) := by
  let p := e ⊔ g
  have hp := he.sup hg
  have a := hp.diff he le_sup_left
  have b := hp.diff hg le_sup_right
  have wa : Pole.width (p-e) < Pole.width p := by simpa
  have wb : Pole.width (p-g) < Pole.width p := by simpa
  obtain ⟨V,hV,h⟩ := hc.joint a b b a wa wb wb wa η hη
  refine ⟨_, hV, fun f hf hs ↦ ?_⟩
  filter_upwards [h f hf hs] with c k X Y hx hy
  refine (k X Y hx hy).trans (le_of_eq ?_)
  rw [add_comm (p-g) (p-e), inf_idem, map_add, map_sub, map_sub]
  dsimp only [p]
  ring
end

omit [B.Valid] [T.Valid] [B.R.NeutralTensor] [PriorAPI] in
lemma Ray.choose [HaveEdgeGeometry] {P : Profile T.K → Prop}
    (h : Ray q P) {η : ℝ} (hη : 0 < η) :
    ∃ f, P f ∧ GentleAt q f ∧ 0 < f.mass ∧ f.mass < η ∧ f.dual = f := by
  obtain ⟨V,hV,h⟩ := h
  obtain ⟨g,hg,gd,pos,s⟩ := (HaveEdgeGeometry.geom T.K).symmetricAt q hV
  have hs : Function.support (drop q g) ⊆ V := by
    intro x hx
    obtain ⟨x,rfl⟩ := proj_surj q x
    apply s
    rw [Function.mem_support, hg.onLevel.drop_apply] at hx
    exact lt_of_le_of_ne (g.nonneg x) (Ne.symm hx)
  have small : ∀ᶠ c in 𝓝[>] (0 : ℝ≥0), (c • g).mass < η := by
    simp only [Profile.mass_smul]
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (NNReal.continuous_coe.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨c,hc,f,hsmall⟩ := ((eventually_mem_nhdsWithin).and ((h g hg hs).and small)).exists
  refine ⟨_, f, hg.smul _, ?_, hsmall, by rw [Profile.dual_smul, gd]⟩
  rw [Profile.mass_smul]
  exact mul_pos (by exact_mod_cast (show 0 < c from hc)) pos

lemma finite [HaveEdgeGeometry] (tr : TransitLaw T) (hc : Coin T)
    (s : Finset Pin) (hg : ∀ g ∈ s, Pin.Fits q g)
    (wg : ∀ g ∈ s, 0 < Pin.width g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Profile T.K) (e : Pin), GentleAt q f ∧ f.dual = f ∧
      e.Fits q ∧ 0 < Pin.width e ∧ Pin.width e < f.mass ∧
      ∀ g ∈ s, Bound q f (Pole.pin T.K e) (Pole.pin T.K g)
        (Pin.width e * (Pin.width g + ε)) := by
  let u (δ : ℝ) := Pole.pin T.K (δ • Pin.H)
  have hw (δ) : Pole.width (u δ) = δ := by simp [u]
  have he (δ) : Pole.Fits q (u δ) := by
    dsimp [u]
    rw [map_smul]
    exact Pole.fits_pin_H.smul δ
  have mono : Monotone u := by
    intro δ δ' h
    dsimp [u]
    rw [map_smul, map_smul]
    apply smul_le_smul_of_nonneg_right h
    exact (Pole.valid_pin_H (q := q)).nonneg
  let η := ε / 3
  have hη : 0 < η := by positivity
  have need := ray_all s fun g hg' ↦ ray hc (he η) ((Pole.fits_pin _).mpr (hg g hg'))
    (by rwa [hw]) (by simpa using wg g hg') hη
  obtain ⟨f,h,hf,pos,small,du⟩ := need.choose hη
  simp only [hw, Pole.width_pin] at h
  have endgame : ∀ᶠ δ in 𝓝[<] f.mass, 0 < δ ∧ δ < f.mass ∧
      ∀ g ∈ s, Bound q f (u δ) (Pole.pin T.K g) (δ * (Pin.width g + ε)) := by
    refine (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds pos)).and
      (eventually_mem_nhdsWithin.and (s.eventually_all.mpr fun g hg' ↦ ?_))
    have : ∀ᶠ δ in 𝓝[<] f.mass,
        f.mass * (η + Pin.width g + η) < δ * (Pin.width g + ε) := by
      apply eventually_nhdsWithin_of_eventually_nhds
      exact (continuous_id.mul continuous_const).continuousAt.eventually
        (lt_mem_nhds (mul_lt_mul_of_pos_left (by dsimp [η]; linarith) pos))
    filter_upwards [this, eventually_mem_nhdsWithin] with δ hr hδ
    exact bound_mono tr hf (he δ) (he η) ((Pole.fits_pin _).mpr (hg g hg'))
      (by simpa using (wg g hg').le)
      (mono ((show δ < f.mass from hδ).trans small).le) hr.le (h g hg')
  obtain ⟨δ,hδ,i,b⟩ := endgame.exists
  refine ⟨f,δ • Pin.H,hf,du,(Pole.fits_pin _).mp (he δ), ?_⟩
  simpa [u] using And.intro hδ (And.intro i b)

end Toll
end OAI.NumberTheory.Langlands.BlochKato.TP
