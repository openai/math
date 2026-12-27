module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Blocks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Existence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Provider
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Loc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Limit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Binary

/-!
# Stability of system qualities and local tests taking limits
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter Topology

namespace BSD.H.Bundles.ALimit
open P2 P2.H SharedCat

variable {I : Type} {A : I → Arith.{0}} {u : Ultrafilter I}
    [CountablyIncomplete u] [∀ i, FrameCompat (A i)]

variable (r : Receipt A u)

lemma Receipt.qualities (h : ∀ i, Qualities (A i)) : Qualities r.arith := by
  have deck := r.nonempty_bitDeck (fun i => (h i).deck)
  refine {
    frame := inferInstance
    deck := deck
    neutral := ?_
  }
  intro m hm
  choose x hn hx using fun i => (h i).neutral hm
  let X : Fam A u := Fam.ofNeutral x ⟨m,.of_forall (fun i => (hx i).le)⟩
  exact ⟨_,r.neutral X (.of_forall hn),
    tendsto_nhds_unique (r.tendsto_mass X)
      (tendsto_const_nhds.congr (fun i => (hx i).symm))⟩

/-- Build shifts and get matrices when the inputs are defined over
varying fields. -/
lemma Receipt.provider (h : ∀ i, Qualities (A i)) (d : ∀ i, Pole → Depth (A i))
    (hd : ∀ F, ∀ᶠ i in u, Mat.Data (d i) F) :
    ∃ _ : Shifts r.arith, Provider r.arith ∧
      ∀ p, r.arith.depth p = r.depth (fun i => d i p) := by
  let hmat := fun F => r.matData d (hd F)
  let := Mat.shifts _ hmat
  exact ⟨inferInstance,⟨r.qualities h,Mat.world _ hmat⟩,fun _ => rfl⟩

lemma sector_pole (B : Arith.{0}) [Shifts B] (v : Sector) (t : ℝ) :
    B.sector v t = B.depth (t⁺ • v.pole) := by
  rcases le_total t 0 with h|h
  · rw [posPart_eq_zero.mpr h,zero_smul,B.depth_zero]
    exact (B.sector v).of_nonpos h
  · rw [posPart_eq_self.mpr h]
    cases v with
    | whole p => exact (B.depth_base _ h).symm
    | single F w => exact (B.depth_place _ _ h).symm

/-- Use when each input already has shifts and matrices. -/
lemma Receipt.provider_sector [∀ i, Shifts (A i)] (h : ∀ i, Provider (A i)) :
    ∃ _ : Shifts r.arith, Provider r.arith ∧
      ∀ v t, r.arith.sector v t = r.depth (fun i => (A i).sector v t) := by
  obtain ⟨s,p,e⟩ := r.provider (fun i => (h i).toQualities) (fun i => (A i).depth)
    (fun F => .of_forall fun i => (h i).world.data F)
  refine ⟨s,p,fun v t => ?_⟩
  simp_rw [sector_pole, e]

omit [CountablyIncomplete u] [∀ i, FrameCompat (A i)] in
lemma sector_cost [∀ i, Shifts (A i)] (v : Sector) (t : ℝ) :
    CostBound u (fun i => (A i).sector v t) := by
  have h (i : I) : ((A i).sector v t).cost = (t⁺ • v.pole).width := by
    rw [sector_pole]
    obtain ⟨F,hv⟩ : ∃ F, Mat.Effective F v.pole := by
      cases v with
      | whole p => exact ⟨Classical.ofNonempty,.base _ _⟩
      | single F w => exact ⟨F,.place _ _⟩
    have h := hv.smul (posPart_nonneg t)
    exact (A i).depth_cost h.nonneg h.valid.1
  exact .of_tendsto (tendsto_const_nhds.congr (fun i => (h i).symm))

namespace Receipt
variable {r}

/-- Rationality on both sides. -/
@[expose] def Paid (r : Receipt A u) (X : Fam A u) (K : ∀ i, Cut (X.rep i)) : Prop :=
  (∀ᶠ i in u, Rational (K i)) ∧ Rational (r.cut X K)

lemma tendsto_miss {X : Fam A u} {K S T : ∀ i, Cut (X.rep i)}
    (hk : r.Paid X K) (hs : r.Paid X S) (ht : r.Paid X T)
    {d : ∀ i, Depth (A i)} (hd : CostBound u d)
    {D : Depth r.arith} (hD : D = r.depth d) :
    Tendsto (fun i => (d i).miss (K i) (S i) (T i)) u
      (𝓝 (D.miss (r.cut X K) (r.cut X S) (r.cut X T))) := by
  obtain ⟨l,hvol,h⟩ := r.specialize X hd D hD
  unfold Depth.miss
  rw [← h K hk.1 hk.2, ← h S hs.1 hs.2, ← h T ht.1 ht.2]
  simp_rw [dirDist_eq_size_sup_sub]
  have e (x y) : l x ⊔ l y = l (x ⊔ y) := (l.map_sup' x y).symm
  rw [e,e]
  exact (hvol _).sub (hvol _)

end Receipt
end BSD.H.Bundles.ALimit

end OAI.NumberTheory.BirchSwinnertonDyer
