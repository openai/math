module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Switch

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped Slices

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Packets
variable {P : Packets K}

lemma HAllows.rows {x : HS I K} {a b : HB I} (h : P.HAllows x a b)
    {f g k} (hx : Draw x f) (ha : Draw a g) (hb : Draw b k) :
    ∀ᶠ n in uf.f, ∀ i, P.Allows (f n i) (g n i) (k n i) := by
  obtain ⟨q,hq,h₁,h₂⟩ := h
  ultra [hq,h₁,h₂,hx,ha,hb] with n hq h₁ h₂ hx ha hb i
  rw [← hx, ← ha, ← hb]
  exact ⟨_, hq i, h₁ i, h₂ i⟩

lemma Allows.lift {x : Seam K} {a b : ℝ} (h : P.Allows x a b) :
    P.HAllows (HS.const I x) (HB.const I a) (HB.const I b) := by
  obtain ⟨q,hq,h₁,h₂⟩ := h
  refine ⟨fun j s => HS.const I (q j s), ?_, ?_, ?_⟩
  · ultra with n i; exact hq
  · ultra with n i; exact h₁
  · ultra with n i; exact h₂

end Packets

namespace Bills
variable (I)

def const : Bills ℝ →+ Bills (HB I) :=
  Finsupp.mapRange.addMonoidHom ((HB.const I).toAddMonoidHom.prodMap (HB.const I).toAddMonoidHom)

lemma draw_const (σ : Bills ℝ) : Draw (const I σ) (fun _ _ => σ) :=
  draw_fin σ.support (Eventually.of_forall fun _ _ => Finset.Subset.refl _) fun _ =>
    (HB.draw_const _).pair (HB.draw_const _)

end Bills

namespace Slices
@[scoped ultra_rule] lemma reel_bill_const (σ : Bills ℝ) :
    Bills.const I σ = reel (Bills.draw_const I σ) := rfl
end Slices

variable {P : Packets K} {b : ℕ → ℝ} {U : Set ℕ}
local notation "t" => P.hbed I b
local notation "t'" => P.bed b

namespace Draw

variable {d : HD I K} {f : RowSeq I (Paint K)}
  {σ : Bills (HB I)} {σ' : RowSeq I (Bills ℝ)}

lemma pays (hd : Draw d f) (hσ : Draw σ σ') (h : (t).Pays U d.2 σ) :
    ∀ᶠ n in uf.f, ∀ i, (t').Pays U (f n i).2 (σ' n i) := by
  let v := d.2.support ∪ σ.support
  have hp : ∀ᶠ n in uf.f, ∀ r ∈ v, ∀ _ : r ∈ Pair.within U, ∀ i,
      (t').ask ((f n i).2 r) (σ' n i r) := by
    rw [eventually_all_finset]
    intro r _
    rw [eventually_all]
    intro hr
    exact Packets.HAllows.rows (h.2 r hr) (hd.snd.get r)
      (hσ.get r).fst (hσ.get r).snd
  filter_upwards [(draw_zero.le hσ).mp h.1,hp,hd.snd.support,hσ.support] with n hn hp hs ht i
  refine ⟨hn i, fun r hr => ?_⟩
  by_cases e : r ∈ v
  · exact hp r e hr i
  simp only [v, Finset.mem_union, not_or] at e
  rw [Finsupp.notMem_support_iff.mp (fun h => e.1 (hs i h)),
    Finsupp.notMem_support_iff.mp (fun h => e.2 (ht i h))]
  exact P.allows_zero

variable (P b) in
lemma uniform (hd : Draw d f) (hσ : Draw σ σ')
    (R : ℕ → ℝ → ℝ → Prop) :
    (∀ j, ∀ᶠ n in uf.f, ∀ i, R j ((t').w (f n i) j) ((t').due (σ' n i) j)) ↔
    ∀ᶠ n in uf.f, ∀ i j, R j ((t').w (f n i) j) ((t').due (σ' n i) j) := by
  refine uniform_ae (((t).shift d).support ∪ (Bills.total σ).support)
    (fun j => R j (b j) 0) ?_
  filter_upwards [(hd.shift P b).support, hσ.total.support] with n hs ht i j hj
  simp only [Finset.mem_union, not_or] at hj
  rw [Bed.w, Bed.due, Finsupp.notMem_support_iff.mp (fun h => hj.1 (hs i h)),
    Finsupp.notMem_support_iff.mp (fun h => hj.2 (ht i h)), add_zero, add_zero]
  exact Iff.rfl

lemma cold (hd : Draw d f) (h : (t).Cold U d) :
    ∀ᶠ n in uf.f, ∀ i, (t').Cold U (f n i) := by
  obtain ⟨σ,hσ,h⟩ := h
  have u := (hd.uniform P b (draw σ) (fun j x y => j ∈ U → x ≤ -y)).mp
  have hu := u (fun j => by
    simp only [← forall_comm (α := j ∈ U), eventually_all]
    intro hj
    exact ((hd.w P b j).le ((draw σ).due P b j).neg).mp (h j hj))
  filter_upwards [hd.pays (draw σ) hσ,hu] with n hp hu i
  exact ⟨_,hp i,hu i⟩

lemma hot (hd : Draw d f) (h : (t).Hot U d) :
    ∀ᶠ n in uf.f, ∀ i, (t').Hot U (f n i) := by
  obtain ⟨σ,hσ,h⟩ := h
  have u := (hd.uniform P b (draw σ) (fun j x y => j ∈ U → y ≤ x)).mp
  have hu := u (fun j => by
    simp only [← forall_comm (α := j ∈ U), eventually_all]
    intro hj
    exact (((draw σ).due P b j).le (hd.w P b j)).mp (h j hj))
  filter_upwards [hd.pays (draw σ) hσ,hu] with n hp hu i
  exact ⟨_,hp i,hu i⟩

end Draw

namespace Packets

variable {d : Paint K} {σ : Bills ℝ}

lemma lift_pays (h : (t').Pays U d.2 σ) :
    (t).Pays U (HD.const I d).2 (Bills.const I σ) := by
  refine ⟨?_, fun r hr => Allows.lift (h.2 r hr)⟩
  ultra with n i; exact h.1

lemma lift_cold (h : (t').Cold U d) : (t).Cold U (HD.const I d) := by
  obtain ⟨σ,hσ,h⟩ := h
  refine ⟨_, lift_pays hσ, fun j hj => ?_⟩
  ultra with n i
  exact h j hj

lemma lift_hot (h : (t').Hot U d) : (t).Hot U (HD.const I d) := by
  obtain ⟨σ,hσ,h⟩ := h
  refine ⟨_, lift_pays hσ, fun j hj => ?_⟩
  ultra with n i
  exact h j hj

end Packets

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
