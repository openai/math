module
public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.C03.Transport.Link
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Law.Weak
import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN

/-!
# Uniform integrability of bundle families

Basic criteria and stability properties, including `uiStable` under
the convolution hypothesis.

Also: convolution is preserved under onto transport. Likewise for
tilted convolution: just lift the cuts of a penalty, leaving its
weights fixed.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC}
variable {X Y Z : ∀ i, (A i).Bundle}

theorem ui_iff_tendsto : UI u X ↔ ∃ m, Tendsto (fun i => (X i).law) u (𝓝 m) :=
  Law.ui_ultra_iff

theorem ui_iff : UI u X ↔
    (∃ C : ℝ, ∀ᶠ i in (u : Filter ι), (X i).rank ≤ C) ∧
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ᶠ i in (u : Filter ι), (X i).call T + (X i).put (-T) ≤ ε := by
  simp only [UI, Law.UI, Bundle.mass_law, Bundle.call_law, Bundle.put_law]

namespace UI

theorem bdd_rank (h : UI u X) :
    ∃ C : ℝ, ∀ᶠ i in (u : Filter ι), (X i).rank ≤ C :=
  (ui_iff.mp h).1

theorem tails (h : UI u X) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ᶠ i in (u : Filter ι), (X i).call T + (X i).put (-T) ≤ ε :=
  (ui_iff.mp h).2 _ hε

theorem of_tendsto {m : Law} (h : Tendsto (fun i => (X i).law) u (𝓝 m)) : UI u X :=
  h.law_ui

theorem of_law_const (m : Law) (h : ∀ᶠ i in (u : Filter ι), (X i).law = m) : UI u X :=
  of_tendsto (tendsto_const_nhds.congr' (h.mono (fun _ e => e.symm)))

theorem iso (h : UI u X) (e : ∀ i, X i ≅ᵦ Y i) : UI u Y := by
  unfold UI
  simp_rw [← (e _).law_eq]
  exact h

theorem prod (hx : UI u X) (hy : UI u Y) : UI u (fun i => X i ×ᵦ Y i) := by
  unfold UI
  simp_rw [Bundle.law_prod]
  exact Law.UI.add hx hy

theorem of_le_add (hx : UI u X) (hz : UI u Z)
    (hr : ∀ᶠ i in (u : Filter ι), (Y i).rank ≤ (X i).rank + (Z i).rank)
    (hc : ∀ t, ∀ᶠ i in (u : Filter ι), (Y i).call t ≤ (X i).call t + (Z i).call t)
    (hp : ∀ t, ∀ᶠ i in (u : Filter ι), (Y i).put t ≤ (X i).put t + (Z i).put t) :
    UI u Y := by
  refine (Law.UI.add hx hz).of_le ?_ ?_ ?_ <;> simpa

theorem of_short (hx : UI u X) (hz : UI u Z)
    {f : ∀ i, (X i).obj ⟶ₒ (Y i).obj} {g : ∀ i, (Y i).obj ⟶ₒ (Z i).obj}
    (h : ∀ i, (f i).Short (g i)) : UI u Y := by
  apply of_le_add hx hz
  · exact .of_forall fun i => by simpa using (h i).vol.le
  · exact fun t => .of_forall fun i => Bundle.call_le_of_lexact _ _ _ (h i).lexact t
  · exact fun t => .of_forall fun i => Bundle.put_le_of_short _ _ _ (h i) t

theorem of_sandwich (hx : UI u X) (hz : UI u Z)
    {f : ∀ i, X i ⟶ᵦ Y i} {g : ∀ i, Y i ⟶ᵦ Z i}
    (hf : ∀ i, Surjective (f i).fiber) (hg : ∀ i, Injective (g i).fiber) :
    UI u Y := by
  apply of_le_add hx hz
  · refine .of_forall fun i => le_add_of_nonneg_of_le (X i).rank_nonneg ?_
    rw [Bundle.rank, Bundle.rank, ← len_top, ← len_top, ← Hom.len_map_of_injective (hg i)]
    exact len_mono le_top
  · exact fun t => .of_forall fun i =>
      le_add_of_nonneg_of_le ((X i).call_nonneg t) ((g i).call_le (hg i) t)
  · exact fun t => .of_forall fun i =>
      le_add_of_le_of_nonneg ((f i).put_le (hf i) t) ((Z i).put_nonneg t)

variable [∀ i, (A i).Tensor]

theorem unit (u : Ultrafilter ι) : UI u (fun i => (A i).unit) := by
  apply of_law_const ((1 : Law).amp 1)
  refine .of_forall fun i => ?_
  rw [Bundle.neutral_iff_law.mp (A i).neutral_unit, Bundle.rank_unit]

theorem tens [∀ i, (A i).Conv] (hx : UI u X) (hy : UI u Y) :
    UI u (fun i => X i ⊗ᵦ Y i) := by
  unfold UI
  simp_rw [Bundle.law_tens]
  exact Law.UI.mul hx hy

end UI

variable (u A) [∀ i, (A i).Tensor]

theorem uiStable_of_tens
    (ht : ∀ {X Y : ∀ i, (A i).Bundle}, UI u X → UI u Y → UI u (fun i => X i ⊗ᵦ Y i)) :
    UIStable u A where
  unit := UI.unit u
  tens := ht
  sandwich hx hz _ _ hf hg := hx.of_sandwich hz hf hg
  extn hx hz _ _ h := hx.of_short hz h

theorem uiStable [∀ i, (A i).Conv] : UIStable u A :=
  uiStable_of_tens u A UI.tens

end OAI.NumberTheory.BSD.AC

namespace OAI.NumberTheory.BSD.AC

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Transport u A B)

theorem conv_of_onto [P.IsOnto] [∀ i, (A i).Conv] : B.Conv where
  convolution x y := by
    obtain ⟨X,⟨l⟩⟩ := P.lift x
    obtain ⟨Y,⟨m⟩⟩ := P.lift y
    apply tendsto_nhds_unique (l.tens m).tendsto_law
    simp only [Bundle.law_tens]
    exact l.tendsto_law.mul m.tendsto_law

namespace Link

variable {P} {X Y : ∀ i, (A i).Bundle} {x y : B.Bundle} (l : P.Link X x) (m : P.Link Y y)

theorem penalty_surj [P.IsOnto] (p : Penalty x.Cut) :
    ∃ q : Penalty (∀ i, (X i).Cut), q.push l.fiber.cut = p := by
  choose s hs using P.ultra.cut_surj l.fiber
  exact ⟨p.push s, by simp [hs]⟩

private theorem cut_tens (U : ∀ i, (X i).Cut) (V : ∀ i, (Y i).Cut) :
    (l.tens m).fiber.cut (fun i => U i ⊗ₛ V i) = l.fiber.cut U ⊗ₛ m.fiber.cut V :=
  ((l.fiber.rel_incl (l.fiber.rel_cut U)).tens (m.fiber.rel_incl (m.fiber.rel_cut V))).range

end Link

theorem tilted_of_onto [P.IsOnto] [∀ i, (A i).Tilted] : B.Tilted where
  convolution x y p q := by
    obtain ⟨X,⟨l⟩⟩ := P.lift x
    obtain ⟨Y,⟨m⟩⟩ := P.lift y
    obtain ⟨p,rfl⟩ := l.penalty_surj p
    obtain ⟨q,rfl⟩ := m.penalty_surj q
    have h := (l.tens m).tendsto_penalized
      (p.push (fun U i => U i ⊗ₛ ⊤) + q.push (fun V i => ⊤ ⊗ₛ V i))
    simp only [Penalty.add_push, Penalty.push_push, Link.cut_tens,
      Stage.Transport.Link.cut_top] at h ⊢
    apply tendsto_nhds_unique h
    refine ((l.tendsto_penalized p).mul (m.tendsto_penalized q)).congr fun i => ?_
    rw [← Tilted.convolution, Penalty.push_push, Penalty.push_push]

end Transport
end OAI.NumberTheory.BSD.AC
