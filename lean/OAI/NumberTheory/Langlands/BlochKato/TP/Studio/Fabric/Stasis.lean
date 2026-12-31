module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.TrustShort
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Alit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loupe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Cast
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PairDawn
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Gales

/-!
# Two-cut stasis theorem

Given a putative failure, fix a source element and its nonzero target.
Track noncontainment to a wide test on a section.
A tiny pad bracketing a short twist lifts the source (by finite
section tests); therefore it kills the target. But the pad costs
nothing on that wide noncontainment.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Fabric

variable {R : Type} [Ring R]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type}
local notation "D" => HD I K
variable {P : Packets K} {β : ℕ → ℝ}

local notation "T" => P.hbar I β

private lemma wide_pad (ok : (T).bed.OK) {d v : D} (w : (T).bed.Wide d)
    (hv : 0 ≤ v) (n : (T).Null v) :
    (T).bed.Wide (d+v) := by
  obtain ⟨σ,⟨pos,pay⟩,h⟩ := w
  refine ⟨σ,⟨pos,fun r hr => Packets.HAllows.change (pay r hr) ?_⟩,
    fun i hi => (h i hi).trans (ok.w_mono (le_add_of_nonneg_right hv) i)⟩
  simpa using n r

variable {M : Type} [AddCommGroup M] [Module R M] {X : HD I K → Submodule R M}
variable {F : Fabric R (HD I K)} {η : M →ₗ[R] F.A} {L : Set (HD I K)}

/-- Cheap pad bracketing a short twist; lifts this source and preserves
two chosen section spaces. -/
private lemma bracket
    (s : (T).Seed X) (cast : (T).Cast X F η) (sandwich : (T).Sandwich ((T).sat X))
    {d} (x : F.slot L d) (e f : D) :
    ∃ v c : D, ∃ hv : 0 ≤ v, (T).Null v ∧ c.AllShort ∧ d-v ≤ c ∧ c ≤ d+v ∧
      F.W (e+v) = F.W e ∧ F.W (f+v) = F.W f ∧
      ∃ z, (F.up L (sub_le_self d hv)).f z = x := by
  classical
  obtain ⟨⟨x,hx⟩,rfl⟩ := F.rf_surj _ _ x
  obtain ⟨u,-,test⟩ := cast.test d x hx 0 le_rfl
  obtain ⟨v,c,hp,hc,lo,hi,h⟩ :=
    sandwich d (insert e (insert f (u.image fun r => d + rect r)))
  have w (g) (hg : g ∈ insert e (insert f (u.image fun r => d + rect r))) :
      F.W (g+v) = F.W g := by
    rw [← cast.w s, ← cast.w s, (h g hg).2]
  refine ⟨v,c,hp.nonneg,hp.null,hc,lo,hi,w e (by simp),w f (by simp),
    (F.rf _ _).f ⟨x,?_⟩,rfl⟩
  refine (sup_idem (F.w (d-v)).space).le (test (d-v) (d-v) (fun r hr => ?_))
  rw [sup_idem,sub_add_eq_add_sub,
    (h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr)))).1]

private lemma panel_zero (θ : F.Op F L 0) {d c v : D}
    (hv : 0 ≤ v) (lo : d-v ≤ c) (hi : c ≤ d+v)
    (van : θ.diag c = 0)
    {x} (h : ∃ z, (F.up L (sub_le_self d hv)).f z = x) :
    (F.up L (le_add_of_nonneg_right hv)).f ((θ.diag d).f x) = 0 := by
  obtain ⟨z,rfl⟩ := h
  unfold Op.diag at *
  rw [θ.pre_apply,θ.post_apply,
    ← θ.pre_apply lo ((add_zero c).le.trans hi),
    ← θ.post_apply (add_zero c).le hi,van]
  simp

theorem trustShort [RawPortal]
    (s : (T).Seed X) (cast : (T).Cast X F η) (calm : (T).Calm X)
    (loupe : F.Loupe) (alit : F.Alit (T).bed) : F.TrustShort := by
  intro a b ha hb reg θ van
  apply Op.ext_diag
  intro d
  ext x
  change (θ.diag d).f x = 0
  obtain ⟨z,hz⟩ := F.rf_surj _ _ ((θ.diag d).f x)
  rw [← hz, F.rf_zero]
  by_contra hn
  obtain ⟨u,y,hy,yn,track⟩ := loupe z.val z.property hn
  apply yn
  refine den_dawn alit (by simp) reg hy.1 (a+b) ?_
  intro e he w
  rw [sub_add_eq_sub_sub] at w
  obtain ⟨v,c,hv,n,hc,lo,hi,w₁,w₂,src⟩ :=
    bracket s cast (RawPortal.stasis s calm) x (e-a) (e-b)
  have kill := panel_zero θ hv lo hi (van c hc) src
  rw [←hz,F.up_rf,F.rf_zero] at kill
  have killed := track _ _ kill
  rw [add_right_comm] at killed
  have ww : (T).bed.Wide (e+v-a-b) := by
    rw [← sub_add_eq_add_sub, ← sub_add_eq_add_sub]
    exact wide_pad alit.ok w hv n
  have mem := cycle_den ha hb reg (alit.wide ww)
    (show y ∈ _ from ⟨F.den_mono _ (add_le_add he le_rfl) killed, hy.2⟩)
  rw [← sub_add_eq_add_sub, ← sub_add_eq_add_sub, w₁,w₂] at mem
  rw [F.den_insert ha,F.den_singleton hb,DC.Sub.sup_space]
  exact sup_le_sup (show F.W _ ≤ _ from inf_le_left) (show F.W _ ≤ _ from inf_le_left) mem

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
