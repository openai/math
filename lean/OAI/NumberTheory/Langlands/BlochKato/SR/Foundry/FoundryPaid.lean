module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundryChange
public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint.Tracks.MintLimit
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
# Closure of paid earnings in a foundry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter TimeGroup Section Fam
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}
  {S : Foundry F L} {f g : Age G} {M N : F.Model}
  {m n : S.mint.Edit} {e e' r : ℝ}

lemma Paid.mono (p : S.Paid f m e) (le : e' ≤ e) : S.Paid f m e' := by
  intro ε hε
  obtain ⟨M,hM,b,t⟩ := p ε hε
  exact ⟨M,hM,b,(sub_le_sub_right le _).trans t⟩

lemma Paid.limit {A : Type*} {l : Filter A} [l.NeBot] {g : A → ℝ} {m' : A → S.mint.Edit}
    (tr : S.mint.Tracks f l m' m) (t : Tendsto g l (𝓝 e))
    (pa : ∀ᶠ i in l, S.Paid f (m' i) (g i)) :
    S.Paid f m e := by
  intro ε hε
  obtain ⟨i,⟨u,p⟩,le⟩ := (((tr _ (half_pos hε)).and pa).and
    (t.eventually (le_mem_nhds (sub_lt_self e (half_pos hε))))).exists
  obtain ⟨M,hM,b,w⟩ := p _ (half_pos hε)
  refine ⟨M,hM,?_,(show e-ε ≤ g i - ε/2 from by linarith).trans w⟩
  filter_upwards [u,b] with z uz bz
  exact (dist_triangle _ (m' i z) _).trans ((add_le_add bz uz).trans (by
    simp only [id]
    linarith))

/-- Residual with quadratic deducted. -/
def net (S : Foundry F L) (f : Age G) (M : F.Model) :=
  S.price M - S.mint.deduction f (S.spot M)

namespace Valid

variable (h : S.Valid)
include h

lemma paid (hm : On f M) (le : e ≤ S.price M) :
    S.Paid f (S.spot M) e :=
  fun _ hε => ⟨M,hm.toModifies,.of_forall fun z =>
    (dist_self _).trans_le (mul_nonneg hε.le (hm.age z)), by
    rw [h.overlay_eq hm]
    exact (sub_le_self _ hε.le).trans le⟩

lemma paid_sequence (hf : Paper B.score f) (p : S.Paid f m e) :
    ∃ (A : ℕ → F.Model) (v : ℕ → ℝ),
      (∀ i, On f (A i)) ∧
      S.mint.Tracks f atTop (fun i => S.spot (A i)) m ∧
      Tendsto v atTop (𝓝 e) ∧ ∀ i, v i ≤ S.price (A i) := by
  let d (n : ℕ) : ℝ := 1/(n+1)
  have t : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A ha b w using fun i => p (d i) (by unfold d; positivity)
  have hm i : On f (A i) := ⟨ha i,hf.nonneg⟩
  refine ⟨A,fun i => e - d i,hm,?_,?_,?_⟩
  · intro ε hε
    filter_upwards [t.eventually (ge_mem_nhds hε)] with i hi
    exact (b i).mono fun z hz =>
      hz.trans (mul_le_mul_of_nonneg_right hi (hf.point _))
  · simpa only [sub_zero] using t.const_sub e
  intro i
  unfold price
  rw [← h.overlay_eq (hm i)]
  exact w i

lemma rate (hf : Paper B.score f) (p : S.mint.Earn f m r) (c : ℝ) (hc : 0 < c) :
    S.mint.Earn (c • f) m r := by
  obtain ⟨⟨d,hd⟩,p⟩ := S.earns_iff.mp p
  have eq : S.mint.deduction (c • f) m = S.mint.deduction f m := by
    unfold Mint.deduction
    rw [hf.test.r_smul h.sound, Mint.pay_smul, Gather.mul]
    refine S.mint.pay_congr f fun z hz => ?_
    simp only [Pi.smul_apply, Age.smul_apply,smul_eq_mul]
    field_simp
  rw [S.earns_iff,eq]
  refine ⟨⟨d/c,fun z => ?_⟩,?_⟩
  · rw [Age.smul_apply,← mul_assoc,div_mul_cancel₀ _ hc.ne']
    exact hd z
  obtain ⟨A,v,a,t,t',le⟩ := h.paid_sequence hf p
  refine Paid.limit ?_ t' (.of_forall fun i => h.paid ((a i).smul hc) (le i))
  intro ε hε
  filter_upwards [t _ (mul_pos hε hc)] with i hi
  exact hi.mono fun _ hz => by rwa [Age.smul_apply,← mul_assoc]

variable [F.Sound] [OrdinaryAPI] [Scope.SunAPI]

lemma earn_sequence (hf : Paper B.score f) (p : S.mint.Earn f m r) :
    ∃ (A : ℕ → F.Model) (v : ℕ → ℝ),
      (∀ i, On f (A i)) ∧
      S.mint.Tracks f atTop (fun i => S.spot (A i)) m ∧
      Tendsto v atTop (𝓝 r) ∧ ∀ i, v i ≤ S.net f (A i) := by
  obtain ⟨b,q⟩ := S.earns_iff.mp p
  obtain ⟨A,v,a,t,t',le⟩ := h.paid_sequence hf q
  refine ⟨A,fun i => v i - S.mint.deduction f (S.spot (A i)),a,t,?_,fun i =>
    sub_le_sub_right (le i) _⟩
  simpa only [add_sub_cancel_right] using t'.sub (t.deduction h.keeps hf b.tight)

lemma earn_limit (hf : Paper B.score f) (bm : S.mint.Backed f m)
    {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → F.Model} {v : ι → ℝ}
    (onA : ∀ i, On f (A i))
    (t : S.mint.Tracks f l (fun i => S.spot (A i)) m)
    (t' : Tendsto v l (𝓝 r)) (le : ∀ i, v i ≤ S.net f (A i)) :
    S.mint.Earn f m r :=
  S.earns_iff.mpr ⟨bm,Paid.limit t (t'.add (t.deduction h.keeps hf bm.tight))
    (.of_forall fun i => h.paid (onA i) (le_sub_iff_add_le.mp (le i)))⟩

omit [Scope.SunAPI] in
lemma tight [PaintAPI] [Scope.RoomAPI] (hm : On f M) :
    S.mint.Tight f (S.spot M) :=
  let ⟨_,p,e⟩ := h.present hm.age hm.toModifies
  (S.earns_iff.mp p).1.tight.congr e

end Valid
end OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
