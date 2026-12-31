module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Bandwidth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Append

/-!
# The vertical split, with stock bought uniformly before installing the cut
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World

open Oscillator Literal Filter Topology

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {A : Family p N κ} {u v w : A.World}

private lemma select {P : ∀ n, Kit (A.s n) p N (Ls n) → Prop}
    (h : ∀ᶠ n in A.U, ∃ K, P n K ∧ ∃ f, ∀ i,
      Append (A.scene n i) (w.k n) K ∧ Bounded (A.scene n i) 1 (w.k n) K f f) :
    ∃ v, w.Bandwidth v 0 ∧ ∀ᶠ n in A.U, P n (v.k n) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty A.Route)
  obtain ⟨k,hk⟩ := Vertical.World.eventually_select w.k h
  refine ⟨⟨k, hk.mono (fun n h => (h.2.choose_spec (r n)).2.target), ?_⟩, ?_, hk.mono fun _ h => h.1⟩
  · filter_upwards [hk,w.safe] with n h hs _ ha
    exact (h.2.choose_spec (r n)).2.sub.osc.dom (hs ha)
  · intro z hz
    filter_upwards [hk] with _ ⟨_,f,h⟩
    exact ⟨f,fun i => ⟨(h i).1,(h i).2.mono le_rfl (by linarith)⟩⟩

variable {Z : Raw p Ls} {b c t : ℝ} [Process] [Helpers]

private lemma buy_grade (h : ∀ r, (w.via r).Val t Z b) :
    ∃ u, w.Bandwidth u 0 ∧
      ∃ B : Ω → ℝ, Tendsto B A.U (𝓝 b) ∧
        ∀ᶠ n in A.U, ∀ i, Supply (A.scene n i) 1 (u.k n) (0,t) (Z n) (B n) := by
  obtain ⟨s,-,hs,ht⟩ := exists_seq_strictMono_tendsto b
  obtain ⟨g,hg,hp⟩ := splice_room (S := fun i => A.full (0,t) Z (s i))
    (fun i r => (h r).full _ (hs i))
  obtain ⟨r⟩ := (inferInstance : Nonempty A.Route)
  obtain ⟨u,hu,k⟩ := hp.buy ((h r).live.isOpen.mono fun n hh i =>
    Program.span (c := A.scene n i) _ hh _)
  exact ⟨u,hu,_,ht.comp hg,u.good.mono fun n hh _ => Charge.of_stock hh (k n)⟩

lemma cut [GateAPI] [Nontrivial N] (h : ∀ r, (w.via r).Val t Z b) (hc : c ≠ 0) :
    ∃ v, w.Bandwidth v 0 ∧ ∃ Y, ∀ r, (v.via r).Cut t Z b c Y := by
  obtain ⟨u,hu,B,hb,hs⟩ := buy_grade h
  let C (n : Ω) : VCut := ⟨t,A.rank n,B n,c⟩
  have span : Tendsto (fun n => (C n).span) A.U atTop :=
    tendsto_natCast_atTop_atTop.comp A.tail
  obtain ⟨v,hv,hi⟩ : ∃ v, u.Bandwidth v 0 ∧
      ∀ᶠ n in A.U, ∃ o, (C n).Installed (v.k n) o (Z n) := by
    apply select (P := fun n k => ∃ o, (C n).Installed k o (Z n))
    obtain ⟨r⟩ := (inferInstance : Nonempty A.Route)
    filter_upwards [span.eventually (eventually_gt_atTop 0),
      (h r).live.liveAt.extend (via_le hu.le r),hs,u.good] with n hn hl hs hk
    have hg : (C n).Good := ⟨hn,hc⟩
    obtain ⟨o,ho⟩ := Infinite.exists_notMem_finset (u.k n).osc.dom
    obtain ⟨_,_,hr⟩ := hg.exists_ready hk hl
    exact ⟨_,⟨o,hg.insert ho⟩,(C n).fee (A.frame n).m,
      fun i => ⟨.of_stock rfl,hg.cut hk ho hr (hs i)⟩⟩
  obtain ⟨o,ho⟩ := Vertical.World.eventually_select (fun _ => 0) hi
  refine ⟨_,(hu.trans hv).mono (by simp),_,fun r =>
    Vertical.World.cut_of_installed C o (.of_forall fun _ => rfl)
      span hb tendsto_const_nhds ho ?_⟩
  filter_upwards [hs,sub hv.le,v.good] with n hs hk hg
  exact (hs (r n)).extend hk hg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World
