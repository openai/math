module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Forenoon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Psi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.EvaluationImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PageDiagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Lookout

/-!
# Unary operator on D in Betti coordinates

Expand upper-cutoff sections, apply scalar motion rule on each row.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Scroll WX

variable {C : Context} {B : Bead C} {s : Spec} {τ : ℕ} {P Q : Width}
variable {S : Scroll C}
variable (V : Primary)

lemma Scroll.Run.sweep_crop (c) (A : Book C s (plus V c))
    (n m : S.Run) (le : m.j ≤ n.j) (i) (hp : eaves C s (plus V c) ≤ P) :
    n.sweep V c i A hp rfl ≫ n.crop m (P infinity) =
    m.sweep V c i A hp rfl := by
  have h := (n.rel_sweep V c i A hp rfl).comp (n.paneRep_crop m rfl le)
  erw [← NatTrans.comp_app, ← Γmap_comp, n.iris_shrink V c i m le] at h
  exact h.unique (m.rel_sweep V c i A hp rfl)

lemma sing_crop (hp : B.top (B.upper V) ≤ P) (i : V.obj.ι) {k j} (le : k ≤ j) :
    B.sing _ hp j i ≫ B.paneCrop (P infinity) j k = B.sing _ hp k i := by
  let n := Day.run C j
  let m := Day.run C k
  erw [sing_primary, sing_primary, ← n.sweep_raw V B.hi i (B.score _) hp rfl B.x,
    ← m.sweep_raw V B.hi i (B.score _) hp rfl B.x]
  exact congrArg (fun f => f.raw B.x)
    (n.sweep_crop V B.hi _ m (fun _ => le) i hp)

namespace Scroll.Run.Focus
variable {n : S.Run} {N} {hp : nominal C ≤ P}
variable {f : S.W.RayHom (n.sliver (P infinity)) (S.slate s τ 1)}

/-- Effect of evaluation on an upper page. -/
lemma upper (w : n.Focus s τ N hp rfl f) (u : S.W.Radiant N)
    (A : Book C s (plus V s.hi)) (hp' : eaves C s (plus V s.hi) ≤ P) (i) :
    S.W.portray N
      (S.W.toReal.map (S.pageRestrict A P τ) ≫ S.stem.pullReal (sluice C s τ V i).sound) =
    S.W.portray N (mill (n.sweep V s.hi i A hp' rfl) ≫ f) := by
  have p := Shine.rise ((sluice C s τ V i).shine u ())
    (S.holds_jewel_plus s τ u hp V s.hi) (S.holds_jewel s τ u hp)
  have q := shine_mount N _ (n.rel_sweep V s.hi i A hp' rfl)
  erw [← tool, iris, tool_comp, toolπ, tool0] at q
  refine ((S.shine_page s τ N A hp').follows p).equation (q.follows w.shine) ?_
  have good := S.W.good_bar S.light () V (.const _ s.hi) i
  rw [← w.chisel.plaque_edge (S.valid (plus V s.hi)), Category.assoc, Category.assoc]
  exact congrArg (S.W.plaque N _ _ ≫ ·) (good.edge_from w.vane)

end Scroll.Run.Focus

namespace EvaluationImpl
variable (hp : B.top (B.upper V) ≤ P) (i : V.obj.ι)

abbrev viaUpper :=
  (test B).sweep V B.hi i (B.score _) hp rfl

lemma sung_via (j) : B.sing _ hp j i = (viaUpper V hp i).raw j :=
  (B.sing_primary V B.hi hp j i).trans
    ((test B).sweep_raw V B.hi i _ hp rfl j).symm

lemma clear_upper {f : Speck B τ (P infinity)} {δ : ℝ}
    (pos : 0 < δ) (k : Clear δ (B.reaches hp) rfl f) :
    EDecays fun j =>
      (B.fileW (B.upper V) P τ).toReal ≫ B.psi V i τ -
      (B.sing _ hp j i).real ≫ (evaluation f).E j := by
  simp_rw [B.psi_access, sung_via]
  exact decay (k.upper V (radiant B pos) (B.score _) hp i) pos
    ((paper B).leaf_concrete ..) ((paper B).slate_concrete ..)

open P5.Lie

lemma matted (p : Nat.Primes) :
    (C.R.lie p).Tame pc (fun j => am (B.sing _ hp j i)) := by
  refine Nice.am p ?_
  simp_rw [sung_via]
  let x := (B.score (B.upper V))
  have a : ((paper B).page x P).IsConcrete :=
    (x.vp P).license_pull (x.concrete P) _ (paper B).stem.linLe.le
  exact ((viaUpper V hp i).shows a ((test B).paneVP_concrete _)).good

abbrev heard (B : Bead C) (P τ) (i : V.obj.ι) :=
  ((B.fileW (B.upper V) P τ).toReal ≫ B.psi V i τ).matrix

lemma sees (p : Nat.Primes) (hs : B.roofS ≤ P) (ht : Small τ) :
    ∃ L : B.Lookout τ (P infinity),
    (L.port p).Shows (fun j => am (B.sing _ hp j i)) (heard V B P τ i) := by
  have high : C.R.b ≤ P infinity :=
    Finsupp.single_eq_same.symm.trans_le (B.reaches hp infinity)
  obtain ⟨f,g,e⟩ := available_clear B τ high
  let L : B.Lookout τ (P infinity) := ⟨ht,hs infinity,evaluation f,g⟩
  refine ⟨L, ⟨matted V hp i p, fun j => ?_⟩, ?_⟩
  · exact (am_comp ..).symm.trans (congrArg am (sing_crop V hp i (Nat.le_succ j)))
  · exact (clear_upper V hp i (inv_pos.mpr (B.toSpec.beamCost_pos C))
      (e _ (B.reaches hp) rfl)).fades (.const _) (.const _) p

end EvaluationImpl

open EvaluationImpl

variable (m : B.steadyRing) (ht : Small τ)

include ht

lemma throughE (h : B.Bell (B.upper V) m.val P Q) (hs : B.roofS ≤ P)
    (hs' : B.roofS ≤ Q) (i : V.obj.ι) :
    rm (B.enact m.val τ) * heard V B P τ i =
    heard V B Q τ i * am h.toll := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  obtain ⟨L,x⟩ := sees V h.dom i p hs ht
  obtain ⟨U,y⟩ := sees V h.cod i p hs' ht
  have ad : m.val.Admits (totalPole (Q-P)) := by
    rw [totalPole, Pole.uniform_sub]
    exact h.pays
  have k := L.rel_motion U p m ad le_rfl x
  have t := y.pre (fit_am p h.toll)
  have e (j) :
      am (B.skim (P infinity) (Q infinity) j (current m.val)) * am (B.sing _ h.dom j i) =
      am (B.sing _ h.cod j i) * am h.toll := by
    rw [← am_comp, ← am_comp, ← h.toll_expand]
  erw [funext e] at k
  exact k.unique t

open Proj.Hom Filter

/-- On the upper band in Betti coordinates, acts on each row by the
unary action on the scalar band. -/
public theorem enactD_psi (i : V.obj.ι) :
    (B.enactD V m.val τ).toReal ≫ B.psi V i τ =
    B.psi V i τ ≫ (B.enact m.val τ).toReal := by
  let X := B.top (B.upper V) ⊔ B.roofS
  have hp : B.top (B.upper V) ≤ X := le_sup_left
  obtain ⟨_,h,k⟩ := ((Bell.eventually m.property.1 hp).and (eventually_ge_atTop B.roofS)).exists
  have := B.fileW_epi _ hp ht
  have ef : Epi (B.fileW (B.upper V) X τ).toReal := by unfold Proj.Hom.toReal; infer_instance
  rw [← cancel_epi (B.fileW (B.upper V) X τ).toReal, ← Category.assoc, ← toReal_comp,
    enactD, h.fileW_enactW ht, toReal_comp, Category.assoc]
  rw [← Category.assoc (B.fileW (B.upper V) X τ).toReal]
  exact Proj.Hom.ext_matrix (throughE V m ht h le_sup_right k i).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
