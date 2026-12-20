module

public import OAI.NumberTheory.BSD.C08.Ext.SyncProd
public import OAI.NumberTheory.BSD.Cat.Cyl.ProdMap
public import OAI.NumberTheory.BSD.C08.Pose.Tensor
import OAI.NumberTheory.BSD.Cat.Cyl.CorrDistributor
import OAI.NumberTheory.BSD.Cat.Grid.CutDist
import OAI.NumberTheory.BSD.C08.Pose.Seg

/-!
# Synchronization and correspondences on intervals

These lemmas repackage the PP operations (especially images under
descended arrows) into the relational algebra on the presented intervals.
A relation synchronized between two poses means synchronization of its
preimage in the product pose.

`SyncCorr` is a reducible alias as for `SyncPre`. Use
`.syncPre` on a proof to switch level.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Deck
open AC Bundle.Pose

variable {G : PhaseGroup} (D : Deck G)
variable {I : Type} {u : Ultrafilter I} (r : BareRate u) (f : Facet)
variable {A B C E : I → D.A.Bundle}
variable {X Y Z W : I → f.Param G → D.A.Bundle}
variable (P : ∀ i z, (A i).Pose (X i z)) (Q : ∀ i z, (B i).Pose (Y i z))
variable {R : ∀ i z, (C i).Pose (Z i z)} {S : ∀ i z, (E i).Pose (W i z)}

/-- Synchronization as relations in posed intervals. -/
abbrev SyncCorr (F : ∀ i z, (X i z).fiber.Corr (Y i z).fiber) : Prop :=
  D.SyncPre r f (fun i z => (P i z).prod (Q i z)) (fun i z => (F i z).cut)

variable {D r f P Q}
variable {F H : ∀ i z, (X i z).fiber.Corr (Y i z).fiber}

theorem SyncCorr.syncPre (h : D.SyncCorr r f P Q F) :
    D.SyncPre r f (fun i z => (P i z).prod (Q i z)) (fun i z => (F i z).cut) := h

private theorem range_eq_graph {c : Stage} {a b : c.Obj} (g : a ⟶ₒ b) :
    (a.id.prod g).range = g.graph := by
  ext ⟨x, y⟩
  simp [Hom.mem_range, Hom.mem_graph]
  constructor
  · rintro ⟨z, e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  · rintro rfl
    exact ⟨x, rfl⟩

/-- Also a variant with descent required only on fibers (one could
recover bundle descent). -/
theorem SyncPre.map_fiber {U} (h : D.SyncPre r f P U) (hq : D.SyncPose r f Q)
    (l : ∀ i, A i ⟶ᵦ B i) {g : ∀ i z, (X i z).fiber ⟶ₒ (Y i z).fiber}
    (d : ∀ i z, (P i z).fiber.Desc (Q i z).fiber (l i).fiber (g i z)) :
    D.SyncPre r f Q (fun i z => (g i z).map (U i z)) :=
  (hq.lo.sup (h.sync.map hq.base l)).congr fun i z =>
    ((d i z).pre_map (U i z)).symm

theorem SyncPose.graph_fiber (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q)
    (l : ∀ i, A i ⟶ᵦ B i) {g : ∀ i z, (X i z).fiber ⟶ₒ (Y i z).fiber}
    (d : ∀ i z, (P i z).fiber.Desc (Q i z).fiber (l i).fiber (g i z)) :
    D.SyncPre r f (fun i z => (P i z).prod (Q i z)) (fun i z => (g i z).graph) :=
  (hp.pre_top.map_fiber (hp.prod hq) (fun i => (A i).id.prod (l i))
    (fun i z => (Obj.Pose.Desc.id (P i z).fiber).prod (d i z))).congr fun i z =>
      range_eq_graph (g i z)

theorem SyncPose.corr_fiber (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q)
    (l : ∀ i, A i ⟶ᵦ B i) {g : ∀ i z, (X i z).fiber ⟶ₒ (Y i z).fiber}
    (d : ∀ i z, (P i z).fiber.Desc (Q i z).fiber (l i).fiber (g i z)) :
    D.SyncCorr r f P Q (fun i z => (g i z).corr) :=
  hp.graph_fiber hq l d

theorem SyncPose.graph (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q)
    (l : ∀ i, A i ⟶ᵦ B i) {g : ∀ i z, X i z ⟶ᵦ Y i z}
    (d : ∀ i z, (P i z).Desc (Q i z) (l i) (g i z)) :
    D.SyncPre r f (fun i z => (P i z).prod (Q i z)) (fun i z => (g i z).fiber.graph) :=
  hp.graph_fiber hq l (fun i z => (d i z).fiber)

theorem SyncPose.corr (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q)
    (l : ∀ i, A i ⟶ᵦ B i) {g : ∀ i z, X i z ⟶ᵦ Y i z}
    (d : ∀ i z, (P i z).Desc (Q i z) (l i) (g i z)) :
    D.SyncCorr r f P Q (fun i z => (g i z).fiber.corr) :=
  hp.graph hq l d

theorem SyncPose.diag (hp : D.SyncPose r f P) :
    D.SyncCorr r f P P (fun _ _ => Corr.diag _) :=
  without_expected_type hp.corr hp (fun i => (A i).id) (fun i z => Desc.id (P i z))

theorem SyncPose.corr_zero (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncCorr r f P Q (fun _ _ => 0) :=
  without_expected_type hp.corr hq (fun _ => 0) (fun i z => Desc.zero (P i z) (Q i z))

theorem SyncPose.corr_bot (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncCorr r f P Q (fun _ _ => ⊥) :=
  (hp.prod hq).pre_bot

theorem SyncPose.corr_top (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncCorr r f P Q (fun _ _ => ⊤) :=
  (hp.prod hq).pre_top

namespace SyncCorr

theorem full_of_clear (a : D.SyncBase r f A) (b : D.SyncBase r f B)
    {L : ∀ i, (A i).fiber.Corr (B i).fiber}
    (c : ∀ i, (A i ×ᵦ B i).Clear (L i).cut) :
    D.SyncCorr r f (fun i _ => full (A i)) (fun i _ => full (B i)) (fun i _ => L i) :=
  (Sync.of_clear c (a.prod b).bound).congr fun i _ =>
    (full_pre (B := A i ×ᵦ B i) (L i).cut).symm

theorem rot (h : D.SyncCorr r f P Q F) (a : I → f.Param G) :
    D.SyncCorr r f (fun i z => P i (a i * z)) (fun i z => Q i (a i * z))
      (fun i z => F i (a i * z)) :=
  h.syncPre.rot a

theorem congr (h : D.SyncCorr r f P Q F) (e : ∀ i z, F i z = H i z) :
    D.SyncCorr r f P Q H :=
  (funext fun i => funext (e i) : F = H) ▸ h

theorem inf (h : D.SyncCorr r f P Q F) (k : D.SyncCorr r f P Q H) :
    D.SyncCorr r f P Q (fun i z => F i z ⊓ H i z) :=
  h.syncPre.inf k.syncPre

theorem sup (h : D.SyncCorr r f P Q F) (k : D.SyncCorr r f P Q H) :
    D.SyncCorr r f P Q (fun i z => F i z ⊔ H i z) :=
  h.syncPre.sup k.syncPre

theorem rev (h : D.SyncCorr r f P Q F) (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncCorr r f Q P (fun i z => (F i z).rev) :=
  without_expected_type h.syncPre.comap (hq.prod hp)
    (fun i => ((B i).snd (A i)).prod ((B i).fst (A i)))
    (fun i z => (Desc.snd (Q i z) (P i z)).prod (Desc.fst ..))

theorem map {U} (h : D.SyncCorr r f P Q F) (hu : D.SyncPre r f P U)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncPre r f Q (fun i z => (F i z).map (U i z)) := by
  have k := hu.comap (hp.prod hq) (fun i => (A i).fst (B i))
    (fun i z => Desc.fst (P i z) (Q i z))
  exact without_expected_type (h.syncPre.inf k).map hq
    (fun i => (A i).snd (B i)) (fun i z => Desc.snd (P i z) (Q i z))

theorem comap {V} (h : D.SyncCorr r f P Q F) (hv : D.SyncPre r f Q V)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncPre r f P (fun i z => (F i z).comap (V i z)) :=
  (h.rev hp hq).map hv hq hp

theorem range (h : D.SyncCorr r f P Q F)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncPre r f Q (fun i z => (F i z).range) :=
  h.map hp.pre_top hp hq

theorem indet (h : D.SyncCorr r f P Q F)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncPre r f Q (fun i z => (F i z).indet) :=
  h.map hp.pre_bot hp hq

theorem dom (h : D.SyncCorr r f P Q F)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncPre r f P (fun i z => (F i z).dom) :=
  h.comap hq.pre_top hp hq

theorem ker (h : D.SyncCorr r f P Q F)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncPre r f P (fun i z => (F i z).ker) :=
  h.comap hq.pre_bot hp hq

open scoped Corr

theorem prodMap {J}
    (h : D.SyncCorr r f P Q F) (k : D.SyncCorr r f R S J)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q)
    (hr : D.SyncPose r f R) (hs : D.SyncPose r f S) :
    D.SyncCorr r f (fun i z => (P i z).prod (R i z)) (fun i z => (Q i z).prod (S i z))
      (fun i z => (F i z).prodMap (J i z)) := by
  have hd := (hp.prod hr).prod (hq.prod hs)
  have h₁ := h.syncPre.comap hd
    (fun i => ((A i).fst (C i)).prodMap ((B i).fst (E i)))
    (fun i z => (Desc.fst (P i z) (R i z)).prodMap (Desc.fst (Q i z) (S i z)))
  have h₂ := k.syncPre.comap hd
    (fun i => ((A i).snd (C i)).prodMap ((B i).snd (E i)))
    (fun i z => (Desc.snd (P i z) (R i z)).prodMap (Desc.snd (Q i z) (S i z)))
  exact (h₁.inf h₂).congr fun i z =>
    ((F i z).prodMap_cut (J i z)).symm

theorem trans {J}
    (h : D.SyncCorr r f P Q F) (k : D.SyncCorr r f Q R J)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) (hr : D.SyncPose r f R) :
    D.SyncCorr r f P R (fun i z => F i z ;;ₒ J i z) :=
  ((hp.diag.prodMap k hp hp hq hr).map h.syncPre (hp.prod hq) (hp.prod hr)).congr
    fun _ _ => (Corr.trans_cut ..).symm

theorem add (h : D.SyncCorr r f P Q F) (k : D.SyncCorr r f P Q H)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncCorr r f P Q (fun i z => F i z + H i z) := by
  have l := hp.corr (hp.prod hp) (fun i => (A i).id.prod (A i).id)
    (fun i z => (Desc.id (P i z)).prod (Desc.id _))
  have r' := (hq.prod hq).corr hq (fun i => (B i).fst (B i) + (B i).snd (B i))
    (fun i z => (Desc.fst (Q i z) (Q i z)).add (Desc.snd ..))
  have m := h.prodMap k hp hq hp hq
  have t := l.trans (m.trans r' (hp.prod hp) (hq.prod hq) hq) hp (hp.prod hp) hq
  exact t.congr fun i z => ((F i z).add_def (H i z)).symm

theorem neg (h : D.SyncCorr r f P Q F)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncCorr r f P Q (fun i z => -F i z) := by
  have k := hq.corr hq (fun i => -(B i).id) (fun i z => (Desc.id (Q i z)).neg)
  exact (h.trans k hp hq hq).congr fun i z => ((F i z).neg_def).symm

theorem sub (h : D.SyncCorr r f P Q F) (k : D.SyncCorr r f P Q H)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncCorr r f P Q (fun i z => F i z - H i z) :=
  h.add (k.neg hp hq) hp hq

theorem sum {ι : Type*} {J : ∀ _ : ι, ∀ i z, (X i z).fiber.Corr (Y i z).fiber}
    {s : Finset ι} (h : ∀ j ∈ s, D.SyncCorr r f P Q (J j))
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncCorr r f P Q (fun i z => ∑ j ∈ s, J j i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp.corr_zero hq
  | @insert j s hj ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hj] using h.1.add (ih h.2) hp hq

end SyncCorr
end OAI.NumberTheory.BSD.Deck

/-! ## Tensor product -/

namespace OAI.NumberTheory.BSD.Deck

variable {G : PhaseGroup} {D : Deck G}
variable {I : Type} {u : Ultrafilter I} {r : BareRate u} {f : Facet}
variable {B C : I → D.A.Bundle}

theorem SyncBase.tens (h : D.SyncBase r f B) (g : D.SyncBase r f C) :
    D.SyncBase r f (fun i => B i ⊗ᵦ C i) where
  neutral i := (h.neutral i).tens (g.neutral i)
  bound hf := by simpa using (h.bound hf).mul (g.bound hf)

theorem Sync.tens {U : ∀ i, f.Param G → (B i).Cut} {V : ∀ i, f.Param G → (C i).Cut}
    (h : D.Sync r f B U) (g : D.Sync r f C V) :
    D.Sync r f (fun i => B i ⊗ᵦ C i) (fun i z => U i z ⊗ₛ V i z) :=
  h.op₂ g (fun _ => (· ⊗ₛ ·)) (h.base.tens g.base).bound
    (fun _ _ _ => D.code_tens) (fun _ _ _ => D.tr_tens)
    fun hf _ _ hx hy => ((hx.mul (g.bound hf)).add ((h.bound hf).mul_tiny hy)).of_le'
      (fun _ => dist_nonneg) (fun _ => Cut.dist_tens_le ..)

open AC Bundle.Pose

theorem Sync.cross {U : ∀ i, f.Param G → (B i).Cut} {V : ∀ i, f.Param G → (C i).Cut}
    (h : D.Sync r f B U) (g : D.Sync r f C V) :
    D.Sync r f (fun i => B i ⊗ᵦ C i) (fun i z => (U i z).cross (V i z)) :=
  (h.tens g.base.top).sup (h.base.top.tens g)

variable {X Y : I → f.Param G → D.A.Bundle}
variable {P : ∀ i z, (B i).Pose (X i z)} {Q : ∀ i z, (C i).Pose (Y i z)}

theorem SyncPose.tens (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncPose r f (fun i z => (P i z).tens (Q i z)) := by
  have l : D.Sync r f (fun i => B i ⊗ᵦ C i) (fun i z => ((P i z).tens (Q i z)).lo) :=
    (hp.lo.cross hq.lo).congr fun _ _ => (Bundle.Pose.tens_lo ..).symm
  exact ⟨l, (l.sup (hp.hi.tens hq.hi)).congr fun _ _ => (Bundle.Pose.tens_hi ..).symm⟩

theorem SyncPre.tens {U V} (h : D.SyncPre r f P U) (g : D.SyncPre r f Q V)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncPre r f (fun i z => (P i z).tens (Q i z)) (fun i z => U i z ⊗ₛ V i z) :=
  ((hp.tens hq).lo.sup (h.sync.tens g.sync)).congr fun _ _ => (Bundle.Pose.pre_tens ..).symm

theorem SyncPre.cross {U V} (h : D.SyncPre r f P U) (g : D.SyncPre r f Q V)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) :
    D.SyncPre r f (fun i z => (P i z).tens (Q i z)) (fun i z => (U i z).cross (V i z)) :=
  (h.tens hq.pre_top hp hq).sup (hp.pre_top.tens g hp hq)

variable {E : I → D.A.Bundle} {Z : I → f.Param G → D.A.Bundle}
variable {R : ∀ i z, (E i).Pose (Z i z)}

theorem SyncCorr.tensRight {F} (h : D.SyncCorr r f P Q F)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) (hr : D.SyncPose r f R) :
    D.SyncCorr r f
      (fun i z => (P i z).tens (R i z))
      (fun i z => (Q i z).tens (R i z))
      (fun i z => (F i z).tensRight (Z i z).fiber) := by
  have c := h.syncPre.tens hr.pre_top (hp.prod hq) hr
  have m := c.map ((hp.tens hr).prod (hq.tens hr))
    (fun i => ((B i).prodTens (C i) (E i)).hom)
    (fun i z => (DescIso.prodTens (P i z) (Q i z) (R i z)).hom)
  exact m.congr fun i z => ((F i z).cut_tensRight (Z i z).fiber).symm

theorem SyncCorr.tensLeft {F} (h : D.SyncCorr r f P Q F)
    (hp : D.SyncPose r f P) (hq : D.SyncPose r f Q) (hr : D.SyncPose r f R) :
    D.SyncCorr r f
      (fun i z => (R i z).tens (P i z))
      (fun i z => (R i z).tens (Q i z))
      (fun i z => (F i z).tensLeft (Z i z).fiber) := by
  have c := hr.pre_top.tens h.syncPre hr (hp.prod hq)
  have m := c.map ((hr.tens hp).prod (hr.tens hq))
    (fun i => ((E i).tensProd (B i) (C i)).hom)
    (fun i z => (DescIso.tensProd (R i z) (P i z) (Q i z)).hom)
  exact m.congr fun i z => ((F i z).cut_tensLeft (Z i z).fiber).symm

end OAI.NumberTheory.BSD.Deck
