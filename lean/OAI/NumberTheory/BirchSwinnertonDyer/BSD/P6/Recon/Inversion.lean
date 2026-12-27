module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Reconstruction

/-!
# Reconstructing an inverse

A two-sided inverse criterion: it suffices to find, at each paid
pair, an inverse at that precision gap. The protocol compatibility
then comes for free.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}




namespace P6
open Motion
namespace Recon

variable {e : Epoch} {s : Finset ℝ} {b : Bgt I} {X Y : PCat (e.base s b)}
variable {L : ℝ} {c : Bgt J} {r : J → I} {h : b.Change c r}
  {p : Spend c} {d k : Rise c.u}


/-- At a depth pair d,k one finds an inverse to f, with the fee
of dropping from d to k. -/
def Turns (p : Spend b) (f : X ⟶ Y) (d k : Rise b.u) : Prop :=
  let z := p.atZone e s
  ∃ (hd : z.Stable d d f) (hk : z.Stable k k f) (u : z.obj Y d ⟶ z.obj X k),
    z.cut d d f hd.ok ≫ u = z.π X d k ∧
    u ≫ z.cut k k f hk.ok = z.π Y d k


lemma Turns.empty [IsEmpty I] {p : Spend b} {f : X ⟶ Y} {d k} :
    Turns p f d k := by
  have h (Z : PCat (e.base s b)) : (p.atZone e s).π Z d k = 0 := by
    change (p.atZone e s).cut d k (𝟙 Z) (Precision.ok_id _) = _
    exact (Precision.cut_congr (f := 𝟙 Z) (PCat.point_ext (fun i => isEmptyElim i))).trans (Precision.cut_zero ..)
  rw [show f = 0 from PCat.point_ext (fun i => isEmptyElim i)]
  exact ⟨Precision.stable_zero _,Precision.stable_zero _,0,by rw [comp_zero,h],by rw [zero_comp,h]⟩


structure TurnsAt (f : X ⟶ Y) (L : ℝ) : Prop where
  bulk : 1 ≤ L
  turns {J : Type} {c : Bgt J} {r : J → I} {h : b.Change c r}
    {p : Spend c} {d k : Rise c.u} (H : Paid L h p d k) :
    Turns p ((along e s h).map f) d k

namespace TurnsAt

variable {f : X ⟶ Y} (G : TurnsAt f L)

include G

lemma epi (p : Spend c)
    (hf : (p.atZone e s).Ok ((along e s h).map f)) (hk : ∀ j, L * b.rate (r j) ≤ k j) :
    Epi ((p.atZone e s).cut k k ((along e s h).map f) hf) := by
  obtain ⟨d,H⟩ := raise_for L h p k hk
  obtain ⟨_,_,u,_,hu⟩ := G.turns H
  have := Precision.π_epi (p.atZone e s) ((along e s h).obj Y) (H.le G.bulk)
  have : Epi (u ≫ (p.atZone e s).cut k k _ hf) := by rw [hu]; infer_instance
  exact epi_of_epi u _



lemma stable (p : Spend c) (hk : ∀ j, L * b.rate (r j) ≤ k j) :
    (p.atZone e s).Stable k k ((along e s h).map f) :=
  let ⟨_,H⟩ := raise_for L h p k hk
  let ⟨_,hk,_⟩ := G.turns H; hk

lemma high (H : Paid L h p d k) (j) : L * b.rate (r j) ≤ d j :=
  (H.high j).trans (Nat.cast_le.mpr (H.le G.bulk j))

def answer (H : Paid L h p d k) := (G.turns H).choose_spec.choose_spec.choose

lemma answer_spec (H : Paid L h p d k) :
    (p.atZone e s).cut d d ((along e s h).map f) (G.stable p (G.high H)).ok ≫ G.answer H =
      (p.atZone e s).π _ d k ∧
    G.answer H ≫ (p.atZone e s).cut k k ((along e s h).map f) (G.stable p (G.high H)).ok =
      (p.atZone e s).π _ d k :=
  (G.turns H).choose_spec.choose_spec.choose_spec


def oracle : Oracle Y X L where
  answer := G.answer
  step := by
    intro J K c r h p d k H c' p' r' g d' k' H' hd hk
    let z := p'.atZone e s
    let h' := h.trans g.budget
    let t := (along e s h').map f
    let D := d.pull r' g.budget.param
    let m := k.pull r' g.budget.param
    have hz : z.Stable D D t := G.stable p' (fun i => G.high H (r' i))
    let F := (g.prec e s).functor
    have pull : z.cut D D t hz.ok ≫ F.map (G.answer H) = z.π _ D m :=
      (F.map_comp _ _).symm.trans (congrArg F.map (G.answer_spec H).1)
    have := G.epi p' hz.ok (G.high H')
    rw [← cancel_epi (z.cut d' d' t hz.ok), ← Category.assoc, (G.answer_spec H').1,
      z.π_π _ hk, z.cut_π_assoc _ hd, ← hz.stable, Category.assoc]
    erw [pull,
      z.π_π _ (show m ≤ D from fun _ => H.le G.bulk _)]


omit G in
lemma detect {u : X ⟶ X}
    (ht : ∀ {J : Type} {c : Bgt J} {r : J → I} {h : b.Change c r}
      {p : Spend c} {d k : Rise c.u}, Paid L h p d k →
      ∃ hf, (p.atZone e s).cut d k ((along e s h).map u) hf = (p.atZone e s).π _ d k) :
    u = 𝟙 X := by
  apply PCat.point_ext
  intro i
  change (along e s (b.change_point i)).map u = (along e s (b.change_point i)).map (𝟙 X)
  obtain ⟨d,k,hd,hk,H⟩ := pay_more L (Trial.const b i) Trial.p Trial.low Trial.low
  exact Trial.detect hd hk (ht H).choose_spec

theorem inverse :
    ∃ g, f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ ∧ Del 0 g := by
  obtain ⟨g,hg⟩ := G.oracle.reconstruct G.bulk
  refine ⟨g,detect (L := L) (fun H => ?_),detect (L := L) (fun H => ?_),hg.del⟩
  · rw [Functor.map_comp]
    refine ⟨_, ((hg.stable H).cut_comp (G.stable _ (G.high H)).ok).trans ?_⟩
    rw [hg.cut H]
    exact (G.answer_spec H).1
  · rw [Functor.map_comp]
    refine ⟨_, ((G.stable _ H.high).cut_comp (hg.stable H).ok).trans ?_⟩
    rw [hg.cut H]
    exact (G.answer_spec H).2

end TurnsAt
end Recon
end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
