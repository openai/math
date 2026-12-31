module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Good
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TensorLim
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Prod
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Internal

/-! # Tensor products of good systems -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function CategoryTheory
open scoped TensorProduct

variable {ℓ : ℕ} {S : Site} {X Y : Spc}

namespace Sh

variable {F G : Sh S X}

private lemma tensor_framed {u : Y ⟶ X}
    (a : F.GroupFrame u) (b : G.GroupFrame u) :
    (F.tensor G).Framed u := by
  obtain ⟨M,_,e,he⟩ := a
  obtain ⟨N,_,d,hd⟩ := b
  let g p := TensorProduct.congr (e p).toIntLinearEquiv (d p).toIntLinearEquiv
  refine ⟨_,Tower.finite_tensor M N, fun z p => g p z, fun z => ?_,fun p => (g p).bijective⟩
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add]; exact (F.tensor G).add_mem hx hy
  | tmul x y => simp only [g,TensorProduct.congr_tmul]; exact (F.tmul G).mem (he x) (hd y)

lemma FinLisse.tensor (a : F.FinLisse) (b : G.FinLisse) :
    (F.tensor G).FinLisse := by
  refine finLisse_iff.mpr fun p => ?_
  obtain ⟨_,u,hu,t,q,rfl⟩ := a.frame_add p
  obtain ⟨_,v,hv,s,r,rfl⟩ := (b.pull u).frame_add q
  exact ⟨_,_,S.comp hv hu,tensor_framed (t.base v) s,r,rfl⟩

lemma Quiet.tensor {c : Beat S X} (a : F.Quiet ℓ c) (b : G.Quiet ℓ c) :
    (F.tensor G).Quiet ℓ c := by
  obtain ⟨n,h⟩ := a.tors
  refine ⟨a.lisse.tensor b.lisse, ⟨n,Killed.tensor h G⟩,fun p g hg => ?_⟩
  obtain ⟨i,hi⟩ := a.small p g hg
  obtain ⟨j,hj⟩ := b.small p g hg
  refine ⟨i+j,fun z => ?_⟩
  let r := g ^ (ℓ ^ (i+j))
  have rx x : r.map a.lisse x = x := by
    rw [show r = (g ^ (ℓ^i)) ^ (ℓ^j) by unfold r; rw [pow_add,pow_mul]]
    exact fixed_pow hi _ x
  have ry y : r.map b.lisse y = y := by
    rw [show r = (g ^ (ℓ^j)) ^ (ℓ^i) by unfold r; rw [add_comm,pow_add,pow_mul]]
    exact fixed_pow hj _ y
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,hx,hy]
  | tmul x y =>
    exact (r.pair a.lisse b.lisse _ (F.tmul G) x y).trans (by rw [rx,ry];rfl)

lemma Formation.tensor {I : Type*} {F G : I → Sh S X}
    (a : Formation ℓ F) (b : Formation ℓ G) :
    Formation ℓ (fun i => (F i).tensor (G i)) := by
  obtain ⟨u,t⟩ := a
  obtain ⟨v,s⟩ := b
  exact ⟨u.meet v, fun i => ((t i).meet_left _).tensor ((s i).meet_right _)⟩

lemma Controlled.tensor {I : Type*} {F G : I → Sh S X}
    (a : Controlled ℓ F) (b : Controlled ℓ G) :
    Controlled ℓ (fun i => (F i).tensor (G i)) :=
  (a.stratified.and b.stratified).mono (fun _ _ h => h.1.tensor h.2)

end Sh

namespace Adic

variable {A B : Adic ℓ S X}

lemma Lisse.tensor (a : A.Lisse) (b : B.Lisse) : (A.tensor B).Lisse :=
  fun n => (a n).tensor (b n)

lemma Lisse.prod (a : A.Lisse) (b : B.Lisse) : (A.prod B).Lisse :=
  fun n => (A.prod_ses B n).lisse (a n) (b n)

namespace Good

variable [Fact ℓ.Prime] (a : A.Good) (b : B.Good)
include a b

lemma prod : (A.prod B).Good := (A.prod_ses B).good a b

lemma tensor : (A.tensor B).Good where
  control := a.control.tensor b.control
  finite p := (A.isTensor B p).finiteLevels (a.finite p) (b.finite p)
  fg p := (A.isTensor B p).fg (a.finite p) (b.finite p) (a.fg p) (b.fg p)

lemma tensor_Q (p) : Bijective (TensorProduct.lift ((A.tmul B).pt p).Q) :=
  (A.isTensor B p).Q (a.finite p) (b.finite p) (a.fg p) (b.fg p)

end Good

end Adic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
