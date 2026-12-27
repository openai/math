module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division.Rim

/-!
Tracking corresponding patches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open scoped BSD.Common.Analytic
open Propagation Module

variable {T : Tower} {G : GS ℚ} {ι : Type} [Fintype ι]
  {S U V : DivTable T} {D : Division T G} {b : Module.Basis ι ℤ G.betti}
  {σ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ} {n : ℕ+}


def Grid.period (A : D.Grid b σ U n) (a : U.Index n) :=
  b.equivFun.symm fun i => (A.label a i : ℤ)

lemma Grid.phase_period (A : D.Grid b σ U n) (a : U.Index n) :
    phase G n (A.offset a.base + (A.period a).val) = G.mapPts σ (D.divPoint a) := by
  rw [period, period_eq_nat]; exact A.label_spec a

variable {C : Scene T} [G.IsSemiAV]
  {N : C.Mark U} {M : C.Mark S} {A : C.Access σ.toRingHom}

def Guides (c : Compass D C) (A : C.Access σ.toRingHom) : Prop :=
  ∀ y, G.expOver ℂ (c.log y) = D.aim σ.toRingHom (A.π y)

variable {c : Compass D C}

lemma stamp (hc : Guides c A) (hm : A.Visits M)
    (b : Basis ι ℤ G.betti) (n : ℕ+) :
    ∃ X : D.Grid b σ S n, X.offset = fun x => c.log (M.d x 0) := by
  refine D.exists_grid b (onto_exp G) σ n _ (fun x => ?_)
  rw [hc,hm]
  exact aimed D x

lemma track (hc : Guides c A) (hm : A.Visits M) (hn : A.Visits N)
    {X : D.Grid b σ S n} (hx : X.offset = fun x => c.log (M.d x 0))
    {Y : D.Grid b σ U n} {B : ℝ} (hy : Y.Bounded B)
    {H : ℕ} (hs : c.Size b N B H) (a : U.Index n) :
    ∃ g, A.Lift g ∧ g (N.d a.base 0) = (T.X n).map σ.toRingHom rfl a.pt ∧
      ∀ l : C.Word, ∀ x : S.Index n,
        g (C.act l (M.d x.base 0)) = (T.X n).map σ.toRingHom rfl x.pt →
        ∀ (q r : ℕ), 0 < q → (l.length+1)*H ≤ r → x ∉ X.edge q r →
          (fun i => X.label x i / q) = (fun i => Y.label a i / q) := by
  let z := N.d a.base 0
  have hp : G.expOver ℂ (c.log z) = G.mapPts σ (D.target a.base) :=
    (hc z).trans ((congrArg _ (hn _)).trans (aimed _ _))
  let d : G.betti := ⟨Y.offset a.base - c.log z, by
    rw [G.mem_betti,map_sub,Y.on_base,hp,sub_self]⟩
  have de : d.val + c.log z = Y.offset a.base := sub_add_cancel _ _
  have db := hs.diff a.base d (by rw [de]; exact hy _)
  let v := Y.period a + d
  let f y := phase G n (c.log y + v.val)
  have hf : Continuous f := (phase_cont n).comp (c.cont.add continuous_const)
  obtain ⟨g,hg,he⟩ := avatar A hf (n:=n) (D:=D) (fun y => by
    rw [nsmul_phase,map_add,(G.mem_betti _).mp v.prop,add_zero,hc])
  refine ⟨g,hg,(he U a z (hn _)).mpr ?_,fun l x hex q r hq hr hm' => ?_⟩
  · rw [← Y.phase_period]
    exact congrArg (phase G n) (show Y.offset _ + _ = c.log z + ((Y.period a).val + d.val)
      by rw [← de]; abel)
  have ht := (he S x _ ((A.act l _).trans (hm _))).mp hex
  obtain ⟨w,hw,wb⟩ := hs.shift l
  have hl : phase G n (X.period x) = phase G n ((w+v : G.betti).val) := by
    unfold f at ht
    rw [← X.phase_period,hx,hw,add_comm w.val,add_assoc,map_add,map_add] at ht
    exact add_left_cancel ht
  ext i
  have h := (phase_eq_repr b n _ _).mp hl i
  unfold v Grid.period at h
  rw [map_add,map_add,Pi.add_apply,Pi.add_apply,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
  refine rim_stable hq (a:=X.slot x i) (c:=Y.slot a i) (r:=r) (fun h' => hm' ⟨i,h'⟩)
    (z:= -(b.equivFun w i + b.equivFun d i)) ?_ ?_
  · rw [abs_neg]
    refine (abs_add_le ..).trans ((add_le_add (wb i) (db i)).trans ?_)
    rw [← add_one_mul]
    exact_mod_cast hr
  · exact (h.add_right _).trans (congrArg (· % ((n:ℕ):ℤ)) (by simp [Grid.slot]; abel))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division
