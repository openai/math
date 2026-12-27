module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BaseCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low

/-! # Cone transgression and monodromy -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory


open unitInterval Sing

private lemma primitive {B : Type} [TopologicalSpace B] {x : B} (p : Path x x)
    {a} (da : (Co B ℚ).Deg 1 a) (ha : (Co B ℚ).Cycle a) :
    ∃ z : Co I ℚ, (Co I ℚ).d z = Sing.pull p.continuous ℚ a ∧
      atPt 0 z = 0 ∧ atPt 1 z = evalLoop (.mk p) ((Co B ℚ).cl a ha) := by
  obtain ⟨z,hz⟩ := (DG.cl_eq_zero ((Sing.pull p.continuous ℚ).cycle ha)).mp
    ((Betti_single_contractible (X:=I) (M:=ℚ)).vanishes (by decide : (1:ℤ) ≠ 0)
      (((Sing.pull p.continuous ℚ).deg₀ da).cl _))
  have e : (PathSys.unitPath.push p.continuous).cast p.source.symm p.target.symm = .mk p := rfl
  refine ⟨z - cnst I ℚ (atPt 0 z), ?_, ?_, ?_⟩
  · rw [map_sub, hz, (cycle_cnst ..).eq, sub_zero]
  · rw [map_sub, atPt_cnst, sub_self]
  · rw [map_sub, atPt_cnst, ← e]
    exact (evalLoop_of_pull p.continuous p.source p.target _ ha hz).symm

namespace Dia
variable {R : Type} [CommRing R] {B : Type} [TopologicalSpace B]
variable (D : Dia (QP R)) (τ : Param R B)

private lemma eval_inc {C : Type} [TopologicalSpace C] {g : C → B}
    (hg : Continuous g) (t : C) (x : B) (h : x = g t) (c) :
    (D.ptIncl' (τ.pull g hg) t (congrArg τ h)).eval (Sing ℚ)
        ((D.pullTotal τ g hg).eval (Sing ℚ) c) =
      (D.ptIncl τ x).eval (Sing ℚ) c := by
  subst x
  rw [ptIncl'_rfl, ← DG.Hom.composeRight_apply, ← Hom.eval_post, ptIncl_pullTotal]

private lemma restriction_cycle {a} (da : (Co B ℚ).Deg 1 a)
    {c u : (D.total τ).eval (Sing ℚ)}
    (h : ((D.total τ).eval (Sing ℚ)).d c = - D.basePairCo τ a u) (x) :
    ((D.pt (τ x)).eval (Sing ℚ)).Cycle ((D.ptIncl τ x).eval (Sing ℚ) c) := by
  unfold DG.Cycle
  have z : atPt x a = 0 := by
    simpa only [da.part, ↓reduceIte, Int.reduceEq] using atPt_part x 1 a
  rw [DG.Hom.d_apply₀, h, map_neg, ptIncl_basePairCo, z, zero_smul, neg_zero]

private lemma eval_loop (ht : D.Threaded τ)
    {a} (da : (Co B ℚ).Deg 1 a) (ca : (Co B ℚ).Cycle a)
    {c u : (D.total τ).eval (Sing ℚ)}
    (cu : ((D.total τ).eval (Sing ℚ)).Cycle u)
    (h : ((D.total τ).eval (Sing ℚ)).d c = - D.basePairCo τ a u)
    {x} (p : Path x x) :
    let w := ((D.pt (τ x)).eval (Sing ℚ)).cl _ (restriction_cycle D τ da h x)
    D.motion τ ℚ p w = w +
      evalLoop (.mk p) ((Co B ℚ).cl a ca) •
        D.toFiber τ ℚ x (((D.total τ).eval (Sing ℚ)).cl u cu) := by
  intro w
  obtain ⟨z,dz,hz0,hz1⟩ := primitive p da ca
  let ρ := τ.pull p p.continuous
  let f := (D.pullTotal τ p p.continuous).eval (Sing ℚ)
  let t := f c + D.basePairCo ρ z (f u)
  have ct : ((D.total ρ).eval (Sing ℚ)).Cycle t := by
    unfold DG.Cycle t f
    rw [map_add, DG.Pair.d_apply, DG.Hom.d_apply₀, DG.Hom.d_apply₀, cu.eq, h,
      map_neg, pullTotal_basePairCo, dz, map_zero, map_zero, add_zero, neg_add_cancel]
  let k := ((D.total ρ).eval (Sing ℚ)).cl t ct

  have aux (i : I) (e : x = p i) :
      D.toFiber' ρ ℚ i (congrArg τ e) k =
        w + atPt i z • D.toFiber τ ℚ x (((D.total τ).eval (Sing ℚ)).cl u cu) := by
    dsimp only [toFiber',toFiber,Hom.B,k,w]
    rw [Hom.ev_cl, Hom.ev_cl, ← DG.cl_smul, ← DG.cl_add]
    apply DG.cl_congr
    dsimp only [t,f,ρ]
    rw [map_add, ptIncl'_basePairCo, eval_inc D τ p.continuous i x e, eval_inc D τ p.continuous i x e]
  have eq := ht.motion_left ℚ p k
  rw [aux 0 p.source.symm, aux 1 p.target.symm, hz0,hz1,zero_smul,add_zero] at eq
  exact eq

private lemma cone_cochain {K D E : Dia TopCat.{0}} {f : D ⟶ᵈ E} (b : ConeView f K)
    {w} (hw : (E.eval (Sing ℚ)).Cycle w) {u} (hu : (D.eval (Sing ℚ)).Cycle u)
    (h : f.B ℚ ((E.eval (Sing ℚ)).cl w hw) = (D.eval (Sing ℚ)).cl u hu) :
    ∃ c : K.eval (Sing ℚ), b.ι.eval (Sing ℚ) c = w ∧
      (K.eval (Sing ℚ)).d c = b.π.eval (Sing ℚ) u := by
  rw [Hom.B, Hom.ev_cl, DG.cl_eq] at h
  obtain ⟨z,hz⟩ := h
  refine ⟨b.fromFiber (Sing ℚ) (w,z), b.ι_fromFiber .., ?_⟩
  rw [DG.Hom.d_apply₀, ← b.fromFiber_fiberIn]
  refine congrArg (b.fromFiber (Sing ℚ)) (Prod.ext hw ?_)
  change f.eval (Sing ℚ) w - (D.eval (Sing ℚ)).d z = u
  rw [hz, sub_sub_cancel]

variable {D} {K E : Dia (QP R)}

private lemma total_basePairCo {i} (f : D.Hom E i) (a u) :
    (f.total τ).eval (Sing ℚ) (E.basePairCo τ a u) =
      D.basePairCo τ ((Co B ℚ).par i a) ((f.total τ).eval (Sing ℚ) u) :=
  (land_map (QP.paramProj τ) f).cAct a u


/--
Monodromy reading of a base-cup relation on a cone.

If `w` on the total `E` pulls to a base cup `α ∪ z` with
`α` of degree one, then on the fiber at `x` we can lift `w|`
to a cone class which transforms by adding
`evalLoop α • δ(z|)`.

At cochain level, choose representatives `a,d` of `α,z`.
On the cone total, obtain `c` restricting to a representative of
`w`, with differential `δ(a ∪ d) = -a ∪ δd` (here `δ` is
the degree-`+1` cone map). Thus restricting `c` to any fiber gives
a cocycle. Over a loop viewed as an interval, use a primitive of
the pullback of `a`, normalized at the initial point; thus we can
modify the pulled `c` by a base cup to make it a cocycle there.
The resulting two endpoint values then correspond by transport.
-/
theorem ConeView.eval_motion {f : D ⟶ᵈ E} (b : ConeView f K)
    (ht : K.Threaded τ) {α} (da : (Betti B ℚ).Deg 1 α)
    {w z} (h : (f.total τ).B ℚ w = D.baseCup τ α z) (x) :
    ∃ v, (b.ι.pt (τ x)).B ℚ v = E.toFiber τ ℚ x w ∧
      ∀ p : Path x x, K.motion τ ℚ p v =
        v + evalLoop (.mk p) α • (b.π.pt (τ x)).B ℚ (D.toFiber τ ℚ x z) := by
  obtain ⟨a,ca,da',rfl⟩ := da.exists_cl
  obtain ⟨w,cw,rfl⟩ := ((E.total τ).eval (Sing ℚ)).exists_cl w

  obtain ⟨d,cd,rfl⟩ := ((D.total τ).eval (Sing ℚ)).exists_cl z
  rw [baseCup_cl] at h
  obtain ⟨c,r,dc⟩ := cone_cochain (b.map (QP.totalFunctor τ)) cw _ h
  change ((K.total τ).eval (Sing ℚ)).d c =
    (b.π.total τ).eval (Sing ℚ) (D.basePairCo τ a d) at dc
  have pa : (Co B ℚ).par 1 a = -a := by simp [da'.par]
  rw [total_basePairCo, pa] at dc
  have dh : ((K.total τ).eval (Sing ℚ)).d c =
      - K.basePairCo τ a ((b.π.total τ).eval (Sing ℚ) d) := by
    rw [dc, map_neg]; rfl
  refine ⟨((K.pt (τ x)).eval (Sing ℚ)).cl _ (restriction_cycle K τ da' dh x), ?_, ?_⟩
  · unfold Dia.toFiber Hom.B
    rw [Hom.ev_cl, Hom.ev_cl]
    apply DG.cl_congr
    have p := congrArg (fun g : (E.pt (τ x)) ⟶ᵈ (K.total τ) => g.eval (Sing ℚ) c)
      (ptIncl_natural b.ι τ x)
    rw [Hom.eval_post, Hom.eval_pre, DG.Hom.composeRight_apply, DG.Hom.composeLeft_apply] at p
    rw [p]
    exact congrArg _ r
  · intro p
    refine (eval_loop K τ ht da' ca ((b.π.total τ).eval (Sing ℚ) |>.cycle cd)
      dh p).trans ?_
    rw [toFiber_natural, Hom.B, Hom.ev_cl (b.π.total τ)]

theorem ConeView.eval_motion_deg {f : D ⟶ᵈ E} (b : ConeView f K)
    (ht : K.Threaded τ) {α} (da : (Betti B ℚ).Deg 1 α) {i}
    {w} (dw : ((E.total τ).B ℚ).Deg (i+1) w)
    {z} (dz : ((D.total τ).B ℚ).Deg i z)
    (h : (f.total τ).B ℚ w = D.baseCup τ α z) (x) :
    ∃ v, ((K.pt (τ x)).B ℚ).Deg (i+1) v ∧
      (b.ι.pt (τ x)).B ℚ v = E.toFiber τ ℚ x w ∧
      ∀ p : Path x x, K.motion τ ℚ p v =
        v + evalLoop (.mk p) α • (b.π.pt (τ x)).B ℚ (D.toFiber τ ℚ x z) := by
  obtain ⟨v,hv,m⟩ := b.eval_motion τ ht da h x
  refine ⟨((K.pt (τ x)).B ℚ).part (i+1) v, DG.deg_part .., ?_, ?_⟩
  · rw [← DG.Hom.part_apply₀, hv, ((E.toFiber τ ℚ x).deg₀ dw).part, _root_.ite_eq_left rfl]
  · intro p
    rw [← DG.Hom.part_apply₀, m p, map_add,
      ((((b.π.pt (τ x)).B ℚ).deg ((D.toFiber τ ℚ x).deg₀ dz)).smul (evalLoop (.mk p) α)).part,
      _root_.ite_eq_left rfl]

end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
