module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FPage
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FTensorGood

/-! # Filtered Künneth -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx

variable {K : Type} [Field K] {A B C : FCx K}

lemma H_cl (f : A.Hom C) {i} (x : A.X i) (hx : A.d i x = 0) :
    f.H i (A.cl x hx) = C.cl (f.f i x) (by rw [f.comm,hx,map_zero]) := rfl

lemma pair_cl (r : A.Pair B C) {i j n} (l : i+j=n)
    (x : A.cycles i) (y : B.cycles j) :
    r.H l (A.quotient i x) (B.quotient j y) =
      C.cl (r.pair l x.val y.val) (by
        rw [r.d_pair, show A.d _ _ = _ from x.2, show B.d _ _ = _ from y.2]; simp) := rfl

lemma proof (r : A.Pair B C) (k : r.desc.Good) (n) :
    ∃ e : (A.page.tensor B.page).X n ≃ₗ[K] C.H n,
      (∀ {i j} (l : i+j=n) (x : A.H i) (y : B.H j),
        e (A.page.pureT B.page l x y) = r.H l x y) ∧
      (C.flagH n).Maps ((A.page.tensor B.page).flag n) e.symm.toLinearMap := by
  let T := A.page.tensor B.page
  obtain ⟨f,hf⟩ := A.retract
  obtain ⟨g,hg⟩ := B.retract
  let z : T.Silent := A.silent.tensor B.silent
  let S := LinearEquiv.ofBijective _ (z.iso n)
  let U := LinearEquiv.ofBijective ((f.tensor g).H n)
    (tensor_qi _ _ (retract_qi hf) (retract_qi hg) n)
  let D := LinearEquiv.ofBijective (r.desc.H n) (k.cx n)
  refine ⟨S.trans (U.symm.trans D), ?_, ?_⟩
  · intro i j l x y
    obtain ⟨x,rfl⟩ := A.surj i x
    obtain ⟨y,rfl⟩ := B.surj j y
    let v := (A.purePair B).H l (A.quotient i x) (B.quotient j y)
    have eq : U v = S (A.page.pureT B.page l (A.quotient i x) (B.quotient j y)) := by
      change (f.tensor g).H n _ = T.cl _ _
      unfold v
      rw [pair_cl, H_cl]
      apply T.cx.cls_congr
      change (f.tensor g).f _ (A.pureT B l x.val y.val) = _
      rw [tensor_pure, hf, hg]
      rfl
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← eq, U.symm_apply_apply]
    change r.desc.H _ _ = _
    unfold v
    rw [pair_cl, H_cl, pair_cl]
    exact C.cx.cls_congr (r.desc_pure ..)
  · intro p x hx
    obtain ⟨v,hv,ev⟩ := k.lifts hx
    have hd : D.symm x = v := by rw [← show D v = x from ev, D.symm_apply_apply]
    change S.symm (U (D.symm x)) ∈ (T.flag n).F p
    rw [hd]
    obtain ⟨y,hy,ey⟩ : U v ∈ (T.flagH n).F p := (f.tensor g).mapsH n hv
    rw [← show S y.val = U v from ey, S.symm_apply_apply]
    exact hy

set_option backward.isDefEq.respectTransparency.types false in
public theorem Pair.kunneth (r : A.Pair B C) (k : r.desc.Good) :
    GMod.Kunneth r.H := by
  intro n
  obtain ⟨e, h, _⟩ := proof r k n
  have eq : GMod.lift (A := A.H) (B := B.H) (n := n) (fun {_ _} l => r.H l) = e.toLinearMap := by
    apply LinearMap.ext
    intro x
    induction x using GMod.tensor_induction with
    | zero => simp
    | add _ _ a b => rw [map_add, map_add, a, b]
    | tmul l x y => rw [GMod.lift_tmul]; exact (h l x y).symm
  rw [eq]
  exact e.bijective

set_option backward.isDefEq.respectTransparency.types false in
public theorem Pair.filtered (r : A.Pair B C) (k : r.desc.Good)
    {n p} (P : C.H n → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (pair : ∀ {i j} (l : i+j=n) {a b}, p ≤ a+b → ∀ x y,
      x ∈ (A.flagH i).F a → y ∈ (B.flagH j).F b → P (r.H l x y))
    {x} (hx : x ∈ (C.flagH n).F p) : P x := by
  obtain ⟨e,h,m⟩ := proof r k n
  suffices ∀ x ∈ ((A.page.tensor B.page).flag n).F p, ∀ c : K, P (c • e x) by
    simpa using this (e.symm x) (m hx) 1
  intro x hx
  change x ∈ T.span _ _ n p at hx
  induction hx using Submodule.span_induction with
  | zero => intro c; simpa using zero
  | add _ _ _ _ ih ik =>
    intro c
    rw [map_add, smul_add]; exact add _ _ (ih c) (ik c)
  | smul _ _ _ ih =>
    intro c
    rw [map_smul, smul_smul]; apply ih
  | mem _ h' =>
    obtain ⟨i,j,l,_,_,ab,x,hx,y,hy,rfl⟩ := h'
    intro c
    change P (c • e (A.page.pureT B.page l x y))
    rw [h, ← map_smul]
    exact pair l ab x _ hx (Submodule.smul_mem _ c hy)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx
