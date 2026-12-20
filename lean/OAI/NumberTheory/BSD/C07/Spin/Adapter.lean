module

public import OAI.NumberTheory.BSD.C07.Spin.Load
public import OAI.NumberTheory.BSD.C07.Spin.Visitor
public import OAI.NumberTheory.BSD.Cat.Neutral.Amp

/-!
# Adapting motions to visits

In the construction we use loads into an unrestricted arithmetic
system `U`. In the end we need a visit, through a trimmed system
`T`. Given this factorization of a load, we transport motions.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07


section
variable {C D : Stage} [C.Tensor] [D.Tensor] (N : D.Obj) (F : AddFun C D)

def mirror : (N.tensRight.comp F).NatIso (lift N F) where
  app X := braid (F.obj X) N
  naturality f := braid_nat (F.map f) N.id

private theorem mirror_sq (R S : D.Obj) :
    Sq ((R ⊗ₒ S).braid N).hom ((R.braid N).hom ⊗ₕ S.id)
      ((AddFun.Pairing.tensRight N).iso R S).hom
      ((AddFun.Pairing.tensLeft N).iso R S).hom := by
  constructor
  change _ ∘ₒ (((N.braid R).hom ⊗ₕ S.id) ∘ₒ
    (N.assoc R S).symm.hom ∘ₒ ((R ⊗ₒ S).braid N).hom) = _
  rw [Hom.tens_comp_tens_assoc, braid_braid, Hom.id_comp, id_tens_id, Hom.id_comp]
  rfl

theorem mirror_over [F.Monoidal] :
    Over (mirror N F) (.refl _)
      ((AddFun.Pairing.tensRight N).comp F.pairing) (liftPair N F) :=
  fun X Y => (braid_sq (F.tensIso X Y).hom N.id).horiz (mirror_sq N _ _)

end

private theorem whisker_refl {C D E : Stage} (F : AddFun C D) (G : AddFun D E) :
    (AddFun.NatIso.refl F).whiskerLeft G = .refl _ := by
  apply AddFun.NatIso.ext
  funext X
  ext x : 1
  exact DFunLike.congr_fun (G.map_id (F.obj X)) x

namespace Visit

variable {S T U : ArithSys} (V : Visit S T U) {K : U.A.N.Obj}

def load (K : U.A.N.Obj) : Load S U :=
  ⟨V.inc.comp V.ext, K⟩

def toLoad (k : V.inc.F.N.obj V.J ≅ₒ K) : V.g.NatIso (V.load K).g :=
  let R := T.A.nG.obj V.J
  let e₁ := (mirror R V.ext.F.G).whiskerLeft V.inc.F.G
  let e₂ := slide V.inc.F.G R V.ext.F.G
  (e₁.trans e₂).trans (liftIso (U.A.nG.mapIso k) (.refl (V.inc.F.G.comp V.ext.F.G)))

theorem toLoad_over (k : V.inc.F.N.obj V.J ≅ₒ K) :
    Over (V.toLoad k) (.refl _) V.passPair (V.load K).pair := by
  let R := T.A.nG.obj V.J
  have h := (mirror_over R V.ext.F.G).post V.inc.F.G.pairing
  rw [whisker_refl] at h
  exact (h.trans (slide_over V.inc.F.G R V.ext.F.G)).trans
    (liftIso_over (U.A.nG.mapIso k) (.refl (V.inc.F.G.comp V.ext.F.G))
      (AddFun.TCompatible.refl _))

local instance : V.map.PresNeutral := by unfold map; infer_instance

private theorem mirror_written (X : S.A.N.Obj) :
    Written T.A.nG (V.map.N.obj X) (V.J ⊗ₒ V.ext.F.N.obj X)
      ((V.ext.F.G.obj (S.A.nG.obj X)).braid (T.A.nG.obj V.J)).hom := by
  have aux (Y : T.A.N.Obj) :
      Written T.A.nG ((T.A.nb V.J).tensRight.N.obj Y) (Y ⊗ₒ V.J)
        (T.A.nG.obj Y ⊗ₒ T.A.nG.obj V.J).id :=
    ⟨_, congrArg Iso.hom (T.A.nG_nTensRight V.J Y)⟩
  exact ((Written.braid (V.ext.F.N.obj X) V.J).comp (aux _)).comp
    (Written.comp_source (T.A.nb V.J).tensRight V.ext.F.toMap X)

private theorem toLoad_written (k : V.inc.F.N.obj V.J ≅ₒ K) (X : S.A.N.Obj) :
    Written U.A.nG (V.inc.F.N.obj (V.map.N.obj X)) ((V.load K).n.obj X)
      ((V.toLoad k).app (S.A.nG.obj X)).hom := by
  have hk : Written U.A.nG (V.inc.F.N.obj V.J) K (U.A.nG.map k.hom) := ⟨_,rfl⟩
  exact (hk.tens (Written.comp_target V.inc.F.toMap V.ext.F.toMap X)).comp
    ((Written.tensIso V.inc.F.toMap V.J (V.ext.F.N.obj X)).comp
      ((V.mirror_written X).through V.inc.F.toMap))

local instance : V.g.LExact := by unfold g; infer_instance
local instance : V.g.RExact := by unfold g; infer_instance

private theorem adapter_linear : V.g.Linear S.k.G.toScalars U.k.G.toScalars :=
  V.inc.linear.G.comp ((T.k.G.tensRight_linear _).comp V.ext.linear.G)

private theorem integral_to_n
    {E : Geo} {p : Set ℚ} {B : ℚ → S.A.Bundle}
    (neutral : ∀ d, (B d).Neutral) {v : GVoice (fun d => (B d).fiber)}
    (op : ∀ d ∈ p, ∀ d' ∈ p, ∀ s ∈ marks E (x.w (d'-d)),
      ∃ f : B d ⟶ᵦ B d', f.fiber = v.op d d' s)
    (gate : ∀ A, ∀ d ∈ p, ∃ f : B d ⟶ᵦ B d, f.fiber = v.gate A d) :
    IntegralVoice E p S.A.nG (fun d => (B d).nobj (neutral d)) v where
  op {d d' _} hd hd' hs :=
    let ⟨f,hf⟩ := op d hd d' hd' _ hs
    ⟨f.nhom (neutral d) (neutral d'), hf⟩
  gate A d hd :=
    let ⟨f,hf⟩ := gate A d hd
    ⟨f.nhom (neutral d) (neutral d), hf⟩

variable [V.inc.F.N.Full]

private theorem descend {X Y : S.A.N.Obj} {f}
    (h : Written U.A.nG (V.inc.F.N.obj (V.map.N.obj X))
      (V.inc.F.N.obj (V.map.N.obj Y)) f) :
    ∃ g : V.map.bundle (S.A.nb X) ⟶ᵦ V.map.bundle (S.A.nb Y),
      V.inc.F.G.map g.fiber = f := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨i,rfl⟩ := V.inc.F.N.surjective_map g
  exact ⟨T.A.nbMap i, rfl⟩

/-- If the last extension of a visit is full on neutrals, motions
with the corresponding load give motions for the visit. -/
theorem good_of_load [MarkAPI] (k : V.inc.F.N.obj V.J ≅ₒ K) {E : Geo} {m}
    (hm : (V.load K).Standard E m) :
    V.Good E (m.rebase (V.toLoad k).symm) where
  valid := hm.valid.rebase _
  passenger := Motion.Passenger.rebase hm.passenger (Over.symm (V.toLoad_over k))
  duet := (hm.valid.rebase _).first V.adapter_linear
  integral B neutral _ v hv op gate d hd d' hd' _ hs := by
    let X (d) := (B d).nobj (neutral d)
    have hi := integral_to_n neutral op gate
    have hw := hm.integral hv hi hd hd' hs
    exact V.descend ((V.toLoad_written k (X d')).inv.comp
      (hw.comp (V.toLoad_written k (X d)).inv.inv))

end Visit
end OAI.NumberTheory.BSD.Spin
