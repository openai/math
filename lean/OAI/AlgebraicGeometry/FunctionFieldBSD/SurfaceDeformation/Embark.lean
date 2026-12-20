module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Passage
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Pair

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

variable {k : Type} [Field k] {d : ℕ} {B : Base k}

lemma boundary_pre {X Y : Scheme} {F : BFlag X} {G : BFlag Y} {f : Y ⟶ X}
    (h : G.x = f.rawMap F.x) :
    f ⁻¹' F.pair.boundary = G.pair.boundary := by
  ext y
  rw [Set.mem_preimage,F.boundary_iff,G.boundary_iff,h,Scheme.Hom.rawMap_apply,isUnit_map_iff]

namespace Hull

variable {M : Family B.S d} {U : B.S.Opens} {p : B.Place}
  {c : Passage U p} {δ : Gauge c.C.S} (L : Hull M c.C c.r δ)

lemma embark [EtIntegralBC.{0}] {n : ℕ}
    (good : δ.good = c.W)
    (e : Echo n (L.F.ι 1) (L.π ⁻¹' (δ.good : Set c.C.S)ᶜ))
    (trans : c.Extends (P := M.F.pair) M.s n)
    {P : Panel k d} (f : P.X ⟶ L.X)
    (sq : IsPullback f P.π L.π c.point.o)
    (flag : L.F.pull f = P.F) :
    Function.Surjective ((BFlag.mapPair flag).pull (ZMod n) 2) := by
  let j := pullback.fst L.π c.W.ι
  let q := pullback.snd L.π c.W.ι
  have pb : IsPullback j q L.π c.W.ι := .of_hasPullback ..
  let G := L.F.pull j
  let u : G.pair.Hom L.F.pair := BFlag.mapPair (show L.F.pull j = G by rfl)
  obtain ⟨a,aj,w⟩ := pb.exists_lift f (P.π ≫ c.mark) (by rw [Category.assoc]; exact sq.w)
  have ha : G.pull a = P.F := by rw [show G = _ from rfl, ← BFlag.pull_comp,aj,flag]
  let v := BFlag.mapPair ha
  have e' : BFlag.mapPair flag = v.trans u := Et.SchPair.Hom.ext aj.symm
  rw [e',Et.SchPair.Hom.pull_trans]
  refine Function.Surjective.comp (f := u.pull (ZMod n) 2) (g := v.pull (ZMod n) 2) ?_ ?_
  · have gd : δ.pull c.W.ι = 1 := (δ.pull_eq_one _).mpr (fun z => by rw [good]; exact z.prop)
    have gj := L.paint j (by rw [pb.w,Gauge.pull_comp,gd,Gauge.pull_one])
    refine trans q (j ≫ L.f) (L.fiber gd pb) (boundary_pre gj.x) P.π v ?_ ?_
    · exact .of_right (by change IsPullback (a ≫ j) ..; rw [aj]; exact sq) w pb
    · exact boundary_pre (congrArg BFlag.x ha.symm)
  · have : IsOpenImmersion u.map := (inferInstance : IsOpenImmersion (pullback.fst L.π c.W.ι))
    refine (Echo.pair u rfl rfl
      (BFlag.isPullback_mapD (show L.F.pull j = G by rfl) 1) ?_ e 2).surjective
    change Set.range j = _
    rw [Echo.pb_range pb,c.W.range_ι,good,Set.preimage_compl,compl_compl]

end Hull
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
