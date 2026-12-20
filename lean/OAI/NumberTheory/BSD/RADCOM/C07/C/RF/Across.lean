module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Hom
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Trans

/-!
# Voter transports across two evaluations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot.Voter
open Sheet Arr

variable {T : Tower} {N M L G : Sheet} {r : Recipe}

def eval (v : Voter T N r) (F : N.Map M) : Voter T M r :=
  ⟨v.pen.push F, fun j i d => F.arr (v.proj j i d)⟩

theorem Valid.eval [N.Linear KB] [M.Linear KB] {v : Voter T N r} (hv : v.Valid)
    (F : N.Map M) [F.Total] [F.ExactOn] [F.Linear KB] :
    (v.eval F).Valid where
  toFine := hv.toFine.pushT F
  supp := hv.supp
  dom := hv.dom
  hom j i := (hv.hom j i).pushT F
  part j _ hd := by
    obtain ⟨p, h⟩ := hv.part j hd
    exact ⟨p.post (F.mapEnd (by wt)), fun i => congrArg F.arr (h i)⟩

structure Across (v : Voter T N r) (w : Voter T M r)
    (η : N.Map G) (ζ : M.Map G) (f : HMat ℕ → G.Arr) : Prop
    extends (v.pen.push η).HomOn (w.pen.push ζ) f (widths r.x) where
  commute (j i) {d} (hd : d ∈ widths r.x) :
    ζ.arr (w.proj j i d) ⊚ f d = f d ⊚ η.arr (v.proj j i d)

variable {v : Voter T N r} {w : Voter T M r} {z : Voter T L r}
  {η : N.Map G} {ζ : M.Map G} {θ : L.Map G} {f g : HMat ℕ → G.Arr}

theorem Across.comp (hg : w.Across z ζ θ g) (hf : v.Across w η ζ f) :
    v.Across z η θ (fun d => g d ⊚ f d) where
  toHomOn := hg.toHomOn.comp hf.toHomOn
  commute j i _ hd := by
    rw [← comp_assoc, hg.commute j i hd, comp_assoc, hf.commute j i hd, comp_assoc]

section
variable [N.Linear KB]

theorem Valid.mem (hv : v.Valid) {d} (hd : d ∈ widths r.x) :
    d ∈ v.pen.dom := hv.dom.symm ▸ hd

theorem Across.hom {v' : Voter T N r} (hf : v.Across v' η η f)
    (hv : v.Valid) :
    v.Hom v' η f where
  hom := hf.toHomOn.hom <| Set.inter_subset_left.trans hv.dom.subset
  commute j i _ hd := hf.commute j i (hv.dom.subset hd)

theorem Hom.across {v' : Voter T N r} (hf : v.Hom v' η f)
    (hv : v.Valid) (hv' : v'.Valid) :
    v.Across v' η η f where
  toHomOn := hf.hom.mono fun _ hd => ⟨hv.mem hd, hv'.mem hd⟩
  commute j i _ hd := hf.commute j i (hv.mem hd)

theorem Valid.proj_on (hv : v.Valid) (j i) {d} (hd : d ∈ widths r.x) :
    v.proj j i d :ₒ v.pen.obj d ⟶ v.pen.obj d :=
  (hv.hom j i).on ⟨hv.mem hd, hv.mem hd⟩

theorem Valid.across_trans (hv : v.Valid) {η' : N.Map G} [η.Total]
    (t : η.Trans η') :
    v.Across v η η' (fun d => t.app (v.pen.obj d)) where
  on _ := t.on _
  natural _ _ _ := t.natural_on (v.pen.map_on ..) (by wt) (by wt)
  commute j i _ hd := t.natural_on (hv.proj_on j i hd) (by wt) (by wt)

theorem Across.symm [M.Linear KB] (hf : v.Across w η ζ f)
    (hi : ∀ d ∈ widths r.x, (f d).Iso)
    (hv : v.Valid) (hw : w.Valid) :
    w.Across v ζ η (fun d => (f d).inv) where
  toHomOn := Pen.IsoOn.symm ⟨hf.toHomOn, hi _⟩ |>.toHomOn
  commute j i d hd := by
    have on : f d :ₒ η.ob (v.pen.obj d) ⟶ ζ.ob (w.pen.obj d) := hf.on hd
    have := hv.proj_on j i hd
    have := hw.proj_on j i hd
    apply (hi d hd).epi.cancel (by wt) (by wt)
    rwₒ [comp_assoc, (hi d hd).inv_comp, comp_id,
      comp_assoc, hf.commute j i hd, ← comp_assoc, (hi d hd).inv_comp, id_comp]

end

end OAI.NumberTheory.BSD.RADCOM.Rot.Voter
