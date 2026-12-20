module

public import OAI.NumberTheory.BSD.C11.E.Site.Defs
public import OAI.NumberTheory.BSD.C11.E.Site.Badge
public import OAI.NumberTheory.BSD.C11.C.Inputs.Power

/-!
# Site-evaluation realization spec
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom ShaFiniteness Stage Obj

variable {C : Stage} {W : C.Obj} {ι : Type} [Fintype ι]

open scoped AuxFast

namespace SiteEval

variable {I : Type}

/-- Realization as a gauge: preserve goodness and badges and give a section
interpretation of path-test evaluations. -/
structure Realize (S : SiteEval W ι I) (G : Gauge W ι) : Prop where
  good (k : C.Scalars Kalg) : S.Good k → G.Good k
  badged (p : W.End → Prop) : S.Badged p → G.Badged p
  read (t : ι → Tors) (w : ι → ℤ) (H : Line M.sp)
    (d : ℤ) (hd : 0 < d) (hH : Deg' H d)
    (x : G.F.on (testVB t w H)) :
    ∃ (n : ℕ) (s : Fin n → Tors → I → Kalg) (z : Fin n → W),
      (∀ j i, (fun r => s j r i) ∈
        Γ (pair (track t w) (.const ((pow ι).pt (S.y i))) + H)) ∧
      ∀ r, (S.u (walk t w r)).symm (G.read t w H r x) =
        ∑ j, S.g.act (s j r) (z j)


/-- Realization of site-evaluation gauges compatibly with tensor powers. -/
class Construction : Prop where
  realize {C : Stage} [C.Tensor] {W : C.Obj} {ι I : Type} [Fintype ι]
    (S : SiteEval W ι I) :
    ∃ G, S.Realize G ∧
      ∀ {J I' : Type} [Fintype J] (T : SiteEval (tensor (fun _ : J => W)) (J × ι) I')
        {proj : J → I' → I}, S.Power T proj → ∃ H, T.Realize H ∧ Nonempty (G.Power H)

end SiteEval
end OAI.NumberTheory.BSD.C11
