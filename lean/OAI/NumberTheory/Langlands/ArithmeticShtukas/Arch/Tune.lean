module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Peg

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open DG LatticeModifications Emission PIT Supply Filter
open scoped Ac

/-! Row-clearance criterion for air PEG speech. -/

open _root_.CategoryTheory
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {L : Type} {D : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}

@[expose] def Rest (x : Years K S) : Note x where
  voice _ := aid _
  supported i := (x i).bench.s.supports_aid ..

/-- Qualification for yearly notes to match through an air projector. -/
@[expose] def Tune (k : Shift x b y) (F : Face) (m : S.Records) (n : T.Records)
    (a : Note x) (d : Note y) :=
  let s := (k.projector F m n).scope
  ∀ᶠ i in U.f, ∀ h : s.good i,
    (s.foot i h).lens.Rel ((s.foot i h).src.cross (tUnit K))
      ((s.foot i h).src.cross (tUnit K)) (a.voice i) d.voice

variable {F : Face} {m : S.Records} {n : T.Records} {a : Note x} {d : Note y}

set_option backward.isDefEq.respectTransparency.types false in
private def sale (h : Tune k F m n a d) :
    (k.projector F m n).Sale (stroke x U F m a.voice (a.close U)) where
  peg := (Rest y).voice
  legal := legal_stroke y V F n _ ((Rest y).close V)
  num := stroke y V F n _ (d.close V)
  sail := by
    refine Scope.Peg.pure (S := (k.projector F m n).scope)
      (c := (one I K).atom) (f := a.voice) (p := (Rest y).voice) (g := d.voice) ?_
    refine h.mono fun i e w => ?_
    refine Foot.Peg.congr (p := (Rest y).voice) (g := d.voice) ?_ ?_ ?_
    · exact Lens.Rel.sail (e w)
    · filter_upwards [b.back i] with j hj
      subst i
      simp
    · filter_upwards [b.back i] with j hj
      subst i
      simp

theorem AirPeg.tuned {c : Seal.Mode} (p : AirPeg k c F m n)
    (rest : chant y V c F n (Rest y) = 𝟙 _) (h : Tune k F m n a d) :
    ((bareDepot K c).emit k F m n).h.map (chant x U c F m a) ≫ p.iso.hom =
      p.iso.hom ≫ chant y V c F n d := by
  have h1 :
      chant y V c F n (Rest y) ≫ p.iso.inv ≫
          ((bareDepot K c).emit k F m n).h.map (chant x U c F m a) ≫ p.iso.hom =
        chant y V c F n d :=
    p.carry.commute (strokeEdge x U F m a.voice (a.close U)) (sale h)
  rw [rest,Category.id_comp] at h1
  rw [← h1,Iso.hom_inv_id_assoc]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
