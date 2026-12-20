module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Glue
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Environment
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Error

/-!
# Gluing PP and moments

Reduce paired-desk realization (`Glue.API`) to

* one side at a time of the algebraic PP construction, and
* the abstract moment theorem applied to both.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Moment.Glue

open PP OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.AR Mark

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X Y : Tile ι τ}

private abbrev pl (X : Tile ι τ) (a : realm ι τ) := X a.1 a.2

private abbrev dk (D : Glue X Y) (a : realm ι τ) : Desk (pl X a) (pl Y a) :=
  D.desk a.1 a.2

private abbrev dbl (X : Tile ι τ) : Double (pl X) := fun _ => X.ten

variable {W : Web (realm ι τ)}

private abbrev atPt (pt : Realizer X W) ⦃a⦄ (x : pl X a) : W a := pt x

namespace Laws
variable {D : Glue X Y} (h : D.Laws)
include h

private theorem laws (a) : (dk D a).Laws := h.desk _ _

private theorem squares : Squares (dk D) (dbl X) (dbl Y) := by
  intro a x z y w hx hz hy hw J hJ
  have := h.laws a
  exact h.ten hJ (hx.fair.finite hy.fair hJ) (hz.fair.finite hw.fair hJ)

section

variable [Lat W] [LooseData W] {pt : Realizer X W}

private theorem axis (w : Works D.env pt) {s : Grading W} (g : Graded D.env pt s)
    {A B : Rows ι} (b : Bal A B) (L : Layout τ) :
    Moment.Axis (dk D) (atPt pt) (s b L) := by
  intro t
  have := h.desk
  have a := (D.desk A L).align_o
  have p := a.lift t
  have q := (D.desk B L).align_o
  refine ⟨_,_, h.align_sum b p q, ?_⟩
  refine (g.sum b p.gen q.gen).trans ?_
  rw [w.lift a.gen, w.origin, w.origin]
  rfl

private theorem spanning (w : Works D.env pt) : Spanning (dk D) (atPt pt) := by
  obtain ⟨s,g⟩ := w.graded
  intro P cl _ proj ker a z
  have shadow {A L} (y : W (row A L)) (hy : Shadow D.env pt s y) : P _ y := by
    obtain ⟨_,b,x,gx,rfl⟩ := hy
    exact proj (s b L) (h.axis w g b L) gx
  obtain ⟨A,L⟩ := a
  refine closure_minimal ?_ (cl _) (g.dense A L z)
  rintro _ ⟨_,b,y,rfl,hy,hp⟩
  exact ker (s b L) y (shadow y hy) (shadow _ hp)

private theorem suitable (w : Works D.env pt) :
    Suitable (dk D) (dbl X) (atPt pt) where
  double hx hz := h.env.gen_ten hx hz
  origin _ := w.origin _ _
  ten hx hz := w.ten hx hz
  length hx := w.length hx
  gap hx hz := w.gap hx hz
  spanning := h.spanning w
  approx hx hz _ hr := by
    obtain ⟨d,aux,e⟩ := w.approx hx hz hr
    obtain ⟨K,pos,bnd⟩ := aux.bound
    exact ⟨fun _ x z => d x z,
      { nonneg := fun hx hz => aux.nonneg hx hz
        quad := fun hx hz => aux.quad hx hz
        bound := ⟨K,pos, fun _ _ _ hx hz => bnd hx hz⟩ }, e⟩

end

private theorem full (mg : Moment.Goal) [PP.Goal] : D.Full where
  rev := h.rev
  desk := h.desk
  env := h.env
  Q_iso := h.Q_iso
  Q_gate := h.Q_gate
  Q_stack := h.Q_stack
  align_rel g _ _ p := h.align_rel g p
  align_gate g _ _ p := h.align_gate g p
  align_ten := h.align_ten
  align_stack := h.align_stack
  realize := by
    have := h.env
    have := h.rev.env
    have := h.laws
    obtain ⟨W,l,t,r,pt,w⟩ := PP.Goal.realizes D.env
    obtain ⟨V,_,_,_,py,v⟩ := PP.Goal.realizes D.rev.env
    obtain ⟨c,m,k⟩ := mg (h.suitable w) (h.rev.suitable v) h.squares
    exact ⟨W,l,t,r,pt,w,c,fun A L => m (row A L), k⟩

end Laws

public theorem api (mg : Moment.Goal) [PP.Goal] : API where
  rev h := h.rev
  isRank h := h.isRank
  full h := h.full mg

end OAI.NumberTheory.BSD.RADCOM.Moment.Glue
