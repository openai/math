module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Saw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Outfit
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Turnover between outfits rotates cabins
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero _root_.CategoryTheory PIT

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false


open scoped Ac

variable {P Q : Profile A.gov} {z : Coord g}

/-- Positive side first. -/
abbrev Outfit.portrait (o : Outfit e P w) (r : A.Ration P.i M) : Portrait A M P.i.data w :=
  ⟨o.front.port,o.back.port,r⟩

abbrev ascX (v : Vista g K) (w z : Coord g) (i j : A.Pad) :
    A.DX i.data w ⟶ A.DX j.data z :=
  A.gov.ascent A.D v (w.x.palette mainU) (z.x.palette mainU) (z.xy.palette mainU) i j

abbrev ascY (v : Vista g K) (w z : Coord g) (i j : A.Pad) :
    A.DY i.data w ⟶ A.DY j.data z :=
  A.gov.ascent A.D v (w.y.palette mainU) (z.y.palette mainU) (z.xy.palette mainU) i j


omit [Serre.Available] [Db.Law] in
private lemma flip {S E : Ac} [Tensor S] [Abel S] [Abel E] {f : AF S E}
    (ex : f.Exact) {X Y : S} (J : Sb (X ⊗ₒ Y)) :
    f.sub ((tBraid Y X).hom.pull J) =
      (f.map (tBraid X Y).hom).push (f.sub J) := by
  rw [(tBraid Y X).pull_eq_push,tBraid_inv,ex.sub_push]

namespace Broker
variable (br : A.Broker b a M)

section
variable {c : ℚ} (r : A.Ration P.i M) (o : Outfit e P w)

-- Kernel after sharpening, read out as passive subobject.
private lemma base (i : (o.front.scope c).Eye) (j : (o.back.scope c).Eye) (ω : M) :
    (A.f.see mainU).sub ((br.showDeal r o c c).ker i j ω) =
      (o.portrait r).neg (o.front.plain i) (o.back.plain j) ω :=
  rfl

private lemma blade (l : P.lo ≤ c)
    (i : (o.front.scope c).Eye) (j : (o.back.scope c).Eye) (ω : M) :
    (A.f.see mainU).sub (((br.cabin r o).deal l l).ker j i ω) =
      ((A.f.see mainU).map (tBraid _ _).hom).push
        ((o.portrait r).neg (o.front.plain i) (o.back.plain j) ω) := by
  rw [cabin_deal,← br.base]
  exact flip e.shared.scale.exact _

private lemma gram (l : P.lo ≤ c)
    (i : (o.front.scope c).Eye) (j : (o.back.scope c).Eye) :
    ((br.cabin r o).deal l l).mass j i =
      br.pay w ((o.front.plain i).w + (o.back.plain j).w) := by
  rw [cabin_deal]
  rfl

end

variable {c : ℚ} {r : A.Ration P.i M} {o : Outfit e P w}
    {r' : A.Ration Q.i M} {o' : Outfit e Q z}

omit [Serre.Available] [Db.Law] in
private lemma shift
    {S E : Ac} [Tensor S] [Abel E]
    {f : AF S E} {A : Active f} {T : Store} {d : Stored T A}
    {X Y X' Y' : S} {α : IsoA (f X) (f X')} {β : IsoA (f Y) (f Y')}
    {U U₀ : Sb (f (X ⊗ₒ Y))} {V V₀ : Sb (f (X' ⊗ₒ Y'))}
    (h : Swivel d α β U V) (l : U₀ = U) (r : V₀ = V) :
    Swivel d α β U₀ V₀ :=
  l.symm ▸ r.symm ▸ h

lemma weathervane
    (k : o.Racket b a) (k' : o'.Racket b a)
    (l : P.lo ≤ c) (l' : Q.lo ≤ c)
    (le : w ≤ z)
    (h : Turnover e (channel b w c) (o.portrait r) (o'.portrait r')
      (ascX a.v w z P.i Q.i) (ascY a.v w z P.i Q.i)) :
    (w.rhs = z.rhs → (br.cabin r o).Clockwise (br.cabin r' o') a.v) ∧
    (w.lhs = z.lhs → (br.cabin r o).Counterclockwise (br.cabin r' o') a.v) := by
  obtain ⟨x,y,t⟩ := h
  let v : Cabin.Veer (br.cabin r o) (br.cabin r' o') c := {
    old := l
    new := l'
    front := o.front.vane o'.front x
    back := o.back.vane o'.back y
    mass := by
      intro _ _ _ _ _ _ d e
      obtain ⟨x,hx⟩ := x.guarded e
      obtain ⟨y,hy⟩ := y.guarded d
      rw [gram,gram,← hx,← hy]
      exact stipend_mono k.license.lot k'.license.lot le
        ((x.1.supports.mono w.left.1).add (y.1.supports.mono w.right.1))
    turn := by
      intro j j' _ i i' _ d e ω
      exact shift (t e d ω).swap (br.blade r o l i j ω) (br.blade r' o' l' i' j' ω)
  }
  have up : v.Up a.v := ⟨o.front.vane_on o'.front x, o.back.vane_on o'.back y⟩
  exact ⟨fun same => ⟨c,v,up,o.front.ahead o'.front x k.pinX k'.pinX,
                        o.back.astern o'.back y k.pinY k'.pinY same⟩,
         fun same => ⟨c,v,up,o.front.astern o'.front x k.pinX k'.pinX same,
                        o.back.ahead o'.back y k.pinY k'.pinY⟩⟩

end Broker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
