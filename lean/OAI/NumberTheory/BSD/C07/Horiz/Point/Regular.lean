module

public import OAI.NumberTheory.BSD.C07.Horiz.Point.Generic
public import OAI.NumberTheory.BSD.C07.Horiz.UnaryShortening
public import OAI.NumberTheory.BSD.Central.Point.Regular
import OAI.NumberTheory.BSD.Central.Point.RegularOps
import OAI.NumberTheory.BSD.C03.Coord.Red

/-!
# Good specialization of unary shortening

`P_dker_Zshorten`: specializing the generic packet gives the dual kernel
of the specialized shortener.
-/

public section

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Horiz

open AC Function Lit

/-- A synced monomorphism identifies the specialized dual kernel. -/
theorem dspec_dker {A : AC} [A.Tensor] {P : A.Point} {B D : A.Bundle}
    {f : B.fiber ⟶ₒ D.fiber} {f' : P.obj B ⟶ₒ P.obj D}
    (hf : P.Sync B D f f') (hi : Injective f') :
    P.dspec D f.dker = f'.dker := by
  change P.spec D (f.map ⊤) = f'.map ⊤
  rw [← P.spec_top B]
  symm
  refine HeckeWeil.AR.eq_of_len_eq (hf.respect le_rfl)
    (le_antisymm (HeckeWeil.AR.strictMono_len.monotone (hf.respect le_rfl)) ?_)
  rw [P.len_spec, Hom.len_map_of_injective hi, P.len_spec]
  exact Hom.len_map_le _ _

variable (S : ArithSys)

theorem regular_tw {E : Geo} (P : S.A.Point)
    (hp : P.Good (fun p : goodPrimes E => S.place p))
    {B D : S.A.Bundle} {f : B.fiber ⟶ₒ D.fiber} {d : Budget ⊤}
    (hd : ∀ p, E.Good p → ∀ w : World, w.base = some p → d w = 0)
    (hi : B.Integral (S.coord.tw d D) f) :
    P.Regular B D f := by
  refine hp.regular fun p => S.coord.regular_of_integral_tw _ rfl ?_ hi
  exact fun w hw => (hd p p.2 w ((Region.mem_rat _).mp hw)).le

variable [UnaryAPI] [TorsAPI]
variable (E : Geo) (P : S.A.Point) {z : Axis} (hz : z.div = true)
    (hp : P.Good (fun p : goodPrimes (z.color.geo E) => S.place p))
    {a b : ℚ} (hle : a ≤ b) (g : Dyad)
include hz hp hle

theorem regular_Zshorten :
    P.Regular _ _ (Zshorten S.coord E z a b g) := by
  refine regular_tw S P hp ?_ (Zshorten_integral _ E hz hle g)
  intro p h w hw
  simp [logSlack_good h hw]

variable [ZshortAPI]

theorem P_Zshorten_leftInverse :
    ∃ k, k ∘ₒ P.rhom _ _ (Zshorten S.coord E z a b g) =
      (P.obj (Z S.coord a)).id := by
  obtain ⟨k,d,hi,hd,left⟩ := Zshorten_leftInverse S.coord E hz hle g
  have hk := regular_tw S P hp hd hi
  refine ⟨P.rhom _ _ k, ?_⟩
  rw [← hk.rhom_comp (regular_Zshorten S E P hz hp hle g), left, Point.rhom_id]

theorem P_Zshorten_injective :
    Injective (P.rhom _ _ (Zshorten S.coord E z a b g)) := by
  obtain ⟨_,h⟩ := P_Zshorten_leftInverse S E P hz hp hle g
  exact LeftInverse.injective (fun x => DFunLike.congr_fun h x)

theorem P_dker_Zshorten :
    (P.rhom _ _ (Zshorten S.coord E z a b g)).dker =
      P.dspec _ (pkt S.coord (z.color.geo E) b g ((b : ℝ) - a)) := by
  rw [← dker_Zshorten S.coord E hz hle]
  exact (dspec_dker (regular_Zshorten S E P hz hp hle g).sync
    (P_Zshorten_injective S E P hz hp hle g)).symm

end OAI.NumberTheory.BSD.Horiz
