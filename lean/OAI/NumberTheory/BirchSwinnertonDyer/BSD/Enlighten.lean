module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Coupled
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.API

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Eligible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.QPReader
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cabin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.CoupledOps


namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Cord
open Function

/-- Liftable to global. -/
private def Luminous (X : Cord meshQ) : Prop := ∃ r : Rzn X.space, X.Coupled r ∧ r.Global

namespace Luminous
variable {X Y : Cord meshQ}

private theorem ofCoupled {r : Rzn X.space} (c : X.Coupled r) (e : r.Eligible) : X.Luminous :=
  ⟨r, c, c.acts, c.realGood, e⟩

private theorem tensor (hx : X.Luminous) (hy : Y.Luminous) : (X.tensor Y).Luminous := by
  obtain ⟨r, c, g⟩ := hx
  obtain ⟨s, d, h⟩ := hy
  exact ⟨_, c.tensor d, g.tensor h⟩

private theorem over (hx : X.Luminous) {f} (hf : X.OverQ Y f) : Y.Luminous := by
  obtain ⟨r, c, g⟩ := hx
  exact ⟨_, c.map hf, g.map f⟩

private theorem pull (hy : Y.Luminous) {f} (hf : X.HomQ Y f) (hi : Injective f) : X.Luminous := by
  obtain ⟨s, c, g⟩ := hy
  have cs := c.stable (p := f.range) hf.range
  exact ⟨_, c.pull hf hi cs.of_top, g.of_inj (cs.hom_pull hi cs.of_top) hi⟩

/-- The bar realizes dual paths. Its realization is eligible by suspension. -/
private theorem pathDual {Z : QP ℚ} [Z.AffCurve] {x y : Z.Seat}
    (apart : x ≠ y) (d : ℕ) : (Z.pathQ d x y).dual.Luminous := by
  let S := Bar.Reader.std x y
  have w := (S.W d).cordQ_coupled
  -- Use the suspended presentation in degree zero, which contains everything.
  have l : (S.W d).cordQ.Luminous := by
    apply ofCoupled w
    apply (S.eligible apart d _ 0).of_surj ((S.W d).hom_sliceIn _ 0)
    intro x
    exact ⟨⟨x, (S.ends _).single ℚ (Bar.rose Z _) d x⟩, rfl⟩
  have t := S.duel placeQ d
  exact l.over (f := LinearEquiv.ofBijective _ (t.left ())) t.pair.curry

private theorem dual (hy : Y.dual.Luminous) {f} (hf : Y.HomQ X f) (hs : Surjective f) :
    X.dual.Luminous :=
  hy.pull (f := f.dualMap) hf.dualMap (LinearMap.dualMap_injective_of_surjective hs)

/-- Given the extension, lighting its dual suffices:
the difference pairing embeds it into internal Hom. -/
private theorem turn {V U : Cord meshQ} {i} {p : U.space →ₗ[ℚ] ℚ}
    (h : V.SeqQ U (unit meshQ) i p)
    (hv : V.Luminous) (hd : U.dual.Luminous) (hn : Nontrivial V.space) : U.Luminous := by
  have ht : (U.homObj V).Luminous :=
    (hd.tensor hv).over (f := dualTensorHomEquiv ℚ U.space V.space) (over_dualTensorHom U V)
  -- u,w ↦ p(u)w − p(w)u.
  let a := LinearMap.lsmul ℚ U.space ∘ₗ p
  let b := a - a.flip
  have be (u w) : b u w = p u • w - p w • u := rfl
  have ap : U.PairQ U U a := (pair_lsmul U).pre h.right
  have bp : U.PairQ U U b := (ap.curry.sub ap.flip.curry).uncurry
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (h.inj ()))
  let f := b.compr₂ r
  have fe (u w) : b u w = i (f u w) := by
    obtain ⟨v, e⟩ : ∃ v, i v = b u w := (h.ex () _).mp (by
      change p (b u w) = (0 : ℚ)
      simp [be, mul_comm])
    change _ = i (r (b u w))
    rw [← e, show r (i v) = v from DFunLike.congr_fun hr v]
  have fp : U.PairQ U V f :=
    h.left.pair_of_injective h.inj (bp.congr_apply (fun _ u w => fe u w))
  refine ht.pull (f := f) fp.curry ((injective_iff_map_eq_zero f).2 ?_)
  intro u e
  have key (w) : p u • w = p w • u :=
    sub_eq_zero.mp (by rw [← be, fe, e, LinearMap.zero_apply, map_zero])
  obtain ⟨v, n⟩ := exists_ne (0 : V.space)
  have n' : i v ≠ 0 := (map_ne_zero_iff i (h.inj ())).mpr n
  have q : p (i v) = 0 := (h.ex () _).mpr ⟨_, rfl⟩
  have z : p u = 0 := (smul_eq_zero.mp (by rw [key (i v), q, zero_smul])).resolve_right n'
  obtain ⟨w, r⟩ : ∃ w, p w = (1 : ℚ) := h.surj () _
  simpa [z, r] using (key w).symm

end Luminous
end BSD.Plate.Cord

namespace BSD.P6.PathMark
open Plate

/-- If an extension cord admits a presentation by paths,
lift it to a global realization compatibly.
Here surjectivity matters. -/
public theorem Ticket.enlighten {V U : Cord meshQ} {i p d} (T : Ticket U p d)
    (surj : Function.Surjective T.t)
    (R : Rzn V.space) (hr : V.Coupled R) (hg : R.Global) (hn : Nontrivial V.space)
    (h : V.SeqQ U (Cord.unit meshQ) i p) :
    ∃ S, U.Coupled S ∧ S.Global ∧ R.Hom S i ⊤ ∧ S.Hom Rzn.unit p ⊤ := by
  have d : U.dual.Luminous := (Cord.Luminous.pathDual T.apart _).dual T.hom surj
  obtain ⟨S, c, g⟩ := Cord.Luminous.turn h ⟨_, hr, hg⟩ d hn
  exact ⟨S, c, g, hr.hom c h.left, c.hom Cord.coupled_unit h.right⟩

end BSD.P6.PathMark

end OAI.NumberTheory.BirchSwinnertonDyer
