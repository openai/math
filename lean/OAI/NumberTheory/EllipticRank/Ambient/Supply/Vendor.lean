module

public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Flyer
public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Ensemble

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open DeskTheory NumberField Rect

namespace Flyer
variable {z : Scenery} (f : Flyer z)

/-- Raw log widths on the inputs. -/
def u (j) := z.raw (f.x j)

/-- Raw log width on the output. -/
def v := z.raw f.y

theorem short_place {p : z.Letter} (h : bound z.kit f.u f.v p) (d) :
    (f.sku d).Short 0 (z.place p) := by
  intro a
  obtain ⟨l,i,rfl⟩ := z.lane a
  change _ ≤ Real.exp (f.widths _ + _)
  rw [Scenery.place_walk,widths_walk,add_zero]
  rcases l with j|j
  · exact h.1 j i
  · simp only [span,Scenery.format]
    split
    · exact h.2 i
    · simp; positivity

/-- The flyer SKU is supplied to these benchmarks (before normalization). -/
def Backed (rate price : ℝ) : Prop :=
  ∃ d, Usher.Coherent f.A d ∧ (f.sku d).Supply z.theater.P price rate

variable [PrismAPI]

abbrev Parcel (d : 𝓞 z.K) :=
  Batch z.theater.P z.kit z.n f.s f.A d f.u f.v

theorem parcel [Grading z.theater.P] {d} (hd : Usher.Coherent f.A d)
    {B : f.Parcel d} {e h : ℝ} (l : e ≤ B.floor) (p : B.price ≤ h) :
    f.Backed e h := by
  obtain ⟨y,s⟩ := Grading.image B.x B.f
  refine ⟨d,hd,B.I,_,inferInstance,inferInstance,y,fun a i => z.place (a.val i),
    ?_,?_,?_,?_⟩
  · exact s.ht.trans ((div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)).mp p)
  · rw [s.e]
    exact (le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos)).mp l
  · exact fun _ _ e => Subtype.ext (funext fun i => z.place_injective (congrFun e i))
  intro i
  constructor
  · rintro ⟨_,a,rfl⟩
    exact f.short_place (B.bound i a) d
  rw [ANG.SKU.trueOn_zero]
  rintro _ ⟨σ,j,rfl⟩
  change Sharp.PowerTag _ _ _ y (fun a =>
    Usher.form f.A d σ (z.read (z.place (a.val i))) j)
  simp_rw [Scenery.read_place]
  exact (mark ..).carry (B.tag i) (s.carry.comp (fun a => a i)) σ j

end Flyer
end OAI.NumberTheory.EllipticRank.Casting
