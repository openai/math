module
public import OAI.NumberTheory.EllipticRank.Ambient.Foyer.Engagement
public import OAI.NumberTheory.EllipticRank.Ambient.Foyer.Refreshment
public import OAI.NumberTheory.EllipticRank.Ambient.Foyer.Splice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance

set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable [PrismAPI]

/-- Curtain call of all parts in all views. -/
structure CurtainCall (z : Playhouse) [z.OffBook] where
  date (v r) : (z.gala v r).Engagement

namespace CurtainCall
variable {z : Playhouse} [z.OffBook] (d : CurtainCall z)

abbrev piece : Showpiece z where
  liner v r := (z.gala v r).liner
  printing v r := (d.date v r).printing
  scope v r := (d.date v r).scope
  pages' v r := (d.date v r).pages
  plus' v r := (d.date v r).colored.toPlusPage

theorem ready : d.piece.Ready where
  canopy v r := (d.date v r).canopy
  sale v r := (d.date v r).colored.sale
  watered := d.piece.watered_mid (d.date .mid .big).air (d.date .mid .big).colored.sale

theorem gauges : Gauges (d.piece.plates .mid .big) :=
  (d.date .mid .big).gauge

variable (v : View)

lemma axis (r) {x} (hx : (z.raw v).Width x) :
    (d.piece.plates v r).v x = (z.gala v r).axis x :=
  (z.gala v r).axis_width hx

lemma solo {x} (hx : (z.raw v).Width x) :
    (d.piece.plates v .solo).v x = z.pin v (z.cubeKey x) := by
  rw [d.axis v .solo hx]
  exact z.solo_pin v (z.cubeKey x)

lemma soloEar {x} (hx : (z.raw v).Width x) (j) :
    ((d.piece.plates v .big).v x).image (z.ear v j) = (d.piece.plates v .solo).v x := by
  rw [d.axis v .big hx, d.solo v hx]
  exact z.big_pin v (z.cubeKey x) j

lemma v_dim (r) {x} (hx : (z.raw v).Width x) :
    ((d.piece.plates v r).v x).dim = (z.chassis v r).unit * v.level.res x := by
  let := (d.date v r).starry
  rw [d.axis v r hx]
  exact Run.Starry.dims (z := z.gala v r) (z.width_size v hx)

/-- Big section is product of solo sections: each coordinate image
is solo section by pin presentation; now dimensions suffice. -/
lemma chorus {x} (hx : (z.raw v).Width x) :
    (d.piece.plates v .big).v x =
      Zone.pi (fun _ : Chorus => (d.piece.plates v .solo).v x) := by
  apply Zone.eq_of_le_of_dim_ge
  · apply Zone.le_iff.mpr
    intro a ha
    have : (⊤ : Obs v.level).q.Small Chorus := inferInstanceAs (v.level.Small Chorus)
    rw [Zone.mem_pi]
    intro j
    exact (d.soloEar v hx j).le (Zone.act_mem_image _ ha)
  · rw [Zone.dim_pi (fun _ : Chorus => (d.piece.plates v .solo).v x), Scale.sum_const,
      d.v_dim v .solo hx, d.v_dim v .big hx]
    change v.level.res (hcard Chorus) * (1 * v.level.res x) ≤
      v.level.res (Ej 12) * v.level.res x
    simp [Chorus, EjN_cast]

end CurtainCall
end OAI.NumberTheory.EllipticRank.Casting
