module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.BoxOffice
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.ColorGuard
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Tapped

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot

namespace Run
variable (z : Run) [PrismAPI] [z.toPlayhouse.OffBook] [z.Starry]

lemma spool_void {k} {f : Advert z.toPlayhouse} (h : f.Fit) (s : f.Print k)
    {a} (e : f.width a = 0) :
    (z.cable k).image (z.spool a) = ⊥ := by
  have v : z.axis 0 = ⊥ := by
    rw [← Zone.dim_eq_zero,z.dims z.size_zero,Scale.res_zero,mul_zero]
  have t := z.sheath h s a
  rw [e,v] at t
  exact eq_bot_iff.mpr t

lemma tapped_axis {x} (hx : z.Size x) :
    z.Tapped (z.cable (z.cubeKey x)) z.pull := by
  refine z.tapped_pull fun a ne =>
    z.spool_void (z.cube_fit hx) (z.cube_keeps z.v hx).stamp ?_
  rcases z.paths a with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · have h : j ≠ 0 := fun e => ne (congrArg _ e)
    rw [Advert.width_in,Playhouse.cube,Playhouse.card_x' _ _ _ _ _ h]
  by_cases g : j = 0
  · simpa only [Playhouse.there,g,Playhouse.cube,Playhouse.card_y] using
      (z.cube x).width_there
  · exact (z.cube x).width_empty g

variable {s x y A}

lemma tapped_pair (hs : z.Spot s) (hx : z.Size x) (hy : z.Size y) (hA : z.Handy A) :
    z.Tapped (z.cable (z.cardKey s x y A)) z.both := by
  have u := fun a => z.spool_void (z.card_fit hs hx hy hA) (z.card_keeps z.v hs hx hy hA).stamp (a := a)
  intro a
  rcases z.paths a with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · by_cases h : j = 0
    · subst j; right; exact ⟨Knobs.fst z.String z.String,by standardize; rfl⟩
    · left; exact u _ ((Advert.width_in ..).trans (z.card_x' _ _ _ _ h))
  · by_cases h : j = 0
    · subst j; right; exact ⟨Knobs.snd z.String z.String,by standardize; rfl⟩
    · left; exact u _ (Advert.width_empty _ h)

lemma pairzone_le (hs : z.Spot s) (hx : z.Size x) (hy : z.Size y) (hA : z.Handy A) :
    z.pairzone s x y A ≤ (z.axis x).prod (z.axis y) := by
  have u := z.sheath (z.card_fit hs hx hy hA) (z.card_keeps z.v hs hx hy hA).stamp
  have l := u z.here; have r := u z.there
  rw [Advert.width_here, Playhouse.card_x] at l
  rw [Advert.width_there, Playhouse.card_y] at r
  refine Zone.image_le_iff.mpr fun _ h => ?_
  rw [both,HX.act_pair,Zone.mem_prod,Pin.fst_pair,Pin.snd_pair]
  exact ⟨l (Zone.act_mem_image _ h), r (Zone.act_mem_image _ h)⟩

lemma pairzone_dim (hs : z.Spot s) (hx : z.Size x) (hy : z.Size y) (hA : z.Handy A) :
    z.base.unit * (z.G.res x + z.G.res y - z.G.res s.mu) ≤ (z.pairzone s x y A).dim := by
  have m : z.G.Mod s.mu := by trop only [z.v.range,z.facts,hs]
  have a := z.size_mod hx
  have b := z.size_mod hy
  rw [pairzone,(z.tapped_pair hs hx hy hA).dim,← Scale.res_add a b,← Scale.res_sub (a.add b) m]
  exact z.le_dim_cable (z.card_keeps z.v hs hx hy hA) ((a.add b).sub m)

end Run

end OAI.NumberTheory.EllipticRank.Casting
