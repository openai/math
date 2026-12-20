module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.ChorusLaws

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

section
variable (hx : z.cfg.Strip x) (hy : z.cfg.Strip y) (le : x ≤ y)
include hx hy le

omit [Spectrum.WAPI] in
/-- Section inclusion along widening. -/
def louder (hx : z.cfg.Strip x) (hy : z.cfg.Strip y) (le : x ≤ y) : z.V x ⟶ₕ z.V y :=
  (z.sheets.v x).map (z.sheets.v y) (Knobs.id _) (by
    rw [Zone.image_id,z.axis_strip hx,z.axis_strip hy]
    exact z.widen (z.fits hx) (z.fits hy) (by trop))

omit [Spectrum.WAPI] in
lemma louder_note (p : (z.V x).El ⊤) :
    z.note (z.louder hx hy le p) = z.note p := by
  rw [louder,note,Zone.val_map,HX.act_id]; rfl

lemma ev_louder (hs : z.Lamp s) (p : (z.V x).El ⊤) :
    z.ev s y (z.louder hx hy le p) = z.ev s x p := by
  apply z.marked_ext hs
  filter_upwards [z.ev_mark hs hy (z.louder hx hy le p), z.ev_mark hs hx p] with b h k
  rw [h,k]
  exact congrArg (b.echo s) (z.louder_note hx hy le p)

end

lemma ev_epi (hs : z.Lamp s) (hy : z.cfg.Strip y) (le : s.mu ≤ y) :
    (z.ev s y).Surjective := by
  refine Hom.surjective_iff.mpr fun p => ⟨_, (z.ev_louder hs.mu hy le hs p).trans ?_⟩
  rw [z.ev_self hs,Hom.id_apply]

omit [z.Starry] [Spectrum.WAPI] in
lemma desc_note {f} (d : Descends (z.V x) (z.V y) f) (p : (z.V x).El ⊤) :
    z.note (d.hom p) = z.C.act f (z.note p) := by
  induction p using El.ind
  rw [Descends.hom_view]; rfl

lemma ev_vx (hs : z.Lamp s) {B} (ok : z.cfg.Pass x y B)
    (d : Descends (z.V x) (z.V y) (z.base.track B)) :
    (z.ev s y).comp d.hom = (z.br s (z.cfg.vert B)).comp (z.ev s x) := by
  have a : z.Handy (z.cfg.vert B) :=
    z.cheap_handy z.v ((z.cfg.cheapB_vert B).mpr ok.cheap)
  ext p
  rw [Hom.comp_apply,Hom.comp_apply]
  apply z.marked_ext hs
  filter_upwards [z.ev_mark hs ok.right.strip (d.hom p), z.br_mark hs a (z.ev s x p),
    z.ev_mark hs ok.left.strip p,z.echo_track s ok (z.note_axis p ok.left.strip)] with b h k e l
  rw [h,k,e]
  exact (congrArg (b.echo s) (z.desc_note d p)).trans l
