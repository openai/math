module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Snow
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.TransferColor
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Amplifier

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run.Session
open Filter
variable {z : Run} {p : HPrime} {o : Obs z.G} (b : z.Session p o)

/-- Just to use Blues' short and mild lines API on the identical production. -/
abbrev bench : z.Bench :=
  ⟨b.port,b.load,b.cued.toFeed,0,Zone.zero_mem _⟩

open Classical in
/-- Choose a mild reading when available. -/
def canes (x : z.Bit o) : z.Wand b.port :=
  if h : ∃ f, b.bench.Mild f ∧ b.pointsTo f = x then h.choose else 0

variable [PrismAPI]

def color (D : z.specimen p b.load) (x : z.Bit o) : z.cfg.yarn (z.cell D) :=
  z.wave D (b.canes x)

lemma color_earth (D) (x) : b.color D x ∈ₗ z.cfg.earth :=
  z.wave_earth ..

variable [z.toPlayhouse.OffBook] (hp : z.cfg.Has p)
include hp

lemma match_wave {f g} (h : b.bench.Mild f) (k : b.bench.Mild g)
    (e : b.pointsTo f = b.pointsTo g) :
    ∀ᶠ D in b.filter, z.wave D f - z.wave D g ∈ₗ z.cfg.sea := by
  have ew : b.pointsTo (f-g) = 0 := by rw [pointsTo,HX.act_sub_map]; exact sub_eq_zero.mpr e
  filter_upwards [b.wave_zero hp ew] with D hd
  rwa [← b.bench.wave_diff D (b.bench.tight_diff le_rfl h k).2]

lemma spec {f} (h : b.bench.Mild f) :
    ∀ᶠ D in b.filter, Same z.cfg.sea (b.color D (b.pointsTo f)) (z.wave D f) := by
  have a : ∃ g, b.bench.Mild g ∧ b.pointsTo g = b.pointsTo f := ⟨f,h,rfl⟩
  simp only [color,canes,dite_eq_left a]
  exact b.match_wave hp a.choose_spec.1 h a.choose_spec.2

lemma spec_diff {f g} (h : b.bench.Short f) (k : b.bench.Short g) :
    ∀ᶠ D in b.filter, Same z.cfg.sea (b.color D (b.pointsTo f - b.pointsTo g))
      (b.color D (b.pointsTo f) - b.color D (b.pointsTo g)) := by
  obtain ⟨d,e⟩ := b.bench.tight_diff (by trop only [z.facts]) h k
  filter_upwards [b.spec hp (b.bench.tight_mono (by trop only [z.facts]) d),
    b.spec hp (b.bench.mild h), b.spec hp (b.bench.mild k)]
    with D l s t
  rw [b.bench.wave_diff D e,pointsTo,HX.act_sub_map] at l
  exact l.trans (s.sub t).symm

lemma spec_track {u v A} (ok : z.cfg.Pass u v A)
    {f} (h : b.bench.Short f) :
    ∀ᶠ D in b.filter, Same z.cfg.sea
      ((z.cfg.nib A).hit (b.color D (b.pointsTo f)))
      (b.color D (z.H.act (z.base.track A) (b.pointsTo f))) := by
  obtain ⟨d,e⟩ := b.bench.dye_track ok h
  filter_upwards [b.spec hp d,b.spec hp (b.bench.mild h)] with D l s
  rw [b.bench.wave_nib D e,pointsTo,HX.act_comp] at l
  exact (s.hit (z.cfg.nib_sea ok.ok)).trans l.symm

end Run.Session

end OAI.NumberTheory.EllipticRank.Casting
