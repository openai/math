module

public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Anchor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run)

lemma by_unit {d : z.G.R} {w : ℝˢ}
    (h : d.val =ₐ[z.G.v] z.strings * w) :
    (d / z.base.unit).val =ₐ[z.G.v] w := by
  have l : (d / z.base.unit).val =ₐ[z.G.v] d.val / z.strings := by
    have e : d / z.base.unit = z.G.res (d.val / z.strings) := by
      rw [z.unit,Scale.res_div d.mod z.strings_spec.2.2 (by trop only [z.strings_spec]),Scale.res_val]
    rw [e]
    rtrop only [z.strings_spec]
  refine l.trans ?_
  have m : z.G.Mod z.strings⁻¹ := by trop only [z.strings_spec]
  have k := h.mul_left m
  rw [inv_mul_cancel_left₀ (by trop only [z.strings_spec])] at k
  rwa [div_eq_inv_mul]

variable [PrismAPI] [z.toPlayhouse.OffBook] {p : HPrime}

abbrev raft (X : z.cfg.soil p) := (z.lock z.mast z.halyard X).image z.pull
abbrev raft₂ (X : z.cfg.ground p) := (z.lock z.masts z.braces X).image z.draws

omit [z.toPlayhouse.OffBook] in
private lemma legal_lock_im {I : NSA.Obj.{0}}
    {R T : z.feed.sig.Wire}
    (a : ∀ p, z.cfg.Land p I → z.H.Zone R) (ha : Legal a) (b : z.Via R T) :
    Legal (fun p X => (a p X).image b) := by legal

@[legal] lemma legal_raft : Legal (@raft z _ _) := by
  exact z.legal_lock_im _ (z.lock_legal z.aboard z.halyard) _

@[legal] lemma legal_raft₂ : Legal (@raft₂ z _ _) := by
  exact z.legal_lock_im _ (z.lock_legal z.together z.braces) _

variable [z.Starry]

lemma raft_le (X : z.cfg.soil p) : z.raft X ≤ z.fleet p :=
  (Zone.image_mono _ (z.lock_le z.aboard ..)).trans (z.anchor p).onto.le

lemma raft₂_le (X : z.cfg.ground p) : z.raft₂ X ≤ (z.fleet p).prod (z.fleet p) :=
  (Zone.image_mono _ (z.lock_le z.together ..)).trans (z.anchors p).onto.le

lemma raft_sea (hp : z.cfg.Has p) : z.raft (p := p) z.cfg.sea = ⊥ := by
  rw [raft,z.lock_sea z.laden hp,Zone.image_bot]

variable [Spectrum.WAPI] (g : Provisions z.p)
include g

lemma raft_earth (hp : z.cfg.Has p) : z.raft (p := p) z.cfg.earth = z.fleet p := by
  rw [raft,z.lock_earth g z.laden hp,(z.anchor p).onto]

lemma raft_dim (hp : z.cfg.Has p) {X : z.cfg.soil p} (h : z.cfg.sea ≤ X) :
    ((z.raft X).dim/z.base.unit).val =ₐ[z.G.v] z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth) := by
  rw [raft,(z.anchor p).dim_image (z.lock_le z.aboard ..)]
  exact z.by_unit (z.weight_lock g z.laden hp h)

lemma raft₂_dim (hp : z.cfg.Has p) {X : z.cfg.ground p} (h : z.cfg.sea ≤ X) :
    ((z.raft₂ X).dim/z.base.unit).val =ₐ[z.G.v] z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth) := by
  rw [raft₂,(z.anchors p).dim_image (z.lock_le z.together ..)]
  exact z.by_unit (z.weight_lock g z.laden₂ hp h)

end Run

end OAI.NumberTheory.EllipticRank.Casting
