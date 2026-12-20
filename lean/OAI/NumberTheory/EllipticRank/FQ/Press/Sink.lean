module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Bed
public import OAI.NumberTheory.EllipticRank.FQ.Press.Stitch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input}

@[internal] def links (x y : Bed z) : Obj.{0} := ★(x.Hom y)

/-- Additive map on encoding groups. -/
abbrev Link (x y : Bed z) : Type := links x y

namespace Link
variable {x y w : Bed z}

instance (x y : Bed z) : Zero (Link x y) := ⟨★(0)⟩

@[internal] def refl (x : Bed z) : Link x x := ★(AddMonoidHom.id _)
@[internal] def comp (f : Link y w) (g : Link x y) : Link x w := ★(f.comp g)
@[internal] def fst (x y : Bed z) : Link (x.prod y) x := ★(AddMonoidHom.fst _ _)
@[internal] def snd (x y : Bed z) : Link (x.prod y) y := ★(AddMonoidHom.snd _ _)
@[internal] def pair (f : Link x y) (g : Link x w) : Link x (y.prod w) := ★(f.prod g)

/-- `(x,y) ↦ y - f x`. -/
@[internal] def twist (f : Link x y) : Link (x.prod y) y := ★(x.twist y f)

@[internal] def Timely (f : Link x y) := ★(x.Timely y f)

/-- It's a projection dropping some slots. -/
@[internal] def Face (f : Link x y) :=
  f.Timely ∧ ★(∃ g, x.c.Project y.c g ∧ ∀ a, f (x.code a) = y.code (g a))

@[internal] def mix (f : Link x y) : Scan (x.prod y).stage := ★(⟨_,x.mix y f⟩)

/-- Criterion to substitute: in addition to dawn compatibility, reading
`y - f x` costs no more entropy than reading `y`. -/
structure Sink (ω : Oracle.Eye) (f : Link x y) : Prop where
  source : x.Ready
  target : y.Ready
  timely : f.Timely
  bound : f.mix.h ω ≤ y.rate ω

variable {ω : Oracle.Eye}

theorem face_fst (x y : Bed z) : (fst x y).Face := by
  standardize
  exact ⟨fun p => by rw [Slab.dawn_prod]; exact Test.fst_le, _, .fst _ _, fun _ => rfl⟩

theorem face_snd (x y : Bed z) : (snd x y).Face := by
  standardize
  exact ⟨fun p => by rw [Slab.dawn_prod]; exact Test.snd_le, _, .snd _ _, fun _ => rfl⟩

theorem timely_refl (x : Bed z) : (refl x).Timely := by
  standardize
  intro p; exact le_of_eq (Test.pull_id _)

theorem Sink.pre {f : Link y w} (h : f.Sink ω)
    {g : Link x y} (e : g.Face) (hx : x.Ready) :
    (f.comp g).Sink ω := by
  refine ⟨hx,h.target,?_, le_trans (le_of_eq ?_) h.bound⟩
  · std_named [t := h.timely] with e
    intro p
    have j := Test.pull_mono (t p) g
    rw [Test.pull_pull] at j
    exact j.trans (e.1 p)
  · apply Scan.marginal _ _ _ (hx.prod h.target).sound
    standardize with e
    obtain ⟨_,v,p,a⟩ := e
    refine ⟨_, p.prod (.refl w.c), ?_⟩
    intro s t
    change w.code s.2 - f (g (x.code s.1)) = w.code t.2 - f (g (x.code t.1)) ↔ _
    rw [a,a]; rfl

theorem Sink.fst_pre {f : Link x w} (h : f.Sink ω) (hy : y.Ready) :
    (f.comp (fst x y)).Sink ω := h.pre (face_fst ..) (h.source.prod hy)

theorem Sink.snd_pre {f : Link y w} (h : f.Sink ω) (hx : x.Ready) :
    (f.comp (snd x y)).Sink ω := h.pre (face_snd ..) (hx.prod h.source)

theorem sink_zero (hx : x.Ready) (hy : y.Ready) : Sink ω (0 : Link x y) := by
  let a : Scan y.stage := ★(⟨_,y.code⟩)
  refine ⟨hx,hy,?_, le_trans (le_of_eq ?_) (a.le_rate ω hy.sound)⟩
  · standardize; intro p; exact Test.pull_const ..
  · apply Scan.marginal _ _ _ (hx.prod hy).sound
    standardize
    refine ⟨_, .snd .., ?_⟩
    simp [Slab.mix,Slab.twist]
    intros; rfl

/-- A component of the discrepancy read. -/
@[internal] def aspect (f : Link x y) (g : Link y w) : Scan (x.prod y).stage :=
  ★(⟨_,g ∘ (x.mix y f)⟩)

theorem aspect_price (f : Link x y) (hx : x.Ready) (hy : y.Ready)
    {g : Link y w} (e : g.Face) :
    (f.aspect g).h ω = (g.comp f).mix.h ω := by
  apply Scan.marginal _ _ _ (hx.prod hy).sound
  standardize with e
  obtain ⟨_,v,p,a⟩ := e
  refine ⟨_, (Ctx.Project.refl x.c).prod p, ?_⟩
  intro s t
  change g (y.code s.2 - f _) = g (y.code t.2 - f _) ↔ _
  rw [map_sub,map_sub,a,a]; rfl

theorem sink_prod {f : Link x (y.prod w)}
    (h : ((fst y w).comp f).Sink ω) (k : ((snd y w).comp f).Sink ω) :
    f.Sink ω := by
  have t := h.target.prod k.target
  refine ⟨h.source,t, ?_, ?_⟩
  · std_named [a := h.timely,b := k.timely]
    intro p; simp only [Slab.dawn_prod,Test.add_pull,Test.pull_pull]
    exact Test.add_le.mpr ⟨a p,b p⟩
  · rw [Bed.rate_prod _ h.target k.target]
    apply le_trans _ (add_le_add h.bound k.bound)
    rw [← aspect_price f h.source t (face_fst ..), ← aspect_price f h.source t (face_snd ..)]
    apply Scan.pair_le _ _ _ _ (h.source.prod t).sound
    standardize; intros; exact Prod.ext ‹_› ‹_›

theorem Sink.pair {f : Link x y} {g : Link x w}
    (h : f.Sink ω) (k : g.Sink ω) : (f.pair g).Sink ω := by
  apply sink_prod
  · simpa only [show (fst y w).comp (f.pair g) = f from by standardize; rfl]
  · simpa only [show (snd y w).comp (f.pair g) = g from by standardize; rfl]
