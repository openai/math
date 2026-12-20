module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bare
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Filter Topology
universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here] {G : QGroup}
variable (F : W.Strong V) (L : Joint U V D) (Φ : CoreAction W G)

-- Need make classes depend on F, L, Φ, annotating one pack
local notation "Packs" => Pack F L

/-- Geometric operations on slide presentations. -/
class SlideOps : Prop where
  plus {s t : Slide F L G} {c P Q B C} :
    s.Shows Φ c P B → t.Shows Φ c Q C →
    (s+t).Shows Φ c (P+Q) (fun z => B z ⊞ C z)
  sat {s : Slide F L G} {c P B x u v} :
    s.Shows Φ c P B → P.Wit x → s.Witness Φ c x u v →
    Bare Φ c (P.pre x) (fun z => D.pre (B z) x) ∧
      Bare Φ c (P.post x) (fun z => D.post (B z) x)
  of_isom {P Q : Packs} {c B C f} :
    Bare Φ c P B → Q.NL → P.Isom Q f → (∀ z, D.chart.Isom (B z) (C z) f) →
    Bare Φ c Q C
  move {P : Packs} {c B d r} :
    Bare Φ c P B → Tendsto (d-c) U (𝓝 r) →
    Bare Φ d P (fun z => (D.place none).shift ((z.lim U).R * r) (B z))

  bare {t : Seed F L G} {c P B} : t.Shows Φ c P B → Bare Φ c P B
  mul_seed {P Q : Packs} {t : Seed F L G} {c d B C} :
    Bare Φ c P B → t.Shows Φ d Q C → Bare Φ (c+d) (P*Q) (B*C)

namespace Slide.Shows
export SlideOps (plus sat)
end Slide.Shows
namespace Seed.Shows
export SlideOps (bare)
end Seed.Shows
namespace Bare
export SlideOps (of_isom move mul_seed)
end Bare

class SlideTheory : Prop where
  ops [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] {G : QGroup}
    (F : W.Strong V) [F.Here] (L : Joint U V D) [Shifted L]
    (Φ : CoreAction W G) [Φ.Optimal] : SlideOps F L Φ

attribute [instance] SlideTheory.ops

namespace Slide.Shows

/-- Principal witness existence theorem. -/
class Laws : Prop where
  witness {s : Slide F L G} {c P B x z} :
    s.Shows Φ c P B → P.Wit x → D.Reg (B z) x → ∃ u v, s.Witness Φ c x u v

export Laws (witness)

end Slide.Shows

namespace Bare

class Laws : Prop where
  reg {P : Packs} {c B x z} :
    Bare Φ c P B → P.Wit x → D.Reg (B z) x → ∀ w, D.Reg (B w) x
  deg {P : Packs} {c B x} :
    Bare Φ c P B → P.Wit x → D.Reg (B 1) x →
    ∀ z, D.deg (B z) x = (z.lim U).R * D.deg (B 1) x
  d {P : Packs} {c B} :
    Bare Φ c P B → ∀ z, D.d (B z) = (z.lim U).R * D.d (B 1)
  slope {P : Packs} {c B} :
    Bare Φ c P B → ∀ z, D.slope (B z) = (D.slope (B 1)).dilate (z.lim U).R

  integral {P Q : Packs} {c B C f z} :
    Bare Φ c P B → Bare Φ c Q C → P.Graph Q f → D.Integral (B z) (C z) f →
    ∀ w, D.Integral (B w) (C w) f
  tight {P Q : Packs} {c B C f z} :
    Bare Φ c P B → Bare Φ c Q C → P.Graph Q f → D.chart.Tight (B z) (C z) f →
    ∀ w, D.chart.Tight (B w) (C w) f
  unique {P : Packs} {c B C z} :
    Bare Φ c P B → Bare Φ c P C → B z = C z → B = C
  eq_of_ae {P : Packs} {c B} {z w : ZSeq G ι} :
    Bare Φ c P B → (∀ᶠ i in U, z i = w i) → B z = B w

export Laws (reg deg d slope integral tight unique eq_of_ae)

end Bare

namespace Bare

class Closure : Prop where
  plus {P Q : Packs} {c B C} :
    Bare Φ c P B → Bare Φ c Q C → Bare Φ c (P+Q) (fun z => B z ⊞ C z)
  same {P Q : Packs} {c B} :
    Bare Φ c P B → Q.NL → P.Same Q → Bare Φ c Q B
  of_mono {P Q : Packs} {c B C f} :
    Bare Φ c P B → Q.NL → Q.Graph P f → f.Mono →
    (∀ z, D.chart.Tight (C z) (B z) f) → Bare Φ c Q C
  of_epi {P Q : Packs} {c B C f} :
    Bare Φ c P B → Q.NL → P.Graph Q f → f.Epi →
    (∀ z, D.chart.Tight (B z) (C z) f) → Bare Φ c Q C
  pre {P : Packs} {c B x} :
    Bare Φ c P B → P.Wit x → D.Reg (B 1) x →
    Bare Φ c (P.pre x) (fun z => D.pre (B z) x)
  post {P : Packs} {c B x} :
    Bare Φ c P B → P.Wit x → D.Reg (B 1) x →
    Bare Φ c (P.post x) (fun z => D.post (B z) x)

export Closure (plus same of_mono of_epi pre post)

end Bare

namespace Rig

class Laws : Prop where
  ready (M : Rig F L Φ) {t} {c P B} : Seed.Shows t Φ c P B → M.Ready c P B
  blank (M : Rig F L Φ) {P : Packs} : P.NL → M.Ready 0 P (fun _ => P.tgt)
  zero (M : Rig F L Φ) (c) : M.Ready c 0 0
  one (M : Rig F L Φ) : M.Ready 0 1 1

export Laws (ready blank zero one)
end Rig

namespace Seed.Shows
export Rig.Laws (ready)
end Seed.Shows

variable {F L Φ}
variable (M : Rig F L Φ)

namespace Rig.Ready

class Laws : Prop where
  plus {P Q : Packs} {c B C} :
    M.Ready c P B → M.Ready c Q C → M.Ready c (P+Q) (fun z => B z ⊞ C z)
  same {P Q : Packs} {c B} :
    M.Ready c P B → Q.NL → P.Same Q → M.Ready c Q B
  of_mono {P Q : Packs} {c B C f} :
    M.Ready c P B → Q.NL → Q.Graph P f → f.Mono →
    (∀ z, D.chart.Tight (C z) (B z) f) → M.Ready c Q C
  of_epi {P Q : Packs} {c B C f} :
    M.Ready c P B → Q.NL → P.Graph Q f → f.Epi →
    (∀ z, D.chart.Tight (B z) (C z) f) → M.Ready c Q C
  of_isom {P Q : Packs} {c B C f} :
    M.Ready c P B → Q.NL → P.Isom Q f → (∀ z, D.chart.Isom (B z) (C z) f) →
    M.Ready c Q C
  transport {P : Packs} {c B} {f : D.G.Arr} :
    M.Ready c P B → f.src = P.base → f.Iso →
    M.Ready c (P.transport f) (fun z => D.transport (B z) f)
  move {P : Packs} {c B d r} :
    M.Ready c P B → Tendsto (d-c) U (𝓝 r) →
    M.Ready d P (fun z => (D.place none).shift ((z.lim U).R * r) (B z))
  shift {P : Packs} {c B} :
    M.Ready c P B → ∀ r : ℝ,
    M.Ready (fun i => c i + r) P (fun z => (D.place none).shift ((z.lim U).R * r) (B z))
  congr {P : Packs} {c B d} : M.Ready c P B → c =ᶠ[(U : Filter ι)] d → M.Ready d P B
  pre {P : Packs} {c B x} :
    M.Ready c P B → P.Wit x → D.Reg (B 1) x →
    M.Ready c (P.pre x) (fun z => D.pre (B z) x)
  post {P : Packs} {c B x} :
    M.Ready c P B → P.Wit x → D.Reg (B 1) x →
    M.Ready c (P.post x) (fun z => D.post (B z) x)

  sliced {P Q : Packs} {s c B C} :
    M.Ready c P B → Q.NL → P.Sliced s Q →
    (∀ z, D.chart.Sliced (B z) s (C z)) → M.Ready c Q C
  slice {P : Packs} {s c B} :
    M.Ready c P B → P.SliceOK s → D.chart.SliceOK (B 1) s →
    M.Ready c (P.slice s) (fun z => D.shapes.slice (B z) s)
  stable {I : Type} [Finite I] {P : I → Packs} {B : I → _} {c t Q C} :
    (∀ i, M.Ready c (P i) (B i)) → Pack.NL Q → Pack.Stable t P Q →
    (∀ z, D.Stable t (fun i => B i z) (C z)) → M.Ready c Q C
  total {I : Type} [Finite I] {P : I → Packs} {B : I → _} {c} :
    (∀ i, M.Ready c (P i) (B i)) → ∀ t : D.G.Stack I, (∀ i, (P i).base = t.part i) →
    M.Ready c (Pack.total t P) (fun z => D.total t (fun i => B i z))
  amp {P : Packs} {c B} {X : D.G.Ob} :
    M.Ready c P B → ∀ p : X.Col, P.base = X →
    M.Ready c (P.amp p) (fun z => D.amp p (B z))

export Laws (plus same of_mono of_epi of_isom transport move shift congr pre post
  sliced slice stable total amp)

end Rig.Ready

variable (F L Φ)

class BareFamily : Prop where
  witness : Slide.Shows.Laws F L Φ
  bare : Bare.Laws F L Φ
  closure : Bare.Closure F L Φ
  rig : Rig.Laws F L Φ
  ready (M : Rig F L Φ) : Rig.Ready.Laws M

attribute [instance]
  BareFamily.witness BareFamily.bare BareFamily.closure BareFamily.rig BareFamily.ready

class BareTheory : Prop where
  pack : Pack.Theory.{u}
  slide : SlideTheory.{u}
  family [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] {G : QGroup}
    (F : W.Strong V) [F.Here] (L : Joint U V D) [Shifted L]
    (Φ : CoreAction W G) [Φ.Optimal] : BareFamily F L Φ

attribute [instance] BareTheory.pack BareTheory.slide BareTheory.family

end OAI.NumberTheory.BSD.RADCOM.Diag
