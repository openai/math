module
public import OAI.NumberTheory.EllipticRank.Flux.Clean

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

abbrev lawTarget (α : Sort*) {S : Space} [Law α S] := S

open ScaleSeq
variable [Regime z] {m : Mill z}

/-- A valid request, its pool, and injectivity of doubling. -/
structure Job (m : Mill z) extends Request m where
  pool : Pool z
  ok : toRequest.Valid pool
  double : (Hom.id V + Hom.id V).Injective

namespace Job
variable (p : Job m)

@[legal] theorem legal_guard : Legal p.guardMap := p.ok.legal_guard
@[legal] theorem legal_src : Legal p.src := p.ok.legal_src
@[legal] theorem legal_tube : Legal p.tube := p.ok.legal_tube
@[legal] theorem legal_rate : Legal p.rate := p.ok.legal_rate
@[legal] theorem legal_target : Legal p.target := p.ok.legal_target

instance : z.G.Small p.guards := p.ok.guards_small.mono (by trop [Regime.high (z:=z)])
instance : z.G.Small p.tests := p.ok.tests_small.mono (by trop [Regime.high (z:=z)])

/-- Seats over a Job, to splice and evaluate at cuts. -/
structure Seat where
  X : m.C.Obj
  guardMap : p.guards → (X ⟶ₕ X)
  src : p.tests → m.C.Obj
  tube : ∀ j, src j ⟶ₕ X.pow p.K
  bare : Bare X
  bare_src : ∀ j, Bare (src j)
  epi : ∀ j, (tube j).Surjective
  guards_ok : Legal guardMap
  src_ok : Legal src
  tube_ok : Legal tube

namespace Seat

instance : Law p.Seat (lawTarget (Σ X : m.C.Obj, (p.guards → (X ⟶ₕ X)) ×
    (Σ S : p.tests → m.C.Obj, ∀ j, S j ⟶ₕ X.pow p.K))) :=
  Law.pull (β := Σ X : m.C.Obj, (p.guards → (X ⟶ₕ X)) ×
    (Σ S : p.tests → m.C.Obj, ∀ j, S j ⟶ₕ X.pow p.K))
    (fun s => ⟨s.X,s.guardMap,s.src,s.tube⟩)

instance : AllLegal p.Seat :=
  ⟨fun s i => ⟨legal_all s.X i,s.guards_ok i,s.src_ok i,s.tube_ok i⟩⟩

@[legal] theorem legal_mk : Legal (@mk z _ m p) := by
  legal_intro I x hx g hg s hs t ht b hb u hu v hv y hy n hn a ha
  exact ⟨hx,hg,hs,ht⟩

@[legal] theorem legal_X : Legal (@X z _ m p) := legal_fun fun _ _ h => h.1
@[legal] theorem legal_guardMap : Legal (@guardMap z _ m p) := legal_fun fun _ _ h => h.2.1
@[legal] theorem legal_src : Legal (@src z _ m p) := legal_fun fun _ _ h => h.2.2.1
@[legal] theorem legal_tube : Legal (@tube z _ m p) := legal_fun fun _ _ h => h.2.2.2

end Seat

/-- Original stock. -/
abbrev base : p.Seat where
  X := p.V
  guardMap := p.guardMap
  src := p.src
  tube := p.tube
  bare := p.ok.bareV
  bare_src := p.ok.bare_src
  epi := p.ok.epi
  guards_ok := p.ok.legal_guard
  src_ok := p.ok.legal_src
  tube_ok := p.ok.legal_tube

variable {p}

/-- Powers of a seat. -/
abbrev Seat.pow (a : p.Seat) (I : NSA.Obj.{0}) [z.G.Small I] : p.Seat where
  X := a.X.pow I
  guardMap i := (a.guardMap i).pow I
  src j := (a.src j).pow I
  tube j := tubePow (a.tube j)
  bare := a.bare.pow I
  bare_src j := (a.bare_src j).pow I
  epi j := (a.X.powSwap ..).surjective.comp (by
    rw [← Hom.range_eq_top_iff,Hom.pow_range,(a.epi j).range]
    exact HX.Obj.Sub.pi_top (by legal))
  guards_ok := by legal
  src_ok := by legal
  tube_ok := by legal

@[legal] theorem Seat.legal_pow : Legal (@Seat.pow z _ m p) := by unfold Seat.pow; legal

/-- Seat for a power of the stock. -/
abbrev deck (p : Job m) (I : NSA.Obj.{0}) [z.G.Small I] := p.base.pow I

/-- Compatibility for splicing. -/
structure Moves (a b : p.Seat) (f : a.X ⟶ₕ b.X) : Prop where
  clean : Clean f
  guards (i) : f.comp (a.guardMap i) = (b.guardMap i).comp f
  lift (j) : ∃ g : a.src j ⟶ₕ b.src j, Clean g ∧
    (f.pow p.K).comp (a.tube j) = (b.tube j).comp g

namespace Moves

theorem good {f : p.V ⟶ₕ p.V} (h : p.Good f) : Moves p.base p.base f :=
  ⟨h.1,h.2.1,fun j =>
   let ⟨g, _, hg⟩ := h.2.2
   ⟨g j, hg j⟩⟩

theorem id (a : p.Seat) : Moves a a (Hom.id a.X) :=
  ⟨.id a.bare,by simp,fun j => ⟨_,.id (a.bare_src j),by simp⟩⟩

theorem zero (a b : p.Seat) : Moves a b 0 :=
  ⟨.zero a.bare b.bare,fun i => by ext; simp,
    fun j => ⟨_,.zero (a.bare_src j) (b.bare_src j),by ext; simp⟩⟩

variable {a b c : p.Seat} {f : a.X ⟶ₕ b.X}

theorem comp {g : b.X ⟶ₕ c.X} (k : Moves b c g) (h : Moves a b f) :
    Moves a c (g.comp f) where
  clean := k.clean.comp h.clean a.bare c.bare
  guards i := by rw [Hom.comp_assoc,h.guards,← Hom.comp_assoc,k.guards,Hom.comp_assoc]
  lift j := by
    obtain ⟨_, cf, ef⟩ := h.lift j
    obtain ⟨_, cg, eg⟩ := k.lift j
    exact ⟨_,cg.comp cf (a.bare_src j) (c.bare_src j),by
      rw [←Hom.pow_comp,Hom.comp_assoc,ef,← Hom.comp_assoc,eg,Hom.comp_assoc]⟩
