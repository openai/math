module
public import OAI.NumberTheory.EllipticRank.Flux.Stratum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

/-- Simultaneous exchange. -/
def Exchange (x x' : (p.V.pow I).Sector) (y y' : (p.V.pow J).Sector) :=
  d.left b.tilt (p.deck I) x.lo + d.left b.tilt (p.deck J) y.lo ≤
    d.left b.tilt (p.deck I) x'.lo + d.left b.tilt (p.deck J) y'.lo ∧
  d.right b.tilt (p.deck I) x.hi + d.right b.tilt (p.deck J) y.hi ≤
    d.right b.tilt (p.deck I) x'.hi + d.right b.tilt (p.deck J) y'.hi

variable {x w x' : (p.V.pow I).Sector} {y y' : (p.V.pow J).Sector}

theorem lattice : b.Exchange x (x ⊓ w) w (x ⊔ w) :=
  ⟨(d.score_left b.tilt).supermod ..,(d.score_right b.tilt).supermod ..⟩

theorem splice {f} (h : Moves (p.deck I) (p.deck J) f) :
    b.Exchange x (x ⊓ y.preimage f) y (x.image f ⊔ y) :=
  ⟨(d.score_left b.tilt).splice h ..,(d.score_right b.tilt).splice h ..⟩

/-- Length on tight pairs. -/
def length (x : (p.V.pow I).Sector) := compileScale.res (b.level x).val

variable {b}

theorem Exchange.normal (e : b.Exchange x x' y y') :
    b.level x + b.level y ≤ b.level x' + b.level y' ∧
    b.rival x + b.rival y ≤ b.rival x' + b.rival y' := by
  unfold level rival
  constructor
  all_goals
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ b.step_pos.le
    rw [sub_add_sub_comm,sub_add_sub_comm]
  · exact sub_le_sub e.1 le_rfl
  · exact sub_le_sub e.2 le_rfl

/-- Level total can only increase, by at most decrease in total slack. -/
theorem Exchange.balance (e : b.Exchange x x' y y') :
    b.level x + b.level y ≤ b.level x' + b.level y' ∧
    b.level x' + b.level y' ≤ b.level x + b.level y +
      ((b.slack x + b.slack y) - (b.slack x' + b.slack y')) := by
  rw [b.conservation x,b.conservation y,b.conservation x',b.conservation y']
  exact ⟨e.normal.1, by linarith only [e.normal.2]⟩

variable [compileScale.Small I] [compileScale.Small J]

theorem Exchange.crisp (e : b.Exchange x x' y y') (hx : b.Crisp x) (hy : b.Crisp y) :
    b.Crisp x' ∧ b.Crisp y' := by
  unfold Crisp at *
  xrtrop only [e.balance,b.nn x',b.nn y',hx,hy]

theorem Crisp.inf (hx : b.Crisp x) (hw : b.Crisp w) :
    b.Crisp (x ⊓ w) := (b.lattice.crisp hx hw).1

theorem Crisp.sup (hx : b.Crisp x) (hw : b.Crisp w) :
    b.Crisp (x ⊔ w) := (b.lattice.crisp hx hw).2

theorem Tight.inf (hx : b.Tight x) (hw : b.Tight w) : b.Tight (x ⊓ w) :=
  ⟨le_inf hx.1 hw.1,inf_le_left.trans hx.2.1,hx.2.2.inf hw.2.2⟩

theorem Tight.sup (hx : b.Tight x) (hw : b.Tight w) : b.Tight (x ⊔ w) :=
  ⟨hx.1.trans le_sup_left,sup_le hx.2.1 hw.2.1,hx.2.2.sup hw.2.2⟩

theorem Tight.bounded (hx : b.Tight x) : compileScale.Mod (b.level x).val := by
  have u := hx.2.2.holds (y := b.s.pow I) (hx.1.1.trans x.le)
  have v := b.tight_n.2.2.holds (y := x) (x.le.trans hx.2.1.2)
  rw [level_s] at u
  rw [level_n] at v
  xrtrop only [u,v,compileScale.small_mod I]

theorem Tight.same (hx : b.Tight x) :
    (b.length x).val =ₐ[compileScale.v] (b.level x).val := by
  unfold length; trop only [Scale.res_approx hx.bounded]

theorem Tight.mono (hx : b.Tight x) (hw : b.Tight w) (le : x ≤ w) :
    b.length x ≤ b.length w := by
  rtrop only [hx.same,hw.same,hw.2.2.holds (y := x) (le.1.trans w.le)]

/-- Exchange within tight stratum conserves length. -/
theorem Exchange.add (e : b.Exchange x x' y y')
    (hx : b.Tight x) (hy : b.Tight y) (hx' : b.Tight x') (hy' : b.Tight y') :
    b.length x' + b.length y' = b.length x + b.length y := by
  have a := e.balance
  have k : ((b.level x' + b.level y') - (b.level x + b.level y)).val =ₐ[compileScale.v] 0 := by
    have cx := hx.2.2
    have cy := hy.2.2
    unfold Crisp at cx cy
    xrtrop only [a,cx,cy,b.nn x',b.nn y']
  xrtrop only [k,hx.same,hy.same,hx'.same,hy'.same]

theorem Tight.modular (hx : b.Tight x) (hw : b.Tight w) :
    b.length (x ⊓ w) + b.length (x ⊔ w) = b.length x + b.length w :=
  b.lattice.add hx hw (hx.inf hw) (hx.sup hw)

variable (b)

/-- Length on tight pairs with legality. -/
def certified (x : (p.V.pow I).Sector) (h : b.Tight x) :=
  compileScale.res' (b.level x).val h.bounded

@[legal] theorem legal_certified :
    Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] [compileScale.Small I] =>
      b.certified (I := I)) := by
  legal_intro P K lk i li j lj x lx h lh
  have l : Plot (fun a => b.level (x a)) := by legal
  obtain ⟨g,e⟩ := l.asLegal.approxRes
  apply plot_iff_legal.mpr
  change Legal (fun a => b.length (x a))
  exact legal_of_approx (fun a => g a) (by legal) (fun a => by
    xrtrop only [e a,(h a).same])

omit [compileScale.Small I] in
theorem length_s : b.length (b.s.pow I) = 0 := by
  rw [length,level_s]
  xrtrop

theorem length_n : b.length (b.n.pow I) = compileScale.res (hcard I) := by
  rw [length,level_n]
  xrtrop only [compileScale.small_mod I]
