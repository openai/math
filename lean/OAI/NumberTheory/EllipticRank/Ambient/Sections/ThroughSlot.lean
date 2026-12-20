module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.LinePress

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open NSA Growth HX ScaleSeq
open Gate Gems FQ
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater

namespace Production.Panel
variable {z : Production} {S : z.Shape} (p : z.Panel S)
variable {f g : Flyer z.toScenery} {k l : z.U}

open scoped Classical

/-- No entropy loss for exact radix placement with widths fitting as specified, by fold saving. -/
lemma through [DeskTheory.Laws z.theater.P]
    (px : f.Print (z.item k).sku z.tix) (py : g.Print (z.item l).sku z.tix)
    (pr : z.Curtained) {m : ℕ} (pos : 0 < m) {a : z.Path} {x y : ℝ}
    (xw : f.span a = x) (yw : g.span a = y)
    (xe : ∀ i, i ≠ a → f.span i = 0) (ye : ∀ i, i ≠ a → g.span i = 0)
    (xt : x ≤ z.dial.width) (sq : 10 ≤ z.n * z.fold)
    (head : x ≤ Real.log m / z.n) (tail : y + Real.log m / z.n ≤ z.dial.width + 1/z.n) :
    z.heardEnt (p.duo k l) (p.zip a a (m • 1)) = z.heardEnt (p.duo k l) LinearMap.id := by
  unfold Production.heardEnt
  apply congrArg (· / z.entryUnit)
  refine Eq.trans (Flow.Ctx.ent_inj _ ?_) (Flow.Ctx.ent_inj _ ?_).symm
  · have n := z.stage.n_pos
    change 0 < (z.n : ℝ) at n
    rw [le_div_iff₀' n] at head
    rw [Gate.Dial.width, ← add_div, le_div_iff₀' n, mul_add, mul_div_cancel₀ _ n.ne'] at tail
    rw [Gate.Dial.width, le_div_iff₀' n] at xt
    apply p.hear_recover px py pr _ _ pos (fun i h => ⟨xe i h,ye i h⟩)
    · rw [xw]
      linarith only [head,sq]
    rw [xw,yw, ← le_sub_iff_add_le]
    exact max_le (by linarith only [xt,sq]) (by linarith only [tail,sq])
  · exact z.call_injective _

end Production.Panel

namespace Run
variable (z : Run)

lemma empty_cube_width (x) (a) (ne : a ≠ z.here) :
    (z.cube x).width a = 0 := by
  rcases z.paths a with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [Advert.width_in,Playhouse.cube,Playhouse.card_x']
    exact fun e => ne (congrArg z.stepIn e)
  · by_cases e : j = 0
    · subst j
      rw [Advert.width_there,Playhouse.cube,Playhouse.card_y]
    · exact Advert.width_empty _ e

variable [z.toPlayhouse.OffBook]
lemma masterFits : 2 * z.master ≤ z.widthTape :=
  by trop only [z.tape,z.facts]

variable [PrismAPI]

/-- Two cube spool inputs. -/
abbrev clips (x y : ℝˢ) : z.Pool z.Double :=
  z.duet (z.cubeKey x) (z.cubeKey y)

/-- Same for two cubes. -/
lemma head_clear {x y} (hx : z.Size x) (hy : z.Size y) {m : ℕˢ} (p : 0 < m)
    (head : x ≤ z.cfg.logSize m)
    (tail : y + z.cfg.logSize m ≤ z.widthTape + 1/z.n) :
    z.heard (z.clips x y) (z.smash z.here (m • 1)) =
      z.heard (z.clips x y) (Knobs.id (K := z.feed.knobs) _) := by
  have s := z.score
  have px := z.cube_print hx
  have py := z.cube_print hy
  have pr := z.curtain
  have xw := z.cube_width x
  have yw := z.cube_width y
  have xe := z.empty_cube_width x
  have ye := z.empty_cube_width y

  have xt := hx.2.trans (show z.master ≤ z.widthTape by trop only [z.masterFits])
  have sq : 10 ≤ z.n * z.fold := by trop only [z.facts,z.weather]
  gstd with p head tail s px py pr xw yw xe ye xt sq
  have := s.laws
  exact F.through px py pr p xw yw xe ye xt sq head tail

/-- Hence dimension of radix join covers both nominal sizes. -/
lemma pair_through {x y} (hx : z.Size x) (hy : z.Size y) {m : ℕˢ} (p : 0 < m)
    (head : x ≤ z.cfg.logSize m)
    (tail : y + z.cfg.logSize m ≤ z.widthTape + 1/z.n) :
    z.base.unit * z.G.res x + z.base.unit * z.G.res y ≤
      (z.axis x ⊔ (z.axis y).image (z.motor.slide m)).dim := by
  have h := z.feed_duet (z.cubeKey x) (z.cubeKey y)
  have d := z.size_image h (z.smash z.here (m • 1))
  have e := z.size_image h (Knobs.id (K := z.feed.knobs) _)
  rw [z.head_clear hx hy p head tail] at d
  have eq := d.trans e.symm
  rw [z.smash_rc, Zone.image_id, duet, z.rc_combine (z.feed_lot _) (z.feed_lot _),Zone.dim_prod] at eq
  apply (add_le_add (z.le_dim_cube hx) (z.le_dim_cube hy)).trans
  exact (Scale.R.eq_iff.mpr eq).ge
