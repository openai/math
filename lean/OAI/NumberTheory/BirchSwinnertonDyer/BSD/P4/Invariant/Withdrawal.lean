module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Keyway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Puffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Support
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Pair

/-!
# Cutoff returns using section precision

On expansions, the cutoff retraction can be read at finite precision
by dividing the section and then expanding at the earlier cutoff.
Closedness of support lets `withdrawal` pass to the limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol

variable {C : Context}
open XTide Filter Topology DSeq

private lemma Dot.rational {X Y : Raw C.R.A} {f : (rat C.R).obj X ⟶ (rat C.R).obj Y}
    (hf : f.over (C.inBlockQ C.model.axes)) :
    Dot C X Y ((Ban.evalRaw C.R.W.archAQ).map f) := by
  intro k l
  let ρ := C.R.W.archAQ
  change End.of (Ban.evalIncl ρ _ k ≫ (Ban.evalRaw ρ).map f ≫ Ban.evalProj ρ _ l) ∈ _
  rw [Ban.evalIncl_map_proj]
  exact hf l k

theorem ink_band {X Y : Raw C.R.A} {f : (rat C.R).obj X ⟶ (rat C.R).obj Y}
    (hf : f.over (C.inBlockQ C.model.axes)) :
    Ink C ((RCat.core _ _).obj X) ((RCat.core _ _).obj Y) (C.R.W.bandArch.map f) :=
  fun _ _ => Dot.rational hf

private lemma fee_limit {T : Type*} [Category* T] [Preadditive T] [CostCat T]
    {X Y : DSeq T} {f : X.prop ⟶ Y.prop} {p : ℕ → (X.prop ⟶ Y.prop)} {c r : ℝ}
    (h : Approximates (fun n : ℕ => ell n) (fun n => fee c r n) (fun _ => f) p)
    (i j) : Tendsto (fun n => p n i j) atTop (𝓝 (f i j)) := by
  suffices Tendsto (fun n => p n i j - f i j) atTop (𝓝 0) from
    by simpa only [sub_add_cancel, zero_add] using this.add_const (f i j)
  have hx : Weight (fun n : ℕ => ell n) (fun n => fee c r n)
      (fun n => p n i j - f i j) :=
    h.symm.cost.entry (y := fun _ => i) (x := fun _ => j) (.const ..) (.const ..)
  refine Read.tendsto_decay (S := weightSys.{0} _) (r := 0) (budget_pos c r)
    ((hx.reindex Prod.snd).of_le fun _ => ?_)
  rw [Read.decay_of_ge (Nat.cast_nonneg _),zero_sub]

private lemma precision {X Y : Shore.L C.R} {c r : ℝ}
    {f : (lit C.R.W).obj X ⟶ (lit C.R.W).obj Y}
    {p : ℕ → ((lit C.R.W).obj X ⟶ (lit C.R.W).obj Y)}
    (h : Approximates (X := fun _ => ((lit C.R.W).obj X).seq)
      (Y := fun _ => ((lit C.R.W).obj Y).seq)
      (fun n : ℕ => ell n) (fun n => fee c r n) (fun _ => f) p)
    (hp : ∀ n, Ink C X Y (p n)) : Ink C X Y f := by
  intro i j
  exact Dot.closed.mem_of_tendsto (fee_limit h i j) (.of_forall fun n => hp n i j)

variable (U : Primary) (b : C.Coast)

private abbrev sea := (C.buoy U b).toShore

variable {q r : ℝ} (e : q ≤ r)

private lemma finite_back (reg : (sea U b).spindrift.Regular)
    (v : Place ℚ) (hv : v ≠ Shore.arch) (k l) :
    Dot C ((((sea U b).X r).band v).B k l) ((((sea U b).X q).band v).B k l)
      (reg.back e v k l) := by
  cases v with
  | infinite i => cases i; exact (hv rfl).elim
  | finite p =>
    obtain ⟨g,eg,hg⟩ := (C.rock_valid b).finite_retraction_over U e p k l
    let G := Ban.evalRaw C.R.W.archAQ
    have := reg e (.finite p) k l
    have eq : reg.back e (.finite p) k l = G.map g := by
      rw [← cancel_epi ((sea U b).spindrift.alphaBand e (.finite p) k l),
          Tide.Regular.alphaBand_back]
      rw [Tide.push_alphaBand] at eg
      erw [Tide.push_alphaBand]
      exact (show 𝟙 _ = G.map _ ≫ _ by rw [← G.map_comp,eg,G.map_id])
    rw [eq]
    exact Dot.rational (fun i j => C.inBlockQ_mono (C.rock_valid b).subset (hg i j))

private lemma pull_ink {c : ℝ} (d : Full Place.sizeR c (sea U b).spindrift)
    (s : Span (sea U b).spindrift q r) :
    Ink C ((RCat.core _ _).obj (((sea U b).X r).E s.a))
      ((RCat.core _ _).obj (((sea U b).X q).E s.b)) (d.pull e s) := by
  let w := (exists_ne Shore.arch).choose
  have f := frame_over C U b q
  have g := frame_over C U b r
  let l := (sea U b).probeEnd q s.b w
  intro i j
  exact Dot.comp (.lit (g.obj.inc s.lo s.le))
    (Dot.comp (.lit (g.obj.read w l s.high le_rfl))
      (Dot.comp (finite_back U b e (d.regular ()) w (exists_ne Shore.arch).choose_spec _ _)
        (.lit (f.detect (low_toLow ..) s.hi (bump_toLow ..)))))

private lemma lit_expand {X : Shore C.R} (v : Place ℚ) {a} (ha : (X.X q).High a) :
    (lit C.R.W).map ((X.sea q).expand v ha) = X.play.openAt v ha :=
  MatSystem.hom_ext (congrArg DSeq.Hom.mat
    ((X.sea q).coords.push_expand (realA _) (X.toTide.canPush _ q) v ha).symm)

/-- Recover any local Laurent transition inverse. -/
lemma withdrawal (v : Place ℚ) {g}
    (hg : litLMap v ((C.buoy U b).rise e) ≫ g = 𝟙 _) :
    Ink C (((C.buoy U b).sea r).LA v) (((C.buoy U b).sea q).LA v) g := by
  let X := sea U b
  obtain ⟨c,d⟩ : ∃ c, Full Place.sizeR c X.spindrift := (C.breezy_buoy U b).full
  refine via_expand (X.sea r) v (frame_over C U b r) ?_
  intro a ha
  rw [X.litStep] at hg
  rw [lit_expand]
  refine precision (d.replay X.play e ha v hg) fun n => ?_
  let s := Span.castOut X.spindrift q r ha n
  have t := ink_expand (X.sea q) v (frame_over C U b q) s.hi
  rw [lit_expand] at t
  exact (pull_ink U b e d s).comp t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
