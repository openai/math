module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Viewer
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Rack.Escalator
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Supplement

/-!
# Slits under adding new test coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Viewer

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [Group K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    [SecondCountableTopology K] {I : Type} [Fintype I]
    {S : Site K} {E : Engine S} {ι κ : Type}
    {U : UFrame ι} {A : ι → Tray K I}
    {V : UFrame κ} {B : κ → Tray K I}
    (X : Viewer E U A) (Y : Viewer E V B)
    (p : Supplement U A V B) (w : Shape I)

/-- Preservation of measurements in the actual slit ultraproducts
when extending with further tests.
Together with `Supplement.enlarge`, explains the catalog convention.
(Use joint relation and compare ranks, e.g. of meets; thus transports
all lattice comparisons on the specified expressions.)

We need only preservation of named cuts and actions on them, not
extension of an invariant subobject arbitrary outside the data.
The relations specify actual pointwise-limiting actions. Continuity
extends to closed-lattice measurements as usual. -/
structure Montage where
  matchCut : (X.film w).L → (Y.film w).L → Prop
  bot : matchCut ⊥ ⊥
  top : matchCut ⊤ ⊤
  axis (i t) : matchCut ((X.film w).axis i t) ((Y.film w).axis i t)
  slit {i j} (ne : i ≠ j) (F) : matchCut (X.slit w ne F) (Y.slit w ne F)
  sup {x y x' y'} (h : matchCut x y) (h' : matchCut x' y') :
    matchCut (x ⊔ x') (y ⊔ y')
  inf {x y x' y'} (h : matchCut x y) (h' : matchCut x' y') :
    matchCut (x ⊓ x') (y ⊓ y')
  rank {x y} (h : matchCut x y) : rk x = rk y
  img {i j r} (a : Signal U A i j r) {x y} (h : matchCut x y) :
    matchCut (((X.film w).act a).img x) (((Y.film w).act (p.up a)).img y)
  pre {i j r} (a : Signal U A i j r) {x y} (h : matchCut x y) :
    matchCut (((X.film w).act a).pre x) (((Y.film w).act (p.up a)).pre y)

variable (f : ∀ n, ((X.boxes (p.s n)).rack w).Escalator ((Y.boxes n).rack w) (p.link n))

open Filter _root_.Topology

inductive Fit :
    (X.film w).L → (Y.film w).L → Prop
  | cls {x : ∀ n, ((X.boxes n).rack w).Out} {y : ∀ n, ((Y.boxes n).rack w).Out} (h : ∀ n, (f n).Match (x (p.s n)) (y n)) :
      Fit ((X.film w).cls x) ((Y.film w).cls y)

def montage
    (g : ∀ n {i j} (ne : i ≠ j) F, (f n).map ((X.boxes (p.s n)).ray w ne F) =
      (Y.boxes n).ray w ne F) : Montage X Y p w where
  matchCut := Fit X Y p w f
  bot := by rw [(X.film w).bot_cls,(Y.film w).bot_cls]; exact .cls (fun n => (f n).bot)
  top := by rw [(X.film w).top_cls,(Y.film w).top_cls]; exact .cls (fun n => (f n).top)
  axis i t := .cls fun n => (f n).cut _ _ (by
    simpa [Stage.axis,Seed.byPad] using (f n).lit (.axis i t))
  slit ne F := .cls fun n => (f n).cut _ _ (g n ne F)
  sup := by
    rintro _ _ _ _ ⟨h⟩ ⟨k⟩
    rw [Roll.sup_cls,Roll.sup_cls]
    exact .cls fun n => (h n).sup (k n)
  inf := by
    rintro _ _ _ _ ⟨h⟩ ⟨k⟩
    rw [Roll.inf_cls,Roll.inf_cls]
    exact .cls fun n => (h n).inf (k n)
  rank := by
    rintro _ _ @⟨x,y,h⟩
    apply (div_left_inj' w.vol_pos.ne').mp
    exact tendsto_nhds_unique (((X.film w).frac x).comp p.s.tendsto |>.congr
      (fun n => (h n).rate)) ((Y.film w).frac y)
  img := by
    rintro i j r a _ _ ⟨h⟩
    rw [Film.act,Film.act, Film.img,Film.img]
    refine .cls (fun n => ?_)
    simp only [Supplement.up]
    cases a.idx (p.s n)
    · exact h n
    · exact (h n).img _
  pre := by
    rintro i j r a _ _ ⟨h⟩
    rw [Film.act,Film.act,Film.step,Film.step,Roll.pre,Roll.pre]
    refine .cls (fun n => ?_)
    simp only [Supplement.up]
    cases a.idx (p.s n)
    · exact h n
    · exact (h n).pre _

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Viewer
