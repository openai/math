module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boundary
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost

/-!
# Stationarity and fresh columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

section
omit [Wires.ExtensionKit]
variable {B : Bench} (s : Socket B)
variable {X Y : B.N}

abbrev run (m) (p : Sb (s.eye.eval X)) := (s.ctrl.run m).wireSb p

lemma run_range (m) (f : Mor (s.eye.eval X) (s.eye.eval Y)) :
    run s m f.range = (s.eye.store.move m f).range := by
  rw [run, ← Mor.push_top, RawPP.Hom.wireSb_push, RawPP.Hom.wireSb_top, Mor.push_top,
    ← s.fit.move]
  rfl

lemma passive_ker_supported (f : Mor X Y) :
    s.ctrl.Supports ⊥ (s.eye.eval.map f).ker := by
  have h m : run s m (s.eye.eval.map f).ker = (s.eye.eval.map f).ker := by
    rw [run, ← Mor.pull_bot, RawPP.Hom.wireSb_pull, RawPP.Hom.wireSb_bot,
      RawPP.Hom.mapWire_map]
  exact fun {m n} _ => (h m).trans (h n).symm

lemma fresh_column (hr : s.eye.Rich)
    (f : Mor (s.eye.eval X) (s.eye.eval Y)) {Z : B.N} (p : Sb (s.eye.eval Z))
    (hp : s.ctrl.Supports ⊥ p) :
    ∃ g : Mor (s.eye.eval Z) (s.eye.eval Z),
      s.eye.active.Commute f g ∧ p = g.range := by
  obtain ⟨r,t,hf⟩ := s.eye.store.exists_tiny f
  obtain ⟨m,h⟩ := B.S.fresh 1 t
  have d : Disjoint r (B.S.act m ⊤) :=
    (Disjoint.symm disjoint_sdiff_self_left).mono_right h
  obtain ⟨g,rfl⟩ := hr.range p
  refine ⟨_, hf.commute (s.eye.store.supports_move m (s.eye.map g)) d, ?_⟩
  rw [← run_range]
  exact (hp.fix (by intro t e; rw [le_bot_iff.mp e]; simp)).symm

end

lemma spread_run {A : Cloud} [QLinear A.C] (w : Height)
    (m) {X : A.N} (p : Sb (A.W.aperture w X)) :
    A.spread w X (run (A.armorSocket w) m p) = A.R.moveSb m (A.spread w X p) := by
  obtain ⟨g,rfl⟩ := (A.armor.rich w).range p
  erw [run_range, spread_range, spread_range, A.R.moveSb_range]
  rfl

lemma Boat.wash_run (q : Boat) (w : Height) (m) (X) (p) :
    q.wash w X (run (q.D.socket w) m p) =
      run (q.E.socket w) m (q.wash w X p) := by
  have h t : q.e.spread w X (q.wash w X t) = q.ep.sp (q.d.spread w X t) :=
    q.ep.spread_tintWash t
  apply (q.e.spread w X).injective
  erw [h, spread_run, spread_run, h, q.move]

lemma Boat.wash_supports (q : Boat) (w : Height)
    {r} {X} {p : Sb (q.dv w X)} (h : (q.D.ctrl w).Supports r p) :
    (q.E.ctrl w).Supports r (q.wash w X p) :=
  fun {m n} e => (q.wash_run w m X p).symm.trans
    ((congrArg _ (h e)).trans (q.wash_run w n X p))

namespace Fleet
variable (q : Fleet) (w : Height) (g : PIT.Grade)

lemma rootLoD_supported :
    (q.E.ctrl w).Supports ⊥ (q.rootLoD w g) := by
  apply q.wash_supports w (p := (q.cameoD w g).lo)
  erw [Coat.cameo_lo]
  exact passive_ker_supported (q.D.socket w) _

lemma rootLoA_supported :
    (q.E.ctrl w).Supports ⊥ (q.rootLoA w g) := by
  apply (q.ferry w).supports (q.coeff g) (fun i => (q.cameoA w g i).lo)
  intro i
  erw [Coat.cameo_lo]
  exact passive_ker_supported (q.A.socket w) _

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
