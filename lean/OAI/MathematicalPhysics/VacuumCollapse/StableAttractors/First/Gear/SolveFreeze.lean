module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveLawGas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Additional
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Convergence on punctured windows

No periodicity needed. `Gear.Freeze` is convenient e.g. for passing to the limit in
the local equations. Related by embedding to the Sobolev
version `Gear.StripLim` (see `Freeze.stripLim`, `StripLim.freeze`, `Freeze.strip_cv` below).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear

set_option autoImplicit false

open Filter
open scoped FastAdditive

/-- Classical convergence of each tap on every compact set away from zero.
Plus global regularity on punctured space, exact representative conditions. -/
structure Freeze {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F]
    (n : ℕ∞) (f : ℋ F) (g : F) : Prop where
  reg : Ev (C n f)
  reg₀ : C n g
  tap (i : Tap F) : Red.Frost n (tap i f) (tap i g)

variable {F G : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F]
  [Gear G] [AddCommGroup G] [Module ℝ G] [Lawful G]
  {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f g : ℋ F} {f₀ g₀ : F} {p : ℋ (F × G)} {p₀ : F × G} {n : ℕ∞}

lemma Freeze.fst (h : Freeze n p p₀) : Freeze n p.1 p₀.1 :=
  ⟨h.reg.mono C.fst, h.reg₀.fst, fun i => h.tap (.inl i)⟩

lemma Freeze.snd (h : Freeze n p p₀) : Freeze n p.2 p₀.2 :=
  ⟨h.reg.mono C.snd, h.reg₀.snd, fun i => h.tap (.inr i)⟩

lemma Freeze.prod {v : ℋ G} {v₀ : G} (h : Freeze n f f₀) (hv : Freeze n v v₀) :
    Freeze n (f, v) (f₀, v₀) := by
  refine ⟨?_, h.reg₀.prod hv.reg₀, Sum.rec h.tap hv.tap⟩
  evt [h.reg, hv.reg] with a b
  exact a.prod b

lemma Freeze.lower (h : Freeze n f f₀) {l : ℕ∞} (hl : l ≤ n) : Freeze l f f₀ :=
  ⟨h.reg.mono fun a => a.lower hl, h.reg₀.lower hl,
    fun i _ ne _ cv => (h.tap i _ ne _ cv).lower hl⟩

lemma Freeze.congr (h : Freeze n f f₀) (he : Ev (f = g)) : Freeze n g f₀ := by
  refine ⟨?_, h.reg₀, fun i _ ne _ cv => (h.tap i _ ne _ cv).congr ?_ EventuallyEq.rfl⟩
  · evt [h.reg, he] with a b
    rwa [← b]
  · evt [he]
    rw [he]

lemma C.freeze (h : C n f₀) : Freeze n f₀ f₀ :=
  ⟨Ev.const_iff.mpr h, h, fun i _ ne _ cv => .fixed (h.tap i _ ne) cv⟩

lemma Freeze.add (h : Freeze n f f₀) (hg : Freeze n g g₀) :
    Freeze n (f+g) (f₀+g₀) := by
  refine ⟨?_, h.reg₀.add hg.reg₀, fun i => ?_⟩
  · evt [h.reg, hg.reg] with a b
    exact a.add b
  · simp only [map_add]
    exact fun _ ne _ cv => (h.tap i _ ne _ cv).add (hg.tap i _ ne _ cv)

lemma Freeze.smul (h : Freeze n f f₀) {c : ℋ ℝ} {c₀ : ℝ} (hc : Cv c c₀) :
    Freeze n (c • f) (c₀ • f₀) := by
  refine ⟨h.reg.mono fun a => a.smul c, h.reg₀.smul _, fun i => ?_⟩
  simp only [map_smul]
  exact fun _ ne _ cv => (CvJet.const hc).smul (h.tap i _ ne _ cv)

lemma Freeze.neg (h : Freeze n f f₀) : Freeze n (-f) (-f₀) := by
  simpa only [neg_one_smul] using h.smul (tendsto_const_nhds (x := (-1 : ℝ)))

lemma Freeze.sub (h : Freeze n f f₀) (hg : Freeze n g g₀) :
    Freeze n (f-g) (f₀-g₀) := by
  simp only [sub_eq_add_neg]
  exact h.add hg.neg

lemma Freeze.uniq (h : Freeze n f f₀) (hg : Freeze n f g₀) : f₀ = g₀ := by
  apply Lawful.ext h.reg₀.rep hg.reg₀.rep
  intro i
  funext x
  by_cases e : x = 0
  · subst x
    exact (origin h.reg₀.rep i).trans (origin hg.reg₀.rep i).symm
  · exact tendsto_nhds_unique (h.tap i _ e _ tendsto_const_nhds).val
      (hg.tap i _ e _ tendsto_const_nhds).val

lemma Freeze.frost {u : ℋ (X d → E)} {u₀ : X d → E} (h : Freeze n u u₀) :
    Red.Frost n u u₀ := h.tap ()

variable {m : ℕ} {s : ℝ}

lemma Freeze.stripLim (h : Freeze m f f₀) (l : s ≤ m) : StripLim s f f₀ := by
  apply stripLim_of_tap
  intro i j
  exact (DSS.stripNorm_cv_of_cvJet (fun _ _ ne => h.tap i _ ne _) DSS.window_χ j l).2

lemma StripLim.freeze [Thin F] {k : ℋ ℕ} {k₀ : ℕ}
    (h : StripLim s f f₀) (r : Ev (Has k s f)) (r₀ : Has k₀ s f₀) (l : 4 + (m : ℝ) < s) :
    Freeze m f f₀ :=
  ⟨r.mono fun a => a.c l, r₀.c l, fun i _ ne _ cv =>
    DSS.cvJet_of_stripNorm ((add_le_add_left (Thin.half i) _).trans_lt l)
      (fun j => r.mono fun a => (a.tap i).loc DSS.window_χ j) ((r₀.tap i).loc DSS.window_χ)
      (h.tap i) _ _ ne cv⟩

lemma Freeze.strip_cv (h : Freeze m f f₀) (l : s ≤ m) (i : ℤ) :
    Cv (strip i s f) (strip i s f₀) := by
  have hr := (h.stripLim l).cv i
  let b := h.reg₀.punc.lower l
  have a := h.reg.mono fun u => u.punc.lower l
  have lb := hr.const_sub (strip i s f₀)
  have ub := hr.add_const (strip i s f₀)
  rw [sub_zero] at lb
  rw [zero_add] at ub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lb ub ?_ ?_
  · refine a.mono fun a => sub_le_iff_le_add.mpr ?_
    simpa only [sub_sub_cancel] using a.strip_sub (a.sub b) i
  · refine a.mono fun a => ?_
    simpa only [sub_add_cancel] using (a.sub b).strip_add b i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear
