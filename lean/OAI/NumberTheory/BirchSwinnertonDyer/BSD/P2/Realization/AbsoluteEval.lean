module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Eval

/-!
# Evaluating AQ

Between two projectives over AQ, an AQ arrow gives a QForm arrow.
Its entries are detected after realization at any one place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P3.Vol Log Probe

variable (R : Realization)

abbrev lEval := Lat.evalRaw R.W.actAQ
abbrev qEval := R.lEval ⋙ Lat.toQFunctor _

abbrev qFrame (X) := (Lat.rawFrame R.W.actAQ X).push (Lat.toQFunctor _)

variable {X Y : Raw R.AQ}

abbrev qEntry (f : R.qEval.obj X ⟶ R.qEval.obj Y) (j : Y.shape) (i : X.shape) :
    R.W.toQ ⟶ R.W.toQ :=
  (R.qFrame X).incl i ≫ f ≫ (R.qFrame Y).proj j

theorem qEntry_ext {f g : R.qEval.obj X ⟶ R.qEval.obj Y}
    (h : ∀ j i, R.qEntry f j i = R.qEntry g j i) : f = g :=
  (R.qFrame X).entry_ext (R.qFrame Y) fun i j => h j i

theorem qEntry_map (f : X ⟶ Y) (j i) :
    R.qEntry (R.qEval.map f) j i = (R.W.actAQ (f.matrix j i)).coeHom.toQ := by
  unfold qEntry
  have : R.qEval.map f = (R.qFrame X).map (R.qFrame Y) f := by
    unfold qFrame
    rw [Raw.Frame.push_map, Lat.rawFrame_map]
    rfl
  rw [this]
  exact (R.qFrame X).incl_map_proj _ _ _ _

/-- Finite-place realization has these entries. -/
def SeeFin (f : R.qEval.obj X ⟶ R.qEval.obj Y)
    (p : Nat.Primes) (c : Matrix Y.shape X.shape (R.F p)) : Prop :=
  ∀ j i, QForm.adicMap p (R.qEntry f j i) = (R.fc p (c j i)).coeHom


/-- Infinite-place realization has these entries. -/
def SeeArch (f : R.qEval.obj X ⟶ R.qEval.obj Y)
    (c : Matrix Y.shape X.shape (End R.W.arch)) : Prop :=
  ∀ j i, QForm.archMap (R.qEntry f j i) = (c j i).coeHom.hom

theorem seeFin_map (f : X ⟶ Y) (p : Nat.Primes) :
    R.SeeFin (R.qEval.map f) p (f.matrix.map (R.af p)) := by
  intro j i
  rw [qEntry_map, Lat.adicMap_toQ]
  exact (R.fc_af p _).symm

theorem seeArch_map (f : X ⟶ Y) :
    R.SeeArch (R.qEval.map f) (f.matrix.map R.W.archAQ) := by
  intro j i
  rw [qEntry_map, Lat.archMap_toQ]
  rfl

variable {R}

theorem SeeFin.unique {f g : R.qEval.obj X ⟶ R.qEval.obj Y}
    {p : Nat.Primes} {c}
    (hf : R.SeeFin f p c) (hg : R.SeeFin g p c) :
    f = g :=
  R.qEntry_ext fun j i =>
    QForm.realizeMap_injective (.finite p) ((hf j i).trans (hg j i).symm)

theorem SeeArch.unique {f g : R.qEval.obj X ⟶ R.qEval.obj Y} {c}
    (hf : R.SeeArch f c) (hg : R.SeeArch g c) :
    f = g :=
  R.qEntry_ext fun j i =>
    QForm.realizeMap_injective (.infinite ratInf) ((hf j i).trans (hg j i).symm)


/-! ## Joint denominator -/

open Filter

section
variable {I : Type} {X Y : I → Raw R.AQ}

/-- Jointly tame family of supported integral matrices. -/
def Cleared (S : I → Subring R.AQ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  R.W.plotAQ.Shows (.basic 0) (fun i => S i ⊓ R.W.iAQ) f

theorem Cleared.arrows {S} {f : ∀ i, X i ⟶ Y i} (h : Cleared S f) (i) :
    ∃ g : (R.lEval.obj (X i)).form ⟶ (R.lEval.obj (Y i)).form,
      Form.homQ g = R.qEval.map (f i) := by
  unfold Cleared at h
  exact ⟨_, Lat.homQ_form (R.lEval.map (f i)) (Lat.integral_evalRaw_map _ _ fun j k =>
    (h.over i j k).2)⟩

theorem eventually_cleared {S} {f : ∀ i, X i ⟶ Y i}
    (h : R.W.plotAQ.Shows (.basic 0) S f) :
    ∀ᶠ n : ℕ in atTop, Cleared S (fun i => n.factorial • f i) := by
  obtain ⟨d,pos,m⟩ := (R.W.plotAQ_good_iff.mp h.good).2 1
  filter_upwards [eventually_ge_atTop d] with n hn
  have sh (a : ℕ) : R.W.plotAQ.Shows (.basic 0) S (fun i => a • f i) := by
    induction a with
    | zero =>
      simp only [zero_nsmul]
      exact Plot.Shows.zero h.good.col h.good.row
    | succ a ih => simp only [succ_nsmul]; exact ih.add h

  refine ⟨fun i j k => ⟨(sh _).over i j k, ?_⟩,(sh _).good⟩
  have e (a : ℕ) : (a • f i).matrix j k = a • (f i).matrix j k := by
    induction a with
    | zero => rw [zero_nsmul,zero_nsmul]; rfl
    | succ a ih => rw [succ_nsmul,succ_nsmul,← ih]; rfl
  obtain ⟨u,hu⟩ := Nat.dvd_factorial pos hn
  rw [e,hu,mul_comm, mul_smul]
  exact nsmul_mem (m i (by simp [Budget.basic,Budget.u]) j k) _

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
