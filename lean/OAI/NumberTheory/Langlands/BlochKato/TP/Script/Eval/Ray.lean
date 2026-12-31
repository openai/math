module

public import OAI.NumberTheory.Langlands.ED.PencilBasic
public import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# Action grids

Packaging elliptic arrows with positive-width states at both ends.
Linearize freely on functions so only products require degree checks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion
open scoped Ac

variable [Division] [TorsionData] {C : Ac} {d I : Type} [Fintype d]

abbrev Fun (d : Type) := (d → P) → K0

structure Ray (w : I → Width d) (X : I → C) where
  go (i j : I) : Fun d →+ Mor (X i) (X j)
  one (i : I) : go i i 1 = aid _
  seq {i j k : I} {f g} : f ∈ gamma (w j - w i) → g ∈ gamma (w k - w j) →
    go i j f ≫ₐ go j k g = go i k (f*g)

namespace Ray

variable {w : I → Width d} {X : I → C} (a : Ray w X)

lemma comm {i j k l : I} (e : w l - w k = w j - w i)
    {f g} (hf : f ∈ gamma (w j - w i)) (hg : g ∈ gamma (w k - w i)) :
    a.go i j f ≫ₐ a.go j l g = a.go i k g ≫ₐ a.go k l f := by
  rw [a.seq hf, a.seq hg, mul_comm]
  · rwa [e]
  · rwa [show w l - w j = w k - w i by rw [sub_eq_sub_iff_sub_eq_sub, e]]

def post {D : Ac} (F : AF C D) : Ray w (fun i => F (X i)) where
  go i j := (F.mapHom _ _).comp (a.go i j)
  one i := by change F.map (a.go i i 1) = _; rw [a.one, F.map_aid]
  seq hf hg := by change F.map _ ≫ₐ F.map _ = F.map _; rw [← F.map_seq, a.seq hf hg]

lemma post_go {D : Ac} (F : AF C D) (i j f) :
    (a.post F).go i j f = F.map (a.go i j f) := rfl

end Ray

variable [TorsionLaws] {W V : Width d}

def emit (W V : Width d) : Fun d →ₗ[K0] Division.Arrow W V :=
  (LinearMap.exists_leftInverse_of_injective arEval
    (LinearMap.ker_eq_bot.mpr (TorsionLaws.injective W V))).choose

lemma emit_eval (f : Division.Arrow W V) : emit W V (arEval f) = f :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective arEval
    (LinearMap.ker_eq_bot.mpr (TorsionLaws.injective W V))).choose_spec _

lemma eval_emit {f} (hf : f ∈ gamma (V-W)) : arEval (emit W V f) = f := by
  rw [gamma_eq_range] at hf
  obtain ⟨g,rfl⟩ := hf
  rw [emit_eval]

lemma emit_one (W : Width d) : emit W W 1 = Division.id W :=
  TorsionLaws.eval_id W ▸ emit_eval _

lemma emit_mul {U : Width d} {f g} (hf : f ∈ gamma (V-W)) (hg : g ∈ gamma (U-V)) :
    emit W U (f*g) = Division.comp (emit W V f) (emit V U g) := by
  simpa only [TorsionLaws.eval_comp, eval_emit hf, eval_emit hg] using
    emit_eval (Division.comp (emit W V f) (emit V U g))

variable {T : Target C} {D : Set (Width d)} {A : Diagram d C}

def play (ha : IsPencil T D A) {w : I → Width d} (hw : ∀ i, w i ∈ D) :
    Ray w (fun i => A (w i)) where
  go i j := {
    toFun f := A.map (emit _ _ f)
    map_zero' := by rw [map_zero, ha.zero (hw i) (hw j)]
    map_add' _ _ := by rw [map_add, ha.add (hw i) (hw j)] }
  one i := by
    change A.map (emit _ _ 1) = _
    rw [emit_one, ha.id _ (hw i)]
  seq {i j k f g} hf hg := by
    change _ = A.map (emit _ _ (f*g))
    rw [emit_mul hf hg, ha.comp (hw i) (hw j) (hw k)]
    rfl

lemma play_go (ha : IsPencil T D A) {w : I → Width d} (hw : ∀ i, w i ∈ D) (i j f) :
    (play ha hw).go i j f = A.map (emit _ _ f) := rfl

lemma play_smul [Division.Laws] (ha : IsPencil T D A) {w : I → Width d}
    (hw : ∀ i, w i ∈ D) (i j) (c : K0) (f) :
    (play ha hw).go i j (c • f) = T.scalar c _ ≫ₐ (play ha hw).go i j f := by
  rw [play_go, play_go, map_smul, ha.smul (hw i) (hw j)]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
