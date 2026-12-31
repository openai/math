module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Stair
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Clear
public import OAI.NumberTheory.Langlands.ScoreRealize
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Thermal stair activations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Section ArithmeticIntersections.Packet

variable {D : DivSys} {F : Fam D} [Scene F]
variable {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E]
variable (X : External F E)

/-- Model realizes a single external slot; stair formula (after saturation)
for every twist. -/
def Glow (d : D) (x : Score E) (m : F.Model) : Prop :=
  ∀ e, (twist e m).val = F.bd (⨆ t : ℝ, X.block (t • d + e) (x.ge t))

variable {X} {d : D} {x y : Score E} {m n : F.Model}

lemma Glow.val (hx : Glow X d x m) :
    m.val = F.bd (⨆ t : ℝ, X.block (t • d) (x.ge t)) := by simpa using hx 0

lemma Glow.unique (hx : Glow X d x m) (hy : Glow X d x n) : m = n :=
  Fam.Model.ext (hx.val.trans hy.val.symm)

lemma Glow.shift (hx : Glow X d x m) (r : ℝ) :
    Glow X d (x.addConst r) (twist (r • d) m) := by
  intro e
  rw [←twist_add,hx]
  apply congrArg
  conv_rhs => rw [←(Equiv.addRight r).iSup_comp]
  refine iSup_congr fun t => ?_
  simp [add_smul,add_assoc,add_comm]

variable (H : External.Standard E)
variable {Ω : Type} [PartialOrder Ω] [Fintype Ω] [MeasurableSpace Ω]
variable [MeasurableSingletonClass Ω]
variable [CutOK E] {G : Grid Ω E} {f g : Ω → ℝ}

private lemma mono_ray (hd : 0 ≤ d) (e : D) : Monotone (fun r : ℝ => r • d + e) :=
  fun _ _ h => add_le_add (smul_le_smul_of_nonneg_right h hd) le_rfl

include H

lemma glow_grid (hd : 0 ≤ d) (hf : G.Realizes x f) :
    Glow X d x m ↔ ∀ e, (twist e m).val = F.bd (X.stair G (fun a => f a • d + e)) := by
  unfold Glow
  refine forall_congr' fun e => ?_
  rw [← Function.comp_def (f:=fun r : ℝ => r • d + e),
    X.stair_ge H G hf.mono (mono_ray hd e)]
  simp only [hf.cut_ge]

lemma Glow.inf_grid (hx : Glow X d x m) (hy : Glow X d y n)
    (hd : 0 ≤ d) (hf : G.Realizes x f) (hg : G.Realizes y g) :
    Glow X d (x ⊓ y) (m ⊓ n) := by
  rw [glow_grid H hd hf] at hx
  rw [glow_grid H hd hg] at hy
  refine (glow_grid H hd (hf.inf hg)).mpr fun e => ?_
  rw [OrderIso.map_inf, Fam.Model.val_inf,hx,hy]
  rw [←F.bd_inf]
  apply congrArg
  exact (X.stair_inf H G ((mono_ray hd e).comp hf.mono) ((mono_ray hd e).comp hg.mono)
    (fun a => Or.imp (fun h => mono_ray hd e h) (fun h => mono_ray hd e h) (le_total (f a) (g a)))).symm.trans
      (congrArg _ (funext fun a => ((mono_ray hd e).map_inf (f a) (g a)).symm))

omit H

structure Crisp (X : External F E) : Prop extends External.Standard E where
  closed (a) : F.bd (X.inc a) = X.inc a
  clear (a d) : F.Clear ((F.line d).val ⊔ X.inc a)

open Set

variable (k : Crisp X)
include k

lemma clear_stair (hf : Monotone f) {d : ℝ → D} (hd : Monotone d) :
    F.Clear (X.stair G (d ∘ f)) := by
  let s := Finset.univ.image f
  let u (r : ℝ) := {a | r ≤ f a}
  have up r : UpperEvent (u r) := ⟨.of_discrete,fun _ _ h hx => le_trans hx (hf h)⟩
  let P r := G.cut (u r)
  have eq : X.stair G (d ∘ f) = s.sup (fun r => X.block (d r) (P r)) := by
    apply le_antisymm
    · rw [X.stair_le]
      intro a
      refine Finset.le_sup_of_le (b:=f a) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_
      exact X.block_mono _ (G.cut_mono ⟨.of_discrete,isUpperSet_Ici _⟩ (up _) (fun _ h => hf h))
    · rw [X.stair_ge k.toStandard _ hf hd]
      exact Finset.sup_le fun r _ => le_iSup_of_le r le_rfl
  rw [eq]
  refine Fam.Clear.steps (fun r => (F.line (d r)).val) (fun r => X.inc (P r)) _
    (fun _ _ h => F.line_mono (hd h)) ?_ (fun _ => .closed (F.bd_scalar _))
    (fun _ => .closed (k.closed _)) (fun _ _ => k.clear ..)
  exact fun _ _ h => OrderHomClass.monotone X.inc (G.cut_mono (up _) (up _) (fun _ hx => h.trans hx))

lemma Glow.trace (hx : Glow X d x m) (hd : 0 ≤ d) (hf : G.Realizes x f) (e) :
    (twist e m).TraceClear (X.stair G (fun a => f a • d + e))
      (fun a => G.law.real {a}) (fun a => F.line (f a • d + e)) := by
  constructor
  · exact ((glow_grid k.toStandard hd hf).mp hx e).symm
  · simpa only [Function.comp_def] using clear_stair k (G := G) hf.mono (mono_ray hd e)
  · obtain ⟨r,hr⟩ := (Set.finite_range f).bddBelow
    change F.Large (X.stair G ((fun t : ℝ => t • d + e) ∘ f))
    rw [X.stair_ge k.toStandard _ hf.mono (mono_ray hd e)]
    refine (F.line (r • d + e)).large.mono (le_iSup_of_le r ?_)
    simp [show {a | r ≤ f a} = univ from eq_univ_of_forall (fun a => hr (mem_range_self _)),
      External.block]
  · simp [G.total,k.top]
  · intro w
    simpa only [Fam.bulk,Function.comp_def,Fam.Model.volume] using
      X.bulk_stair k.toStandard G w ((mono_ray hd e).comp hf.mono)

end Descent
end OAI.NumberTheory.Langlands.BlochKato
