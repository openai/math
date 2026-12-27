module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter

/-! # The depth category of analytic propagators, as in the specification -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec.Ports
open scoped ENNReal

namespace BSD.P4.Spec
open Depth P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


variable (R : Context)

namespace DockBridge

abbrev E := EntCat (Ban ℂ R.R.P.up)
abbrev coords (X : E R) : ArrayPin (board R ℂ) := ⟨X.ι, X.d, X.seq.base.obj⟩

abbrev matEntry {X Y : E R} (F : Mat X.seq Y.seq) :=
  fun y x (n : ℕ) => F y x n

lemma grows_iff (X Y : E R) (F : Mat X.seq Y.seq) (l : Label) :
    BSDSpec.Ports.Grows (coords R X) (coords R Y) (matEntry R F)
      l.a l.b l.K ↔ EBound l F := by
  let E₀ := MEntry (fun _ : Unit => X.seq) (fun _ : Unit => Y.seq)
  constructor
  · rintro ⟨_,_,h⟩
    refine ⟨.const .., .const .., .const .., ?_⟩
    apply of_eweight
    intro r
    have := (weigh_iff _).mp (h r)
    have := this.reindex (fun i : E₀ × ℕ => (i.1.x,i.1.y,i.2))
    simp only [Entry.param, abs_zero, zero_add, abs_of_nonneg (add_nonneg (ell_nonneg _) (ell_nonneg _))]
    exact this
  · intro h
    refine ⟨l.ab,l.pos,fun r => (weigh_iff _).mpr ?_⟩
    have := (h.entries.eweight r).reindex
      (fun i : X.ι × Y.ι × ℕ => (⟨(),i.1,i.2.1⟩,i.2.2))
    simp only [Entry.param, abs_zero, zero_add, abs_of_nonneg (add_nonneg (ell_nonneg _) (ell_nonneg _))] at this
    exact this

end DockBridge

open DockBridge

abbrev dock : Dock (board R ℂ) where
  Obj := EntCat (Ban ℂ R.R.P.up)
  cat := inferInstance
  preadd := inferInstance
  linear := inferInstance
  record := coords R
  entry f := matEntry R f.mat
  coeff f n := (EntCat.static _).map (EntCat.coeff f n)
  eval f y x z := Formal.eval (f y x) z
  record_injective := by
    rintro ⟨⟨⟨i,d,_ ,_⟩,X⟩⟩ ⟨⟨⟨j,e,_ ,_⟩,Y⟩⟩ h
    change ArrayPin.mk (B := board R ℂ) i d (fun x => (X x).base) =
      ArrayPin.mk j e (fun x => (Y x).base) at h
    obtain ⟨rfl,h,h'⟩ := ArrayPin.mk.inj h
    cases eq_of_heq h
    have : X = Y := funext fun x =>
      congrArg Formal.of (congrFun (eq_of_heq h') x)
    cases this; rfl
  small X := ⟨X.seq.finite, (slowOver_iff ..).mpr X.seq.moderate⟩
  onto X h :=
    ⟨⟨⟨⟨X.ι,X.depth,h.1,(slowOver_iff ..).mp h.2⟩,fun x => Formal.of (X.slot x)⟩⟩,rfl⟩
  entry_ext _ _ h := by ext : 3; exact h _ _ _
  grows f := by
    obtain ⟨l,h⟩ := f.ebound
    exact ⟨_,_,_,(grows_iff R _ _ _ l).mpr h⟩
  full X Y M a b K h := by
    let F : Mat X.seq Y.seq := Mat.of M
    have hF := (grows_iff R X Y F ⟨a,b,K,h.1,h.2.1⟩).mp h
    exact ⟨⟨F,_,(),hF⟩,rfl⟩
  entry_one X x := by
    change Mat.id X.seq x x 0 = _
    rw [Mat.id_self]; rfl
  entry_away X y x n h := by
    change Mat.id X.seq y x n = _
    by_cases hy : y = x
    · subst y
      rw [Mat.id_self, Formal.id_apply, ite_eq_right (h.resolve_left (by simp))]
    · rw [Mat.id_ne hy]; rfl
  entry_comp f g z x n := Formal.hasSum_iff.mp (f.hasSum g z x) n
  entry_add _ _ _ _ _ := rfl
  entry_smul _ _ _ _ _ := rfl
  entry_coeff _ _ _ _ _ := rfl
  sum_eval f y x z := by
    obtain ⟨_,h⟩ := f.ebound
    exact (h.entries.eweight.isEntire ⟨(),x,y⟩).hasSum_eval z

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
