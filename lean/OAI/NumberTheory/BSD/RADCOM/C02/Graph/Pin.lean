module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Laws
public import OAI.NumberTheory.BSD.RADCOM.C02.FocusZero
public import OAI.NumberTheory.BSD.RADCOM.C02.Stable

/-!
# Integral matrix graphs and focusing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G Filter

variable {P : Type} {ν : P → ℝ} {K : Type} [Field K]
  {v : P → K → ℝ} {active : P → Prop} {S : Stage ν} {r : ℝ}

namespace General

abbrev forget (A : Powers S.pinned.F) : Powers S.F where
  obj n := (A.obj n).1
  glue n m k h := (A.glue n m k h).1

lemma forget_usual (A : S.pinned.F) :
    forget (usual A) = usual A.1 :=
  Powers.eq_usual _ _ rfl (fun _ => rfl) (fun _ => HEq.rfl) (fun _ _ _ _ => HEq.rfl)

section
variable (A : Powers S.pinned.F)

lemma forget_swapGate (n m k : ℕ) (h : n + m = k) :
    (swapGate A n m k h).1 = swapGate (forget A) n m k h := by
  change S.F.ctrl .two _ = S.F.ctrl .two _
  congr 1
  funext i
  cases i <;> rfl

def pin (w : Witness K v active S r (forget A)) :
    Witness K v active S.pinned r A := {
  w with
  laws := {
    w.laws with
    swap := by
      intro n m k h c hc
      change w.g c = S.X.act (swapGate A n m k h).1 _
      rw [forget_swapGate]
      exact w.laws.swap n m k h c hc
  }
}

end

variable [ResetAPI] [TransverseAPI.{1}] (f : Focus S) (hd : S.Trimmed)
  {A : Powers S.F}

def refocus (h0 : ∀ I n, f.d (reg A I n) = 0)
    (w : Witness K v active S r A) :
    Witness K v active (f.stage hd) r A := by
  have p : Preserves (fun x => f.gx.project x) A := {
    zero := Horizon.project_zero ..
    anch := fun t => by unfold anchor; rw [Horizon.project_shift, Horizon.project_zero]
    act := f.gx.project_act
    ten := f.gx.project_ten
    stk := f.gx.project_stack
    mx := f.gx.project_mix
    len := f.gx.len_project
    sup := (f.still_gx (h0 _ _)).sup
    size := fun x => by
      simpa [size, Horizon.project_zero] using (f.still_gx (h0 _ _)).dist x 0
  }
  exact {
    U := w.U
    fine := w.fine
    g c := f.gx.project (w.g c)
    laws := p.laws w.laws
    bound c := (f.h_project hd _).trans (w.bound c)
    rank a b := by rw [← p.sup, p.len]; exact w.rank a b
    spec v I n a b d t hp h ht hr := by
      have e (x : S.X (reg A I n)) :
          dil t (f.gx.project x) = f.gx.project (dil t x) := Tra.dil_proj ht.le _ _
      change f.R v _ = f.R v _
      rw [e, e, f.still_R (h0 I n) hd, f.still_R (h0 I n) hd,
        w.spec v a b d t hp h ht hr]
  }

end General

theorem Has.focus [ResetAPI] [TransverseAPI.{1}]
    (h : Has K v active S) (hd : S.Trimmed) :
    Has K v active (S.universal.stage hd.pinned) := by
  intro r hr
  obtain ⟨w⟩ := h r hr
  let A : S.pinned.F := ⟨w.A, 0, center_zero, S.h_zero⟩
  have wg : General.Witness K v active S r (General.forget (usual A)) := by
    rw [General.forget_usual]
    exact w.general
  let f := S.universal
  refine ⟨(General.refocus f hd.pinned ?_ (General.pin (usual A) wg)).witness⟩
  intro I n
  have a : f.d A = 0 := rfl
  have b : f.d (powReg A n) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change f.d (A ▣ powReg A n) = 0
      rw [← f.ten, ih, a]
      simp
  change f.d (_ ▣ powReg A n) = 0
  rw [← f.ten, f.copy, b]
  simp

end OAI.NumberTheory.BSD.RADCOM.Graph
