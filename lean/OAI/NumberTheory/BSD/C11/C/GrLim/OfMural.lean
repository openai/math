module

public import OAI.NumberTheory.BSD.C11.C.GrLim.OfMuralDefs
public import OAI.NumberTheory.BSD.Cat.Ultra.Linear
import OAI.NumberTheory.BSD.C11.Mural.Grading
import OAI.NumberTheory.BSD.Cat.Ultra.Matrix
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-! # Good properties of grading plus transport -/

public section
namespace OAI.NumberTheory.BSD.C11.GrLim

open ShaFiniteness ShaFiniteness.Stage Transport

variable {C : ℕ → Stage} [∀ n, (C n).Full] {D : Stage} {tr : Transport C D} [tr.Exact]
variable {ι : ℕ → Type} [∀ n, PartialOrder (ι n)] [∀ n, Fintype (ι n)]
variable {X Y : ∀ n, (C n).Obj} {W : D.Obj}
variable (m : ∀ n, Mural (ι n) (X n) (Y n)) (l : tr.Link Y W)

theorem rel_ofMural {s : Type} [Finite s] (a : ∀ n, ((C n).copies s (X n)).Cut) :
    (Link.pi fun _ : s => l).relCut (fun n => ((m n).cp s).linear (a n))
      ((ofMural m l).cut a) := rfl

theorem good_ofMural {K : Type*} [Semiring K] {k₀ : ∀ n, (C n).Scalars K} {k : D.Scalars K}
    {u : Ultrafilter ℕ} (hu : tr.Limit u) (hk : tr.Linear k₀ k) :
    (ofMural m l).Good u k₀ k where
  tendsto_len a := by
    simpa only [Pi.one_apply, one_mul, Mural.len_linear] using
      hu.tendsto_len (rel_ofMural m l a)
  top s _ := (rel_ofMural m l _).congr_eq (Link.rel_top _) (fun _ => Mural.linear_top _)
  matrix {s t} _ _ M {a b} h := by
    have hm : (Link.pi fun _ : s => l).relHom (Link.pi fun _ : t => l)
        (fun n => (Y n).matrix ((k₀ n).map _) M) (W.matrix (k.map _) M) :=
      Link.rel_matrix (fun _ _ => hk.rel_scalar l _)
    refine hm.sends (rel_ofMural m l a) (rel_ofMural m l b) (fun n => ?_)
    exact (((m n).tracks_matrix (k₀ n) M).map_linear _).trans
      (((m n).cp _).linear_mono (h n))

open Obj

theorem stable_ofMural {e₀ : ∀ n, (Y n).End} {e : W.End} (he : l.relHom l e₀ e)
    (hs : ∀ n i, e₀ n * (m n).pin i = (m n).pin i ∨ e₀ n * (m n).pin i = 0) :
    (ofMural m l).Stable e := by
  intro s _ a
  refine (Link.rel_piMap (fun _ : s => he)).sends
    (rel_ofMural m l a) (rel_ofMural m l a) (fun n => ?_)
  let M := (m n).cp s
  let U := M.linear (a n)
  apply Hom.map_le.mpr
  intro y hy
  rw [← M.sum_pin_apply y, map_sum]
  refine U.sg.sum_mem fun i _ => ?_
  have hp : M.pin i = Hom.piMap fun _ => (m n).pin i := (m n).pin_cp _
  rcases hs n i with h|h
  · have h1 : (Hom.piMap fun _ => e₀ n) (M.pin i y) = M.pin i y := by
      rw [hp]; funext j
      exact DFunLike.congr_fun h (y j)
    rw [h1]
    exact Hom.map_le.mp (M.split_linear _ i) hy
  · have h0 : (Hom.piMap fun _ => e₀ n) (M.pin i y) = 0 := by
      rw [hp]; funext j
      exact DFunLike.congr_fun h (y j)
    rw [h0]
    exact U.zero_mem

end OAI.NumberTheory.BSD.C11.GrLim
