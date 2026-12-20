module

public import OAI.NumberTheory.BSD.C09.Chart.WindowOps
public import OAI.NumberTheory.BSD.C09.Chart.PiSheet
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Finite products of windows

Choose products at the palette level; independent of degree/probe.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Palette

variable {G : Stage}

instance (X : G.Obj) : Nonempty (Sheet X) := ⟨.one X⟩

variable [G.Full] {P : Palette G} {R : P.Domain}
variable {ι : Type} [Finite ι] {A : ι → G.Obj}

lemma Chart.IsPi.full {D : Chart P} {x : P.Expr} {a : ι → P.Expr} {e}
    (he : D.IsPi x a e) (h : R ≤ D.domain) :
    (D.windows h).IsPi (Window.full R x).expr (fun i => (Window.full R (a i)).expr) e where
  eval i := (D.integral_full h).mpr (he.eval i)
  single i := (D.integral_full h).mpr (he.single i)

section

variable [Nonempty P.Expr] (w : (i : ι) → R.Win (A i))

private theorem exists_pi :
    ∃ v : R.Win (G.pi A), ∀ (D : Chart P) (h : R ≤ D.domain),
      (D.windows h).IsPi v.expr (fun i => (w i).expr) (.refl _) := by
  rcases isEmpty_or_nonempty ι with h | h
  · let x : P.Expr := Classical.ofNonempty
    let v := (Window.full R x).mono (0 : G.pi A ⟶ₒ _) (fun _ _ _ => funext isEmptyElim)
      (by simp)
    exact ⟨v, fun _ _ => ⟨isEmptyElim, fun {_} => isEmptyElim⟩⟩
  · obtain ⟨⟨X,v⟩,e,he⟩ := R.palette.exists_isPi (fun i => (w i).expr)
    refine ⟨v.transport e.symm,fun D h => ?_⟩
    have := (he _).trans (D.isom_transport h v e.symm)
    rwa [Iso.symm_trans_self] at this

@[no_expose] def Palette.Window.pi : R.Win (G.pi A) := (exists_pi w).choose

lemma Chart.isPi_windowPi (D : Chart P) (h : R ≤ D.domain)
    (w : (i : ι) → R.Win (A i)) :
    (D.windows h).IsPi (Window.pi w).expr (fun i => (w i).expr) (.refl _) :=
  (exists_pi w).choose_spec D h

end

variable {X : G.Obj}

def Palette.Window.cols (w : R.Win X) (s : Sheet X) : R.Win s.obj :=
  have : Nonempty P.Expr := ⟨w.x⟩
  (pi (fun _ : s.idx => w)).transport s.repr

lemma Chart.isPi_cols (D : Chart P) (h : R ≤ D.domain)
    (w : R.Win X) (s : Sheet X) :
    (D.windows h).IsPi (w.cols s).expr (fun _ => w.expr) s.repr :=
  have : Nonempty P.Expr := ⟨w.x⟩
  (D.isPi_windowPi h (fun _ : s.idx => w)).trans (D.isom_transport h _ s.repr)

end OAI.NumberTheory.BSD

/-! ## Regrouping sigma columns -/

namespace OAI.NumberTheory.BSD.ColumnChart
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} [G.Full] {X : G.Obj} (D : ColumnChart X)
  {ι : Type} [Finite ι] (J : ι → Type) [∀ i, Finite (J i)]

lemma isPi_piSigma :
    D.chart.IsPi (.copies X (Sigma J)) (fun i => .copies X (J i))
      (piSigma fun _ => X) := by
  let a := fun i => Sheet.copies X (J i)
  let s := Sheet.copies X (Sigma J)
  have h : s.perm (.pi a) (.refl _) = piSigma (fun _ => X) := by
    apply Sheet.perm_eq
    intro i v
    rw [Sheet.coord_pi]
    rfl
  have he := D.isom_perm s (.pi a) (.refl _)
  rw [h] at he
  exact (D.isPi_pi a).trans he

lemma d_sigma_zero {V : (G.copies (Sigma J) X).Cut}
    (U : (i : ι) → (G.copies (J i) X).Cut)
    (hv : ∀ v, v ∈ V ↔ ∀ i, (fun j => v ⟨i,j⟩) ∈ U i)
    (h : ∀ i, (D.copies (J i)).d (U i) = 0) :
    (D.copies (Sigma J)).d V = 0 := by
  cases nonempty_fintype ι
  have he : V = (piSigma (fun _ => X)).symm.cut (.pi U) := by
    ext v
    rw [hv, Iso.mem_cut, Iso.symm_symm]
    rfl
  rw [he]
  by_cases hr : ∀ i, (D.copies (J i)).reg (U i)
  · exact Eq.trans ((D.isPi_piSigma J).d_cutPi hr) (Finset.sum_eq_zero fun i _ => h i)
  · exact Degree.d_eq_zero _ (mt ((D.isPi_piSigma J).reg_cutPi U).mp hr)

end OAI.NumberTheory.BSD.ColumnChart
