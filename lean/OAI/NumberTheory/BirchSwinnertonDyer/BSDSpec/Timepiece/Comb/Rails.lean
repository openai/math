module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Axes
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Sampling.Sample

/-!
Extension from rails with dyadic equivalences to zone projections with volume law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open BirchSwinnertonDyer
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable [Fintype I]

/-- A cell glass with the volume law exists given compatible rail
projections and spectator-compatible dyadic equivalences. -/
lemma exists_glass [Length.Complete C]
    (c : I → ℝ) (m : Cell I) (r : I → Rail (End X))
    (sc : ∀ i, (r i).scale = c i)
    (comm : ∀ i j a b, Commute ((r i).high (m i) a) ((r j).high (m j) b))
    (bin : ∀ i, ∃ R : Subring (End X), (r i).Binary R ∧
      ∀ j, i ≠ j → ∀ x ∈ R, ∀ a, Commute x ((r j).high (m j) a)) :
    ∃ P : Glass I (End X), P (cell c m) = 1 ∧
      (∀ i a, P (high (ax i) a) = (r i).high (m i) a) ∧
      ∀ s, rk (P s).coeHom = len X / (∏ i, c i) * vol (s ⊓ cell c m) := by
  exact Sampling.exists_glass c m r sc comm bin

/-- Volume law also for any given cell glass matching those rails. -/
lemma Glass.mass_of_rail [Length.Complete C] (P : Glass I (End X))
    (c : I → ℝ) (m : Cell I) (r : I → Rail (End X))
    (sc : ∀ i, (r i).scale = c i)
    (ax : ∀ i a, P (high (ax i) a) = (r i).high (m i) a)
    (bin : ∀ i, ∃ R : Subring (End X), (r i).Binary R ∧
      ∀ j, i ≠ j → ∀ x ∈ R, ∀ a, Commute x ((r j).high (m j) a))
    (s : Zone I) :
    rk (P s).coeHom = len X / (∏ i, c i) * vol (s ⊓ cell c m) := by
  obtain ⟨Q, qcell, qax, qmass⟩ := exists_glass c m r sc
    (fun _ _ _ _ => by rw [← ax, ← ax]; apply P.commute) bin
  have hq : Q.Soft := ⟨_, bdd_cell c m, qcell, _, qmass⟩
  rw [Glass.eq_of_ax (P := P) hq (by simp [ax, qax])]
  apply qmass

attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

/-- Assembly by cell. -/
def Geometry.ofGlass (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (P : Cell I → Glass I (End X))
    (cl : ∀ m, P m (cell c m) = 1)
    (vols : ∀ m s, rk (P m s).coeHom = len X / (∏ i, c i) * vol (s ⊓ cell c m)) :
    Geometry I X where
  c := c
  pos := hc
  cut s := diagonal (fun m => P m s)
  cut_top := by
    rw [show (fun m => P m ⊤) = 1 from funext (fun _ => Glass.top _), map_one]
  cut_compl s := by
    rw [show (fun m => P m sᶜ) = 1 - (fun m => P m s) from
      funext (fun _ => Glass.compl _ _), map_sub, map_one]
  cut_inf s t := by
    rw [← map_mul]
    exact congrArg diagonal (funext (fun _ => Glass.inf _ _ _))
  cut_cell m := by
    rw [LM.delta, LM.crop]
    apply congrArg diagonal
    funext n
    by_cases h : n = m
    · subst n; simp [cl]
    · simpa [cl, h] using (P n).mul_of_disjoint (cell_disjoint hc h)
  mass s m := by
    rw [LM.entry_diagonal_same]
    exact vols m s

@[simp] lemma Geometry.proj_ofGlass (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (P : Cell I → Glass I (End X)) (cl vols m s) :
    (Geometry.ofGlass c hc P cl vols).proj m s = P m s :=
  LM.entry_diagonal_same ..

variable [Length.Complete C] {G : Grid (End X)}

lemma assemble_frame (F : G.Frame I) :
    ∃ D : Geometry I X, D.c = (fun i => G.size (F.kind i)) ∧
      ∀ m i a, D.proj m (high (ax i) a) = (F.track i).high (m i) a := by
  let c i := G.size (F.kind i)
  have commute {i j} (h : i ≠ j) := G.commute (P := {F.axis i}) (Q := {F.axis j})
    (by simp [h])
  choose P cl ax vols using (fun m : Cell I =>
    exists_glass c m F.track (fun _ => G.scale_rail ..)
      (fun i j a b => by
        by_cases i = j
        · subst j; exact (F.track i).commute ..
        · exact commute ‹_› _ (F.track_mem ..) _ (F.track_mem ..))
      (fun i => ⟨_, F.track_binary i, fun _ h _ hx _ => commute h _ hx _ (F.track_mem ..)⟩))
  exact ⟨.ofGlass c (fun _ => G.size_pos _) P cl vols, rfl, by simp [ax]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
