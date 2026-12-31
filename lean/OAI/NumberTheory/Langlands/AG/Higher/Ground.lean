module

public import OAI.NumberTheory.Langlands.AG.Higher.Pages
public import OAI.NumberTheory.Langlands.AG.Relations
import OAI.NumberTheory.Langlands.AG.Higher.Ordinary
import OAI.NumberTheory.Langlands.AG.Cy.RelationOpen
import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus

/-!
# Degree zero

Comparison to ordinary Chow homology including naturality. Grounding
uses classMap (and identifies the singleton simplex with the base via
push, consistently with weight convention). Its image on cycles is
the grade_piece and kernel there the boundaries.
Via P¹-families: simplex on two vertices is the open subset from
sum-of-coordinates nonvanishing; both coordinate sections agree. Thus
our face cuts are the normalized orientation cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

open scoped RatTopology
open ProjLine

variable {k : Type} [Field k] {X : Space k}

instance (X : Space k) : IsIso (shelf X 1) :=
  IsPullback.isIso_fst_of_isIso (prod.isPullback X _)

section
open QC
variable (X) {A : CommAlgCat.{0} k}

-- Projection between the two smallest nonempty simplices
private abbrev bar := rush X (fun _ : Fin 2 => (0 : Fin 1))

private lemma end_bar (j : Fin 2) : rush X j.succAbove ≫ bar X = 𝟙 _ :=
  (cancel_mono (shelf X 1)).mp rfl

private lemma spans ⦃A⦄ (x : pad X 2 A) :
    Submodule.span A (Set.range fun j => (Higher.coord X j).eval x) = ⊤ := by
  show Submodule.span A (Set.range x.2.val) = (⊤ : Submodule A A)
  apply (Ideal.eq_top_iff_one _).mpr
  refine Eq.mp (congrArg (fun t => t ∈ Submodule.span A (Set.range x.2.val)) x.2.prop) ?_
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span (Set.mem_range_self _)

private abbrev arch := ProjSpace.lift (bar X) (Line.one _) (Higher.coord X) (spans X)
private abbrev frmIso := ProjSpace.liftIso (bar X) (Line.one _) (Higher.coord X) (spans X)

private abbrev PC := ProjLine.coord (pad X 1)
private abbrev addPC := PC X 0 + PC X 1

-- As in ../ProjSpace/Chart
private def frm (x : pad X 2 A) :
    (O1 _).Frame ((arch X).app x) where
  coeffL :=
    { (frmIso X).hom.appL x with
      invFun := (frmIso X).inv.app x
      left_inv := QC.inv_hom_app (frmIso X) x
      right_inv := QC.hom_inv_app (frmIso X) x }

variable {X}

private lemma key (x : pad X 2 A) (i) :
    (frm X x).coeff ((PC X i).eval ((arch X).app x)) = x.2.val i :=
  congrArg (fun s => Sec.eval s x) (ProjSpace.liftIso_hom_coord _ _ _ (spans X) i)

private lemma one (x : pad X 2 A) :
    (frm X x).coeff ((addPC X).eval ((arch X).app x)) = 1 := by
  rw [addPC, Sec.eval_add, Line.Frame.coeff_add,key,key]
  exact (Fin.sum_univ_two _).symm.trans x.2.prop

private lemma scalar (x : pad X 2 A) (i) :
    (PC X i).eval ((arch X).app x) = x.2.val i • (addPC X).eval ((arch X).app x) := by
  apply (frm X x).coeff_injective
  rw [key,Line.Frame.coeff_smul,one,mul_one]

variable (X)

private lemma arch_open : OpenImm (arch X) := by
  have : Mono (arch X) := by
    rw [Space.mono_iff_injective]
    intro A x y e
    refine Prod.ext (congrArg (fun z : ProjLine (pad X 1) A => (Grass.Point.base z).1) e)
      (Subtype.ext (funext fun i => ?_))
    have he := scalar x i
    rw [e] at he
    rw [← key y,he,Line.Frame.coeff_smul,one,mul_one]
  apply OpenImm.of_open _ ((addPC X).isOpen_nonvanishing (O1 _).isLine.isBundle)
  intro A y
  show _ ↔ (addPC X).away.mem y
  rw [Sec.away_mem_line]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨frm X x, (frm X x).coeff_injective (by rw [Line.Frame.coeff_vec,one])⟩
  · rintro ⟨e,h⟩
    refine ⟨(y.base.1,⟨fun i => e.coeff ((PC X i).eval y), ?_⟩),?_⟩
    · rw [Fin.sum_univ_two, ← Line.Frame.coeff_add, ← Sec.eval_add]
      exact (congrArg _ h.symm).trans e.coeff_vec
    · exact ProjSpace.point_ext_frame (app_injective (shelf X 1) rfl) (frm X _) e (key _)

private lemma corners (j : Fin 2) :
    rush X j.succAbove ≫ arch X = face _ j := by
  rw [arch, ← ProjSpace.lift_comp,end_bar]
  refine ProjSpace.lift_iso _ _ _ _ _ _ _ (.refl _) (fun i => ?_)
  ext A x
  change ((simplex.facet j).app x.2).val i = if j=i then (0:A) else 1
  have z := simplex.zero_facet j x.2
  have e := (Fin.sum_univ_two _).symm.trans ((simplex.facet j).app x.2).prop
  fin_cases j <;> fin_cases i <;> simp_all

end

open CycleAPI Cy
variable [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X] {i : ℤ}

lemma chain_small {n} {z : block X n} (h : z ∈ graded _ (i+n-1))
    (g : ∀ m, 0 < m → m < n → ∀ e : Fin m → Fin n, Function.Injective e →
      ptMap (rush X e) ⁻¹' carrier z ⊆ dimLE _ (i+m-1)) :
    z ∈ chain X i n := by
  refine mem_chain.mpr ⟨h,fun {m} e he => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · exact fun x => isEmptyElim x
  rcases (show m ≤ n by simpa using Fintype.card_le_of_injective e he).lt_or_eq with lt|rfl
  · exact g _ hm lt _ he
  · simpa using (rush_smooth (Finite.surjective_of_injective he)).flat.dimLE_pre
      (carrier_dimLE (PlotAPI.finite _) h)

lemma chain_one {z : block X 1} : z ∈ chain X i 1 ↔ z ∈ graded _ i := by
  refine ⟨fun h => by simpa using (mem_chain.mp h).1,
    fun h => chain_small (by simpa) (fun _ _ _ => by omega)⟩

lemma script_zero (X : Space k) [Good X] (i) :
    (script X i).z 0 = graded (pad X 1) i := by
  ext z
  refine Tape.mem_z.trans ((and_iff_left_of_imp fun h => ?_).trans chain_one)
  have := (script_laws X i).next h
  rwa [(script_laws X i).bottom, Submodule.mem_bot] at this

lemma chain_two {w : block X 2} :
    w ∈ chain X i 2 ↔ w ∈ graded _ (i+1) ∧
      ∀ j : Fin 2, ptMap (rush X j.succAbove) ⁻¹' carrier w ⊆ dimLE _ i := by
  rw [show i+1 = i+↑(2:ℕ)-1 by omega]
  constructor
  · intro h
    exact ⟨(mem_chain.mp h).1, fun j => by simpa using (mem_chain.mp h).2.any j.succAbove⟩
  · rintro ⟨h,g⟩
    refine chain_small h fun m hm l => ?_
    obtain rfl : m = 1 := by omega
    intro e _
    obtain ⟨j,rfl⟩ : ∃ j : Fin 2, j.succAbove = e := by
      refine ⟨(e 0).rev, funext fun a => ?_⟩
      rw [show a = 0 from Subsingleton.elim _ _]; generalize e 0 = b; fin_cases b <;> rfl
    simpa using g j

private lemma bar_op (j : Fin 2) {a} (e : rush X j.succAbove ≫ bar X = a) :
    (flatOp (bar X)).thenAs (dial (shelf X 2) _) e = flatOp a := by
  subst a
  have h : Leg (bar X) 1 := leg (rush_smooth (fun _ => ⟨0,Subsingleton.elim _ _⟩))
  have u : Leg (rush X j.succAbove ≫ bar X) 0 := by rw [end_bar]; exact leg (BSmooth.iso _)
  have v := h.then (rush X j.succAbove)
  rw [dial_post h u (shelf_leg X 1)] at v
  exact v

lemma script_rat [ProjLineAPI k] (X : Space k) [Good X] (i) :
    (script X i).b 0 = rational (pad X 1) i := by
  have := (arch_open X).mono
  ext z
  rw [Cy.rational_open (arch_open X).bsmooth.flat (f:=bar X) rfl
    (fun j => rush X j.succAbove) (corners X) (fun j => dial (shelf X 2) (rush X j.succAbove))
    (fun j => dial_degree (f:=rush X j.succAbove) (e:=0) (shelf_leg X 2) (shelf_leg X 1)) (end_bar X)
    (fun _ => (bar_op _ _).trans (flatOp_id _)), Tape.mem_b]
  refine exists_congr fun w => ?_
  have e : (script X i).d w = page X (0:Fin 2).succAbove w - page X (1:Fin 2).succAbove w := by
    rw [script_d,edge_alt]; simp [alt,Fin.sum_univ_two,sub_eq_add_neg]
  rw [e,← and_assoc]
  exact and_congr chain_two .rfl

def ground (X : Space k) : block X 1 →ₗ[ℚ] CH X :=
  (AG.push (shelf X 1)).comp (classMap _)

theorem ground_surj (X : Space k) [Good X] (i) :
    ((script X i).z 0).map (ground X) = grade X i := by
  rw [script_zero]
  ext x; constructor
  · rintro ⟨y,hy,rfl⟩; exact push_grade (.iso _) (Cy.classMap_grade hy)
  · intro hx
    obtain ⟨z,hz,e⟩ := Cy.classMap_surj (push_grade (.iso (inv (shelf X 1))) hx)
    exact ⟨z,hz,(congrArg _ e).trans (inv_push _ _)⟩

theorem ground_ker [ProjLineAPI k] [CycleRelAPI k] (X : Space k) [Good X] (i) :
    (script X i).b 0 = (script X i).z 0 ⊓ (ground X).ker := by
  rw [script_rat, script_zero]
  ext z
  refine Cy.rational_iff.trans (and_congr .rfl ?_)
  show _ ↔ AG.push _ (classMap _ z) = _
  exact ⟨fun h => by rw [h,map_zero], fun h => by rw [← push_inv (shelf X 1) (classMap _ z),h,map_zero]⟩

theorem ground_push {Y : Space k} [Good Y] {f : X ⟶ Y} (hf : BProper f)
    (z : block X 1) :
    ground Y (send f 1 z) = AG.push f (ground X z) := by
  have p := hf.base (along_pb f 1).flip
  rw [ground,LinearMap.comp_apply,send,Cy.classMap_push p z,
    push_push_eq p (.iso _) (along_pb f 1).w, ← push_push_eq (.iso _) hf rfl]
  rfl
