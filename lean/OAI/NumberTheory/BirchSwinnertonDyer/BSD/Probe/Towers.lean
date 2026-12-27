module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerDefs
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Applications of sequential conditions

For reduced abelian sheaves on a saturated probe category, the
entropy length is continuous; the category is replete and
countable products are exact.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
open scoped ENNReal

namespace BSD.Probe

open RAb SharedCat

universe u v
variable {P : Probe.{u}}

section Continuous

variable [P.Saturated] {X : P.RAb}

theorem h_top_iInf_seq (S : ℕ → Subobject X) (hs : Antitone S) :
    h ⊤ (⨅ n, S n).part = ⨆ n, h ⊤ (S n).part := by
  refine le_antisymm ?_ (iSup_le fun n => h_anti_right _ (Subobject.part_mono (iInf_le _ n)))
  rw [Subobject.part_iInf]
  let A := fun n => (S n).part
  refine (h_triangle _ (A 0) _).trans ((add_le_add le_rfl (h_iInf_seq_le A)).trans ?_)
  rw [ENNReal.tsum_eq_iSup_nat,ENNReal.add_iSup]
  refine iSup_mono fun n => le_of_eq ?_
  change h ⊤ (A 0) + ∑ i ∈ Finset.range n, h (A i) (A (i+1)) = h ⊤ (A n)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ←add_assoc, ih]
    exact (h_trans_group le_top (S n).isGroup_part
      (Subobject.part_mono (hs (Nat.le_succ n)))).symm


instance : LengthInf.Continuous P.RAb where
  esize_mono g := esize_iSup _ g.directed_le
  elen_quot_anti g := by simp only [elen_quot_eq,h_top_iInf_seq _ g]

end Continuous

section Replete

variable {F : ℕᵒᵖ ⥤ P.RAb} {c : Cone F}

theorem limit_tower_exists (hc : IsLimit c) {U : P.C} (x : ∀ n, F.obj (op n) U)
    (h : ∀ n, F.map (homOfLE (Nat.le_succ n)).op (x (n+1)) = x n) :
    ∃ y : c.pt U, ∀ n, c.π.app (op n) y = x n := by
  refine (existsUnique_isLimit hc (fun i => x i.unop) ?_).exists.imp (fun _ g n => g (op n))
  rintro ⟨m⟩ ⟨n⟩ f
  have a : n ≤ m := leOfHom f.unop
  change F.map f (x m) = x n
  induction m,a using Nat.le_induction with
  | base => rw [show f = 𝟙 _ from Subsingleton.elim ..]; simp
  | succ m a ih =>
    rw [show f = (homOfLE (Nat.le_succ m)).op ≫ (homOfLE a).op from Subsingleton.elim ..,
      F.map_comp, RAb.comp_apply, h]
    apply ih

variable [P.Saturated]

theorem h_tower_le (hc : IsLimit c) (A : ∀ n, (F.obj (op n)).Part) :
    h (A 0) ((⨅ n, (A n).preimage (c.π.app (op n))).image (c.π.app (op 0))) ≤
      ∑' n, h (A n) ((A (n+1)).image (F.map (homOfLE (Nat.le_succ n)).op)) := by
  apply h_le
  intro U x hx
  let f n := F.map (homOfLE (Nat.le_succ n)).op
  refine (cost_mono ?_).trans (cost_seq_part (X := fun n => F.obj (op n)) A f hx)
  rintro V g ⟨z,hz,ha,eq⟩
  obtain ⟨y,hy⟩ := limit_tower_exists hc z eq
  rw [← hz, ←hy]
  apply Part.mem_image
  simp [hy,ha]

theorem epi_tower (hc : IsLimit c)
    (g : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) :
    Epi (c.π.app (op 0)) := by
  have e := h_tower_le hc (fun _ => ⊤)
  simp at e
  rw [epi_iff]
  intro U x
  have hh : Part.image ⊤ (c.π.app (op 0)) x := Part.mono_mem e.ge trivial
  simpa [Part.image_apply] using hh

instance : Replete P.RAb where
  epi_π {F} g i := by
    let T : ℕ ⥤ ℕ := {
      obj n := i.unop + n
      map a := homOfLE (Nat.add_le_add_left (leOfHom a) _)
    }
    have : T.Final := Functor.final_of_exists_of_isFiltered T
      (fun n => ⟨n,⟨homOfLE (Nat.le_add_left ..)⟩⟩)
      (fun _ _ => ⟨_,𝟙 _,Subsingleton.elim ..⟩)
    exact epi_tower
      ((Functor.Initial.isLimitWhiskerEquiv T.op _).symm (limit.isLimit F))
      (fun n => g (i.unop + n))

end Replete

section Products

variable [UnivLE.{v,u}] {ι : Type v} [LocChoice P ι]


theorem epi_lim_discrete {F G : Discrete ι ⥤ P.RAb}
    (φ : F ⟶ G) [Epi φ] : Epi (limMap φ) := by
  rw [epi_iff]
  intro U x
  have g (i : ι) := loc_surj (φ.app ⟨i⟩) (limit.π G ⟨i⟩ x)
  apply (Loc.all g).mono
  intro V a h
  choose y hy using h
  obtain ⟨z,hz⟩ := limit_exists (F := F) (V := V) (fun i => y i.as) (by
    rintro ⟨i⟩ ⟨j⟩ f
    obtain rfl : i = j := Discrete.eq_of_hom f
    rw [show f = 𝟙 _ from Subsingleton.elim ..]; simp)
  refine ⟨z,limit_ext ?_⟩
  rintro ⟨i⟩
  rw [←RAb.comp_apply,limMap_π]
  simp [hz,hy]

omit [UnivLE.{v,u}] in
private theorem exactLimits
    {C : Type*} [Category* C] [Abelian C] {J : Type*} [Category* J]
    [HasLimitsOfShape J C]
    (e : ∀ {F G : J ⥤ C} (φ : F ⟶ G) [Epi φ], Epi (limMap φ)) :
    HasExactLimitsOfShape J C := by
  constructor
  have := Functor.additive_of_preserves_binary_products (lim (J := J) (C := C))
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  intro S g
  have := g.epi_g
  exact ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono lim).mp
    inferInstance S g).1, e S.g⟩

instance : HasExactLimitsOfShape (Discrete ι) P.RAb :=
  exactLimits epi_lim_discrete

end Products

instance [P.Saturated] : CountableAB4Star P.RAb where
  ofShape _ _ := inferInstance

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
