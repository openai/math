module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Bicart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.PIDDual

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

/-!
# Mayer–Vietoris
-/

namespace DG

open Function

variable {A B C D A' B' C' D' E E' : DG} {k : ℤ} {R : Type} [CommRing R]

variable {p : A.Hom B} {q : A.Hom C} {i : B.Hom D} {j : C.Hom D}
  {p' : A'.Hom B'} {q' : A'.Hom C'} {i' : B'.Hom D'} {j' : C'.Hom D'}

theorem qi_iff_of_square {k l m n} {p : A.Hom B k} {j : C.Hom D n}
    (q : A.Hom C l) (i : B.Hom D m) (e : ∀ x, i (p x) = j (q x))
    (hq : q.QI) (hi : i.QI) : p.QI ↔ j.QI := by
  have h : i.H ∘ p.H = j.H ∘ q.H := funext (Hom.H_comm e)
  rw [Hom.QI, Hom.QI, ← hi.bijective.of_comp_iff', h, hq.bijective.of_comp_iff]

theorem Bicart.iff_cone (e : ∀ x, i (p x) = j (q x)) :
    Bicart p q i j ↔ (q.coneMap i p j e).QI :=
  (iff_qi e).trans (qi_iff_of_square q.coneToFiber i.coneToFiber
    (by intro; ext <;> simp)
    (Hom.qi_of_bijective _ q.coneToFiber_bijective)
    (Hom.qi_of_bijective _ i.coneToFiber_bijective)).symm

theorem Hom.qi_of_dual_map (f : A.Hom B)
    (h : ∀ (M : Type) [AddCommGroup M], (f.dualMap M).QI) :
    f.QI := by
  rw [qi_iff_cone_acyclic]
  apply acyclic_of_dual
  intro M _
  exact (Hom.qi_of_bijective _ (f.toDualCone_bijective M)).acyclic_iff.mp
    ((qi_iff_fiber_acyclic _).mp (h M))

namespace Bicart

theorem dual_iff_cone (M : Type) [AddCommGroup M] (e : ∀ x, i (p x) = j (q x)) :
    Bicart (i.dualMap M) (j.dualMap M) (p.dualMap M) (q.dualMap M) ↔
      ((q.coneMap i p j e).dualMap M).QI := by
  rw [show Bicart _ _ _ _ ↔ Bicart (j.dualMap M) (i.dualMap M) (q.dualMap M) (p.dualMap M)
    from ⟨flip,flip⟩]
  refine (iff_qi ?_).trans ?_
  · intro; ext; simp [e]
  · exact qi_iff_of_square (i.toDualCone M) (q.toDualCone M)
      (by intro; ext; simp)
      (Hom.qi_of_bijective _ (i.toDualCone_bijective M))
      (Hom.qi_of_bijective _ (q.toDualCone_bijective M))

theorem dual [Module.Free ℤ A] [Module.Free ℤ B] [Module.Free ℤ C] [Module.Free ℤ D]
    (s : Bicart p q i j) (M : Type) [AddCommGroup M] :
    Bicart (i.dualMap M) (j.dualMap M) (p.dualMap M) (q.dualMap M) :=
  (dual_iff_cone M s.comm).mpr (((iff_cone s.comm).mp s).dualMap M)

theorem of_dual (e : ∀ x, i (p x) = j (q x))
    (h : ∀ (M : Type) [AddCommGroup M],
      Bicart (i.dualMap M) (j.dualMap M) (p.dualMap M) (q.dualMap M)) :
    Bicart p q i j :=
  (iff_cone e).mpr (Hom.qi_of_dual_map _
    (fun M _ => (dual_iff_cone M e).mp (h M)))

end Bicart
end DG

namespace Sing

open Topology

variable {W U V X : Type} [TopologicalSpace W] [TopologicalSpace U]
  [TopologicalSpace V] [TopologicalSpace X]
variable {p : W → U} {s : W → V} {i : U → X} {j : V → X}

/-- The square

    W -p→ U
    s     i
    ↓     ↓
    V -j→ X

gives Mayer–Vietoris. This is the property of giving a bicartesian square
on chains, or equivalently on cochains with arbitrary coefficients.
-/
structure MV (p : W → U) (s : W → V) (i : U → X) (j : V → X) : Prop where
  cp : Continuous p
  cs : Continuous s
  ci : Continuous i
  cj : Continuous j
  comm (x) : i (p x) = j (s x)
  ch : DG.Bicart (push cp) (push cs) (push ci) (push cj)

namespace MV

section
variable (hp : Continuous p) (hs : Continuous s)
  (hi : Continuous i) (hj : Continuous j) (sq : ∀ x, i (p x) = j (s x))
  (M : Type) [AddCommGroup M]
include sq

theorem push_sq (x) : push hi (push hp x) = push hj (push hs x) := by
  rw [push_push,push_push,push_congr (hi.comp hp) (hj.comp hs) sq]

theorem pull_sq (x) : pull hp M (pull hi M x) = pull hs M (pull hj M x) := by
  rw [pull_pull,pull_pull,pull_congr (hi.comp hp) (hj.comp hs) M sq]

theorem bicart_iff :
    DG.Bicart ((push hi).dualMap M) ((push hj).dualMap M)
      ((push hp).dualMap M) ((push hs).dualMap M) ↔
      DG.Bicart (pull hi M) (pull hj M) (pull hp M) (pull hs M) :=
  DG.Bicart.equiv (q X M) (q U M) (q V M) (q W M)
    (pull_q hi) (pull_q hj) (pull_q hp) (pull_q hs)
    (by intro; ext; simp [push_sq hp hs hi hj sq])
    (pull_sq hp hs hi hj sq M) (q_qi ..) (q_qi ..) (q_qi ..) (q_qi ..)

theorem of_co
    (h : ∀ (M : Type) [AddCommGroup M],
      DG.Bicart (pull hi M) (pull hj M) (pull hp M) (pull hs M)) :
    MV p s i j :=
  ⟨hp,hs,hi,hj,sq, DG.Bicart.of_dual (push_sq hp hs hi hj sq)
    (fun M _ => (bicart_iff hp hs hi hj sq M).mpr (h M))⟩

end

section
variable (h : MV p s i j)
variable (M : Type) [AddCommGroup M]
include h

theorem flip : MV s p j i :=
  ⟨h.cs,h.cp,h.cj,h.ci,fun x => (h.comm x).symm,h.ch.flip⟩

theorem co : DG.Bicart (pull h.ci M) (pull h.cj M) (pull h.cp M) (pull h.cs M) :=
  (bicart_iff h.cp h.cs h.ci h.cj h.comm M).mp (h.ch.dual M)

/-- Connecting morphism from `co`. Convention: difference map is
`p* - s*`, connecting as `SES` (lift, d). See `DG.Bicart`. -/
abbrev δ : (Betti W M).Hom (Betti X M) 1 :=
  (h.co M).δ

theorem δ_linear (R : Type) [CommRing R] [Module R M] :
    (h.δ M).Linear R :=
  (h.co M).δ_linear (pull_linear _ _ R) (pull_linear _ _ R) (pull_linear _ _ R) (pull_linear _ _ R)

variable {M}
variable {N L : Type} [AddCommGroup N] [AddCommGroup L] {R : Type} [CommRing R]

theorem δ_bCoeff (u : M →+ N) (x) :
    h.δ N (bCoeff W u x) = bCoeff X u (h.δ M x) :=
  (h.co M).naturality (h.co N) (coeff X u) (coeff U u) (coeff V u) (coeff W u)
    (pull_coeff _ _) (pull_coeff _ _) (pull_coeff _ _) (pull_coeff _ _) x

theorem δ_bCupWith_left (l : M →+ N →+ L) (x y) :
    h.δ L (bCupWith W l x (bPull (h.ci.comp h.cp) N y)) =
      bCupWith X l (h.δ M x) y := by
  let r : (Co X N).Hom (Co W N) := pull (h.ci.comp h.cp) N
  have e := (h.co M).δ_pair_left (h.co L) (cupWith X l)
    ((cupWith U l).comp (DG.id _) (pull h.ci N))
    ((cupWith V l).comp (DG.id _) (pull h.cj N))
    ((cupWith W l).comp (DG.id _) r)
    (pull_cupWith _ l) (pull_cupWith _ l)
    (by simp [pull_cupWith,r,pull_pull])
    (by simp [pull_cupWith,r,pull_pull,
        pull_congr (h.ci.comp h.cp) (h.cj.comp h.cs) N h.comm]) x y
  rw [DG.Pair.H_comp,DG.Hom.H_id] at e
  exact e

theorem δ_bCup_left (x y) :
    h.δ R (bCup W R x (bPull (h.ci.comp h.cp) R y)) =
      bCup X R (h.δ R x) y :=
  h.δ_bCupWith_left _ x y

theorem δ_bCupWith_right (l : N →+ M →+ L) (x y) :
    h.δ L (bCupWith W l (bPull (h.ci.comp h.cp) N x) y) =
      bCupWith X l ((Betti X N).odd x) (h.δ M y) := by
  let r : (Co X N).Hom (Co W N) := pull (h.ci.comp h.cp) N
  have e := (h.co M).δ_pair_right (h.co L) (cupWith X l)
    ((cupWith U l).comp (pull h.ci N) (DG.id _))
    ((cupWith V l).comp (pull h.cj N) (DG.id _))
    ((cupWith W l).comp r (DG.id _))
    (pull_cupWith _ l) (pull_cupWith _ l)
    (by simp [pull_cupWith,r,pull_pull])
    (by simp [pull_cupWith,r,pull_pull,
        pull_congr (h.ci.comp h.cp) (h.cj.comp h.cs) N h.comm]) x y
  rw [DG.Pair.H_comp,DG.Hom.H_id] at e
  exact e

theorem δ_bCup_right (x y) :
    h.δ R (bCup W R (bPull (h.ci.comp h.cp) R x) y) =
      bCup X R ((Betti X R).odd x) (h.δ R y) :=
  h.δ_bCupWith_right _ x y

end

open Shape

theorem of_cover
    (hp : IsEmbedding p) (hs : IsEmbedding s)
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (sq : ∀ x, i (p x) = j (s x))
    (meet : j ⁻¹' Set.range i ⊆ Set.range s)
    (cov : interior (Set.range i) ∪ interior (Set.range j) = Set.univ) :
    MV p s i j := by
  refine ⟨hp.continuous, hs.continuous, hi.continuous, hj.continuous, sq, ?_⟩
  let C : Bool → Set X := fun b => if b then Set.range i else Set.range j
  have cov' (x : X) : ∃ b, C b ∈ 𝓝 x := by
    rcases Set.mem_union _ _ _ |>.mp (cov.symm ▸ Set.mem_univ x) with h|h
    · exact ⟨true, mem_interior_iff_mem_nhds.mp h⟩
    · exact ⟨false, mem_interior_iff_mem_nhds.mp h⟩
  let T := (space X).small C
  have r := (space X).small_map C
  have rp := space_map hp.continuous
  have rs := space_map hs.continuous
  have ri : (space U).Map T i :=
    fun _ _ h => ⟨space_map hi.continuous h, true, Set.range_comp_subset_range ..⟩
  have rj : (space V).Map T j :=
    fun _ _ h => ⟨space_map hj.continuous h, false, Set.range_comp_subset_range ..⟩
  have comm (x) : mapCh ri (mapCh rp x) = mapCh rj (mapCh rs x) := by
    rw [mapCh_mapCh,mapCh_mapCh,mapCh_congr (ri.comp rp) (rj.comp rs) sq]
  have mv : DG.Bicart (mapCh rp) (mapCh rs) (mapCh ri) (mapCh rj) := by
    apply DG.Bicart.of_ses
    rw [DG.ses_square_iff]
    refine ⟨?_,?_,?_⟩
    · intro x h _
      exact mapCh_injective rp hp.injective (by simpa)
    · intro y z
      constructor
      · exact chain_intersection rp rs ri rj sq hi.injective hj.injective
          (space_reflects hs.isInducing) meet y z
      · rintro ⟨x,rfl,rfl⟩
        exact comm x
    · have hi' : (space U).Reflects T i := fun _ _ h => space_reflects hi.isInducing h.1
      have hj' : (space V).Reflects T j := fun _ _ h => space_reflects hj.isInducing h.1
      intro d
      have lift (n) (c : T.Cube n) :
          Set.range c ⊆ Set.range i ∨ Set.range c ⊆ Set.range j := by
        obtain ⟨b,h⟩ := c.good.2
        cases b
        · exact Or.inr h
        · exact Or.inl h
      obtain ⟨y,z,rfl⟩ := chain_union ri rj hi' hj' lift d
      exact ⟨y,-z,by simp⟩
  exact (DG.Bicart.equiv (DG.id _) (DG.id _) (DG.id _) (mapCh r)
    (by intro; rfl) (by intro; rfl)
    (fun x => (mapCh_mapCh r ri x).symm) (fun x => (mapCh_mapCh r rj x).symm)
    comm (push_sq hp.continuous hs.continuous hi.continuous hj.continuous sq)
    (DG.Hom.qi_id _) (DG.Hom.qi_id _) (DG.Hom.qi_id _)
    (small_map_qi .id C cov')).mp mv

variable {u v : Set X}

theorem cover (h : interior u ∪ interior v = Set.univ) :
    MV (Set.inclusion (Set.inter_subset_left (s := u) (t := v)))
      (Set.inclusion Set.inter_subset_right) Subtype.val Subtype.val := by
  refine of_cover (.inclusion _) (.inclusion _) .subtypeVal .subtypeVal (fun _ => rfl) ?_ ?_
  · rw [Set.range_inclusion,Subtype.range_val]
    exact fun x h => ⟨h,x.prop⟩
  · simpa

theorem opens (hu : IsOpen u) (hv : IsOpen v) (h : u ∪ v = Set.univ) :
    MV (Set.inclusion (Set.inter_subset_left (s := u) (t := v)))
      (Set.inclusion Set.inter_subset_right) Subtype.val Subtype.val :=
  cover (by rwa [hu.interior_eq,hv.interior_eq])

theorem union (hu : IsOpen u) (hv : IsOpen v) :
    MV (Set.inclusion (Set.inter_subset_left (s := u) (t := v)))
      (Set.inclusion Set.inter_subset_right)
      (Set.inclusion Set.subset_union_left) (Set.inclusion Set.subset_union_right) := by
  refine of_cover (.inclusion _) (.inclusion _) (.inclusion _) (.inclusion _) (fun _ => rfl) ?_ ?_
  · rw [Set.range_inclusion,Set.range_inclusion]
    exact fun x h => ⟨h,x.prop⟩
  · rw [Set.range_inclusion,Set.range_inclusion]
    change interior (Subtype.val ⁻¹' u) ∪ interior (Subtype.val ⁻¹' v) = _
    rw [(hu.preimage continuous_subtype_val).interior_eq,
      (hv.preimage continuous_subtype_val).interior_eq]
    exact Set.eq_univ_of_forall fun x => x.prop

variable {W' U' V' X' : Type} [TopologicalSpace W'] [TopologicalSpace U']
  [TopologicalSpace V'] [TopologicalSpace X']
variable {p' : W' → U'} {s' : W' → V'} {i' : U' → X'} {j' : V' → X'}
variable {w : W → W'} {u₁ : U → U'} {v₁ : V → V'} {f : X → X'}

theorem naturality
    (h : MV p s i j) (h' : MV p' s' i' j')
    (hw : Continuous w) (hu : Continuous u₁) (hv : Continuous v₁) (hf : Continuous f)
    (ep : ∀ x, u₁ (p x) = p' (w x)) (es : ∀ x, v₁ (s x) = s' (w x))
    (ei : ∀ x, f (i x) = i' (u₁ x)) (ej : ∀ x, f (j x) = j' (v₁ x))
    (M : Type) [AddCommGroup M] (y) :
    h.δ M (bPull hw M y) = bPull hf M (h'.δ M y) :=
  (h'.co M).naturality (h.co M) (pull hf M) (pull hu M) (pull hv M) (pull hw M)
    (pull_sq h.ci hu hf h'.ci ei M)
    (pull_sq h.cj hv hf h'.cj ej M)
    (pull_sq h.cp hw hu h'.cp ep M)
    (pull_sq h.cs hw hv h'.cs es M) y

end MV

theorem push_qi_iff {f : W → X} (hf : Continuous f) :
    (push hf).QI ↔ ∀ (M : Type) [AddCommGroup M], (pull hf M).QI :=
  ⟨fun h => pull_qi_of_push hf h, fun h =>
    DG.Hom.qi_of_dual_map _ (fun M _ => (pull_qi_iff_raw hf M).mp (h M))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
