module

public import OAI.NumberTheory.Langlands.AG.Projection
public import OAI.NumberTheory.Langlands.AG.PushProof
import OAI.NumberTheory.Langlands.AG.Projection.Efface
import OAI.NumberTheory.Langlands.AG.Projection.Line
import OAI.NumberTheory.Langlands.AG.High
import OAI.NumberTheory.Langlands.AG.QC.Vanish
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Weak-perfect projection: proof

By the acyclic coefficient lemma, high twists and proper dévissage.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG


namespace Projection
open Space WK Filter

variable {k : Type} [Field k] {X Y : Space k}
    [HigherAPI] [CapAPI k] [GPushAPI k]

section

variable [FTSep X] [FTSep Y] {f : X ⟶ Y}
    {s t u : Set X.Pt} {s' t' u' : Set Y.Pt}
    {P : WPerf Y} {M : QC X}

lemma main_good (hf : Proper f) (hs : ptMap f ⁻¹' s' ⊆ s)
    (ht : Set.MapsTo (ptMap f) t t') (hu : Set.MapsTo (ptMap f) u u')
    (h : s ∩ t ⊆ u) (h' : s' ∩ t' ⊆ u') (hp : P.Supp s') (hm : M.CohOn t)
    (g : Good f P M) :
    cap h' (of P hp) (G.push f t t' (G.cl t M)) =
      G.push f u u' (cap h (pull f hs (of P hp)) (G.cl t M)) := by
  have S := fun i => Nonempty.intro (src f P i M).sys
  have T := fun i => Nonempty.intro (dst f P i M).sys
  obtain ⟨ct, fin⟩ := WK.tor_coh (hp.pull f hs) hm T
  have cs := (WK.tor_coh hp (hm.push hf ht) S).1
  rw [G.push_acyclic hf ht hm g.base,
    cap_spec h' hp (hm.push hf ht) _ S, pull_of,
    cap_spec h (hp.pull f hs) hm _ T, map_finsum]
  · apply finsum_congr
    intro i
    have := compare_good g i
    rw [map_smul, G.push_acyclic hf hu ((ct i).mono h) (g.more i)]
    exact congrArg (fun z => (-1 : ℚ)^i • z) (K0.iso ((cs i).mono h') (((ct i).mono h).push hf hu) (asIso (comparison f P i M)))
  · exact fin.subset fun i hi hz =>
      hi (by simp only [G.cl, K0.cl_of_isZero _ hz, smul_zero])

variable [AmpleAPI] [SerreAPI]

lemma ample (hf : Proper f) {L : QC.Line X} (hl : Ample L)
    (hs : ptMap f ⁻¹' s' ⊆ s)
    (ht : Set.MapsTo (ptMap f) Set.univ t') (hu : Set.MapsTo (ptMap f) u u')
    (h : s ∩ Set.univ ⊆ u) (h' : s' ∩ t' ⊆ u') (x : WK s') (y : G.all X) :
    cap h' x (G.push f _ t' y) = G.push f u u' (cap h (pull f hs x) y) := by
  induction x using WK.inductionOn with
  | of P hp => ?_
  | _ => simp [*]
  induction y using G.induction_high hl with
  | high M hm => ?_
  | _ => simp [*]
  have rel : RelAmple f L := hl.relAmple (separated _)
  let T (i) := (dst f P i M).obj
  obtain ⟨c, fin⟩ := WK.tor_coh (hp.pull f hs) hm (T := T) (fun i => ⟨(dst f P i M).sys⟩)

  have v (i) := SerreAPI.vanishing hf (c i).finite rel
  filter_upwards [SerreAPI.vanishing hf hm.finite rel, (eventually_all_finite fin).mpr
      (fun i _ => v i)] with n hn hi
  refine main_good hf hs ht hu h h' hp
    ⟨SerreProof.finite_twist hm.finite L n, Set.subset_univ _⟩ ⟨hn, fun i => ?_⟩
  obtain ⟨e⟩ := sheet_line (dst f P i M) (L.pow n) (dst f P i (M.twist L n))
  suffices z : ((T i).twist L n).AcyclicOver f from z.of_iso e.symm
  by_cases hz : IsZero (T i)
  · obtain ⟨m, hm⟩ := (v i).exists
    have zero (r) : IsZero ((T i).twist L r) :=
      (QC.tensorRight (L.pow r).sheaf).map_isZero hz
    exact hm.of_iso ((zero n).iso (zero m))
  exact hi i hz

end

public theorem api [GBasic k] [GLengthAPI k] [AmpleAPI] [Devissage.RedClosedAPI k]
    [SerreAPI] [ChowLemma] : CapProjAPI k := by
  refine ⟨?_⟩
  intro X Y _ _ f s t u s' t' u' hf hs ht hu h h' x y
  suffices e : (cap h' x).comp (G.push f t t') =
      (G.push f u u').comp (cap h (pull f hs x)) from LinearMap.congr_fun e y
  apply G.ext_qp
  intro W _ r hr him z
  obtain ⟨L, hl⟩ := QP.exists_ample W
  have rt : Set.MapsTo (ptMap r) Set.univ t := fun _ _ => him ⟨_, rfl⟩
  let a := ptMap r ⁻¹' s
  have rs : ptMap r ⁻¹' s ⊆ a := Set.Subset.rfl
  have ru : Set.MapsTo (ptMap r) a u := fun w hw => h ⟨hw, rt trivial⟩
  have cs : ptMap (r ≫ f) ⁻¹' s' ⊆ a :=
    fun w hw => hs (by rw [Set.mem_preimage, ← ptMap_comp]; exact hw)
  have ct : Set.MapsTo (ptMap (r ≫ f)) Set.univ t' :=
    fun w hw => by rw [ptMap_comp]; exact ht (rt hw)
  have cu : Set.MapsTo (ptMap (r ≫ f)) a u' :=
    fun w hw => by rw [ptMap_comp]; exact hu (ru hw)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← G.push_comp hr hf rt ht,
    ample (hr.comp hf) hl cs ct cu Set.inter_subset_left h',
    ample hr hl rs rt ru Set.inter_subset_left h, G.push_comp hr hf ru hu,
    pull_pull]

end Projection
end OAI.NumberTheory.Langlands.AG
