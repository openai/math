module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing

/-!
# Positivity on integral curves

* Ample line ⇒ positive degree.
* High-degree twists acyclic (uniformly across twists).
* Surjectivity of restriction when twist down acyclic.
-/

public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] {X : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

theorem IsAmple.degree_pos [IsIntegral X] {L : X.Line} (h : L.IsAmple)
    (f : X ⟶ Sp k) [IsProper f] (hd : Order.krullDim X = 1) :
    0 < L.degree f := by
  have : Nontrivial X := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    rw [Order.krullDim_eq_zero] at hd
    exact zero_ne_one hd
  obtain ⟨x,hx⟩ := exists_ne (genericPoint X)
  have ns : ¬ x ⤳ genericPoint X :=
    fun h => hx ((h.antisymm (genericPoint_specializes x)).eq)
  let U : X.Opens := ⟨_, (isClosed_closure (s := ({x} : Set X))).isOpen_compl⟩
  obtain ⟨n,hn,s,hs,gen,_,le⟩ := h.exists_unitOpen_le (U := U) (x := genericPoint X)
    (mt specializes_iff_mem_closure.mpr ns)
  have nz : s ≠ 0 := fun e => (hs.mem_unitOpen.mp gen).ne_zero (congrFun e _)
  have pos := hs.degree_pos f hd.le (hs.isRegular nz) (x := x) fun hu =>
    le (hs.mem_unitOpen.mpr hu) (subset_closure (Set.mem_singleton _))
  rw [degree_pow f hd.le] at pos
  exact pos_of_mul_pos_right pos (by positivity)

end OAI.NumberTheory.Transcendence.LineBundle

namespace OAI.NumberTheory.Transcendence.ModSh

variable {M N : X.Mod} {L K : X.Line} (hd : Order.krullDim X ≤ 1)
include hd

section
variable [AlgebraicGeometry.IsNoetherian X]

lemma acyclic_of_surjective_dim_one (u : M.Hom N) (hu : ∀ x, Function.Surjective (u x))
    (hm : M.Acyclic) : N.Acyclic := by
  intro i hi
  exact Cx.zero_of_exact_zero ((u.shortExact_ker hu).les.right (i := i) rfl)
    (hm i hi) (H_vanish _ (d := 1) (by simpa) (by omega))

variable {s : X.Raw}

lemma acyclic_cutSub (hs : L.Reg s) (hm : (M.twist L⁻¹).Acyclic) :
    (M.cutSub s).mod.Acyclic :=
  acyclic_of_surjective_dim_one hd _ (M.cutOnto_surjective hs) hm

lemma acyclic_of_cut (hs : L.Reg s) (hr : ∀ x, IsRegular (s x))
    (hm : (M.twist L⁻¹).Acyclic) : M.Acyclic := by
  have := hs.cut.closed
  let i := X.cutι s
  refine (hs.cut.shortExact_cutSub (M.isBC_unit i)).acyclic_mid (acyclic_cutSub hd hs hm) ?_
  have := i.noetherian_dom
  have d0 := hs.cut.krullDim_le (n := 0) hr (by simpa)
  intro j hj
  have hj' := (M.pb i).H_vanish d0 (i := j) (by simpa)
  exact (((M.pb i).isPush_counit i).bijective_H_closed
    (IsClosedImmersion.isClosedEmbedding i) j).injective.subsingleton

lemma surjective_sections_cut {Y : Scheme.{0}} {i : Y ⟶ X}
    (hi : i.IsHypersurface s) (hs : L.Reg s)
    (hm : (M.twist L⁻¹).Acyclic)
    {P : Y.Mod} {u : Map i.map𝒪 M P} (hu : u.IsBC) :
    Function.Surjective u.sections :=
  have := hi.closed
  (hi.shortExact_cutSub hu).surjective_closed_sections (acyclic_cutSub hd hs hm 1 (by decide))

end

variable [IsIntegral X]

lemma acyclic_of_degree {f : X ⟶ Sp k} [IsProper f]
    (hm : (M.twist L).Acyclic)
    (h : L.degree f - (1 : X.Line).euler f < K.degree f) :
    (M.twist K).Acyclic := by
  have := f.noetherian_dom
  obtain ⟨s,hs,nz⟩ := LineBundle.exists_section_of_degree hd (L := K / L) (f := f)
    (by rw [LineBundle.degree_div f hd]; omega)
  exact acyclic_of_cut hd hs (hs.isRegular nz)
    (by simpa [twist_twist, div_eq_mul_inv, mul_assoc])

variable (f : X ⟶ Sp k) [IsProjective f]

theorem FP.exists_acyclic_of_degree (hm : M.FP) :
    ∃ b : ℤ, ∀ L : X.Line, b ≤ L.degree f → (M.twist L).Acyclic := by
  have := IsProjective.isProper f
  obtain ⟨ι,fin,g,cl⟩ := IsProjective.embedding (f := f)
  obtain ⟨n,hn⟩ := (OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Twists.vanishing_affine f g hm).exists
  exact ⟨((g.lineMap (PSpace.O1 ι)) ^ n).degree f - (1 : X.Line).euler f + 1,
    fun L h => acyclic_of_degree hd hn (f := f) (by omega)⟩

theorem _root_.OAI.NumberTheory.Transcendence.LineBundle.exists_acyclic_of_degree :
    ∃ b : ℤ, ∀ L : X.Line, b ≤ L.degree f → L.toMod.Acyclic := by
  simpa only [LineBundle.twist_self] using X.𝒪.vb_self.fp.exists_acyclic_of_degree hd f

end OAI.NumberTheory.Transcendence.ModSh
