module

public import OAI.NumberTheory.BSD.MRP.Parity.Flags
public import OAI.NumberTheory.BSD.MRP.Move
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.Cat.Mat.Matrix
import OAI.NumberTheory.BSD.C05.Flags.Push
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Pencil parity: naturality

Both gradings satisfy a naturality property (image inclusion) for all
morphisms respecting the scalar actions.

Applications:

* Transport to an isomorphic ambient to make the sectors literal.
* Amplify the first grading with an extra register, and see that it
  contracts RMS permutation cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.MRP.Parity
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR
open scoped BigOperators

variable {C : Stage} {V W : C.Obj} {S U k ι D : Type} [CommRing k]
variable (ρ : (U → k) →+* V.End) (σ : (U → k) →+* W.End)

/-! ### Scalar-linear morphisms -/

def Linear (g : V ⟶ₒ W) : Prop :=
  ∀ f x, g (ρ f x) = σ f (g x)

/-- Scalar action on copies. -/
def amp (ρ : (U → k) →+* V.End) (D : Type) [Finite D] :
    (U → k) →+* (C.copies D V).End :=
  (rep D).comp ρ

section
variable [Finite D]

lemma amp_apply (f : U → k) (x : C.copies D V) (d : D) :
    amp ρ D f x d = ρ f (x d) := rfl

lemma linear_eval (d : D) : Linear (amp ρ D) ρ (eval _ d) :=
  fun _ _ => rfl

lemma linear_single [DecidableEq D] (d : D) : Linear ρ (amp ρ D) (single (fun _ => V) d) := by
  intro f x
  funext a
  rcases eq_or_ne a d with rfl | h
  · simp [amp_apply]
  · simp [amp_apply, h]

lemma linear_rack (A : U → Matrix D D k) :
    Linear (amp ρ D) (amp ρ D) (rack ρ A) := by
  let := Fintype.ofFinite D
  intro f x
  funext a
  simp only [amp_apply, rack_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Hom.mul_apply, ← Hom.mul_apply, ← map_mul, ← map_mul, mul_comm]

lemma linear_basisEnd {ι : Type} [Fintype ι] (T : U → ι → GLbit k) :
    Linear (amp ρ (Bits ι)) (amp ρ (Bits ι)) (basisEnd ρ T) :=
  linear_rack ρ _

end

namespace Linear
variable {ρ σ}

lemma symm {e : V ≅ₒ W} (h : Linear ρ σ e.hom) : Linear σ ρ e.symm.hom := by
  intro f y
  apply e.injective
  simp only [Iso.hom_apply, Iso.apply_symm_apply]
  change _ = e.hom _
  rw [h, Iso.hom_apply, Iso.apply_symm_apply]

lemma rack_eq [Finite D] {g : V ⟶ₒ W} (h : Linear ρ σ g)
    (A : U → Matrix D D k) (x : C.copies D V) (a : D) :
    rack σ A (fun b => g (x b)) a = g (rack ρ A x a) := by
  let := Fintype.ofFinite D
  simp only [rack_apply, map_sum, h _]

variable (q : U → S) (π : S → Equiv.Perm ι)
  [Fintype ι] (T : U → ι → GLbit k)

lemma firstCut_le {g : V ⟶ₒ W} (h : Linear ρ σ g)
    {Q R} (hQR : g.map Q ≤ R) (d : Bits ι) :
    g.map (firstCut ρ T d Q) ≤ firstCut σ T d R := by
  refine Hom.map_le.mpr fun x hx => ?_
  obtain ⟨y, hy, hhead, rfl⟩ := mem_coordinate.mp hx
  refine mem_coordinate.mpr ⟨fun b => g (y b), (mem_start _ _).mpr (fun a => ?_), ?_, rfl⟩
  · rw [basisEnd, h.rack_eq]
    exact hQR (g.map_mem ((mem_start _ _).mp hy a))
  · rw [mem_headCut]
    intro a ha
    rw [mem_headCut.mp hhead a ha, map_zero]

variable [C.Full]

lemma grade_le [Fintype S] [LinearOrder S] {g : V ⟶ₒ W} (h : Linear ρ σ g)
    {Q R} (hQR : g.map Q ≤ R) :
    g.map ((blocks ρ q).grade Q) ≤ (blocks σ q).grade R :=
  (diag_proj ρ q).map_grade_le (diag_proj σ q)
    (fun _ => Hom.ext fun _ => (h _ _).symm) hQR

lemma grade_eq [Fintype S] [LinearOrder S] {g : V ⟶ₒ W} (h : Linear ρ σ g)
    (hg : Function.Injective g) (Q) :
    g.map ((blocks ρ q).grade Q) = (blocks σ q).grade (g.map Q) := by
  apply eq_of_len_eq (h.grade_le q le_rfl)
  rw [Hom.len_map_of_injective hg, Blocks.len_grade, Blocks.len_grade,
    Hom.len_map_of_injective hg]

variable {e : V ≅ₒ W} (h : Linear ρ σ e.hom)
include h

omit [C.Full] in
lemma firstCut_eq (d : Bits ι) (Q) :
    e.hom.map (firstCut ρ T d Q) = firstCut σ T d (e.hom.map Q) := by
  refine le_antisymm (h.firstCut_le T le_rfl d) ?_
  have he : e.symm.hom.map (e.hom.map Q) ≤ Q := by
    refine Hom.map_le.mpr fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Hom.mem_map.mp hy
    change e.symm (e x) ∈ Q
    simpa
  intro y hy
  exact Hom.mem_map.mpr ⟨_, h.symm.firstCut_le T he d (e.symm.hom.map_mem hy),
    e.apply_symm_apply _⟩

lemma firstF_eq (d : Bits ι) (F : V.Flt) :
    e.mapF (firstF ρ T d F) = firstF σ T d (e.mapF F) := by
  refine cut_ext fun t => ?_
  rw [Iso.cut_mapF, cut_firstF, h.firstCut_eq, cut_firstF, Iso.cut_mapF]

lemma pencilF_eq (d : Bits ι) (F : V.Flt) :
    e.mapF (pencilF ρ q π T d F) = pencilF σ q π T d (e.mapF F) := by
  classical
  let : LinearOrder (Bits ι) := keyOrder
  refine cut_ext fun t => ?_
  rw [Iso.cut_mapF, cut_pencilF, cut_pencilF, pencilCut, pencilCut,
      sideCut_eq_grade, sideCut_eq_grade, h.grade_eq _ e.injective,
      h.firstCut_eq, Iso.cut_mapF]

end Linear

/-! ### Amplification -/

section
variable [Finite D]

lemma blocks_grade_pi [C.Full] [Fintype S] [LinearOrder S] (q : U → S)
    (Q : D → V.Cut) :
    (blocks (amp ρ D) q).grade (Cut.pi Q) =
      Cut.pi (fun d => (blocks ρ q).grade (Q d)) := by
  classical
  refine le_antisymm (Cut.le_pi.mpr fun d => ?_) (Cut.pi_le.mpr fun d => ?_)
  · exact (linear_eval ρ d).grade_le q (Cut.eval_map_pi ..).le
  · exact (linear_single ρ d).grade_le q (Cut.single_map_le_pi ..)

lemma grF_pi [C.Full] [Fintype S] [LinearOrder S] (q : U → S)
    (F : D → V.Flt) :
    (blocks (amp ρ D) q).grF (Flt.pi F) =
      Flt.pi (fun d => (blocks ρ q).grF (F d)) := by
  refine cut_ext fun t => ?_
  simp only [Flt.cut_pi, Blocks.cut_grF, blocks_grade_pi]

variable [Fintype ι] (T : U → ι → GLbit k)

lemma firstCut_pi (d : Bits ι) (Q : D → V.Cut) :
    firstCut (amp ρ D) T d (Cut.pi Q) =
      Cut.pi (fun j => firstCut ρ T d (Q j)) := by
  classical
  refine le_antisymm (Cut.le_pi.mpr fun j => ?_) (Cut.pi_le.mpr fun j => ?_)
  · exact (linear_eval ρ j).firstCut_le T (Cut.eval_map_pi ..).le d
  · exact (linear_single ρ j).firstCut_le T (Cut.single_map_le_pi ..) d

lemma firstF_copies [C.Full] (d : Bits ι) (F : V.Flt) :
    firstF (amp ρ D) T d (Flt.copies D F) =
      Flt.copies D (firstF ρ T d F) := by
  refine cut_ext fun t => ?_
  rw [cut_firstF, Flt.cut_copies, Flt.cut_copies, firstCut_pi, cut_firstF]

end

/-! ### Reduction to literal sectors -/

private lemma exists_linear (e : V ≅ₒ W) :
    ∃ σ, Linear ρ σ e.hom := by
  let z (f : U → k) := (e.hom.comp (ρ f)).comp e.symm.hom
  have w (f) (x) : z f (e x) = e (ρ f x) := by
    change e (ρ f (e.symm (e x))) = _
    rw [Iso.symm_apply_apply]
  let σ : (U → k) →+* W.End :=
    { toFun := z
      map_add' := by
        intro a b
        ext y
        obtain ⟨x, rfl⟩ := e.surjective y
        simp [w]
      map_zero' := by
        ext y
        obtain ⟨x, rfl⟩ := e.surjective y
        simp [w]
      map_one' := by
        ext y
        obtain ⟨x, rfl⟩ := e.surjective y
        simp [w]
      map_mul' := by
        intro a b
        ext y
        obtain ⟨x, rfl⟩ := e.surjective y
        simp [w] }
  exact ⟨σ, fun f x => (w f x).symm⟩

/-- The sector projectors are standard. -/
def Standard [Finite S] {X : S → C.Obj} (ρ : (U → k) →+* (C.pi X).End) (q : U → S) :
    Prop :=
  ∀ I, proj ρ q I = maskHom X I

section
variable [C.Full] [Fintype S] [Fintype ι] [Fintype (Bits ι)]

lemma Standard.blocks_eq {X : S → C.Obj} {ρ : (U → k) →+* (C.pi X).End} {q : U → S}
    (h : Standard ρ q) :
    blocks ρ q = sectors X :=
  Blocks.ext (funext fun _ => by rw [blocks_block, sectors_block, h])

lemma reduce_estimates
    (q : U → S) (π : S → Equiv.Perm ι) (T : U → ι → GLbit k)
    {X : S → C.Obj} (e : V ≅ₒ C.pi X)
    (F : V.Flt) (P : (U → k) → Prop)
    (hv : V.vol = 1)
    (he : ∀ I, e.hom.comp (proj ρ q I) = (maskHom X I).comp e.hom)
    (hc : ∀ f, P f → ∀ t, (ρ f).Stable (cut F t))
    {K : ℝ}
    (step : ∀ σ (G : (C.pi X).Flt), (C.pi X).vol = 1 →
      Standard σ q →
      (∀ f, P f → σ f ∈ cheap G) →
      Estimates π (.refl (C.pi X)) G (fun d => pencilF σ q π T d G) K) :
    Estimates π e F (fun d => pencilF ρ q π T d F) K := by
  obtain ⟨σ, hσ⟩ := exists_linear ρ e
  have hs : Standard σ q := by
    intro I
    ext y
    obtain ⟨x, rfl⟩ := e.bijective.2 y
    rw [proj, ← hσ]
    exact DFunLike.congr_fun (he I) x
  have hc' (f) (hf : P f) : σ f ∈ cheap (e.mapF F) := by
    rw [mem_cheap]
    intro t
    rw [Iso.cut_mapF]
    refine Hom.map_le.mpr fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Hom.mem_map.mp hy
    rw [← hσ]
    exact e.hom.map_mem ((hc f hf t).mem hx)
  obtain ⟨hp, hw, hl⟩ := step σ (e.mapF F) (e.vol_eq.symm.trans hv) hs hc'
  simp only [Iso.mapF_refl, ← hσ.pencilF_eq, Iso.len_mapF] at hp hw hl
  exact ⟨hp, hw, hl⟩
end

/-! ### Permutation cost -/

variable (π : S → Equiv.Perm ι)

/-- Sitewise register permutation matrix. -/
def shuffle [DecidableEq (Bits ι)] (q : U → S) (π : S → Equiv.Perm ι) (u : U) :
    Matrix (Bits ι) (Bits ι) k :=
  (1 : Matrix (Bits ι) (Bits ι) k).submatrix
    (Bits.reindex (π (q u))).symm (Equiv.refl _)

section
variable [Finite S] [Fintype ι] {X : S → C.Obj}
  {ρ : (U → k) →+* (C.pi X).End} {q : U → S}

lemma Standard.rack_shuffle (h : Standard ρ q) [DecidableEq (Bits ι)] :
    rack ρ (shuffle q π) = (bitPerm X π).hom := by
  apply Hom.entry_ext
  intro a b
  rw [entry_bitPerm, rack, entry_matrix, ← h, proj]
  congr 1
  funext u
  rw [table_apply, shuffle, Matrix.submatrix_apply, Bits.symm_reindex_apply,
    Equiv.refl_apply, Matrix.one_apply]
  split <;> simp [*]

lemma Standard.linear_bitPerm (h : Standard ρ q) :
    Linear (amp ρ (Bits ι)) (amp ρ (Bits ι)) (bitPerm X π).hom := by
  classical
  rw [← h.rack_shuffle]
  exact linear_rack _ _

end

variable [C.Full] [Fintype ι] [Fintype (Bits ι)]

lemma expect_dist_sq_firstF_le (T : U → ι → GLbit k) (F G : V.Flt) :
    𝔼 d, dist (firstF ρ T d F) (firstF ρ T d G) ^ 2 ≤ dist F G ^ 2 := by
  have h (H : V.Flt) :
      Flt.pi (fun d => firstF ρ T d H) =
        pushF (fun Q => Cut.pi fun d => firstCut ρ T d Q) H := by
    refine cut_ext fun t => ?_
    simp only [Flt.cut_pi, cut_firstF, (grade_pi_firstCut ..).toPush.cut_pushF]
  rw [Fintype.expect_eq_sum_div_card, ← Nat.card_eq_fintype_card,
    div_le_iff₀' (Nat.cast_pos.mpr Nat.card_pos), ← Flt.dist_sq_pi, h, h]
  exact (grade_pi_firstCut ..).toPush.dist_pushF_sq_le F G

lemma Standard.expect_permCost_firstF_le [Finite S] {X : S → C.Obj}
    {ρ : (U → k) →+* (C.pi X).End} {q : U → S}
    (h : Standard ρ q) (T : U → ι → GLbit k) (F : (C.pi X).Flt) :
    𝔼 d, permCost π (firstF ρ T d F) ≤ permCost π F := by
  simp only [permCost, ← Finset.expect_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hd := expect_dist_sq_firstF_le (amp ρ (Bits ι)) T (Flt.copies _ F)
    ((bitPerm X π).mapF (Flt.copies _ F))
  simp only [← (h.linear_bitPerm π).firstF_eq, firstF_copies] at hd
  exact hd

end OAI.NumberTheory.BSD.MRP.Parity

namespace OAI.NumberTheory.BSD.MRP.Parity
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR
open scoped BigOperators

variable {C : Stage} [C.Full] {V : C.Obj} {S U k ι D : Type} [CommRing k]
variable (ρ : (U → k) →+* V.End)

/-! ### Free scalars -/

/-- Allowed coefficients for operations stabilizing the flag. -/
def free (F : V.Flt) : Subring (U → k) :=
  (cheap F).comap ρ

lemma cheap_rack [Finite D] {F : V.Flt} (A : U → Matrix D D k)
    (h : ∀ a b, (fun u => A u a b) ∈ free ρ F) :
    rack ρ A ∈ cheap (Flt.copies D F) := by
  let := Fintype.ofFinite D
  refine mem_cheap.mpr fun t => ?_
  rw [Flt.cut_copies]
  refine Hom.map_le.mpr fun x hx => Cut.mem_pi.mpr fun a => ?_
  rw [rack_apply]
  exact sum_mem fun b _ => (mem_cheap.mp (h a b) t).mem (hx b)

lemma cheap_kron [Fintype ι] [Finite D] {F : V.Flt}
    (A : U → ι → Matrix D D k)
    (h : ∀ i a b, (fun u => A u i a b) ∈ free ρ F) :
    rack ρ (fun u => kron (A u)) ∈ cheap (Flt.copies (ι → D) F) := by
  refine cheap_rack ρ _ fun a b => ?_
  have eq : (fun u => kron (A u) a b) =
      ∏ i, (fun u => A u i (a i) (b i)) := by
    funext u
    rw [kron_apply, Finset.prod_apply]
  rw [eq]
  exact (free ρ F).prod_mem fun i _ => h i _ _

lemma cheap_basisEnd [Fintype ι] (T : U → ι → GLbit k) {F : V.Flt}
    (h : ∀ i a b, (fun u => (T u i).val a b) ∈ free ρ F) :
    basisEnd ρ T ∈ cheap (Flt.copies (Bits ι) F) :=
  cheap_kron ρ (fun u i => (T u i).val) h

variable [Fintype S] (q : U → S)

omit [C.Full] [Fintype S] in
lemma proj_commute (I : Set S) (f : U → k) :
    Commute (proj ρ q I) (ρ f) :=
  (Commute.all _ _).map ρ

lemma mem_free_flag (c : S → ℝ) (f : U → k) :
    f ∈ free ρ ((blocks ρ q).flag c) := by
  change ρ f ∈ cheap _
  refine mem_cheap.mpr fun t => ?_
  rw [Blocks.cut_flag, blocks_mask, ← Hom.map_top]
  exact Hom.Stable.top.map (proj_commute ..).symm

lemma mem_free_grF [LinearOrder S] {F : V.Flt} (f : U → k)
    (h : ∀ s, ∃ g ∈ free ρ F, ∀ u, q u = s → f u = g u) :
    f ∈ free ρ ((blocks ρ q).grF F) := by
  change ρ f ∈ cheap _
  refine mem_cheap.mpr fun t => ?_
  rw [Blocks.cut_grF]
  have eq : ρ f = ∑ s, ρ f * proj ρ q {s} := by
    rw [← Finset.mul_sum, (diag_proj ρ q).sum_univ, mul_one]
  rw [eq]
  refine Hom.Stable.sum fun s _ => ?_
  obtain ⟨g, hg, hl⟩ := h s
  have eq' : ρ f * proj ρ q {s} = ρ g * proj ρ q {s} := by
    rw [proj, ← map_mul, ← map_mul]
    congr 1
    funext u
    by_cases hu : q u = s
    · simp [hu, hl u hu]
    · simp [hu]
  rw [eq']
  have hg' := (diag_proj ρ q).stable_blocks_grade
    (fun _ => proj_commute ρ q _ g) (mem_cheap.mp hg t)
  exact hg'.mul ((diag_proj ρ q).stable_grade s _)

variable [Fintype ι] (T : U → ι → GLbit k)

/-! ### Grading H₀ by sector -/

lemma Localized.grF_startF [LinearOrder S] {F : V.Flt} {P : (U → k) → Prop}
    (hl : Localized q T P) (hc : ∀ f, P f → f ∈ free ρ F) :
    (blocks (amp ρ (Bits ι)) q).grF (startF ρ T F) =
      Flt.copies (Bits ι) ((blocks ρ q).grF F) := by
  have hcheap : basisEnd ρ T ∈ cheap (Flt.copies (Bits ι) ((blocks ρ q).grF F)) := by
    refine cheap_basisEnd ρ T fun i a b => mem_free_grF ρ q _ fun s => ?_
    obtain ⟨f, hf, he⟩ := hl s i a b
    exact ⟨f, hc f hf, he⟩
  let e := (⟨basisEnd ρ T, basisEnd_bijective ..⟩ : _ ≅ₒ _)
  apply e.isometry_mapF.injective
  change (basisEnd ρ T).mapF _ = (basisEnd ρ T).mapF _
  rw [action_fix (basisEnd_isUnit ..) hcheap]
  refine cut_ext fun t => ?_
  rw [Hom.cut_mapF (basisEnd_bijective ..).2, Blocks.cut_grF, cut_startF,
    (linear_basisEnd ρ T).grade_eq _ (basisEnd_bijective ..).1, start, ← Hom.mul_map,
    basisEnd_mul_inv, Hom.one_map, blocks_grade_pi, Flt.cut_copies, Blocks.cut_grF]

/-! ### From distance to mean bound -/

variable [Fintype (Bits ι)]

lemma Localized.expect_len_sq_le {F : V.Flt} {P : (U → k) → Prop}
    (hl : Localized q T P) (hc : ∀ f, P f → f ∈ free ρ F) (hv : V.vol = 1)
    {Y : Bits ι → V.Flt} {R : ℝ}
    (hd : dist (startF ρ T F) (Flt.pi Y) ≤ Real.sqrt (Fintype.card (Bits ι)) * R) :
    𝔼 d, (len (Y d) - len F) ^ 2 ≤ R ^ 2 := by
  let : LinearOrder S := LinearOrder.lift' _ (Fintype.equivFin S).injective
  let b := blocks ρ q
  have len_gr (G : V.Flt) : len (b.grF G) = len G :=
    (b.grade_grade.len_pushF _).trans (one_mul _)
  have hcon := (blocks (amp ρ (Bits ι)) q).dist_sq_grF (Flt.pi Y) (startF ρ T F)
  rw [grF_pi, hl.grF_startF ρ _ _ hc, Flt.copies, Flt.dist_sq_pi] at hcon
  have hr : rate V.Flt = 1 := total_obj.symm.trans hv
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀' (Nat.cast_pos.mpr Fintype.card_pos)]
  refine (Finset.sum_le_sum (fun d _ => ?_)).trans (hcon.trans ?_)
  · have := abs_len_sub (b.grF (Y d)) (b.grF F)
    rw [len_gr, len_gr, hr, Real.sqrt_one, one_mul] at this
    exact sq_le_sq.mpr (this.trans (le_abs_self _))
  · rw [dist_comm]
    exact (pow_le_pow_left₀ dist_nonneg hd 2).trans_eq (by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)])

/-! ### From distance to width bound -/

lemma expect_pair_flag_le {F : V.Flt} {Y : Bits ι → V.Flt} {R : ℝ}
    (hd : dist (startF ρ T F) (Flt.pi Y) ≤ Real.sqrt (Fintype.card (Bits ι)) * R)
    (c : S → ℝ) :
    𝔼 d, pair (Y d) ((blocks ρ q).flag c) ≤
      pair F ((blocks ρ q).flag c) + R * size ((blocks ρ q).flag c) := by
  let G := (blocks ρ q).flag c
  let A := Flt.copies (Bits ι) F
  let B := Flt.copies (Bits ι) G
  let n : ℝ := Fintype.card (Bits ι)
  let e := (⟨basisEnd ρ T⁻¹, basisEnd_bijective ..⟩ : _ ≅ₒ _)
  have fixB : e.mapF B = B :=
    action_fix (basisEnd_isUnit ..)
      (cheap_basisEnd ρ T⁻¹ fun _ _ _ => mem_free_flag ρ q c _)
  have ha : pair (startF ρ T F) B = n * pair F G := by
    change pair (e.mapF A) B = _
    rw [← fixB, Iso.pair_mapF]
    dsimp only [A, B, Flt.copies, n]
    rw [Flt.pair_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hb : size B = Real.sqrt n * size G := by
    rw [← Real.sqrt_sq (size_nonneg B)]
    dsimp only [B, Flt.copies]
    rw [Flt.size_sq_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (size_nonneg _)]
  have h := (le_abs_self _).trans (abs_pair_sub_left (Flt.pi Y) (startF ρ T F) B)
  rw [ha, dist_comm] at h
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀' (Nat.cast_pos.mpr Fintype.card_pos),
    mul_add, ← sub_le_iff_le_add', ← Flt.pair_pi]
  refine h.trans ((mul_le_mul_of_nonneg_right hd (size_nonneg _)).trans_eq ?_)
  rw [hb]
  change Real.sqrt n * R * (Real.sqrt n * size G) = n * (R * size G)
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]

lemma width_le {F : V.Flt} {Y : Bits ι → V.Flt} {R : ℝ}
    (hd : dist (startF ρ T F) (Flt.pi Y) ≤ Real.sqrt (Fintype.card (Bits ι)) * R)
    (c : S → ℝ) :
    (blocks ρ q).width F c ≤
      (𝔼 d, (blocks ρ q).width (Y d) c) + 2 * R * size ((blocks ρ q).flag c) := by
  have hp := expect_pair_flag_le ρ q T hd c
  have hm := expect_pair_flag_le ρ q T hd (-c)
  have hb : size ((blocks ρ q).flag (-c)) = size ((blocks ρ q).flag c) := by
    rw [← Real.sqrt_sq (size_nonneg _), ← Real.sqrt_sq (size_nonneg ((blocks ρ q).flag c))]
    simp [Blocks.size_flag_sq]
  rw [hb] at hm
  simp only [Blocks.width, Finset.expect_sub_distrib, Finset.expect_neg_distrib]
  cash only [hp, hm]

/-! ### The two gradings -/

attribute [local instance] keyOrder

variable (π : S → Equiv.Perm ι) {X : S → C.Obj}

lemma finish
    {ρ : (U → k) →+* (C.pi X).End} {F : (C.pi X).Flt}
    (hs : Standard ρ q) (hv : (C.pi X).vol = 1)
    {P : (U → k) → Prop}
    (hl : Localized q T P) (hc : ∀ f, P f → f ∈ free ρ F)
    {A : ℝ}
    (ha : dist (startF ρ T F) ((sectors fun _ => C.pi X).grF (startF ρ T F)) ≤
      Real.sqrt (Fintype.card (Bits ι)) * (A * Real.sqrt (permCost π F)))
    (hb : ∀ (d : Bits ι) (G : (C.pi X).Flt),
      let H := ((sectors X).coarsen (tau π d)).grF G
      permCost π H ≤ permCost π G ∧ dist G H ≤ 8 * Real.sqrt (permCost π G)) :
    Estimates π (.refl (C.pi X)) F (fun d => pencilF ρ q π T d F) (2 * (A + 8)) := by
  let R := Real.sqrt (permCost π F)
  let Y := fun d => pencilF ρ q π T d F
  let Z := fun d => firstF ρ T d F
  let n : ℝ := Fintype.card (Bits ι)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hz : 𝔼 d, permCost π (Z d) ≤ permCost π F :=
    hs.expect_permCost_firstF_le π T F
  have hstep (d) : permCost π (Y d) ≤ permCost π (Z d) ∧
      dist (Z d) (Y d) ≤ 8 * Real.sqrt (permCost π (Z d)) := by
    dsimp only [Y]
    rw [pencilF_eq_grF, ← blocks_coarsen, hs.blocks_eq]
    exact hb d _
  have hd₂ : dist (Flt.pi Z) (Flt.pi Y) ≤ Real.sqrt n * (8 * R) := by
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀' hn] at hz
    apply le_of_sq_le_sq _ (by positivity)
    rw [Flt.dist_sq_pi]
    refine (Finset.sum_le_sum (fun d _ =>
      pow_le_pow_left₀ dist_nonneg (hstep d).2 2)).trans ?_
    simp only [mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt (permCost_nonneg ..),
      ← Finset.mul_sum, R]
    rw [mul_left_comm n]
    exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)
  have hd : dist (startF ρ T F) (Flt.pi Y) ≤ Real.sqrt n * ((A + 8) * R) := by
    rw [add_mul, mul_add]
    rw [← pi_firstF] at ha
    exact (dist_triangle ..).trans (add_le_add ha hd₂)
  constructor
  · simp only [Iso.mapF_refl]
    exact (Finset.expect_le_expect fun d _ => (hstep d).1).trans hz
  · intro c
    simp only [Iso.mapF_refl]
    rw [← hs.blocks_eq, mul_assoc 2 (A + 8)]
    exact width_le ρ q T hd c
  · rw [Iso.mapF_refl]
    refine (hl.expect_len_sq_le ρ q T hc hv hd).trans ?_
    dsimp only [R]
    simp only [mul_pow, Real.sq_sqrt (permCost_nonneg ..)]
    cash only [sq_nonneg (A+8), permCost_nonneg π F]

end OAI.NumberTheory.BSD.MRP.Parity
