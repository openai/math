module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Sheet
import Mathlib.Combinatorics.Nullstellensatz

/-!
# A primary test

On a nonempty reduced generic page, this **proves** primality (thus the
one-piece primary decomposition). This positive version needs
to succeed for all pages of our atlas of a geometrically integral
generic fiber. It doesn't need to produce a decomposition in
the reducible case.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
open MvPolynomial
variable {n N : ℕ} {R S F : Type} [CommRing R] [CommRing S] [Field F]

/-! ## Finite words and grid -/

lemma mem_words {q d} {w : List ℕ} :
    w ∈ words q d ↔ w.length ≤ d ∧ ∀ i ∈ w, i < q := by
  induction d generalizing w with
  | zero => cases w <;> simp [words]
  | succ d ih =>
    cases w <;> simp [words,ih]
    tauto

lemma grid_zero [IsDomain R] [CharZero R] {d} (p : Clay n R)
    (hd : p.totalDegree ≤ d)
    (h : ∀ l ∈ words (d+1) (n+1), aeval (node (R := R) l) p = 0) : p = 0 := by
  classical
  apply eq_zero_of_eval_zero_at_prod_finset p (fun _ => (Finset.range (d+1)).image Nat.cast)
  · intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree ..).trans hd)
  · intro x hx
    choose y hy e using fun j => Finset.mem_image.mp (hx j)
    have : node (List.ofFn y) = x := funext fun j => by rw [node,fetch,e]
    rw [← this]
    exact h _ (mem_words.mpr ⟨by simp,fun _ k =>
      let ⟨j,e⟩ := List.mem_ofFn.mp k
      e ▸ Finset.mem_range.mp (hy j)⟩)

/-! ## Degrees -/

lemma spell_bound {I J A : Type} (c : A → R) (idx : I → J) (t) :
    (spell c idx t).totalDegree ≤ (t.map fun p => p.2.length).sum := by
  rw [totalDegree_le_iff]
  intro m h
  obtain ⟨a,l,hl,rfl⟩ := support_spell _ _ h
  rw [degree_powers]
  exact List.le_sum_of_mem (List.mem_map_of_mem hl)

variable {s : Surface}

lemma root_bound (z : R) :
    (rootPoly n z s.1).totalDegree ≤ reach n s :=
  spell_bound ..

def factorPoly (n) (s : Surface) (a : ℕ → R) : Clay n R :=
  spell id (var n) (factorTerms n s a)

lemma aeval_factor [Algebra R S] (a : ℕ → R) (x : Vec n S) :
    aeval x (factorPoly n s a) = factor s ((algebraMap R S) ∘ a) x := by
  change eval₂Hom _ _ (spell _ _ _) = _
  rw [eval_spell]
  simp only [factor,factorTerms,evalTerms,List.map_map,Function.comp_def,id_eq]

lemma factor_bound (a : ℕ → R) :
    (factorPoly n s a).totalDegree ≤ reach n s := by
  rw [totalDegree_le_iff]
  intro m h
  obtain ⟨c,l,hl,rfl⟩ := support_spell _ _ h
  obtain ⟨j,hj,e⟩ := List.mem_map.mp hl
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (List.mem_range.mp hj),Option.getD_some] at e
  cases e
  rw [degree_powers]
  exact (mem_words.mp (List.getElem_mem _)).1

private lemma coord {m : Fin (n+1) →₀ ℕ} (h : m.degree ≤ reach n s) :
    ∃ j < (support n s).length, powers (var n) ((support n s).getD j []) = m := by
  obtain ⟨w,rfl⟩ := surjective_powers _ Function.surjective_id m
  have : w.map Fin.val ∈ support n s :=
    mem_words.mpr ⟨by simpa using h,by simp; intros; omega⟩
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp this
  exact ⟨j,hj,by simp [hj,e,powers,Function.comp_def]⟩

private lemma factor_sum (a : ℕ → R) :
    factorPoly n s a = ∑ j ∈ Finset.range (support n s).length,
      monomial (powers (var n) ((support n s).getD j [])) (a j) := by
  rw [factorPoly,spell_by,factorTerms,List.map_map,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rfl

lemma write_factor {p : Clay n R} (h : p.totalDegree ≤ reach n s) :
    ∃ a, factorPoly n s a = p := by
  rw [p.as_sum]
  refine Finset.sum_induction _ (fun q => ∃ a, factorPoly n s a = q) ?_ ?_ ?_
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,by simp [factor_sum,Finset.sum_add_distrib]⟩
  · exact ⟨0,by simp [factor_sum]⟩
  · intro m hm
    obtain ⟨j,hj,e⟩ := coord ((totalDegree_le_iff ..).mp h m hm)
    refine ⟨fun i => if i = j then p.coeff m else 0,?_⟩
    rw [factor_sum,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · rw [e,_root_.ite_eq_left rfl]
    · intro i _ ne; simp [ne]

private lemma grid_product [CharZero F] (z : F) (a b : ℕ → F)
    (h : ∀ l ∈ grid n s, factor (n := n) s a (node l) * factor (n := n) s b (node l) =
      root (n := n) z s.1 (node l)) :
    factorPoly n s a * factorPoly n s b = rootPoly n z s.1 := by
  refine sub_eq_zero.mp (grid_zero (d := 2 * reach n s) _ ?_ ?_)
  · rw [two_mul]
    exact (totalDegree_sub ..).trans (max_le
      ((totalDegree_mul ..).trans (add_le_add (factor_bound _) (factor_bound _)))
      ((root_bound _).trans (Nat.le_add_right ..)))
  · intro l hl
    rw [map_sub,map_mul,aeval_factor,aeval_factor,aeval_root,sub_eq_zero]
    exact h l hl

/-! ## Restriction to the chart -/

namespace Surface

def point (s : Surface) (n) (z : R) : Vec (n+1) (SheetRing n z s) :=
  Cut.seed _ _

def restrict (s : Surface) (n) (z : R) : Clay n R →ₐ[R] SheetRing n z s :=
  (Cut.liftAlg ..).comp (Cut.mkAlg ..)

variable {z : R}

lemma restrict_eq : s.restrict n z = aeval (rowTail (s.point n z)) := by
  rw [point,Cut.tail_seed]
  symm
  apply DFunLike.ext
  intro p
  rw [Cut.aeval_map_tuple]
  rfl

lemma restrict_root : s.restrict n z (rootPoly n z s.1) = 0 := by
  rw [restrict,AlgHom.comp_apply]
  have : (sheet n z s).mkAlg (rootPoly n z s.1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [this,map_zero]

lemma specialize [Algebra R S] (f : SheetRing n z s →ₐ[R] S) (p) :
    f (s.restrict n z p) = aeval (rowTail (f ∘ s.point n z)) p := by
  rw [restrict_eq,← AlgHom.comp_apply,comp_aeval]
  rfl

lemma on [Algebra R S] (f : SheetRing n z s →ₐ[R] S) :
    OnSurface (algebraMap R S z) s (f ∘ s.point n z) :=
  (surface_iff ..).mpr (Cut.knot_map_seed ..)

lemma lift [Algebra R S] {x : Vec (n+1) S} (hx : OnSurface (algebraMap R S z) s x) :
    ∃ f : SheetRing n z s →ₐ[R] S, f ∘ s.point n z = x :=
  Cut.exists_map _ _ ((surface_iff ..).mp hx)

end Surface

lemma together_of_noZeroDivisors [CharZero F] {z : F} [NoZeroDivisors (SheetRing n z s)] (a b x y) :
    Together (n := n) z s a b x y := by
  intro hx hy h
  obtain ⟨f,rfl⟩ := Surface.lift (z := z) hx
  obtain ⟨g,rfl⟩ := Surface.lift (z := z) hy
  let A := s.restrict n z (factorPoly n s a)
  let B := s.restrict n z (factorPoly n s b)
  have : A * B = 0 := by
    unfold A B
    rw [← map_mul,grid_product z a b h,Surface.restrict_root]
  have e : f A * g B = 0 := by
    rcases mul_eq_zero.mp this with e | e <;> simp [e]
  rw [Surface.specialize,Surface.specialize,aeval_factor,aeval_factor] at e
  exact e

/-! ## Primary test is sound -/

private lemma pair_maps [Algebra F S] [IsReduced S] {a b : S} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (f g : S →ₐ[F] L),
      f a ≠ 0 ∧ g b ≠ 0 := by
  have open_nt {x : S} (hx : x ≠ 0) : Nontrivial (Localization.Away x) := by
    rw [← not_subsingleton_iff_nontrivial,IsLocalization.subsingleton_iff (M := .powers x)]
    exact fun h => hx (IsReduced.eq_zero _ h)
  have := open_nt ha
  have := open_nt hb
  let T := TensorProduct F (Localization.Away a) (Localization.Away b)
  obtain ⟨I,_⟩ := Ideal.exists_maximal T
  let := Ideal.Quotient.field I
  let q := Ideal.Quotient.mkₐ F I
  have aux {x : S} (u : Localization.Away x →ₐ[F] T) :
      ∃ f : S →ₐ[F] T ⧸ I, f x ≠ 0 :=
    ⟨(q.comp u).comp (IsScalarTower.toAlgHom ..),
      ((IsLocalization.Away.algebraMap_isUnit x).map (q.comp u)).ne_zero⟩
  obtain ⟨f,hf⟩ := aux Algebra.TensorProduct.includeLeft
  obtain ⟨g,hg⟩ := aux Algebra.TensorProduct.includeRight
  exact ⟨_,_,_,f,g,hf,hg⟩

namespace Primary

variable {z : F} (h : Primary N n s) (hz : z*N=1)
include h hz

/-- Every splitting has one factor vanishing on the whole page. -/
lemma split [CharZero F] [IsReduced (SheetRing n z s)] {p q : Clay n F}
    (e : rootPoly n z s.1 = p*q) :
    s.restrict n z p = 0 ∨ s.restrict n z q = 0 := by
  have hd : p.totalDegree + q.totalDegree ≤ reach n s := by
    have hn := e ▸ (rootPoly_ne (n := n) z s.1)
    rw [← totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),← e]
    exact root_bound _
  obtain ⟨a,rfl⟩ := write_factor (show p.totalDegree ≤ reach n s by omega)
  obtain ⟨b,rfl⟩ := write_factor (show q.totalDegree ≤ reach n s by omega)
  by_contra! ne
  obtain ⟨L,_,_,f,g,hf,hg⟩ := pair_maps (F := F) ne.1 ne.2
  have : CharZero L := ⟨fun _ _ k => Nat.cast_injective (R := F)
    ((algebraMap F L).injective (by simpa))⟩
  apply mul_ne_zero hf hg
  rw [Surface.specialize,Surface.specialize,aeval_factor,aeval_factor]
  refine h L _ (sent hz _) _ _ _ _ (Surface.on f) (Surface.on g) ?_
  intro l _
  rw [← aeval_factor,← aeval_factor,← map_mul,← e,aeval_root]

end Primary

namespace Surface

variable {z : F}

lemma unit : IsUnit (s.restrict n z (printPoly n z s.2)) :=
  IsLocalization.Away.algebraMap_isUnit ((sheet n z s).mkAlg (printPoly n z s.2))

lemma numerator (x : SheetRing n z s) :
    ∃ p u, IsUnit u ∧ s.restrict n z p = u * x := by
  obtain ⟨k,c,h⟩ := IsLocalization.Away.surj ((sheet n z s).mkAlg (printPoly n z s.2)) x
  obtain ⟨p,rfl⟩ : ∃ p, (sheet n z s).mkAlg p = c := Ideal.Quotient.mk_surjective c
  rw [mul_comm] at h
  exact ⟨p,_,unit.pow k,h.symm⟩

lemma kernel {p} (hp : s.restrict n z p = 0) :
    ∃ k : ℕ, rootPoly n z s.1 ∣ (printPoly n z s.2)^k * p := by
  let u := (sheet n z s).mkAlg (printPoly n z s.2)
  change algebraMap _ (SheetRing n z s) ((sheet n z s).mkAlg p) = 0 at hp
  obtain ⟨k,h⟩ := IsLocalization.Away.exists_of_eq u (hp.trans (map_zero _).symm)
  refine ⟨k,?_⟩
  rw [← Ideal.mem_span_singleton]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (sheet n z s).mkAlg _ = 0
  rw [map_mul,map_pow,h,mul_zero]

end Surface

namespace Primary

variable [CharZero F] {z : F} [IsReduced (SheetRing n z s)]
variable (h : Primary N n s) (hz : z*N=1)
include h hz

lemma noZeroDivisors : NoZeroDivisors (SheetRing n z s) := by
  constructor
  intro x y e
  obtain ⟨p,u,hu,hp⟩ := Surface.numerator x
  obtain ⟨q,v,hv,hq⟩ := Surface.numerator y
  have : s.restrict n z (p*q) = 0 := by rw [map_mul,hp,hq,mul_mul_mul_comm,e,mul_zero]
  obtain ⟨k,hk⟩ := Surface.kernel this
  rw [← mul_assoc] at hk
  obtain ⟨a,b,ha,hb,hab⟩ := dvd_mul.mp hk
  rcases h.split hz hab with h | h
  · have w := map_dvd (s.restrict n z) ha
    rw [h,zero_dvd_iff,map_mul,map_pow,hp] at w
    exact .inl (hu.mul_right_eq_zero.mp ((Surface.unit.pow k).mul_right_eq_zero.mp w))
  · have w := map_dvd (s.restrict n z) hb
    rw [h,zero_dvd_iff,hq] at w
    exact .inr (hv.mul_right_eq_zero.mp w)

end Primary

/-- Characterization when all characteristic-zero base changes are reduced. -/
theorem primary_iff
    (red : ∀ (F : Type) [Field F] [CharZero F] (z : F), z*N=1 →
      IsReduced (SheetRing n z s)) :
    Primary N n s ↔
      ∀ (F : Type) [Field F] [CharZero F] (z : F), z*N=1 →
      NoZeroDivisors (SheetRing n z s) := by
  constructor
  · intro h F _ _ z hz
    have := red F z hz
    exact h.noZeroDivisors hz
  · intro h F _ _ z hz
    have := h F z hz
    exact together_of_noZeroDivisors

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
