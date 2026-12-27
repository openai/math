module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Cell

/-!
# Spectral support laws in cell algebras
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H

/-- The algebraic frequency-support rules shared by cell projection systems. -/
structure Prism (A : Type) [CommRing A] where
  proj : Page → Cell → A →+ A
  proj_top (P : Page) (x : A) : proj P ⊤ x = x
  proj_proj (P : Page) (U V : Cell) (x : A) :
    proj P U (proj P V x) = proj P (U ⊓ V) x
  proj_tiling (P : Page) {S : Cell} {ι : Type} {s : Finset ι} {U : ι → Cell}
    (h : Tiling S s U) (x : A) :
    ∑ i ∈ s, proj P (U i) x = proj P S x
  prod_support (P : Page) {U : Cell} {ι : Type} {s : Finset ι}
    {V : ι → Cell} {x : ι → A} (hx : ∀ i ∈ s, proj P (V i) (x i) = x i)
    (h : proj P U (∏ i ∈ s, x i) ≠ 0) :
    ∃ q : ι → Plane, (∀ i ∈ s, q i ∈ V i) ∧ ∑ i ∈ s, q i ∈ U
  proj_absorb {P Q : Page} {d e : Plane} (h : P.place d = Q.place e) (b : ℝ) (x : A) :
    proj Q (.cut e b) (proj P (.cut d b) x) = proj P (.cut d b) x

attribute [simp] Prism.proj_top

namespace Prism

variable {A : Type} [CommRing A] (p : Prism A)
variable {P Q : Page} {U V W : Cell} {x y : A}

@[simp] lemma proj_idem (P : Page) (U : Cell) (x : A) :
    p.proj P U (p.proj P U x) = p.proj P U x := by
  rw [proj_proj, inf_idem]

@[simp] lemma proj_bot (P : Page) (x : A) : p.proj P ⊥ x = 0 := by
  have h : Tiles ⊥ ∅ := {
    le := by simp
    disjoint := by simp
    cover := by simp }
  rw [← p.proj_tiling P h]
  simp

lemma proj_disjoint (h : Disjoint U V) (P : Page) (x : A) :
    p.proj P U (p.proj P V x) = 0 := by
  rw [proj_proj, disjoint_iff.mp h, proj_bot]

lemma proj_eq_iff :
    p.proj P U x = x ↔ ∀ V : Cell, Disjoint U V → p.proj P V x = 0 := by
  constructor
  · intro hx V hV
    rw [← hx, proj_disjoint _ hV.symm]
  · intro h
    obtain ⟨_,ha,hm⟩ := U.exists_tiles_mem
    have hsum := p.proj_tiling P ha x
    rw [proj_top, Finset.sum_eq_single_of_mem U hm] at hsum
    · exact hsum
    · exact fun V hv ne ↦ h V (ha.disjoint hm hv ne.symm)

lemma proj_one_eq_zero (h : 0 ∉ U) (P : Page) : p.proj P U 1 = 0 := by
  by_contra hn
  obtain ⟨_, _, hq⟩ := p.prod_support P (s := (∅ : Finset Unit))
    (x := fun _ ↦ 0) (V := fun _ ↦ U) (by simp) (by simpa using hn)
  exact h (by simpa using hq)

lemma proj_one (h : 0 ∈ U) (P : Page) : p.proj P U 1 = 1 :=
  p.proj_eq_iff.mpr fun _ hv ↦ p.proj_one_eq_zero (Cell.disjoint_iff.mp hv h) _

lemma proj_eq_mono (h : U ≤ V) (hx : p.proj P U x = x) : p.proj P V x = x := by
  rw [← hx, proj_proj, inf_eq_right.mpr h]

lemma proj_zero_mono (h : U ≤ V) (hx : p.proj P V x = 0) : p.proj P U x = 0 := by
  rw [← inf_eq_left.mpr h, ← proj_proj, hx, map_zero]

lemma proj_cut_add (P : Page) (x : A) (d : Plane) {b : ℝ} (hb : b ≠ 0) :
    p.proj P (.cut d b) x + p.proj P (.cut (-d) (-b)) x = x := by
  simpa [Fintype.sum_bool] using p.proj_tiling P (Tiling.cut d hb) x

lemma proj_cut_eq {d e : Plane} (h : P.place d = Q.place e)
    (h' : P.place (-d) = Q.place (-e)) (b : ℝ) (x : A) :
    p.proj P (.cut d b) x = p.proj Q (.cut e b) x := by
  by_cases hb : b = 0
  · simp [hb]
  have hx := congrArg (p.proj P (.cut d b)) (p.proj_cut_add Q x e hb)
  rw [map_add, p.proj_absorb h.symm, ← p.proj_absorb h'.symm (-b) x,
      p.proj_disjoint (Cell.disjoint_cut d hb), add_zero] at hx
  exact hx.symm

lemma proj_cut_base (P Q : Page) (d : Base) (b : ℝ) (x : A) :
    p.proj P (.cut (Base.plane d) b) x = p.proj Q (.cut (Base.plane d) b) x := by
  apply proj_cut_eq
  · simp
  · rw [← Base.plane.map_neg]; simp only [Pages.place_ofBase]

lemma proj_band (P Q : Page) (e : Axis) (a b : ℝ) (x : A) :
    p.proj P (.band e a b) x = p.proj Q (.band e a b) x := by
  rw [Cell.band,Cell.slab, ← Base.plane.map_neg, ← proj_proj,
    p.proj_cut_base P Q, p.proj_cut_base P Q, proj_proj]

variable {ι : Type} {s : Finset ι}

lemma proj_sum_eq {z : ι → A} (h : ∀ i ∈ s, p.proj P U (z i) = z i) :
    p.proj P U (∑ i ∈ s, z i) = ∑ i ∈ s, z i := by
  rw [map_sum]; exact Finset.sum_congr rfl h

lemma proj_prod_eq {V : ι → Cell} {z : ι → A} (h : ∀ i ∈ s, p.proj P (V i) (z i) = z i)
    (hV : ∀ q : ι → Plane, (∀ i ∈ s, q i ∈ V i) → ∑ i ∈ s, q i ∈ U) :
    p.proj P U (∏ i ∈ s, z i) = ∏ i ∈ s, z i := by
  rw [proj_eq_iff]
  intro W hW
  by_contra hn
  obtain ⟨q,hq,hw⟩ := p.prod_support P h hn
  exact Cell.disjoint_iff.mp hW (hV q hq) hw

lemma mul_support (hx : p.proj P U x = x) (hy : p.proj P V y = y)
    (h : p.proj P W (x*y) ≠ 0) :
    ∃ a ∈ U, ∃ b ∈ V, a+b ∈ W := by
  obtain ⟨q,hq,hw⟩ := p.prod_support P (s := Finset.univ) (U := W)
    (V := fun i : Bool ↦ cond i U V) (x := fun i ↦ cond i x y)
    (by rintro (_|_) _; exact hy; exact hx) (by simpa using h)
  exact ⟨_, hq true (Finset.mem_univ _), _, hq false (Finset.mem_univ _), by simpa using hw⟩

lemma proj_mul_eq (hx : p.proj P U x = x) (hy : p.proj P V y = y)
    (h : ∀ a ∈ U, ∀ b ∈ V, a+b ∈ W) :
    p.proj P W (x*y) = x*y := by
  rw [proj_eq_iff]
  intro T ht
  by_contra hn
  obtain ⟨a,ha,b,hb,hm⟩ := p.mul_support hx hy hn
  exact Cell.disjoint_iff.mp ht (h _ ha _ hb) hm

lemma proj_dilate_prod {z : ι → A} {w : ι → ℝ}
    (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i)
    (h : ∀ i ∈ s, p.proj P (U.dilate (w i)) (z i) = z i) :
    p.proj P (U.dilate (∑ i ∈ s, w i)) (∏ i ∈ s, z i) = ∏ i ∈ s, z i := by
  refine p.proj_prod_eq h fun q hq ↦ Cell.mem_dilate.mpr ?_
  have he := U.convex.centerMass_mem (w := w) (z := fun i ↦ (w i)⁻¹ • q i)
    (fun i hi ↦ (hw i hi).le) (Finset.sum_pos hw hs) (fun i hi ↦ Cell.mem_dilate.mp (hq i hi))
  rw [Finset.centerMass, Finset.sum_congr rfl (g := q)
    (fun i hi ↦ smul_inv_smul₀ (hw i hi).ne' _)] at he
  exact he

lemma proj_dilate_pow (hx : p.proj P U x = x) {n : ℕ} (hn : 0 < n) :
    p.proj P (U.dilate n) (x^n) = x^n := by
  simpa using p.proj_dilate_prod (U := U) (P := P) (z := fun _ ↦ x) (s := Finset.range n)
    (w := fun _ ↦ 1) ⟨0, Finset.mem_range.mpr hn⟩ (by simp) (by simp [hx])

lemma proj_dilate_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx : p.proj P (U.dilate s) x = x) (hy : p.proj P (U.dilate t) y = y) :
    p.proj P (U.dilate (s+t)) (x*y) = x*y := by
  simpa using p.proj_dilate_prod (U := U) (P := P) (z := fun i : Bool ↦ cond i x y)
    (w := fun i ↦ cond i s t) Finset.univ_nonempty
    (by rintro (_|_) _; exact ht; exact hs) (by rintro (_|_) _; exact hy; exact hx)

/-- Induce an entire prism structure on B by jointly injective homomorphisms into A,
where cells are dilated for each homomorphism. -/
def induce {B : Type} [CommRing B] {J : Type*}
    (f : J → B →+* A) (inj : ∀ x y, (∀ j, f j x = f j y) → x = y)
    (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (e : Page → Cell → B → B)
    (h : ∀ j P S x, f j (e P S x) = p.proj P (S.dilate (w j)) (f j x)) :
    Prism B where
  proj P S := {
    toFun := e P S
    map_zero' := inj _ _ (by simp [h])
    map_add' _ _ := inj _ _ (by simp [h]) }
  proj_top _ _ := inj _ _ (by simp [h])
  proj_proj _ _ _ _ := inj _ _ (by simp [h, Cell.dilate_inf, p.proj_proj])
  proj_absorb hPQ _ _ := inj _ _ (fun j => by simp [h, Cell.dilate_cut (hw j), p.proj_absorb hPQ])
  proj_tiling P _ _ _ _ hT x := inj _ _ (fun j => by
    simpa [h] using p.proj_tiling P (hT.dilate (w j)) (f j x))
  prod_support := by
    intro P U ι s V x hx hn
    by_contra hd
    apply hn
    refine inj _ _ (fun j => ?_)
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, map_prod, map_zero]
    by_contra hj
    have he : ∀ i ∈ s, p.proj P ((V i).dilate (w j)) (f j (x i)) = f j (x i) :=
      fun i hi ↦ (h _ _ _ _).symm.trans (congrArg (f j) (hx i hi))
    obtain ⟨q,hq,hU⟩ := p.prod_support P he hj
    exact hd ⟨fun i ↦ (w j)⁻¹ • q i, fun i hi ↦ Cell.mem_dilate.mp (hq i hi), by
      rw [← Finset.smul_sum]; exact Cell.mem_dilate.mp hU⟩

lemma induce_proj {B : Type} [CommRing B] {J : Type*} (f : J → B →+* A) inj w hw e h
    (P : Page) (S : Cell) (x : B) : (p.induce f inj w hw e h).proj P S x = e P S x := rfl

end Prism

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
