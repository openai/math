module

public import OAI.NumberTheory.BSD.C03.Form.Prod
public import OAI.NumberTheory.BSD.C03.Form.Embed

/-!
# Biproducts of lattices

`Lat.prod`, `Lat.pi`; their compatibilities with the lattice, shift, and
reduction-cut embeddings.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} {X Y : A.G.Obj} {ι : Type}

@[expose] public section

namespace ShiftDatum

variable (v : A.ShiftDatum)

theorem shift_prod (t : ℝ) (L : A.Form X) (M : A.Form Y) :
    v.shift t (L.prod M) = (v.shift t L).prod (v.shift t M) := by
  apply le_antisymm
  · rw [Form.le_prod_iff, integral_shift_shift_iff, integral_shift_shift_iff]
    exact ⟨L.integral_fst M, L.integral_snd M⟩
  · rw [Form.prod_le_iff, integral_shift_shift_iff, integral_shift_shift_iff]
    exact ⟨L.integral_inl M, L.integral_inr M⟩

theorem shift_pi [Finite ι] (t : ℝ) {X : ι → A.G.Obj} (L : ∀ i, A.Form (X i)) :
    v.shift t (Form.pi L) = Form.pi fun i => v.shift t (L i) := by
  classical
  apply le_antisymm
  · exact Form.le_pi_iff.mpr fun i => v.shift_integral t (Form.integral_eval L i)
  · exact Form.pi_le_iff.mpr fun i => v.shift_integral t (Form.integral_single L i)

end ShiftDatum

namespace BarePlace

variable {v : A.BarePlace}

namespace Near

theorem prod {L L' : A.Form X} {M M' : A.Form Y}
    (hl : v.Near L L') (hm : v.Near M M') :
    v.Near (L.prod M) (L'.prod M') := by
  obtain ⟨a,b,ha,hb⟩ := hl
  obtain ⟨c,d,hc,hd⟩ := hm
  refine ⟨min a c, max b d, ?_, ?_⟩
  · rw [v.shift_prod]
    exact Form.prod_mono
      ((v.monotone_shift L' (min_le_left _ _)).trans ha)
      ((v.monotone_shift M' (min_le_right _ _)).trans hc)
  · rw [v.shift_prod]
    exact Form.prod_mono
      (hb.trans (v.monotone_shift L' (le_max_left _ _)))
      (hd.trans (v.monotone_shift M' (le_max_right _ _)))

theorem pi [Finite ι] {X : ι → A.G.Obj} {L L' : ∀ i, A.Form (X i)}
    (h : ∀ i, v.Near (L i) (L' i)) :
    v.Near (Form.pi L) (Form.pi L') := by
  choose a b ha hb using h
  obtain ⟨l,hl⟩ := (Set.finite_range a).bddBelow
  obtain ⟨u,hu⟩ := (Set.finite_range b).bddAbove
  refine ⟨l,u,?_,?_⟩
  · rw [v.shift_pi]
    exact Form.pi_mono fun i =>
      (v.monotone_shift (L' i) (hl (Set.mem_range_self i))).trans (ha i)
  · rw [v.shift_pi]
    exact Form.pi_mono fun i =>
      (hb i).trans (v.monotone_shift (L' i) (hu (Set.mem_range_self i)))

end Near

namespace Lat

section prod

variable {B D : A.Bundle} (L L' : v.Lat B) (M M' : v.Lat D)

def prod : v.Lat (B ×ᵦ D) where
  form := L.form.prod M.form
  near := by rw [Bundle.prod_form]; exact L.near.prod M.near

@[simp] theorem form_prod : (L.prod M).form = L.form.prod M.form := rfl

@[simp] theorem len_prod : len (L.prod M) = len L + len M := by
  rw [len_def, len_def, len_def, form_prod, Form.mass_prod, Bundle.mass_prod]
  ring

theorem shift_prod (t : ℝ) :
    shift (L.prod M) t = (shift L t).prod (shift M t) :=
  ext (v.shift_prod t L.form M.form)

@[simp] theorem prod_zero_zero : (0 : v.Lat B).prod (0 : v.Lat D) = 0 :=
  ext (B.prod_form D).symm

@[simp] theorem prod_anchor (t : ℝ) :
    (anchor t : v.Lat B).prod (anchor t : v.Lat D) = anchor t := by
  rw [anchor, anchor, ← shift_prod, prod_zero_zero]
  rfl

theorem le_prod_iff (N : v.Lat (B ×ᵦ D)) :
    N ≤ L.prod M ↔
      N.Integral L (B.fiber.fst D.fiber) ∧ N.Integral M (B.fiber.snd D.fiber) :=
  Form.le_prod_iff

theorem prod_le_iff (N : v.Lat (B ×ᵦ D)) :
    L.prod M ≤ N ↔
      L.Integral N (B.fiber.inl D.fiber) ∧ M.Integral N (B.fiber.inr D.fiber) :=
  Form.prod_le_iff

@[simp] theorem prod_le_prod_iff :
    L.prod M ≤ L'.prod M' ↔ L ≤ L' ∧ M ≤ M' :=
  Form.prod_le_prod_iff

theorem prod_mono {L L' : v.Lat B} {M M' : v.Lat D}
    (hl : L ≤ L') (hm : M ≤ M') :
    L.prod M ≤ L'.prod M' :=
  Form.prod_mono hl hm

theorem prod_sup : (L ⊔ L').prod (M ⊔ M') = L.prod M ⊔ L'.prod M' := by
  apply eq_of_forall_ge_iff
  intro N
  rw [prod_le_iff, sup_integral_iff, sup_integral_iff, sup_le_iff, prod_le_iff, prod_le_iff]
  exact and_and_and_comm

theorem prod_inf : (L ⊓ L').prod (M ⊓ M') = L.prod M ⊓ L'.prod M' := by
  apply eq_of_forall_le_iff
  intro N
  rw [le_prod_iff, integral_inf_iff, integral_inf_iff, le_inf_iff, le_prod_iff, le_prod_iff]
  exact and_and_and_comm

end prod

section pi

variable {B : ι → A.Bundle} (L L' : ∀ i, v.Lat (B i))

def pi [Finite ι] : v.Lat (Bundle.pi B) where
  form := Form.pi fun i => (L i).form
  near := by rw [Bundle.pi_form]; exact Near.pi fun i => (L i).near

@[simp] theorem form_pi [Finite ι] :
    (pi L).form = Form.pi fun i => (L i).form := rfl

theorem len_pi [Fintype ι] : len (pi L) = ∑ i, len (L i) := by
  simp only [len_def, form_pi, Form.mass_pi, Bundle.mass_pi,
    ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]

variable [Finite ι]

theorem shift_pi (t : ℝ) :
    shift (pi L) t = pi (fun i => shift (L i) t) :=
  ext (v.shift_pi t (fun i => (L i).form))

@[simp] theorem pi_zero : pi (fun i => (0 : v.Lat (B i))) = 0 :=
  ext (Bundle.pi_form B).symm

@[simp] theorem pi_anchor (t : ℝ) :
    pi (fun i => (anchor t : v.Lat (B i))) = anchor t := by
  unfold anchor
  rw [← shift_pi, pi_zero]

theorem le_pi_iff (N : v.Lat (Bundle.pi B)) :
    N ≤ pi L ↔ ∀ i, N.Integral (L i) (eval (fun j => (B j).fiber) i) :=
  Form.le_pi_iff

theorem pi_le_iff [DecidableEq ι] (N : v.Lat (Bundle.pi B)) :
    pi L ≤ N ↔ ∀ i, (L i).Integral N (single (fun j => (B j).fiber) i) :=
  Form.pi_le_iff

@[simp] theorem pi_le_pi_iff :
    pi L ≤ pi L' ↔ ∀ i, L i ≤ L' i :=
  Form.pi_le_pi_iff

theorem pi_mono {L L' : ∀ i, v.Lat (B i)} (h : ∀ i, L i ≤ L' i) :
    pi L ≤ pi L' :=
  Form.pi_mono h

theorem pi_sup : pi (fun i => L i ⊔ L' i) = pi L ⊔ pi L' := by
  classical
  apply eq_of_forall_ge_iff
  intro N
  simp only [pi_le_iff, sup_integral_iff, sup_le_iff, forall_and]

theorem pi_inf : pi (fun i => L i ⊓ L' i) = pi L ⊓ pi L' := by
  apply eq_of_forall_le_iff
  intro N
  simp only [le_pi_iff, integral_inf_iff, le_inf_iff, forall_and]

end pi

end Lat

variable (v)

theorem embed_prod (t : ℝ) (B D : A.Bundle)
    (U : (v.R t B).Cut) (V : (v.R t D).Cut) :
    v.embed t (B ×ᵦ D) (((v.red t).prodIso B.obj D.obj).hom.comap (U.prod V)) =
      (v.embed t B U).prod (v.embed t D V) := by
  apply Lat.ext
  apply Form.eq_of_le_of_mass_le
  · rw [Lat.form_le, Lat.le_prod_iff]
    constructor
    · rw [← Bundle.fst_fiber, v.integral_embed_iff, Hom.gc]
      exact fun _ hx => (Cut.mem_prod.mp (Hom.mem_comap.mp hx)).1
    · rw [← Bundle.snd_fiber, v.integral_embed_iff, Hom.gc]
      exact fun _ hx => (Cut.mem_prod.mp (Hom.mem_comap.mp hx)).2
  · rw [Lat.form_prod, Form.mass_prod, mass_embed, mass_embed, mass_embed,
      Bundle.mass_prod, Bundle.rank_prod, dlen_iso_comap, dlen_prod]
    exact le_of_eq (by ring)

theorem cut_prod (t : ℝ) (B D : A.Bundle) (L : v.Lat B) (M : v.Lat D) :
    v.cut t (B ×ᵦ D) (L.prod M) =
      ((v.red t).prodIso B.obj D.obj).hom.comap ((v.cut t B L).prod (v.cut t D M)) := by
  apply v.embed_injective
  rw [embed_prod, embed_cut, embed_cut, embed_cut,
      Lat.prod_sup, Lat.prod_inf, Lat.prod_zero_zero, Lat.prod_anchor]

theorem embed_pi [Finite ι] (t : ℝ) (B : ι → A.Bundle)
    (U : ∀ i, (v.R t (B i)).Cut) :
    v.embed t (Bundle.pi B) (((v.red t).piIso (fun i => (B i).obj)).hom.comap (Cut.pi U)) =
      Lat.pi (fun i => v.embed t (B i) (U i)) := by
  apply Lat.ext
  apply Form.eq_of_le_of_mass_le
  · rw [Lat.form_le, Lat.le_pi_iff]
    intro i
    rw [← Bundle.eval_fiber, v.integral_embed_iff, Hom.gc]
    exact fun _ hx => Cut.mem_pi.mp (Hom.mem_comap.mp hx) i
  · let := Fintype.ofFinite ι
    simp only [Lat.form_pi, Form.mass_pi, mass_embed, Bundle.mass_pi, Bundle.rank_pi,
      dlen_iso_comap, dlen_pi, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, le_refl]

theorem cut_pi [Finite ι] (t : ℝ) (B : ι → A.Bundle) (L : ∀ i, v.Lat (B i)) :
    v.cut t (Bundle.pi B) (Lat.pi L) =
      ((v.red t).piIso (fun i => (B i).obj)).hom.comap
        (Cut.pi fun i => v.cut t (B i) (L i)) := by
  apply v.embed_injective
  simp only [embed_pi, embed_cut, Lat.pi_sup, Lat.pi_inf, Lat.pi_zero, Lat.pi_anchor]

end BarePlace

end
end OAI.NumberTheory.BSD.AC
