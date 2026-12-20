module

public import OAI.NumberTheory.BSD.C03.Form.Maps
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

/-!
# Biproducts of forms

Defines `Form.prod`, `Form.pi` and gives their universal properties:
`integral_prod_iff`, `prod_integral_iff`, etc.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} {X Y Z W : A.G.Obj} {ι : Type}

@[expose] public section

namespace Form

/-- Binary biproduct of forms. -/
def prod (L : A.Form X) (M : A.Form Y) : A.Form (X ×ₒ Y) :=
  (L.bundle ×ᵦ M.bundle).form

/-- Finite biproduct of forms. -/
def pi [Finite ι] {X : ι → A.G.Obj} (L : ∀ i, A.Form (X i)) : A.Form (A.G.pi X) :=
  (Bundle.pi fun i => (L i).bundle).form

@[simp] theorem mass_prod (L : A.Form X) (M : A.Form Y) :
    (L.prod M).mass = L.mass + M.mass := by
  rw [prod, Bundle.form_mass, Bundle.mass_prod]
  rfl

theorem mass_pi [Fintype ι] {X : ι → A.G.Obj} (L : ∀ i, A.Form (X i)) :
    (pi L).mass = ∑ i, (L i).mass := by
  rw [pi, Bundle.form_mass, Bundle.mass_pi]
  rfl

section prod

variable (L : A.Form X) (M : A.Form Y)

theorem integral_fst : (L.prod M).Integral L (X.fst Y) := by
  have h := (L.bundle.fst M.bundle).formIntegral
  rw [bundle_form] at h
  exact h

theorem integral_snd : (L.prod M).Integral M (X.snd Y) := by
  have h := (L.bundle.snd M.bundle).formIntegral
  rw [bundle_form] at h
  exact h

theorem integral_inl : L.Integral (L.prod M) (X.inl Y) := by
  have h := (L.bundle.inl M.bundle).formIntegral
  rw [bundle_form] at h
  exact h

theorem integral_inr : M.Integral (L.prod M) (X.inr Y) := by
  have h := (L.bundle.inr M.bundle).formIntegral
  rw [bundle_form] at h
  exact h

variable {L M} {N : A.Form Z}

theorem Integral.prod {f : Z ⟶ₒ X} {g : Z ⟶ₒ Y}
    (hf : N.Integral L f) (hg : N.Integral M g) :
    N.Integral (L.prod M) (f.prod g) := by
  have h := (hf.lift.prod hg.lift).formIntegral
  rw [bundle_form] at h
  exact h

theorem Integral.desc {f : X ⟶ₒ Z} {g : Y ⟶ₒ Z}
    (hf : L.Integral N f) (hg : M.Integral N g) :
    (L.prod M).Integral N (f.desc g) :=
  (hf.comp (integral_fst L M)).add (hg.comp (integral_snd L M))

theorem Integral.prodMap {P : A.Form W} {f : X ⟶ₒ Z} {g : Y ⟶ₒ W}
    (hf : L.Integral N f) (hg : M.Integral P g) :
    (L.prod M).Integral (N.prod P) (f.prodMap g) :=
  (hf.comp (integral_fst L M)).prod (hg.comp (integral_snd L M))

theorem integral_prod_iff {f : Z ⟶ₒ X ×ₒ Y} :
    N.Integral (L.prod M) f ↔
      N.Integral L ((X.fst Y).comp f) ∧ N.Integral M ((X.snd Y).comp f) :=
  ⟨fun h => ⟨(integral_fst L M).comp h, (integral_snd L M).comp h⟩,
   fun ⟨h,h'⟩ => h.prod h'⟩

theorem prod_integral_iff {f : X ×ₒ Y ⟶ₒ Z} :
    (L.prod M).Integral N f ↔
      L.Integral N (f.comp (X.inl Y)) ∧ M.Integral N (f.comp (X.inr Y)) := by
  refine ⟨fun h => ⟨h.comp (integral_inl L M), h.comp (integral_inr L M)⟩, ?_⟩
  rintro ⟨h,h'⟩
  have eq : (f.comp (X.inl Y)).desc (f.comp (X.inr Y)) = f := by
    apply Hom.ext
    rintro ⟨x,y⟩
    change f (x,0) + f (0,y) = _
    rw [← map_add, show ((x,0) : X ×ₒ Y) + (0,y) = (x,y) from
      Prod.ext (add_zero x) (zero_add y)]
  exact eq ▸ h.desc h'

theorem le_prod_iff {P : A.Form (X ×ₒ Y)} :
    P ≤ L.prod M ↔ P.Integral L (X.fst Y) ∧ P.Integral M (X.snd Y) := by
  rw [le_def]
  exact integral_prod_iff

theorem prod_le_iff {P : A.Form (X ×ₒ Y)} :
    L.prod M ≤ P ↔ L.Integral P (X.inl Y) ∧ M.Integral P (X.inr Y) :=
  prod_integral_iff (f := (X ×ₒ Y).id)

@[simp] theorem integral_prodMap_iff {P : A.Form W} {f : X ⟶ₒ Z} {g : Y ⟶ₒ W} :
    (L.prod M).Integral (N.prod P) (f.prodMap g) ↔ L.Integral N f ∧ M.Integral P g := by
  refine ⟨fun h => ?_, fun ⟨h,h'⟩ => h.prodMap h'⟩
  exact ⟨(integral_fst N P).comp (h.comp (integral_inl L M)),
         (integral_snd N P).comp (h.comp (integral_inr L M))⟩

@[simp] theorem prod_le_prod_iff {L' : A.Form X} {M' : A.Form Y} :
    L.prod M ≤ L'.prod M' ↔ L ≤ L' ∧ M ≤ M' :=
  integral_prodMap_iff (f := X.id) (g := Y.id)

theorem prod_mono {L' : A.Form X} {M' : A.Form Y} (hl : L ≤ L') (hm : M ≤ M') :
    L.prod M ≤ L'.prod M' :=
  prod_le_prod_iff.mpr ⟨hl,hm⟩

theorem transport_prod (L : A.Form X) (M : A.Form Y)
    (e : X ≅ₒ Z) (d : Y ≅ₒ W) :
    (L.prod M).transport (e.prod d) = (L.transport e).prod (M.transport d) :=
  transport_eq_of_integral ((integral_transport L e).prodMap (integral_transport M d))
    (by simp)

end prod

section pi

variable [Finite ι] {X Y : ι → A.G.Obj} (L : ∀ i, A.Form (X i))

theorem integral_eval (i : ι) : (pi L).Integral (L i) (eval X i) := by
  have h := (Bundle.eval (fun i => (L i).bundle) i).formIntegral
  rw [bundle_form] at h
  exact h

theorem integral_single [DecidableEq ι] (i : ι) : (L i).Integral (pi L) (single X i) := by
  have h := (Bundle.single (fun i => (L i).bundle) i).formIntegral
  rw [bundle_form] at h
  exact h

variable {L} {M : A.Form Z} {N : ∀ i, A.Form (Y i)}

theorem Integral.pi {f : ∀ i, Z ⟶ₒ X i} (hf : ∀ i, M.Integral (L i) (f i)) :
    M.Integral (Form.pi L) (Hom.pi f) := by
  have h := (Bundle.Hom.pi fun i => (hf i).lift).formIntegral
  rw [bundle_form] at h
  exact h

theorem Integral.descPi {f : ∀ i, X i ⟶ₒ Z} (hf : ∀ i, (L i).Integral M (f i)) :
    (Form.pi L).Integral M (Hom.descPi f) := by
  let := Fintype.ofFinite ι
  rw [Hom.descPi_eq]
  exact sum fun i _ => (hf i).comp (integral_eval L i)

theorem Integral.piMap {f : ∀ i, X i ⟶ₒ Y i} (hf : ∀ i, (L i).Integral (N i) (f i)) :
    (Form.pi L).Integral (Form.pi N) (Hom.piMap f) :=
  Integral.pi (fun i => (hf i).comp (integral_eval L i))

theorem integral_pi_iff {f : Z ⟶ₒ A.G.pi X} :
    M.Integral (pi L) f ↔ ∀ i, M.Integral (L i) ((eval X i).comp f) :=
  ⟨fun h i => (integral_eval L i).comp h, fun h => Integral.pi h⟩

theorem pi_integral_iff [DecidableEq ι] {f : A.G.pi X ⟶ₒ Z} :
    (pi L).Integral M f ↔ ∀ i, (L i).Integral M (f.comp (single X i)) := by
  refine ⟨fun h i => h.comp (integral_single L i), fun h => ?_⟩
  have eq : Hom.descPi (fun i => f.comp (single X i)) = f := by
    let := Fintype.ofFinite ι
    ext x
    rw [Hom.descPi_apply]
    simp_rw [Hom.comp_apply]
    rw [← map_sum, sum_single]
  exact eq ▸ Integral.descPi h

theorem le_pi_iff {P : A.Form (A.G.pi X)} :
    P ≤ pi L ↔ ∀ i, P.Integral (L i) (eval X i) :=
  integral_pi_iff (f := (A.G.pi X).id)

theorem pi_le_iff [DecidableEq ι] {P : A.Form (A.G.pi X)} :
    pi L ≤ P ↔ ∀ i, (L i).Integral P (single X i) :=
  pi_integral_iff (f := (A.G.pi X).id)

@[simp] theorem integral_piMap_iff {f : ∀ i, X i ⟶ₒ Y i} :
    (pi L).Integral (pi N) (Hom.piMap f) ↔ ∀ i, (L i).Integral (N i) (f i) := by
  classical
  refine ⟨fun h i => ?_, Integral.piMap⟩
  have eq : (eval Y i).comp ((Hom.piMap f).comp (single X i)) = f i :=
    Hom.ext fun x => congrArg (f i) (single_apply_same i x)
  exact eq ▸ (integral_eval N i).comp (h.comp (integral_single L i))

@[simp] theorem pi_le_pi_iff {L' : ∀ i, A.Form (X i)} :
    pi L ≤ pi L' ↔ ∀ i, L i ≤ L' i :=
  integral_piMap_iff (f := fun i => (X i).id)

theorem pi_mono {L' : ∀ i, A.Form (X i)} (h : ∀ i, L i ≤ L' i) :
    pi L ≤ pi L' :=
  pi_le_pi_iff.mpr h

theorem transport_pi (L : ∀ i, A.Form (X i)) (e : ∀ i, X i ≅ₒ Y i) :
    (pi L).transport (Iso.pi e) = pi fun i => (L i).transport (e i) :=
  transport_eq_of_integral (Integral.piMap fun i => integral_transport (L i) (e i))
    (by let := Fintype.ofFinite ι; simp [mass_pi])

variable {κ : Type} [Finite κ] {Z : κ → A.G.Obj} {P : ∀ i, A.Form (Z i)}

theorem integral_iff_entry {f : A.G.pi X ⟶ₒ A.G.pi Z} :
    (pi L).Integral (pi P) f ↔ ∀ i j, (L j).Integral (P i) (f.entry i j) := by
  classical
  rw [integral_pi_iff]
  simp_rw [pi_integral_iff, Hom.entry_eq]
  rfl

@[simp] theorem integral_matrix_iff {f : ∀ i j, X j ⟶ₒ Z i} :
    (pi L).Integral (pi P) (Hom.matrix f) ↔ ∀ i j, (L j).Integral (P i) (f i j) := by
  rw [integral_iff_entry, Hom.entry_matrix]

end pi

end Form

namespace Bundle

@[simp] theorem prod_form (B D : A.Bundle) :
    (B ×ᵦ D).form = B.form.prod D.form := by
  apply le_antisymm
  · exact Form.le_prod_iff.mpr ⟨(B.fst D).formIntegral, (B.snd D).formIntegral⟩
  · exact Form.prod_le_iff.mpr ⟨(B.inl D).formIntegral, (B.inr D).formIntegral⟩

@[simp] theorem pi_form [Finite ι] (B : ι → A.Bundle) :
    (pi B).form = Form.pi fun i => (B i).form := by
  classical
  apply le_antisymm
  · exact Form.le_pi_iff.mpr fun i => (eval B i).formIntegral
  · exact Form.pi_le_iff.mpr fun i => (single B i).formIntegral

end Bundle

end
end OAI.NumberTheory.BSD.AC
