module

public import OAI.NumberTheory.BSD.C03.Form.Prod
public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.C09.Chart.PiTensPi
public import OAI.NumberTheory.BSD.Cat.Interchange
import OAI.NumberTheory.BSD.C03.Form.TensorMaps
import OAI.NumberTheory.BSD.C03.TensPi

/-!
# Copies of forms

Compatibility of reindexing and distributivity isomorphisms with form transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Form

open ShaFiniteness Stage Obj
variable {A : AC} {X Y Z W : A.G.Obj}
variable {ι κ : Type}

/-- Constant family of forms, summed as a form on copies. -/
abbrev copies (L : A.Form X) (ι : Type) [Finite ι] : A.Form (A.G.copies ι X) :=
  pi fun _ => L

theorem transport_piOne [Unique ι] {P : ι → A.G.Obj} (L : ∀ i, A.Form (P i)) :
    (pi L).transport (piOne P) = L default :=
  transport_eq_of_integral (integral_eval L default) (by
    let := Fintype.ofFinite ι
    rw [mass_pi, Fintype.sum_unique])

variable [Finite ι] [Finite κ]

theorem transport_piProd {P : ι × κ → A.G.Obj} (L : ∀ i, A.Form (P i)) :
    (pi L).transport (piProd P) = pi (fun i => pi (fun j => L (i,j))) :=
  transport_eq_of_integral
    (Integral.pi fun i => Integral.pi fun j => integral_eval L (i,j)) (by
      let := Fintype.ofFinite ι
      let := Fintype.ofFinite κ
      simp only [mass_pi, Fintype.sum_prod_type, le_refl])

variable [A.Tensor]
variable {P : ι → A.G.Obj} {Q : κ → A.G.Obj}

theorem transport_interchange (L : A.Form X) (M : A.Form Y)
    (N : A.Form Z) (K : A.Form W) :
    ((L.tens M).tens (N.tens K)).transport (interchange X Y Z W) =
      (L.tens N).tens (M.tens K) := by
  simp only [interchange, transport_trans, transport_assoc, transport_tens,
    transport_braid, transport_assoc_symm, transport_refl]

theorem transport_piTens (L : ∀ i, A.Form (P i)) (M : A.Form Y) :
    ((pi L).tens M).transport (piTens P Y) = pi (fun i => (L i).tens M) := by
  have h := (Bundle.piTens (fun i => (L i).bundle) M.bundle).form_transport
  simp only [Bundle.tens_form, Bundle.pi_form, bundle_form] at h
  exact h

theorem transport_tensPi (L : A.Form X) (M : ∀ j, A.Form (Q j)) :
    (L.tens (pi M)).transport (tensPi X Q) = pi (fun j => L.tens (M j)) := by
  have h := (Bundle.tensPi L.bundle (fun j => (M j).bundle)).form_transport
  simp only [Bundle.tens_form, Bundle.pi_form, bundle_form] at h
  exact h

theorem transport_piTensPi (L : ∀ i, A.Form (P i)) (M : ∀ j, A.Form (Q j)) :
    ((pi L).tens (pi M)).transport (piTensPi P Q) =
      pi (fun p : ι × κ => (L p.1).tens (M p.2)) := by
  simp only [piTensPi, transport_trans, transport_piTens, transport_pi, transport_tensPi]
  rw [← transport_piProd (fun p => (L p.1).tens (M p.2)), transport_transport_symm]

end OAI.NumberTheory.BSD.AC.Form
