module

public import OAI.NumberTheory.BSD.C07.Local.Residue.Defs
public import OAI.NumberTheory.BSD.Central.Point.Good
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Morphisms given at a positive duration map to residue morphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Place

open ShaFiniteness Stage Obj Filter Function
open scoped Topology

theorem tick_pos (n : ℕ) : 0 < tick n :=
  pow_pos (inv_pos.mpr zero_lt_two) _

theorem tendsto_tick : Tendsto tick atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_pos.mpr zero_lt_two).le (inv_lt_one_of_one_lt₀ one_lt_two)

namespace Residue

variable {A : AC} [A.Tensor] {v : A.Place} {ω : v.Eval}
variable (r : v.Residue ω)
variable {t : ℝ} (ht : 0 < t) (B C D : A.Bundle)

@[simp] theorem map_id :
    r.map ht B B (v.R t B).id = (r.P.obj B).id :=
  (r.link ht B).map_id

theorem rel_map (f : v.R t B ⟶ₒ v.R t C) :
    (r.link ht B).relHom (r.link ht C) f (r.map ht B C f) :=
  rfl

-- Not a simp lemma: intermediate bundle is an argument.
theorem map_comp (g : v.R t C ⟶ₒ v.R t D) (f : v.R t B ⟶ₒ v.R t C) :
    r.map ht B D (g ∘ₒ f) = r.map ht C D g ∘ₒ r.map ht B C f :=
  ((r.rel_map ht C D g).comp (r.rel_map ht B C f)).eq

@[simp] theorem map_zero : r.map ht B C 0 = 0 :=
  (r.link ht B).map_zero (r.link ht C)

@[simp] theorem map_add (f g : v.R t B ⟶ₒ v.R t C) :
    r.map ht B C (f + g) = r.map ht B C f + r.map ht B C g :=
  (r.link ht B).map_add (r.link ht C) f g

@[simp] theorem map_neg (f : v.R t B ⟶ₒ v.R t C) :
    r.map ht B C (-f) = -r.map ht B C f :=
  (r.link ht B).map_neg (r.link ht C) f

@[simp] theorem map_sub (f g : v.R t B ⟶ₒ v.R t C) :
    r.map ht B C (f - g) = r.map ht B C f - r.map ht B C g :=
  (r.link ht B).map_sub (r.link ht C) f g

@[simp] theorem map_sum {ι : Type*} (s : Finset ι) (f : ι → v.R t B ⟶ₒ v.R t C) :
    r.map ht B C (∑ i ∈ s, f i) = ∑ i ∈ s, r.map ht B C (f i) :=
  _root_.map_sum ((r.link ht B).mapAdd (r.link ht C)) f s

theorem map_surjective {f : v.R t B ⟶ₒ v.R t C} (h : Surjective f) :
    Surjective (r.map ht B C f) :=
  (r.rel_map ht B C f).surjective h

theorem map_spec_le (f : v.R t B ⟶ₒ v.R t C) {U : B.Cut} {V : C.Cut}
    (h : f.map (v.spec t B U) ≤ v.spec t C V) :
    (r.map ht B C f).map (r.P.spec B U) ≤ r.P.spec C V :=
  (r.rel_map ht B C f).map_le (r.rel_spec ht B U) (r.rel_spec ht C V) h

theorem map_spec (f : v.R t B ⟶ₒ v.R t C) {U : B.Cut} {V : C.Cut}
    (h : f.map (v.spec t B U) = v.spec t C V) :
    (r.map ht B C f).map (r.P.spec B U) = r.P.spec C V :=
  ((r.rel_map ht B C f).map (r.rel_spec ht B U)).congr_eq (r.rel_spec ht C V) h

theorem rel_shorter {s : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (r.link ht B).relHom (r.link hs B) (v.shorter hst B.obj) (r.P.obj B).id :=
  (r.rel_proj ht B).cancel_right surjective_id (r.rel_proj hs B)

theorem map_eq_map {s : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {f : v.R t B ⟶ₒ v.R t C} {g : v.R s B ⟶ₒ v.R s C}
    (h : v.shorter hst C.obj ∘ₒ f = g ∘ₒ v.shorter hst B.obj) :
    r.map ht B C f = r.map hs B C g :=
  ((r.rel_shorter ht C hs hst).comp (r.rel_map ht B C f)).congr_eq
    ((r.rel_map hs B C g).comp (r.rel_shorter ht B hs hst)) h

variable {B C}

theorem map_base (f : B ⟶ᵦ C) :
    r.map ht B C ((v.red t).map f.obj) = r.P.map f :=
  ((r.rel_map ht B C _).comp (r.rel_proj ht B)).congr_eq
    ((r.rel_proj ht C).comp (r.P.rel_map f)) (v.red_map_comp_proj ..)

def mapLocal (f : v.LocalHom B C) : r.P.obj B ⟶ₒ r.P.obj C :=
  r.map zero_lt_one B C (f.app 1)

theorem map_app (f : v.LocalHom B C) :
    r.map ht B C (f.app t) = r.mapLocal f :=
  match le_total 1 t with
  | .inl h => r.map_eq_map ht B C zero_lt_one h (f.shorter_comm h)
  | .inr h => (r.map_eq_map zero_lt_one B C ht h (f.shorter_comm h)).symm

theorem rel_app (f : v.LocalHom B C) :
    (r.link ht B).relHom (r.link ht C) (f.app t) (r.mapLocal f) :=
  r.map_app ht f

include ht in
theorem rigid {U V : B.Cut}
    (h : v.spec t B U ⊔ v.spec t B V = v.spec t B (U ⊔ V)) :
    r.P.Rigid B U V :=
  ((r.rel_spec ht B U).sup (r.rel_spec ht B V)).congr_eq (r.rel_spec ht B _) h

theorem good {ι : Type*} {vs : ι → A.Place} (h : v ∈ Set.range vs) :
    r.P.Good vs := by
  obtain ⟨i, rfl⟩ := h
  exact fun _ _ _ hh => r.rigid zero_lt_one (hh i _ zero_lt_one)

end Residue
end OAI.NumberTheory.BSD.AC.Place
