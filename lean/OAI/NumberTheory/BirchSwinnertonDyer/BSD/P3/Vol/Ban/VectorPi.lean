module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bpi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element.ElementSubobject

/-!
# Vectors in products of Banach objects

Use `E.prod`, `E.pi` for packing. Coordinates: `(fst X Y).act`,
`(π X i).act`, etc.; `E.prod_ext`, `E.pi_ext`, `E.bpi_ext`.

For infinite products, note that although vectors are determined
by their coordinates, an arbitrary tuple (even bounded) need not yield
a vector by the API. Ball membership and bounds are coordinatewise.
-/

@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Vol.Ban
open Probe
variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜] {Z : Ban 𝕜 P} {r : ℝ}

section Prod
variable {X Y : Ban 𝕜 P}

def E.prod (x : X.E) (y : Y.E) : (X.prod Y).E :=
  Element.eprod (X := X.obj) (Y := Y.obj) x y

lemma E.prod_ext {x y : (X.prod Y).E}
    (h : (fst X Y).act x = (fst X Y).act y)
    (k : (snd X Y).act x = (snd X Y).act y) : x = y :=
  Element.eprod_ext (X := X.obj) (Y := Y.obj) h k

@[simp] lemma fst_act_prod (x : X.E) (y : Y.E) : (fst X Y).act (x.prod y) = x :=
  Element.fst_eprod ..
@[simp] lemma snd_act_prod (x : X.E) (y : Y.E) : (snd X Y).act (x.prod y) = y :=
  Element.snd_eprod ..

@[simp] lemma E.prod_eta (x : (X.prod Y).E) :
    E.prod ((fst X Y).act x) ((snd X Y).act x) = x := by apply E.prod_ext <;> simp

@[simp] lemma lift_act (f : Z ⟶ X) (g : Z ⟶ Y) (z : Z.E) :
    (lift f g).act z = E.prod (f.act z) (g.act z) := by
  apply E.prod_ext <;> simp [← comp_act]

@[simp] lemma inl_act (x : X.E) : (inl X Y).act x = x.prod 0 := by simp [inl]
@[simp] lemma inr_act (y : Y.E) : (inr X Y).act y = E.prod 0 y := by simp [inr]

@[simp] lemma desc_act (f : X ⟶ Z) (g : Y ⟶ Z) (x : (X.prod Y).E) :
    (desc f g).act x = f.act ((fst X Y).act x) + g.act ((snd X Y).act x) := by
  simp [desc]

@[simp] lemma prodMap_act {X' Y' : Ban 𝕜 P} (f : X ⟶ X') (g : Y ⟶ Y') (x : (X.prod Y).E) :
    (prodMap f g).act x = E.prod (f.act ((fst X Y).act x)) (g.act ((snd X Y).act x)) := by
  simp [prodMap]

namespace E
lemma mem_ball_prod {x : (X.prod Y).E} :
    x ∈ₑ (X.prod Y).ball r ↔ (fst X Y).act x ∈ₑ X.ball r ∧ (snd X Y).act x ∈ₑ Y.ball r := by
  rw [← mem_preimage, ← mem_preimage (f := snd X Y), ← mem_inf]; rfl

lemma bd_prod {x : (X.prod Y).E} :
    x.Bd r ↔ ((fst X Y).act x).Bd r ∧ ((snd X Y).act x).Bd r :=
  ⟨fun h => ⟨⟨h.nonneg,(mem_ball_prod.mp h.mem).1⟩,⟨h.nonneg,(mem_ball_prod.mp h.mem).2⟩⟩,
    fun ⟨h,k⟩ => ⟨h.nonneg,mem_ball_prod.mpr ⟨h.mem,k.mem⟩⟩⟩

lemma Bd.fst {x : (X.prod Y).E} (h : x.Bd r) : ((fst X Y).act x).Bd r := (bd_prod.mp h).1
lemma Bd.snd {x : (X.prod Y).E} (h : x.Bd r) : ((snd X Y).act x).Bd r := (bd_prod.mp h).2

@[simp] lemma prod_bd {x : X.E} {y : Y.E} : (x.prod y).Bd r ↔ x.Bd r ∧ y.Bd r := by
  rw [bd_prod, fst_act_prod, snd_act_prod]

lemma Bd.prod {x : X.E} {y : Y.E} (h : x.Bd r) (k : y.Bd r) : (x.prod y).Bd r :=
  prod_bd.mpr ⟨h,k⟩

lemma forall_prod {p : (X.prod Y).E → Prop} :
    (∀ z, p z) ↔ ∀ x y, p (prod x y) :=
  ⟨fun h _ _ => h _, fun h z => by rw [← prod_eta z]; apply h⟩

@[simp] lemma zero_prod_zero : prod (0 : X.E) (0 : Y.E) = 0 := by apply E.prod_ext <;> simp

variable (x x' : X.E) (y y' : Y.E)

@[simp] lemma add_prod : x.prod y + x'.prod y' = (x+x').prod (y+y') := by
  apply E.prod_ext <;> simp
@[simp] lemma sub_prod : x.prod y - x'.prod y' = (x-x').prod (y-y') := by
  apply E.prod_ext <;> simp
@[simp] lemma neg_prod : -(x.prod y) = (-x).prod (-y) := by apply E.prod_ext <;> simp

@[simp] lemma smul_prod (a : 𝕜) : a • x.prod y = (a • x).prod (a • y) := by
  apply E.prod_ext <;> simp
@[simp] lemma smul_real_prod (a : ℝ) : a • x.prod y = (a • x).prod (a • y) := by
  apply E.prod_ext <;> simp
@[simp] lemma op_prod (p : P.Operator) : p • x.prod y = (p • x).prod (p • y) := by
  apply E.prod_ext <;> simp [← op_act]

end E
end Prod

variable {I : Type} {X Y : I → Ban 𝕜 P}

section Pi
variable [Finite I]

lemma E.pi_ext {x y : (pi X).E}
    (h : ∀ i, (π X i).act x = (π X i).act y) : x = y :=
  Element.epi_elt_ext (F := fun i => (X i).obj) h

@[simp] lemma π_act_ι (i : I) (x : (X i).E) : (π X i).act ((ι X i).act x) = x := by
  rw [← comp_act, ι_π_self, id_act]

@[simp] lemma π_act_ι_ne {i j : I} (h : i ≠ j) (x : (X i).E) :
    (π X j).act ((ι X i).act x) = 0 := by rw [← comp_act, ι_π_ne _ h, zero_act]

@[simp] lemma π_act_liftPi (f : ∀ i, Z ⟶ X i) (i : I) (z : Z.E) :
    (π X i).act ((liftPi f).act z) = (f i).act z := by rw [← comp_act, liftPi_π]

@[simp] lemma π_act_mapPi (f : ∀ i, X i ⟶ Y i) (i : I) (x : (pi X).E) :
    (π Y i).act ((mapPi f).act x) = (f i).act ((π X i).act x) := by simp [mapPi]

lemma descPi_act {I : Type} [Fintype I] {X : I → Ban 𝕜 P}
    (f : ∀ i, X i ⟶ Z) (x : (pi X).E) :
    (descPi f).act x = ∑ i, (f i).act ((π X i).act x) := by simp [descPi_eq_sum]

lemma E.mem_ball_pi {x : (pi X).E} :
    x ∈ₑ (pi X).ball r ↔ ∀ i, (π X i).act x ∈ₑ (X i).ball r := by
  have e : (pi X).ball r = ⨅ i, ((X i).ball r).preimage (π X i).hom := by ext; simp
  simp only [e, mem_iInf, mem_preimage]

lemma E.bd_pi {x : (pi X).E} (hr : 0 ≤ r) :
    x.Bd r ↔ ∀ i, ((π X i).act x).Bd r := by
  simp only [bd_iff hr, mem_ball_pi]

lemma E.Bd.π {x : (pi X).E} (h : x.Bd r) (i : I) : ((π X i).act x).Bd r :=
  (bd_pi h.nonneg).mp h i

def E.pi (x : ∀ i, (X i).E) : (pi X).E :=
  letI := Fintype.ofFinite I
  ∑ i, (ι X i).act (x i)

@[simp] lemma π_act_pi (x : ∀ i, (X i).E) (i : I) : (π X i).act (E.pi x) = x i := by
  let := Fintype.ofFinite I
  dsimp only [E.pi]
  rw [map_sum, Fintype.sum_eq_single i]
  · rw [π_act_ι]
  · intro j hj; rw [π_act_ι_ne hj]

@[simp] lemma E.pi_eta (x : (Ban.pi X).E) : E.pi (fun i => (π X i).act x) = x :=
  pi_ext (by simp)

lemma E.pi_bd (hr : 0 ≤ r) (x : ∀ i, (X i).E) :
    (E.pi x).Bd r ↔ ∀ i, (x i).Bd r := by rw [bd_pi hr]; simp

end Pi

section Bpi

lemma E.bpi_ext {x y : (bpi X).E}
    (h : ∀ i, (bπ X i).act x = (bπ X i).act y) : x = y :=
  Element.jointly_act_ext (fun i => (bπ X i).hom)
    (fun _ _ _ => Bounded.ext (fun i => (X i).gauge.toBalls)) h

@[simp] lemma bπ_act_bι (i : I) (x : (X i).E) : (bπ X i).act ((bι X i).act x) = x := by
  rw [← comp_act, bι_bπ_self, id_act]

@[simp] lemma bπ_act_bι_ne {i j : I} (h : i ≠ j) (x : (X i).E) :
    (bπ X j).act ((bι X i).act x) = 0 := by rw [← comp_act, bι_bπ_ne _ h, zero_act]

@[simp] lemma bπ_act_bliftPi (f : ∀ i, Z ⟶ X i) (h) (i : I) (z : Z.E) :
    (bπ X i).act ((bliftPi f h).act z) = (f i).act z := by rw [← comp_act, bliftPi_bπ]

@[simp] lemma bπ_act_bmapPi (f : ∀ i, X i ⟶ Y i) (h) (i : I) (x : (bpi X).E) :
    (bπ Y i).act ((bmapPi f h).act x) = (f i).act ((bπ X i).act x) := by simp [bmapPi]

lemma E.mem_ball_bpi {x : (bpi X).E} :
    x ∈ₑ (bpi X).ball r ↔ ∀ i, (bπ X i).act x ∈ₑ (X i).ball r := by
  have e : (bpi X).ball r = ⨅ i, ((X i).ball r).preimage (bπ X i).hom := by ext; simp
  simp only [e, mem_iInf, mem_preimage]

lemma E.bd_bpi {x : (bpi X).E} (hr : 0 ≤ r) :
    x.Bd r ↔ ∀ i, ((bπ X i).act x).Bd r := by
  simp only [bd_iff hr, mem_ball_bpi]

lemma E.Bd.bπ {x : (bpi X).E} (h : x.Bd r) (i : I) : ((bπ X i).act x).Bd r :=
  (bd_bpi h.nonneg).mp h i

end Bpi
end BSD.P3.Vol.Ban

end OAI.NumberTheory.BirchSwinnertonDyer
