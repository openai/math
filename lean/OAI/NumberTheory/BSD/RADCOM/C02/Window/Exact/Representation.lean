module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Exact
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Exact.MatrixSeed
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Exact.Rectangular
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Model
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Barr

/-!
# Weak window representation theorem

Given the seed of the window, use Barr representation to realize it by
literal additive subgroups. Read these in coordinates (all vertices
are powers of the singleton vertex); scalar closure gives subspaces.
This completes ExactTheory.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Cell
open OAI.NumberTheory.HeckeWeil.G SlotsLA
open scoped Classical

variable {I J K L : Slots}
variable {P : Slots → Type 1} [∀ I, Lattice (P I)] [∀ I, BoundedOrder (P I)]

open MatrixSeed Builder

namespace Coordinates

abbrev one := Slots.of Unit

variable {s : Seed preadd P} (m : Seed.Model.{1,0,1,1} s)

lemma act_act (f : Route J K) (g : Route I J) (x) :
    m.act f (m.act g x) = m.act (f.comp g) x := m.act_act f g x

lemma act_id (x : m.El I) : m.act (LinearMap.id : Route I I) x = x :=
  DFunLike.congr_fun (m.act_id _) x

local instance : Module ℚ (m.El one) where
  smul r := m.act (scalar _ r)
  smul_add r := map_add (m.act _)
  smul_zero _ := map_zero (m.act _)
  one_smul x := by
    change m.act (scalar _ 1) x = x
    rw [scalar, one_smul, act_id]
  mul_smul r t x := by
    change m.act (scalar _ (r*t)) x = m.act (scalar _ r) (m.act (scalar _ t) x)
    have mul : scalar one (r*t) = (scalar one r).comp (scalar one t) :=
      LinearMap.ext fun y => mul_smul r t y
    rw [act_act, mul]
  add_smul r t x := by
    change m.act (scalar _ (r+t)) x = _
    rw [scalar, add_smul, m.act_add]
    rfl
  zero_smul x := by
    change m.act (scalar _ 0) x = _
    rw [scalar, zero_smul, m.act_zero]
    rfl

def single (i : I) : Route one I where
  toFun x := Pi.single i (x ())
  map_add' x y := by funext j; by_cases h : j = i <;> simp [h]
  map_smul' c x := by funext j; by_cases h : j = i <;> simp [h]

def proj (i : I) : Route I one where
  toFun x _ := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma single_proj (I : Slots) :
    ∑ i : I, (single i).comp (proj i) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply]
  exact Finset.univ_sum_single x

lemma proj_single (i j : I) :
    (proj i).comp (single j) = if i = j then LinearMap.id else 0 := by
  apply LinearMap.ext
  intro x
  funext t
  cases t
  by_cases h : i = j <;> simp [h, proj, single]

lemma act_sum (f : I → Route J K) (x : m.El J) :
    ∑ i, m.act (f i) x = m.act (∑ i, f i) x := by
  let e : Route J K →+ m.El K :=
    AddMonoidHom.mk' (fun f => m.act f x) fun f g => DFunLike.congr_fun (m.act_add f g) x
  exact (map_sum e f Finset.univ).symm

def coord (I : Slots) : m.El I ≃+ (I → m.El one) where
  toFun x i := m.act (proj i) x
  invFun y := ∑ i, m.act (single i) (y i)
  left_inv x := by
    simp only [act_act]
    rw [act_sum, single_proj, act_id]
  right_inv y := by
    funext i
    simp only [map_sum, act_act]
    rw [Finset.sum_eq_single i]
    · rw [proj_single, ite_eq_left rfl, act_id]
    · intro j _ h
      rw [proj_single, ite_eq_right (Ne.symm h), m.act_zero]
      rfl
    · simp
  map_add' x y := funext fun _ => map_add _ x y

lemma proj_comp (f : Route I J) (j : J) :
    (proj j).comp f = ∑ i, (scalar one (f (Pi.single i 1) j)).comp (proj i) := by
  refine LinearMap.ext fun x => funext fun _ => ?_
  rw [LinearMap.sum_apply,Finset.sum_apply]
  have e := expand_apply ℚ f x j
  rw [expand_rat] at e
  exact e

lemma coord_act (f : Route I J) (x : m.El I) :
    coord m J (m.act f x) = expand (m.El one) f (coord m I x) := by
  funext j
  rw [expand_apply]
  change m.act (proj j) (m.act f x) = _
  rw [act_act, proj_comp, ← act_sum]
  exact Finset.sum_congr rfl fun i _ => (act_act ..).symm

variable {c : Cell P} (h : Fits s c)

def space (h : Fits s c) (u : P I) : Submodule ℚ (I → m.El one) where
  carrier := (m.sub u).map (coord m I).toAddMonoidHom
  add_mem' := AddSubgroup.add_mem _
  zero_mem' := AddSubgroup.zero_mem _
  smul_mem' r := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨m.act (scalar I r) x, m.sub_mono (h.stable I r u) (m.act_mem_map _ hx),
      (coord_act m (scalar I r) x).trans (expand_scalar _ _)⟩

lemma mem_space (x : m.El I) (u : P I) :
    coord m I x ∈ space m h u ↔ x ∈ m.sub u := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact (coord m I).injective e ▸ hy
  · exact fun hx => ⟨_,hx,rfl⟩

lemma space_inf (u v : P I) :
    space m h (u ⊓ v) = space m h u ⊓ space m h v := by
  ext x
  obtain ⟨x,rfl⟩ := (coord m I).surjective x
  rw [Submodule.mem_inf,mem_space,mem_space,mem_space,m.sub_inf]
  rfl

lemma space_top (I) : space m h (⊤ : P I) = ⊤ := by
  ext x
  obtain ⟨x,rfl⟩ := (coord m I).surjective x
  simp [mem_space]

lemma space_le (u v : P I) : space m h u ≤ space m h v ↔ u ≤ v := by
  rw [← m.sub_le]
  refine ⟨fun a x hx => (mem_space m h x v).mp (a ((mem_space m h x u).mpr hx)), ?_⟩
  rintro a _ ⟨x,hx,rfl⟩
  exact ⟨x,a hx,rfl⟩

lemma space_comap (f : Route I J) (u) :
    space m h (s.comap f u) = (space m h u).comap (expand (m.El one) f) := by
  ext x
  obtain ⟨x,rfl⟩ := (coord m I).surjective x
  rw [Submodule.mem_comap,← coord_act,mem_space,mem_space,m.sub_comap]
  rfl

lemma space_map (f : Route I J) (u) :
    space m h (s.map f u) = (space m h u).map (expand (m.El one) f) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [m.sub_map] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨coord m I y, (mem_space ..).mpr hy,(coord_act ..).symm⟩
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨m.act f y,m.act_mem_map f hy,coord_act m f y⟩

lemma space_inf_fin {α : Type} (d : Finset α) (u : α → P I) :
    space m h (d.inf u) = d.inf (fun a => space m h (u a)) := by
  induction d using Finset.induction_on with
  | empty => exact space_top m h I
  | insert _ _ _ ih => rw [Finset.inf_insert,space_inf,ih,Finset.inf_insert]

/-- Read the seed model in coordinates. -/
def realize (m : Seed.Model.{1,0,1,1} s) (h : Fits s c) : Model c where
  V := m.El one
  read := space m h
  map := s.map
  comap := s.comap
  read_le := space_le m h
  read_bot I := by
    ext x
    obtain ⟨x,rfl⟩ := (coord m I).surjective x
    simp [mem_space]
  read_top := space_top m h
  read_inf := space_inf m h
  read_sup {I} u v := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [m.sub_sup] at hx
      obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
      exact Submodule.mem_sup.mpr ⟨_, (mem_space ..).mpr ha,_, (mem_space ..).mpr hb,
        (map_add (coord m I) a b).symm⟩
    · exact sup_le ((space_le ..).mpr le_sup_left) ((space_le ..).mpr le_sup_right)
  read_map := space_map m h
  read_comap := space_comap m h
  read_perm I J e u := by rw [h.perm,space_map,expand_relabel]
  read_mix I g u := by rw [h.mix,space_map]
  read_stack K I u := by
    rw [h.stack,space_inf_fin,striped_eq]
    exact Finset.inf_congr rfl fun _ _ => space_comap ..

end Coordinates

/-- Exact windows and common rectangular operations. -/
public theorem exactTheory : ExactTheory where
  model win g := by
    obtain ⟨_,_,_,⟨w⟩⟩ := win
    obtain ⟨_,pb,h⟩ := w.exists_seed g
    obtain ⟨m,_⟩ := pb.exists_model
    exact ⟨Coordinates.realize m h⟩
  sync m n s := s.routes m n

end OAI.NumberTheory.BSD.RADCOM.C02.Cell
