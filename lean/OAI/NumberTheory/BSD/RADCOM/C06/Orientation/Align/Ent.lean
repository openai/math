module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Join
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren
import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic

/-!
# Square and cube

A frame square: join with another copy. Frame cube: join with
yet another copy. Construct entwining arrows from the square with
spectator to the cube, placing the active copies in slots 01,12,02.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame
open Sheet Arr
open Equiv (Perm swap)

variable {T : Tower} {C : Sheet}
  {F G H P : Frame T C} {i j : Set Pos} {a b c d : Set ℕ} {σ τ ρ : Perm ℕ}

lemma maps_reindex (m : Set.MapsTo σ c d) :
    Set.MapsTo (Pos.recopy σ) (cloud c) (cloud d) :=
  fun _ hx => m hx

lemma maps_one {m n : ℕ} (e : σ m = n) :
    Set.MapsTo (Pos.recopy σ) (cloud {m}) (cloud {n}) :=
  maps_reindex (by simpa)

lemma copy_zero (F : Frame T C) (σ : Perm ℕ) :
    (F.recopy σ).obj 0 = F.obj 0 := by simp

lemma ent_strict
    (obj : ∀ {u}, Good i u → G.obj u = F.obj u)
    (map : ∀ {u v s}, Good i u → Good i v → s ∈ T.H (v-u) → G.map u v s = F.map u v s)
    (sw : ∀ {x y u}, Sw i x y → Good i u → G.sw x y u = F.sw x y u) :
    F.Ent i G (F.obj 0).id :=
  ⟨fun u => (F.obj u).id, ⟨fun hu => ⟨rfl,(obj hu).symm⟩,
    fun hu hv hs => by simp [map hu hv hs],
    fun w hu => by simp [sw w hu]⟩,rfl⟩

lemma Ent.pre_id {f} (h : G.Ent i H f) (k : F.Ent i G (F.obj 0).id) : F.Ent i H f := by
  have := h.comp k
  have e : f.src = F.obj 0 := h.on.src.trans k.on.tgt.symm
  rwa [comp_id e] at this

variable [T.BasicLaws]

private lemma ent_refl :
    F.Ent i (F.recopy (.refl _)) (F.obj 0).id :=
  ent_strict (by simp [recopyAxes]) (by
    intro u v s _ _ hs; simp [recopyAxes,T.ren_id hs]) (by simp [recopyAxes])

lemma ent_eq (eq : Set.EqOn σ τ c) :
    (F.recopy τ).Ent (cloud c) (F.recopy σ) ((F.recopy τ).obj 0).id := by
  have p : Set.EqOn (Pos.recopy σ) (Pos.recopy τ) (cloud c) := by
    intro x hx; ext <;> simp [eq hx]
  have same {u} (hu : Good (cloud c) u) :
      u.ren (recopyAxes σ) = u.ren (recopyAxes τ) := by
    obtain ⟨l,hl,hu⟩ := hu
    exact hu.ren_congr (p.mono hl)
  apply ent_strict
  · intro u hu; simp [same hu]
  · intro u v s hu hv hs
    obtain ⟨l,hl,a,b⟩ := hu.pair hv
    simp only [recopy_map,same hu,same hv]
    rw [T.ren_congr hs (b.width.sub a.width).on (axisMap_eq_on (p.mono hl))]
  · intro x y u w hu
    simp only [recopy_sw,same hu,p w.left,p w.right]

lemma ent_fix (eq : Set.EqOn σ id c) :
    F.Ent (cloud c) (F.recopy σ) (F.obj 0).id := by
  simpa only [copy_zero] using (ent_eq (τ:=.refl _) (F:=F) eq).pre_id ent_refl

private lemma ent_comp :
    (F.recopy (σ.trans τ)).Ent i ((F.recopy τ).recopy σ) (F.obj 0).id := by
  have e : recopyAxes (σ.trans τ) = recopyAxes τ ∘ recopyAxes σ :=
    axisMap_comp (Pos.recopy τ) (Pos.recopy σ)
  rw [← copy_zero F (σ.trans τ)]
  apply ent_strict
  · intro u _; rw [recopy_obj,recopy_obj,recopy_obj,HMat.ren_ren,e]
  · intro u v s _ _ hs
    rw [recopy_map,recopy_map,recopy_map,HMat.ren_ren,HMat.ren_ren,e,
      T.ren_ren hs (recopy_color _) (recopy_color _)]
  · intro x y u _ _
    rw [recopy_sw,recopy_sw,recopy_sw,HMat.ren_ren,e]; rfl

lemma ent_reindex (eq : Set.EqOn (τ ∘ σ) ρ c) :
    (F.recopy ρ).Ent (cloud c) ((F.recopy τ).recopy σ) (F.obj 0).id :=
  ent_comp.pre_id (ent_eq eq)

lemma ent_cancel (eq : Set.EqOn (τ ∘ σ) id c) :
    F.Ent (cloud c) ((F.recopy τ).recopy σ) (F.obj 0).id :=
  ent_comp.pre_id (ent_fix eq)

variable [C.Linear KB] [C.Tensor] [C.Length]

lemma Join.reindex (h : Join (cloud c) (cloud d) F G P)
    (m : Set.MapsTo σ a c) (n : Set.MapsTo σ b d) :
    Join (cloud a) (cloud b) (F.recopy σ) (G.recopy σ) (P.recopy σ) where
  apart := by
    intro x hx y hy e
    apply h.apart (maps_reindex m hx) (maps_reindex n hy)
    simpa [Pos.kind_eq] using e
  left := h.left.recopy (maps_reindex m)
  right := h.right.recopy (maps_reindex n)
  ready := h.ready.recopy (fun _ => Or.imp (fun t => maps_reindex m t) (fun t => maps_reindex n t))
  obj hu hv := by
    rw [recopy_obj, HMat.ren_add, h.obj (hu.recopy (maps_reindex m)) (hv.recopy (maps_reindex n))]
    rfl
  map hu hv hu' hv' hs ht := by
    rw [recopy_map,HMat.ren_add,HMat.ren_add,T.ren_mul hs ht]
    exact h.map (hu.recopy (maps_reindex m)) (hv.recopy (maps_reindex n))
      (hu'.recopy (maps_reindex m)) (hv'.recopy (maps_reindex n))
      (by rw [← HMat.ren_sub]; exact T.ren_mem hs (recopy_color _))
      (by rw [← HMat.ren_sub]; exact T.ren_mem ht (recopy_color _))
  sw_left w hu hv := by
    rw [recopy_sw,HMat.ren_add]
    exact h.sw_left (w.recopy (maps_reindex m)) (hu.recopy (maps_reindex m))
      (hv.recopy (maps_reindex n))
  sw_right w hu hv := by
    rw [recopy_sw,HMat.ren_add]
    exact h.sw_right (w.recopy (maps_reindex n)) (hu.recopy (maps_reindex m))
      (hv.recopy (maps_reindex n))


omit [T.BasicLaws] [C.Tensor] in
private lemma unit_map (h : F.Ready i) : F.map 0 0 1 = (F.obj 0).id :=
  (h.ex (p:=∅) (by simp)).map_one Ok.zero

private lemma unit_mem : 1 ∈ T.H ((0:HMat ℕ) - 0) := by simpa using Tower.one_mem (T:=T)

lemma Join.in_left (h : Join i j F G P) :
    (F.tensor (G.obj 0)).Ent i P (P.obj 0).id := by
  rw [h.obj_zero, ← tensor_obj]
  refine ent_strict (fun hu => ?_) (fun hu hv hs => ?_) (fun w hu => ?_)
  · simpa using h.obj hu .zero
  · simpa [unit_map h.right] using h.map hu .zero hv .zero hs unit_mem
  · simpa using h.sw_left w hu .zero

lemma Join.in_right (h : Join i j F G P) :
    (G.tensor (F.obj 0)).Ent j P ((G.obj 0).swap (F.obj 0)) := by
  refine ⟨fun u => (G.obj u).swap (F.obj 0),⟨fun hu => ?_, ?_, ?_⟩, rfl⟩
  · have e := h.obj .zero hu
    rw [zero_add] at e
    rw [e]
    exact Ob.swap_on ..
  · intro u v s hu hv hs
    have e := h.map .zero hu .zero hv unit_mem hs
    rw [zero_add,zero_add,one_mul,unit_map h.left] at e
    rw [e,tensor_map]
    exact (Ob.swap_nat_on (G.map_on ..) ⟨rfl,rfl⟩).symm
  · intro x y u w hu
    have e := h.sw_right w .zero hu
    rw [zero_add] at e
    rw [e,tensor_sw]
    exact (Ob.swap_nat_on (G.sw_on ..) ⟨rfl,rfl⟩).symm

/-! Pair and cube. -/

abbrev two : Set ℕ := {0} ∪ {1}
abbrev three : Set ℕ := two ∪ {2}
abbrev secondPerm := swap 1 0
abbrev thirdPerm := swap 2 0

lemma maps_second : Set.MapsTo (Pos.recopy secondPerm) (cloud {1}) (cloud {0}) :=
  maps_one (Equiv.swap_apply_left ..)

/-- A square frame. -/
structure Square (F P : Frame T C) : Prop extends
    Join (cloud {0}) (cloud {1}) F (F.recopy secondPerm) P

/-- A cube frame. -/
structure Cube (F P H : Frame T C) : Prop where
  sq : Square F P
  join : Join (cloud two) (cloud {2}) P (F.recopy thirdPerm) H

omit [T.BasicLaws] in
lemma Square.base (s : Square F P) :
    P.obj 0 = F.obj 0 * F.obj 0 := by rw [s.obj_zero,copy_zero]

omit [T.BasicLaws] in
lemma Cube.base (s : Cube F P H) :
    H.obj 0 = F.obj 0 * F.obj 0 * F.obj 0 := by
  rw [s.join.obj_zero,s.sq.base,copy_zero]

variable [JoinLaws T C]

lemma Ready.square (h : F.Ready (cloud {0})) : ∃ P, Square F P := by
  obtain ⟨P,hp⟩ := JoinLaws.join (apart_cloud (by simp)) h (h.recopy maps_second)
  exact ⟨P,⟨hp⟩⟩

lemma Square.cube (h : Square F P) : ∃ H, Cube F P H := by
  have k : (F.recopy thirdPerm).Ready (cloud {2}) :=
    h.left.recopy (maps_one (Equiv.swap_apply_left ..))
  obtain ⟨H,u⟩ := JoinLaws.join (apart_cloud (c:=two) (by simp [two])) h.ready k
  exact ⟨H,h,u⟩

/-- Tensor-square an entwining arrow. -/
lemma Square.arrow (h : Square F P) (k : Square G H)
    {X : C.Ob} {f} (hf : (F.tensor X).Ent (cloud {0}) G f) :
    (P.tensor (X * X)).Ent (cloud two) H
      (f * f ⊚ ((F.obj 0).id * (F.obj 0).swap X * X.id)) := by
  have u := hf.recopy maps_second
  rw [← tensor_recopy] at u
  have z := JoinLaws.weave h.toJoin k.toJoin hf u
  rwa [copy_zero] at z

namespace Cube

omit [JoinLaws T C] in
lemma ent01 (s : Cube F P H) :
    (P.tensor (F.obj 0)).Ent (cloud two) (H.recopy (.refl _)) (H.obj 0).id := by
  have e := s.join.in_left
  rw [copy_zero] at e
  have p := (ent_refl (F:=H)).comp e
  simpa using p

/-- General pair involving copy 2. -/
private lemma ent2 (s : Cube F P H) (e0 : σ 0 ∈ two) (e1 : σ 1 = 2)
    {f} (hf : (F.tensor (F.obj 0)).Ent (cloud {0}) (P.recopy σ) f) :
    (P.tensor (F.obj 0)).Ent (cloud two) (H.recopy σ)
      (f * (F.obj 0).id ⊚ ((F.obj 0).id * (F.obj 0).swap (F.obj 0))) := by
  have k : ((F.recopy secondPerm).tensor 1).Ent (cloud {1})
      ((F.recopy thirdPerm).recopy σ) (F.obj 0).id := by
    rw [tensor_one]
    refine ent_reindex ?_
    rintro _ rfl
    simp [e1,secondPerm,thirdPerm]
  have h := s.join.reindex (a:={0}) (b:={1}) (σ:=σ) (by simpa using e0) (by simpa)
  have z := JoinLaws.weave s.sq.toJoin h hf k
  rwa [copy_zero,Tensor.id_one,mul_one,mul_one] at z

omit [T.BasicLaws] [C.Linear KB] [C.Length] [JoinLaws T C] in
private lemma spectator {X : C.Ob} (k : F.Ent i G (F.obj 0).id) :
    (F.tensor X).Ent i (G.tensor X) ((F.tensor X).obj 0).id := by
  rw [tensor_obj,Tensor.id_mul]
  exact k.tensor ⟨rfl,rfl⟩

lemma ent02 (s : Cube F P H) (e0 : σ 0 = 0) (e1 : σ 1 = 2) :
    (P.tensor (F.obj 0)).Ent (cloud two) (H.recopy σ)
      ((F.obj 0).id * (F.obj 0).swap (F.obj 0)) := by
  have f := s.sq.in_left.recopy (maps_one e0)
  rw [← tensor_recopy,copy_zero,s.sq.base] at f
  have k := ent_fix (F:=F) (σ:=σ) (c:={0}) (by simpa)
  have z := s.ent2 (by simp [e0,two]) e1 (f.pre_id (spectator k))
  rwa [← Tensor.id_mul,id_comp] at z
  simp [mul_assoc]

lemma ent12 (s : Cube F P H) (e0 : σ 0 = 1) (e1 : σ 1 = 2) :
    (P.tensor (F.obj 0)).Ent (cloud two) (H.recopy σ)
      (((F.obj 0)*(F.obj 0)).swap (F.obj 0)) := by
  have f := s.sq.in_right.recopy (maps_one e0)
  rw [← tensor_recopy,copy_zero] at f
  rw [Ob.swap_mul_left]
  exact s.ent2 (by simp [e0,two]) e1 (f.pre_id (spectator (ent_cancel (by
    rintro _ rfl; simp [e0,secondPerm]))))

end Cube
end OAI.NumberTheory.BSD.RADCOM.SF.Frame
