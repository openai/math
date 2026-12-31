module

public import OAI.NumberTheory.Langlands.DG.Shape.Box.TensorIn
public import OAI.NumberTheory.Langlands.DG.PreShape.Conil
public import OAI.NumberTheory.Langlands.DG.Shape.Edge

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

private theorem mem_via {V : Type} [AddCommGroup V] [Module ℚ V]
    {S : Submodule ℚ V} {x : V}
    (h : ∀ {W : Type} [AddCommGroup W] [Module ℚ W] (f : V →ₗ[ℚ] W), S ≤ f.ker → f x = 0) :
    x ∈ S :=
  (Submodule.Quotient.mk_eq_zero S).mp (h S.mkQ (by rw [Submodule.ker_mkQ]))

namespace Shape.Box

open PreShape

variable {K L : Shape} {i k : K.Obj} {r t : L.Obj}

abbrev BoxSub (K L : Shape) := (pre K L).Sub

variable {S : BoxSub K L} (h : (pre K L).Inductive S)

theorem inl_mem {a : K.edge i k} (ea : K.eps a = 0) (r : L.Obj)
    (h : (pre K L).Inductive S) :
    pair K L a (L.point r) ∈ S _ _ :=
  h.on_map (left K L r) ea

theorem inr_mem {x : L.edge r t} (ex : L.eps x = 0) (i : K.Obj)
    (h : (pre K L).Inductive S) :
    pair K L (K.point i) x ∈ S _ _ :=
  h.on_map (right K L i) ex

def outer (S : BoxSub K L) : K.Sub := fun i k => {
  carrier := {a | ∀ {r t} (x : L.edge r t), pair K L a x ∈ S _ _}
  add_mem' := fun ha hb _ _ x => by
    rw [map_add,LinearMap.add_apply]
    exact add_mem (ha x) (hb x)
  zero_mem' := by intro r t x; rw [map_zero,LinearMap.zero_apply]; exact zero_mem _
  smul_mem' := fun q _ ha _ _ x => by
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ q (ha x) }

def inner (S : BoxSub K L) (a : K.edge i k) : L.Sub :=
  fun _ _ => (S _ _).comap (pair K L a)

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable (f : duo K L (i,r) (k,t) →ₗ[ℚ] V)
variable (hf : (pre K L).reducedSpan S (i,r) (k,t) ≤ f.ker)

include hf

theorem kill {j : K.Obj} {s : L.Obj}
    {a : K.edge j k} {b : K.edge i j} {x : L.edge s t} {y : L.edge r s}
    {p q m n} (ha : Deg p a) (hb : Deg q b) (hx : Deg m x) (hy : Deg n y)
    (e : K.eps a = 0 ∨ L.eps x = 0) (d : K.eps b = 0 ∨ L.eps y = 0)
    (sa : pair K L a x ∈ S _ _) (sb : pair K L b y ∈ S _ _) :
    f (shuffle K L (K.join a b) (L.join x y)) = 0 := by
  apply hf
  rw [shuffle_join hb hx]
  apply Submodule.smul_mem
  exact join_mem (ha.pair hx) ((eps_pair _ _).trans (mul_eq_zero.mpr e)) sa
    (hb.pair hy) ((eps_pair _ _).trans (mul_eq_zero.mpr d)) sb

theorem killOuter (u : L.duo r t)
    {j} {a : K.edge j k} {b : K.edge i j} {p q}
    (ha : Deg p a) (ea : K.eps a = 0) (sa : a ∈ outer S j k)
    (hb : Deg q b) (eb : K.eps b = 0) (sb : b ∈ outer S i j) :
    f (shuffle K L (K.join a b) u) = 0 := by
  induction u using Gr.duo_induction with
  | zero => rw [map_zero,map_zero]
  | add _ _ h k => rw [map_add,map_add,h,k,add_zero]

  | join _ _ _ hx _ _ hy =>
    exact kill f hf ha hb hx hy (.inl ea) (.inl eb) (sa _) (sb _)

variable {a : K.edge i k} {x : L.edge r t} {m n}
  (ha : Deg m a) (ea : K.eps a = 0)
  (ra : K.reduced a ∈ K.reducedSpan (outer S) i k)
  (hx : Deg n x) (ex : L.eps x = 0)
  (rx : L.reduced x ∈ L.reducedSpan (inner S a) r t)

include h ha ea hx ex rx

theorem termLeft :
    f (shuffle K L (K.join (K.point k) a) (L.delta x)) =
      f ((pre K L).join ((pre K L).point (k,t)) (pair K L a x)) := by
  have z := mod_reduced rx (f ∘ₗ shuffle K L (K.join (K.point k) a))
    (fun _ _ _ _ _ hu eu _ hv _ sv =>
      kill f hf (K.deg_point k) ha hu hv (.inr eu) (.inl ea) (inr_mem eu k h) sv)
  dsimp only [LinearMap.comp_apply] at z
  rw [z,kill f hf (K.deg_point k) ha hx (L.deg_point r) (.inr ex) (.inl ea)
      (inr_mem ex k h) (inl_mem ea r h),
    add_zero,shuffle_join ha (L.deg_point t),mul_zero,sign_zero,one_smul]

theorem termRight :
    f (shuffle K L (K.join a (K.point i)) (L.delta x)) =
      f ((pre K L).join (pair K L a x) ((pre K L).point (i,r))) := by
  have z := mod_reduced rx (f ∘ₗ shuffle K L (K.join a (K.point i)))
    (fun _ _ _ _ _ hu _ su hv ev _ =>
      kill f hf ha (K.deg_point i) hu hv (.inl ea) (.inr ev) su (inr_mem ev i h))
  dsimp only [LinearMap.comp_apply] at z

  rw [z,kill f hf ha (K.deg_point i) (L.deg_point t) hx (.inl ea) (.inr ex)
      (inl_mem ea t h) (inr_mem ex i h),
    zero_add,shuffle_join (K.deg_point i) hx,zero_mul,sign_zero,one_smul]

include ra

theorem term :
    f ((pre K L).reduced (pair K L a x)) = 0 := by
  have z := mod_reduced ra (f ∘ₗ (shuffle K L).flip (L.delta x))
    (fun _ _ _ _ _ => killOuter f hf (L.delta x))
  dsimp only [LinearMap.comp_apply,LinearMap.flip_apply] at z
  rw [reduced_eq,delta_pair,map_sub,map_sub,sub_sub,z,
    termLeft h f hf ha ea hx ex rx,
    termRight h f hf ha ea hx ex rx,sub_self]

omit hf hx ex rx

theorem inner_mem (x : L.edge r t) (ex : L.eps x = 0) :
    pair K L a x ∈ S _ _ := by
  refine L.conil (inner S a) ?_ _ _ x ex
  intro r t n x hx ex rx
  change pair K L a x ∈ S _ _
  apply h (x := pair K L a x) (ha.pair hx) ((eps_pair _ _).trans (mul_eq_zero.mpr (.inl ea)))
  exact mem_via (fun f hf => term h f hf ha ea ra hx ex rx)

omit ha ea ra

theorem outer_mem {a : K.edge i k} (ea : K.eps a = 0) (x : L.edge r t) :
    pair K L a x ∈ S _ _ := by
  refine K.conil (outer S) ?_ _ _ a ea x
  intro i k m b hb eb rb r t y
  induction y using L.edge_induction with
  | add _ _ _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | point => rw [map_smul]; exact Submodule.smul_mem _ _ (inl_mem eb _ h)
  | ker _ _ _ _ _ ey => exact inner_mem h hb eb rb _ ey

end Shape.Box
end OAI.NumberTheory.Langlands.DG
