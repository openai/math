module

public import OAI.AlgebraicTopology.SingularChains.Complex
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.FiveLemma

namespace OAI

@[expose] public section
/-!
# Snake lemma for mesh complexes
Constructed as the graph of a map given by cycle-lifting formulas (no splittings).
-/
namespace AlgebraicTopology.SingularChains
open Function
noncomputable section
variable {R : Type*} [CommRing R] {A B C D A' B' C' : ChainComplex R}
lemma ChainMap.H_comm {f : ChainMap A B} {g : ChainMap B C} {u : ChainMap A D}
    {v : ChainMap D C} (e : g.comp f = v.comp u) (n : ℕ) : (g.homologyMap n).comp
    (f.homologyMap n) = (v.homologyMap n).comp
    (u.homologyMap n) := by rw [← homologyMap_comp,← homologyMap_comp, e]
variable {f : ChainMap A B} {g : ChainMap B C}
namespace ShortExact
variable (s : ShortExact f g)
include s
lemma zero (n) (x) : g.f n (f.f n x) = 0 := (s.exactD n).apply_apply_eq_zero x
lemma cycle_of_image_cycle {n x} (h : f.f n x ∈ B.Z n) : x ∈ A.Z n := by
 cases n with
 | zero => simp
 | succ n => rw [B.cycle_succ_iff,← f.comm] at h; exact s.inj _ (h.trans (map_zero _).symm)
lemma preimage_cycle (n x) (y : B.M (n+1)) (hx : f.f n x = B.d n y) : x ∈ A.Z n :=
    s.cycle_of_image_cycle (hx.symm ▸ B.bound_cycle n y)
lemma image_cycle (n x) (y : B.M (n+1)) (hx : f.f n x = B.d n y) : g.f _ y ∈ C.Z (n+1) := by
 rw [C.cycle_succ_iff,← g.comm,← hx, s.zero]

def ConnectingRelation (n) (z : C.H (n+1)) (a : A.H n) := ∃ x y, ∃ (h : f.f n x = B.d n y),
     z = C.cl _ (s.image_cycle n x y h) ∧ a = A.cl x (s.preimage_cycle n x y h)
lemma exists_connecting_class (n) (z : C.H (n+1)) : ∃ a, s.ConnectingRelation n z a := by
 obtain ⟨z, v, rfl⟩ := C.exists_representative _ z; obtain ⟨y, rfl⟩ := s.sur _ z; obtain ⟨x, hx⟩ := (s.exactD n _).1 ((g.comm ..).trans ((C.cycle_succ_iff ..).1 v)); exact ⟨_, x, y, hx, rfl, rfl⟩
lemma unique_connecting_class {n z a b} (h : s.ConnectingRelation n z a)
    (k : s.ConnectingRelation n z b) : a = b := by
 obtain ⟨x, y, h, rfl, rfl⟩ := h; obtain ⟨x', y', k, e, rfl⟩ := k
 apply (A.class_eq_iff _ _).mpr; rw [C.class_eq_iff] at e; obtain ⟨v, hv⟩ := e; obtain ⟨c, rfl⟩ := s.sur _ v; rw [← g.comm] at hv
 obtain ⟨w, hw⟩ := (s.exactD (n+1) (y-y'-B.d _ c)).1 (by rw [map_sub, map_sub, hv, sub_self]); refine ⟨w, s.inj n ?_⟩; rw [f.comm, hw, map_sub, map_sub, B.sq, sub_zero, map_sub, h, k]
def connectingFun (n) (z : C.H (n+1)) := (s.exists_connecting_class n z).choose
lemma iff_fly {n z a} : s.connectingFun n z = a ↔ s.ConnectingRelation n z a :=
    ⟨fun hh => hh ▸ (s.exists_connecting_class n z).choose_spec, fun e => s.unique_connecting_class (s.exists_connecting_class n z).choose_spec e⟩
/-- connecting morphism without sign correction; usual homological convention. -/
def connectingMap (n) : C.H (n+1) →ₗ[R] A.H n where
 toFun := s.connectingFun n
 map_add' x y := by
   apply s.iff_fly.mpr
   -- keep fly unchanged through substitution
   obtain ⟨c, d, e, v, w⟩ := s.iff_fly.mp (show s.connectingFun n x = _ from rfl); obtain ⟨c', d', e', v', w'⟩ := s.iff_fly.mp (show s.connectingFun n y = _ from rfl)
   refine ⟨c+c', d+d', by rw [map_add, map_add, e, e'],?_,?_⟩
   · rw [v, v',← C.add_cl]; congr 1; exact (map_add ..).symm
   rw [w, w',← A.add_cl]
 map_smul' r x := by
   change s.connectingFun n (r • x) = r • s.connectingFun n x
   apply s.iff_fly.mpr; obtain ⟨c, d, e, v, w⟩ := s.iff_fly.mp (show s.connectingFun n x = _ from rfl)
   refine ⟨r • c, r • d, by rw [map_smul, map_smul, e],?_,?_⟩
   · rw [v,← C.sc_cl]; congr 1; exact (map_smul ..).symm
   rw [w,← A.sc_cl]
lemma connectingMap_class {n x y} (h : f.f n x = B.d n y) : s.connectingMap n
    (C.cl _ (s.image_cycle n x y h)) = A.cl _ (s.preimage_cycle n x y h) :=
    s.iff_fly.mpr ⟨x, y, h, rfl, rfl⟩
lemma exact_left (n) : Exact (s.connectingMap n) (f.homologyMap n) := by
 intro x; obtain ⟨x, h, rfl⟩ := A.exists_representative _ x; constructor
 · intro t; rw [f.on_cl, B.class_eq_zero_iff] at t; obtain ⟨c, k⟩ := t; exact ⟨_, s.connectingMap_class k.symm⟩
 rintro ⟨y, w⟩; rw [← w]; obtain ⟨x, y, h, v, w⟩ := s.iff_fly.mp (show s.connectingFun n y = _ from rfl); erw [show s.connectingMap n _ = _ from w, f.on_cl, B.class_eq_zero_iff]; exact ⟨_, h.symm⟩
lemma exact_middle (n) : Exact (f.homologyMap n) (g.homologyMap n) := by
 intro y; constructor
 · obtain ⟨y, v, rfl⟩ := B.exists_representative n y; rw [g.on_cl, C.class_eq_zero_iff]; rintro ⟨x, e⟩; obtain ⟨z, rfl⟩ := s.sur _ x; rw [← g.comm] at e
   obtain ⟨x, h⟩ := (s.exactD n (y-B.d n z)).1 (by rw [map_sub, e, sub_self]); have w : x ∈ A.Z n := s.cycle_of_image_cycle (h.symm ▸ (B.Z n).sub_mem v (B.bound_cycle n z)); refine ⟨_, (f.on_cl w).trans ((B.class_eq_iff _ _).2 ⟨-z,?_⟩)⟩; rw [map_neg, h]; abel
 rintro ⟨x, rfl⟩; obtain ⟨x, h, rfl⟩ := A.exists_representative n x; rw [f.on_cl, g.on_cl, C.class_eq_zero_iff, s.zero]; exact Submodule.zero_mem _
lemma connectingMap_image (n x) (h : x ∈ B.Z (n+1)) : s.connectingMap n (C.cl _ (g.cycles h)) = 0 :=
    (s.connectingMap_class (by exact (map_zero (f.f n)).trans ((B.cycle_succ_iff ..).1 h).symm)).trans (A.cl_zero ..)
lemma exact_right (n) : Exact (g.homologyMap (n+1)) (s.connectingMap n) := by
 intro x; constructor
 · intro h; obtain ⟨c, d, e, rfl, v⟩ := s.iff_fly.mp h; rw [eq_comm, A.class_eq_zero_iff] at v; obtain ⟨z, rfl⟩ := v
   rw [f.comm] at e -- graph output dependent?
   have t : (d-f.f (n+1) z) ∈ B.Z (n+1) := by rw [B.cycle_succ_iff, map_sub, e, sub_self]
   refine ⟨_, (g.on_cl t).trans ?_⟩; congr 1; rw [map_sub, s.zero, sub_zero]
 rintro ⟨y, rfl⟩; obtain ⟨c, h, rfl⟩ := B.exists_representative _ y; exact s.connectingMap_image n c h
lemma surjective_zero : Surjective (g.homologyMap 0) := by
 intro x; obtain ⟨y, h, rfl⟩ := C.exists_representative _ x; obtain ⟨z, rfl⟩ := s.sur _ y; exact ⟨_, g.on_cl (B.cycle_zero z)⟩

/- Naturality. -/
variable {f' : ChainMap A' B'} {g' : ChainMap B' C'} (t : ShortExact f' g') {a : ChainMap A A'} {b : ChainMap B B'}
 {c : ChainMap C C'}
lemma connecting_natural (k : f'.comp a = b.comp f) (l : g'.comp b = c.comp g) (n : ℕ) :
     (t.connectingMap n).comp (c.homologyMap (n+1)) = (a.homologyMap n).comp (s.connectingMap n) := by
 apply LinearMap.ext; intro x; obtain ⟨u, v, e, rfl, _⟩ := s.iff_fly.mp (show s.connectingFun n x = _ from rfl)
 simp only [LinearMap.comp_apply, c.on_cl, s.connectingMap_class e, a.on_cl]
 have r {w} : f'.f n (a.f n w) = b.f n (f.f n w) := DFunLike.congr_fun (congrFun (congrArg ChainMap.f k) _) _
 have y : f'.f n (a.f n u) = B'.d n (b.f (n+1) v) := by rw [r, e, b.comm]
 rw [← t.connectingMap_class y]; congr 2; exact (DFunLike.congr_fun (congrFun (congrArg ChainMap.f l) _) v).symm
include t in
lemma quasiIso_right (k : f'.comp a = b.comp f) (l : g'.comp b = c.comp g) (α : a.IsQuasiIso)
    (β : b.IsQuasiIso) : c.IsQuasiIso := by
 intro n; cases n with
 | zero => exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _ _ _ _ (ChainMap.H_comm k _) (ChainMap.H_comm l 0) (s.exact_middle _) (t.exact_middle _) (α _).2 (β 0) s.surjective_zero t.surjective_zero
 | succ n => exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _ (ChainMap.H_comm k _) (ChainMap.H_comm l (n+1)) (s.connecting_natural t k l n) (ChainMap.H_comm k n) (s.exact_middle _) (s.exact_right _) (s.exact_left _) (t.exact_middle _) (t.exact_right _) (t.exact_left _) (α _).2 (β _) (α _) (β n).1

theorem quasiIso_iff_acyclic : f.IsQuasiIso ↔ ∀ n, Subsingleton (C.H n) := by
 constructor
 · intro u n
   have v : g.homologyMap n = 0 := (LinearMap.surjective_iff_eq_zero_of_exact (s.exact_middle n)).mp (u n).2
   have h : Surjective (g.homologyMap n) := by
     cases n with
     | zero => exact s.surjective_zero
     | succ n => exact (LinearMap.surjective_iff_eq_zero_of_exact (s.exact_right n)).2 ((LinearMap.injective_iff_eq_zero_of_exact (s.exact_left n)).1 (u n).1)
   refine ⟨fun x y =>?_⟩; obtain ⟨x, rfl⟩ := h x; obtain ⟨y, rfl⟩ := h y; simp [v]
 intro v n; constructor
 · apply (LinearMap.injective_iff_eq_zero_of_exact (s.exact_left n)).mpr; apply LinearMap.ext; intro x
   have h : x = 0 := by have := v (n+1); exact Subsingleton.elim ..
   rw [h]; simp
 apply (LinearMap.surjective_iff_eq_zero_of_exact (s.exact_middle n)).mpr; have := v n; apply LinearMap.ext; intro x; exact Subsingleton.elim ..
end ShortExact
end
end AlgebraicTopology.SingularChains

end

end OAI
