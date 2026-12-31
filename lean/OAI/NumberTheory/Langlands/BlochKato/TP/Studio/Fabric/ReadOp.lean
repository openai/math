module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-! # Action on sections of a global slot operator -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
open DC Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
variable {F G H : Fabric R D} {r p s t u : D}

lemma bij_castZ_empty (F : Fabric R D) (s : D) :
    Bijective (F.castZ ∅ s) := by
  let f := F.rf ∅ s
  have h := F.rf_empty_bij s
  have hb : Bijective (f.cycles 0) :=
    ⟨fun x y he => Subtype.ext (h.1 (congrArg Subtype.val he)),
      fun y => ⟨(f.inv h).cycles 0 y,Subtype.ext (f.f_inv_f h _)⟩⟩
  exact hb.comp (F.Wcycles s).bijective

variable [IsOrderedAddMonoid D]

namespace Op

def Wmap (m : Op F G ∅ r) (h : s + r ≤ t) : F.W s →ₗ[R] G.W t :=
  (LinearEquiv.ofBijective _ (G.bij_castZ_empty t)).symm.toLinearMap.comp
    (((m.map h).cycles 0).comp (F.castZ ∅ s))

lemma castZ_Wmap (m : Op F G ∅ r) (h : s + r ≤ t) (x : F.W s) :
    G.castZ ∅ t (m.Wmap h x) = (m.map h).cycles 0 (F.castZ ∅ s x) :=
  (LinearEquiv.ofBijective _ (G.bij_castZ_empty t)).apply_symm_apply _

lemma castZ_Wmap_val (m : Op F G ∅ r) (h : s + r ≤ t) (x : F.W s) :
    (G.castZ ∅ t (m.Wmap h x)).val = (m.map h).f (F.castZ ∅ s x).val :=
  congrArg Subtype.val (castZ_Wmap ..)

lemma castH_Wmap (m : Op F G ∅ r) (h : s + r ≤ t) (x : F.W s) :
    G.castH ∅ t (m.Wmap h x) = (m.map h).H 0 (F.castH ∅ s x) :=
  congrArg ((G.slot ∅ t).mkH 0) (castZ_Wmap ..)

lemma cut_castZ (m : Op F G ∅ r) (K : Set D) (h : s + r ≤ t) (x : F.W s) :
    ((m.cut (Set.empty_subset K)).map h).cycles 0 (F.castZ K s x) =
      G.castZ K t (m.Wmap h x) := by
  refine Subtype.ext ?_
  have e := m.cut_res_apply (Set.empty_subset K) h (F.castZ ∅ s x).val
  rw [← castZ_Wmap_val] at e
  exact e

lemma cut_castH (m : Op F G ∅ r) (K : Set D) (h : s + r ≤ t) (x : F.W s) :
    ((m.cut (Set.empty_subset K)).map h).H 0 (F.castH K s x) =
      G.castH K t (m.Wmap h x) :=
  congrArg ((G.slot K t).mkH 0) (cut_castZ ..)

lemma Wmap_pre (m : Op F G ∅ r) (a : s ≤ t) (b : t+r ≤ u) (x : F.W s) :
    m.Wmap b (F.Wup a x) = m.Wmap ((add_le_add_left a _).trans b) x := by
  apply (bij_castZ_empty ..).1
  rw [castZ_Wmap, castZ_Wmap]
  exact Subtype.ext (m.pre_apply a b (F.castZ ∅ s x).val)

lemma Wmap_post (m : Op F G ∅ r) (a : s+r ≤ t) (b : t ≤ u) (x : F.W s) :
    G.Wup b (m.Wmap a x) = m.Wmap (a.trans b) x := by
  apply (bij_castZ_empty ..).1
  rw [castZ_Wmap _ (a.trans b)]
  have e := m.post_apply a b (F.castZ ∅ s x).val
  rw [← castZ_Wmap_val] at e
  exact Subtype.ext e

lemma pay_Wmap (m : Op F G ∅ r) (a : r ≤ p) (h : s+p ≤ t) :
    (m.pay a).Wmap h = m.Wmap ((add_le_add_right a _).trans h) := rfl

lemma comp_Wmap (n : Op G H ∅ p) (m : Op F G ∅ r) (a : s + r ≤ t) (b : t+p ≤ u)
    (x : F.W s) :
    (n.comp m).Wmap ((add_assoc ..).symm.le.trans ((add_le_add_left a _).trans b)) x =
      n.Wmap b (m.Wmap a x) := by
  apply (bij_castZ_empty ..).1
  rw [castZ_Wmap,castZ_Wmap,castZ_Wmap,comp_map n m a b]
  rfl

lemma zero_Wmap (h : s+r ≤ t) : (0 : Op F G ∅ r).Wmap h = 0 := by
  refine LinearMap.ext fun x => (bij_castZ_empty ..).1 ?_
  rw [castZ_Wmap, LinearMap.zero_apply,map_zero]
  rfl

lemma add_Wmap (m n : Op F G ∅ r) (h : s+r ≤ t) :
    (m+n).Wmap h = m.Wmap h + n.Wmap h := by
  refine LinearMap.ext fun x => (bij_castZ_empty ..).1 ?_
  rw [castZ_Wmap, LinearMap.add_apply,map_add, castZ_Wmap,castZ_Wmap]
  rfl

lemma id_Wmap (h : s + 0 ≤ t) :
    (id F ∅).Wmap h = F.Wup ((add_zero _).symm.le.trans h) := by
  refine LinearMap.ext fun x => (bij_castZ_empty ..).1 ?_
  rw [castZ_Wmap]
  rfl

def Wdiag (s : D) : Op F F ∅ 0 →+* Module.End R (F.W s) where
  toFun m := m.Wmap (add_zero s).le
  map_zero' := zero_Wmap _
  map_add' _ _ := add_Wmap ..
  map_one' := (id_Wmap _).trans rfl
  map_mul' n m := LinearMap.ext (comp_Wmap n m (add_zero s).le (add_zero s).le)


lemma Wmap_fetch (m : Op F G ∅ r) {a s' t' : D}
    (h : F.Readway s t a) (h' : G.Readway s' t' a)
    (l : s+r ≤ s') (u : t+r ≤ t') (x : F.W t) :
    m.Wmap l (F.fetch s t a x) = G.fetch s' t' a (m.Wmap u x) := by
  symm
  rw [h'.fetch_eq, Wmap_post, ← Wmap_pre m h.le u, ← cut_castH, ← cut_castH, h.castH_fetch]

end Op

lemma Carries.op_Wmap {f : F.A ⟶d G.A} (hf : F.Carries G f r) (h : s+r ≤ t) :
    (hf.op ∅).Wmap h = hf.Wmap h := by
  refine LinearMap.ext fun x => (bij_castZ_empty ..).1 ?_
  rw [Op.castZ_Wmap]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
