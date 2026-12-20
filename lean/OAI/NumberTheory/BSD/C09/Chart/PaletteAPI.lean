module

public import OAI.NumberTheory.BSD.C09.Chart.Defs

/-! Biproduct API for palettes.

For element calculations use `P.pack x y a b` for elements of
`P.obj (P.pair x y)`, `induction p using P.pairInduction`.

To simplify existing Hom and Iso applications:
`simp [Hom.comp_apply, Iso.hom_apply]`. When calculating with
`P.pairIso`, bear in mind the stage distinction between a pair in
`X × Y` and in `X ×ₒ Y` (defeq, but not always for simp; see
`OAI.NumberTheory.ShaFiniteness.Bundle.Stage`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Palette
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} (P : Palette G) (x y x' y' z : P.Expr) {Z : G.Obj}

def pack (a : P.obj x) (b : P.obj y) : P.obj (P.pair x y) :=
  (P.pairIso x y).symm (a,b)

@[simp] lemma pairIso_pack (a b) : P.pairIso x y (P.pack x y a b) = (a,b) :=
  Iso.apply_symm_apply ..

lemma pairIso_apply (p) : P.pairIso x y p = (P.fst x y p, P.snd x y p) := rfl

@[simp] lemma fst_pack (a b) : P.fst x y (P.pack x y a b) = a :=
  congrArg Prod.fst (P.pairIso_pack x y a b)

@[simp] lemma snd_pack (a b) : P.snd x y (P.pack x y a b) = b :=
  congrArg Prod.snd (P.pairIso_pack x y a b)

@[simp] lemma pack_fst_snd (p) : P.pack x y (P.fst x y p) (P.snd x y p) = p :=
  (P.pairIso x y).symm_apply_apply p

lemma pair_ext {p q} (h : P.fst x y p = P.fst x y q)
    (k : P.snd x y p = P.snd x y q) : p = q :=
  (P.pairIso x y).injective (Prod.ext h k)

@[simp] lemma pack_eq_pack {a a' b b'} :
    P.pack x y a b = P.pack x y a' b' ↔ a = a' ∧ b = b' := by
  rw [← (P.pairIso x y).injective.eq_iff, pairIso_pack, pairIso_pack]
  exact Prod.mk.injEq .. |>.to_iff

@[elab_as_elim]
def pairInduction {x y : P.Expr}
    {motive : P.obj (P.pair x y) → Sort*} (p)
    (mk : ∀ a b, motive (P.pack x y a b)) : motive p :=
  (P.pack_fst_snd x y p) ▸ mk _ _

@[simp] lemma pack_zero : P.pack x y 0 0 = 0 :=
  map_zero (P.pairIso x y).symm

@[simp] lemma add_pack (a b a' b') :
    P.pack x y a b + P.pack x y a' b' = P.pack x y (a + a') (b + b') :=
  (map_add (P.pairIso x y).symm _ _).symm

@[simp] lemma neg_pack (a b) :
    -P.pack x y a b = P.pack x y (-a) (-b) :=
  (map_neg (P.pairIso x y).symm _).symm

@[simp] lemma sub_pack (a b a' b') :
    P.pack x y a b - P.pack x y a' b' = P.pack x y (a - a') (b - b') := by
  simp [sub_eq_add_neg]

@[simp] lemma inl_apply (a) : P.inl x y a = P.pack x y a 0 := rfl

@[simp] lemma inr_apply (b) : P.inr x y b = P.pack x y 0 b := rfl

@[simp] lemma lift_apply (f : Z ⟶ₒ P.obj x) (g : Z ⟶ₒ P.obj y) (a) :
    P.lift x y f g a = P.pack x y (f a) (g a) := rfl

lemma desc_apply (f : P.obj x ⟶ₒ Z) (g : P.obj y ⟶ₒ Z) (p) :
    P.desc x y f g p = f (P.fst x y p) + g (P.snd x y p) := rfl

@[simp] lemma desc_pack (f : P.obj x ⟶ₒ Z) (g : P.obj y ⟶ₒ Z) (a b) :
    P.desc x y f g (P.pack x y a b) = f a + g b := by simp [desc_apply]

lemma pack_eq (a b) : P.pack x y a b = P.inl x y a + P.inr x y b := by simp

lemma pairMap_apply (f g p) :
    P.pairMap x y x' y' f g p = P.pack x' y' (f (P.fst x y p)) (g (P.snd x y p)) := rfl

@[simp] lemma pairMap_pack (f g a b) :
    P.pairMap x y x' y' f g (P.pack x y a b) = P.pack x' y' (f a) (g b) := by
  simp [pairMap_apply]

lemma pairIsoMap_hom (e f) :
    (P.pairIsoMap x y x' y' e f).hom = P.pairMap x y x' y' e.hom f.hom := rfl

@[simp] lemma pairIsoMap_pack (e f a b) :
    P.pairIsoMap x y x' y' e f (P.pack x y a b) = P.pack x' y' (e a) (f b) :=
  P.pairMap_pack x y x' y' e.hom f.hom _ _

@[simp] lemma pairIsoMap_symm (e f) :
    (P.pairIsoMap x y x' y' e f).symm = P.pairIsoMap x' y' x y e.symm f.symm := by
  apply Iso.ext
  intro p
  induction p using P.pairInduction
  apply (P.pairIsoMap x y x' y' e f).injective
  simp

@[simp] lemma swapIso_pack (a b) :
    P.swapIso x y (P.pack x y a b) = P.pack y x b a := by
  simp [swapIso]; exact rfl

@[simp] lemma swapIso_symm :
    (P.swapIso x y).symm = P.swapIso y x := by
  apply Iso.ext
  intro p
  induction p using P.pairInduction
  apply (P.swapIso x y).injective
  simp

@[simp] lemma assocIso_pack (a b c) :
    P.assocIso x y z (P.pack _ _ (P.pack _ _ a b) c) =
      P.pack _ _ a (P.pack _ _ b c) := by
  simp [assocIso]; exact rfl

@[simp] lemma assocIso_symm_pack (a b c) :
    (P.assocIso x y z).symm (P.pack _ _ a (P.pack _ _ b c)) =
      P.pack _ _ (P.pack _ _ a b) c := by
  apply (P.assocIso x y z).injective
  simp

lemma hom_into_ext {f g : Z ⟶ₒ P.obj (P.pair x y)}
    (h : (P.fst x y).comp f = (P.fst x y).comp g)
    (k : (P.snd x y).comp f = (P.snd x y).comp g) : f = g :=
  Hom.ext fun a => P.pair_ext x y (DFunLike.congr_fun h a) (DFunLike.congr_fun k a)

lemma hom_out_ext {f g : P.obj (P.pair x y) ⟶ₒ Z}
    (h : f.comp (P.inl x y) = g.comp (P.inl x y))
    (k : f.comp (P.inr x y) = g.comp (P.inr x y)) : f = g := by
  ext p
  induction p using P.pairInduction with
  | mk a b =>
    rw [pack_eq, map_add, map_add]
    exact congrArg₂ _ (DFunLike.congr_fun h a) (DFunLike.congr_fun k b)

variable {x y}

lemma lift_eta (f : Z ⟶ₒ P.obj (P.pair x y)) :
    P.lift x y ((P.fst x y).comp f) ((P.snd x y).comp f) = f :=
  Hom.ext fun _ => P.pack_fst_snd x y _

lemma desc_eta (f : P.obj (P.pair x y) ⟶ₒ Z) :
    P.desc x y (f.comp (P.inl x y)) (f.comp (P.inr x y)) = f := by
  ext
  rw [desc_apply, Hom.comp_apply, Hom.comp_apply, ← map_add, ← pack_eq, pack_fst_snd]

open HeckeWeil.AR

variable (x y)

@[simp] lemma mem_pairCut (U V p) :
    p ∈ P.pairCut x y U V ↔ P.fst x y p ∈ U ∧ P.snd x y p ∈ V := by
  rw [← (P.pairIso x y).apply_mem_cut, pairCut, Iso.cut_symm_cut]
  exact Cut.mem_prod

@[simp] lemma len_pairCut (U V) :
    len (P.pairCut x y U V) = len U + len V := by simp [pairCut]

lemma pairCut_mono {U U' : (P.obj x).Cut} {V V' : (P.obj y).Cut}
    (h : U ≤ U') (k : V ≤ V') : P.pairCut x y U V ≤ P.pairCut x y U' V' := by
  intro p
  rw [mem_pairCut, mem_pairCut]
  exact fun h' => ⟨h h'.1, k h'.2⟩

@[simp] lemma pairCut_top : P.pairCut x y ⊤ ⊤ = ⊤ := by simp [pairCut]
@[simp] lemma pairCut_bot : P.pairCut x y ⊥ ⊥ = ⊥ := by
  ext p
  induction p using P.pairInduction with
  | mk a b =>
    simpa only [mem_pairCut, fst_pack, snd_pack, Cut.mem_bot, ← pack_zero]
      using (P.pack_eq_pack x y (a := a) (b := b) (a' := 0) (b' := 0)).symm

lemma pairCut_inf (U U' V V') :
    P.pairCut x y (U ⊓ U') (V ⊓ V') = P.pairCut x y U V ⊓ P.pairCut x y U' V' := by
  ext
  simp only [mem_pairCut, Cut.mem_inf]
  exact and_and_and_comm

lemma pairCut_sup (U U' V V') :
    P.pairCut x y (U ⊔ U') (V ⊔ V') = P.pairCut x y U V ⊔ P.pairCut x y U' V' := by
  refine le_antisymm ?_ (sup_le (P.pairCut_mono x y le_sup_left le_sup_left)
    (P.pairCut_mono x y le_sup_right le_sup_right))
  intro p
  induction p using P.pairInduction with
  | mk a b =>
    simp only [mem_pairCut, fst_pack, snd_pack, Cut.mem_sup]
    rintro ⟨⟨u,hu,u',hu',rfl⟩,⟨v,hv,v',hv',rfl⟩⟩
    exact ⟨P.pack x y u v, by simp [hu,hv], P.pack x y u' v', by simp [hu',hv'], add_pack ..⟩

@[simp] lemma mem_graph (f p) :
    p ∈ P.graph x y f ↔ f (P.fst x y p) = P.snd x y p := by
  rw [← (P.pairIso x y).apply_mem_cut, graph, Iso.cut_symm_cut]
  exact Hom.mem_graph

@[simp] lemma len_graph (f) :
    len (P.graph x y f) = (P.obj x).vol := by
  have e : f.graph = f.graphOn ⊤ := by ext; simp
  rw [graph, Iso.len_cut, e, Hom.len_graphOn]
  rfl

end OAI.NumberTheory.BSD.Palette
