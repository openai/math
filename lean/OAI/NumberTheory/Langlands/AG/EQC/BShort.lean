module

public import OAI.NumberTheory.Langlands.AG.EQC.Dual
public import OAI.NumberTheory.Langlands.BShortKernel

/-!
# Short exact sequences of equivariant vector bundles
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.EQC

variable {k : Type} [CommRing k]
variable {X Y : Space k} {G : GD X} {H : GD Y}
variable {M N P : EQC G}

variable {Q : EQC G} {i : M ⟶ N} {p : N ⟶ P}

/-- Equivariant short exact sequence of vector bundles. -/
def BShort (i : M ⟶ N) (p : N ⟶ P) : Prop := QC.BShort i.hom p.hom

namespace BShort

lemma hom (h : BShort i p) : QC.BShort i.hom p.hom := h

lemma left (h : BShort i p) : M.val.IsBundle := h.hom.left
lemma mid (h : BShort i p) : N.val.IsBundle := h.hom.mid
lemma right (h : BShort i p) : P.val.IsBundle := h.hom.right

lemma pull (h : BShort i p) {f : Y ⟶ X} (g : GD.Map H G f) :
    BShort ((pull g).map i) ((pull g).map p) := h.hom.pull _

lemma dual (h : BShort i p) :
    BShort (dualMap ⟨N, h.mid⟩ ⟨P, h.right⟩ p)
      (dualMap ⟨M, h.left⟩ ⟨N, h.mid⟩ i) := h.hom.dual

lemma tensor (h : BShort i p) (hQ : Q.val.IsBundle) :
    BShort (tensorHom i (𝟙 Q)) (tensorHom p (𝟙 Q)) := h.hom.tensor hQ

lemma zero (h : BShort i p) : i ≫ p = 0 := hom_ext h.hom.zero

lemma injective (h : BShort i p) {A} (x : X A) :
    Function.Injective (i.hom.app x) := h.hom.appSEPair.injective x

lemma exact (h : BShort i p) {A} (x : X A) :
    Function.Exact (i.hom.app x) (p.hom.app x) := h.hom.appSEPair.exact x

lemma surjective (h : BShort i p) : QC.Surjective p.hom :=
  fun _ x => h.hom.appSEPair.surjective x

lemma mono (h : BShort i p) : Mono i where
  right_cancellation a b e := by
    have := h.hom.appSEPair.mono
    exact hom_ext ((cancel_mono i.hom).1 (congrArg Hom.hom e))

lemma epi (h : BShort i p) : Epi p where
  left_cancellation a b e := by
    have := h.hom.appSEPair.epi
    exact hom_ext ((cancel_epi p.hom).1 (congrArg Hom.hom e))

lemma exists_lift (h : BShort i p) (u : Q ⟶ N) (hu : u ≫ p = 0) :
    ∃ v, v ≫ i = u := by
  obtain ⟨v, hv⟩ := h.hom.appSEPair.exists_lift u.hom (congrArg Hom.hom hu)
  refine ⟨⟨v, ?_⟩, hom_ext hv⟩
  intro A x y a e t
  apply h.injective y
  rw [i.app_act, ← QC.comp_app, ← QC.comp_app, hv, u.app_act]

lemma exists_desc (h : BShort i p) (u : N ⟶ Q) (hu : i ≫ u = 0) :
    ∃ v, p ≫ v = u := by
  obtain ⟨v, hv⟩ := h.hom.appSEPair.exists_desc u.hom (congrArg Hom.hom hu)
  refine ⟨⟨v, ?_⟩, hom_ext hv⟩
  intro A x y a e t
  obtain ⟨t, rfl⟩ := h.surjective x t
  rw [← p.app_act, ← QC.comp_app, ← QC.comp_app, hv, u.app_act]

lemma of_iso (h : BShort i p) {M' N' P' : EQC G} {i' : M' ⟶ N'} {p' : N' ⟶ P'}
    (a : M ≅ M') (b : N ≅ N') (c : P ≅ P')
    (hi : a.hom ≫ i' = i ≫ b.hom) (hp : b.hom ≫ p' = p ≫ c.hom) :
    BShort i' p' :=
  h.hom.of_iso ((forget G).mapIso a) ((forget G).mapIso b) ((forget G).mapIso c)
    (congrArg Hom.hom hi) (congrArg Hom.hom hp)

end BShort

/-- Lift an objectwise kernel to the equivariant category. -/
lemma kernel_of_appSEPair {M : QC X} {i : M ⟶ N.val} (h : QC.AppSEPair i p.hom) :
    ∃ (M' : EQC G) (j : M' ⟶ N), QC.AppSEPair j.hom p.hom := by
  have aux {A} {x y : X A} {a} (e : G.Edge a x y) (m : M.obj x) :
      ∃ m', i.app y m' = N.act e (i.app x m) := by
    apply (h.exact y _).1
    rw [p.app_act, (h.exact x _).mpr ⟨m,rfl⟩, map_zero]
  choose act' hact using @aux
  let act {A} {x y : X A} {a} (e : G.Edge a x y) : M.obj x →ₗ[A] M.obj y :=
    { toFun := act' e
      map_add' m m' := h.injective y (by simp [hact])
      map_smul' c m := h.injective y (by simp [hact]) }
  have eqn {A} {x y : X A} {a} (e : G.Edge a x y) (m) :
      i.app y (act e m) = N.act e (i.app x m) := hact e m
  have mul {A} {x y z : X A} {a b c} (e : G.Edge a x y) (f : G.Edge b y z) (g : G.Edge c x z)
      (eq : G.comp a b (e.link f) = c) (m) :
      act f (act e m) = act g m := h.injective z (by rw [eqn, eqn, eqn, N.act_act e f g eq])
  have unit {A} (x : X A) (m) : act (G.edge_id x) m = m := h.injective x (by rw [eqn, N.act_id])
  refine ⟨⟨M, act, ?_, mul, ?_⟩, ⟨i, eqn⟩, h⟩
  · intro A x y a e
    exact ⟨Function.LeftInverse.injective (g := act e.inv) (fun m => by
      rw [mul e e.inv (G.edge_id x) (by simp [e.src]), unit]),
      fun m => ⟨act e.inv m, by rw [mul e.inv e (G.edge_id y) (by simp [e.tgt]), unit]⟩⟩
  · intro A B x y x' y' a a' φ e e' hx hy he m
    apply h.injective y'
    rw [eqn, i.naturality, i.naturality, eqn, N.map_act φ e e' hx hy he]

lemma exists_kernel (hp : QC.Surjective p.hom) (hn : N.val.IsBundle) (hpr : P.val.IsBundle) :
    ∃ (M : EQC G) (i : M ⟶ N), BShort i p := by
  obtain ⟨_, _, h⟩ := hp.exists_appSEPair hpr
  obtain ⟨M, i, hi⟩ := kernel_of_appSEPair h
  exact ⟨M, i, hi.bShort_left hn hpr⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_cokernel (M N : Bund G) (i : M.obj ⟶ N.obj)
    (hi : QC.Surjective (dualMap M N i).hom) :
    ∃ (P : EQC G) (p : N.obj ⟶ P), BShort i p := by
  obtain ⟨K, j, h⟩ := exists_kernel hi N.dual.property M.dual.property
  refine ⟨_, (bidualIso N).hom ≫ dualMap ⟨K, h.left⟩ N.dual j,
    h.dual.of_iso (bidualIso M).symm (bidualIso N).symm (.refl _)
      ?_ ?_⟩
  · exact (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2 (bidualIso_natural _ _ _) |>.trans
      (Category.assoc ..))
  · simp [Bund.dual]

namespace BShort

lemma of_app (hm : M.val.IsBundle) (hn : N.val.IsBundle) (hp : P.val.IsBundle)
    (hi : ∀ {A} (x : X A), Function.Injective (i.hom.app x))
    (he : ∀ {A} (x : X A), Function.Exact (i.hom.app x) (p.hom.app x))
    (hs : QC.Surjective p.hom) : BShort i p :=
  ⟨hm, hn, hp, fun x => sePair_module_iff.mpr ⟨hi x, he x, hs x⟩⟩

lemma app_eq_of_comp {M N P Q : EQC G} {a : M ⟶ N} {b : N ⟶ Q}
    {c : M ⟶ P} {d : P ⟶ Q} (h : a ≫ b = c ≫ d) {A} (x : X A) (m) :
    b.hom.app x (a.hom.app x m) = d.hom.app x (c.hom.app x m) :=
  congrArg (fun f => f.hom.app x m) h

/-- Kernels for a composite of two surjections. -/
lemma kernels {K L : EQC G} {j : L ⟶ P} {q : P ⟶ Q} {k : K ⟶ N}
    (h : BShort i p) (h' : BShort j q) (hc : BShort k (p ≫ q)) :
    ∃ (a : M ⟶ K) (b : K ⟶ L), BShort a b ∧ a ≫ k = i ∧ b ≫ j = k ≫ p := by
  obtain ⟨a, ea⟩ := hc.exists_lift i (by rw [← Category.assoc, h.zero, Limits.zero_comp])
  obtain ⟨b, eb⟩ := h'.exists_lift (k ≫ p) (by rw [Category.assoc, hc.zero])
  subst i
  refine ⟨a, b, of_app h.left hc.left h'.left ?_ ?_ ?_, rfl, eb⟩
  · exact fun x _ _ e => h.injective x (congrArg (k.hom.app x) e)
  · intro A x v
    rw [← (h'.injective x).eq_iff, QC.Hom.app_zero, app_eq_of_comp eb, h.exact]
    simp [Set.mem_range, (hc.injective x).eq_iff]
  · intro A x v
    obtain ⟨n, e⟩ := h.surjective x (j.hom.app x v)
    have : q.hom.app x (p.hom.app x n) = 0 := by rw [h'.exact]; exact ⟨v, e.symm⟩
    obtain ⟨w, rfl⟩ := (hc.exact x n).mp this
    exact ⟨w, h'.injective x ((app_eq_of_comp eb x w).trans e)⟩

/-- Two filtrations, with one subobject contained in the other. -/
lemma factor {K : EQC G} {j : K ⟶ N} {q : N ⟶ Q}
    (h : BShort i p) (h' : BShort j q) (e : i ≫ q = 0) :
    ∃ (L : EQC G) (a : M ⟶ K) (b : K ⟶ L) (c : L ⟶ P) (d : P ⟶ Q),
      BShort a b ∧ BShort c d ∧ a ≫ j = i ∧ b ≫ c = j ≫ p ∧ p ≫ d = q := by
  obtain ⟨d, rfl⟩ := h.exists_desc q e
  obtain ⟨L, c, hc⟩ := exists_kernel (QC.Surjective.of_comp (f := p.hom) (g := d.hom)
    h'.surjective) h.right h'.right
  obtain ⟨a,b,ha,e₁,e₂⟩ := h.kernels hc h'
  exact ⟨L,a,b,c,d,ha,hc,e₁,e₂,rfl⟩

lemma surj_comp {K : EQC G} {j : K ⟶ P} {q : P ⟶ Q}
    (h : BShort i p) (h' : BShort j q) :
    ∃ (L : EQC G) (a : L ⟶ N) (b : M ⟶ L) (c : L ⟶ K),
      BShort a (p ≫ q) ∧ BShort b c ∧ b ≫ a = i ∧ c ≫ j = a ≫ p := by
  obtain ⟨L,a,ha⟩ := exists_kernel (p := p ≫ q) (h.surjective.comp h'.surjective) h.mid h'.right
  obtain ⟨b,c,hb,e₁,e₂⟩ := h.kernels h' ha
  exact ⟨L,a,b,c,ha,hb,e₁,e₂⟩

end BShort

end OAI.NumberTheory.Langlands.AG.EQC
