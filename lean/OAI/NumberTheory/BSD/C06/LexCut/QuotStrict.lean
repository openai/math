module
public import OAI.NumberTheory.BSD.C06.LexCut.Basic
public import OAI.NumberTheory.BSD.C06.LexCut.Short
public import OAI.NumberTheory.BSD.C06.Lex.Basic

/-!
# Pointwise calculus of short sequences

If a sequence is short, at any bundle where its first term is acyclic,
it evaluates to a short exact sequence.

The pointwise quotient maps associated with a cut are always defined.
If the cut is acyclic at a bundle, sequences starting there are sent to
left exact sequences. If it is exact, the pointwise quotient is itself
a left exact functor, `X.quotStrict`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR
open AG

variable {S : LexChart} {C : Stage} {F G H : LexMod S C}

namespace Cut

@[simp] theorem top_acyclic (U : VB S.X) :
    (⊤ : F.Cut).Acyclic U ↔ F.Acyclic U := F.topSubIso.acyclic_iff

@[simp] theorem top_exact : (⊤ : F.Cut).Exact ↔ F.Exact := F.topSubIso.exact_iff

@[simp] theorem bot_acyclic (U : VB S.X) : (⊥ : F.Cut).Acyclic U := by
  constructor
  intro V W f g s
  have h := (⊥ : F.Cut).sub.hom_ses s
  exact ⟨h.injective, h.exact, fun _ => ⟨0, (F.bot_sub_subsingleton _).allEq _ _⟩⟩

@[simp] theorem bot_exact : (⊥ : F.Cut).Exact := fun U => bot_acyclic U

variable {X Y : F.Cut}

theorem comap_incl_acyclic (h : X ≤ Y) {U : VB S.X} :
    (Y.incl.comap X).Acyclic U ↔ X.Acyclic U := (X.inclusionIso Y h).acyclic_iff.symm

theorem comap_incl_exact (h : X ≤ Y) :
    (Y.incl.comap X).Exact ↔ X.Exact := (X.inclusionIso Y h).exact_iff.symm

end Cut

namespace Iso

variable (e : F.Iso G)

@[simp] theorem cut_acyclic (X : F.Cut) (U : VB S.X) :
    (e.cut X).Acyclic U ↔ X.Acyclic U := (e.sub X _ rfl).acyclic_iff.symm

@[simp] theorem cut_exact (X : F.Cut) :
    (e.cut X).Exact ↔ X.Exact := (e.sub X _ rfl).exact_iff.symm

end Iso

section left

variable {p : F.Hom G} {q : G.Hom H}

/-- If the sequence is pointwise left exact and F acyclic at U,
pointwise range pulls back along an SES embedding of U. -/
theorem comap_range_ses_of_lex (h : ∀ U, (p.app U).LExact (q.app U))
    (U V : S.Obj) (ha : F.Acyclic U.vb)
    {B : VB S.X} {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ B}
    (s : VB.SES f g) :
    (H.map U V f).comap (q.app V).range = (q.app U).range := by
  apply le_antisymm _ (q.le_comap_range U V f)
  let W : S.Obj := .ofVB B
  have hF := ha.map_ses U V W s
  have hG := G.map_ses U V W s
  have hH := H.map_ses U V W s
  intro z hz
  obtain ⟨y,hy⟩ := Obj.Hom.mem_range.mp (Obj.Hom.mem_comap.mp hz)
  have hy' : q.app W (G.map V W g y) = 0 := by
    rw [q.naturality_apply, hy, hH.exact.apply_eq_zero]
  obtain ⟨x,hx⟩ := (h W).exact.exists_eq hy'
  obtain ⟨x,rfl⟩ := hF.surjective x
  have hy'' : G.map V W g (y - p.app V x) = 0 := by
    rw [_root_.map_sub, ← p.naturality_apply, hx, sub_self]
  obtain ⟨y',hy'⟩ := hG.exact.exists_eq hy''
  refine Obj.Hom.mem_range.mpr ⟨y', hH.injective ?_⟩
  rw [← q.naturality_apply, hy', _root_.map_sub, (h V).exact.apply_eq_zero, sub_zero, hy]

/-- Converse assuming G acyclic. -/
theorem acyclic_of_lex_of_range
    (h : ∀ U, (p.app U).LExact (q.app U)) (U : S.Obj) (ha : G.Acyclic U.vb)
    (hl : ∀ (V : S.Obj) {W : VB S.X} {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W},
      VB.SES f g → (H.map U V f).comap (q.app V).range ≤ (q.app U).range) :
    F.Acyclic U.vb := by
  constructor
  intro B D f g s
  have hF := F.hom_ses s
  refine ⟨hF.injective, hF.exact, fun x => ?_⟩
  let V : S.Obj := .ofVB B
  let W : S.Obj := .ofVB D
  have hG := ha.map_ses U V W s
  have hH := H.map_ses U V W s
  obtain ⟨y,hy⟩ := hG.surjective (p.app W x)
  have hy' : H.map V W g (q.app V y) = 0 := by
    rw [← q.naturality_apply, hy, (h W).exact.apply_eq_zero]
  obtain ⟨z,hz⟩ := hH.exact.exists_eq hy'
  obtain ⟨u,hu⟩ := Obj.Hom.mem_range.mp
    (hl V s (Obj.Hom.mem_range.mpr ⟨y,hz.symm⟩))
  have hu' : q.app V (y - G.map U V f u) = 0 := by
    rw [_root_.map_sub, q.naturality_apply, hu, hz, sub_self]
  obtain ⟨x',hx'⟩ := (h V).exact.exists_eq hu'
  refine ⟨x', (h W).injective ?_⟩
  change p.app W (F.map V W g x') = _
  rw [p.naturality_apply, hx', _root_.map_sub, hG.exact.apply_eq_zero, sub_zero, hy]

theorem acyclic_of_lex_of_surjective
    (h : ∀ U, (p.app U).LExact (q.app U)) (U : S.Obj) (ha : G.Acyclic U.vb)
    (hs : Function.Surjective (q.app U)) : F.Acyclic U.vb := by
  apply acyclic_of_lex_of_range h U ha
  intros; rw [Obj.Hom.range_eq_top.mpr hs]; exact le_top

end left

namespace Hom

variable (q : G.Hom H)

theorem lex_ker (U : S.Obj) : (q.ker.incl.app U).LExact (q.app U) :=
  (q.app U).lexact_ker

theorem comap_range_ses (U V : S.Obj) (ha : q.ker.Acyclic U.vb)
    {B : VB S.X} {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ B}
    (s : VB.SES f g) :
    (H.map U V f).comap (q.app V).range = (q.app U).range :=
  comap_range_ses_of_lex q.lex_ker U V ha s

theorem ker_acyclic_of_surjective (U : S.Obj) (ha : G.Acyclic U.vb)
    (hs : Function.Surjective (q.app U)) : q.ker.Acyclic U.vb :=
  acyclic_of_lex_of_surjective q.lex_ker U ha hs

theorem ker_acyclic_of_image [C.Full] (U : S.Obj) (ha : G.Acyclic U.vb)
    (hs : q.image.obj U = (q.app U).range) : q.ker.Acyclic U.vb := by
  apply acyclic_of_lex_of_range q.lex_ker U ha
  intro V W f g s
  rw [← hs, ← q.image.comap_eq_ses U V s]
  exact (H.map U V f).comap_mono (q.le_image_obj V)

end Hom

namespace Short

variable {p : F.Hom G} {q : G.Hom H}

/-- Lifting surjectivity locally and then correcting along the first term. -/
theorem app (h : Short p q) (U : S.Obj) (ha : F.Acyclic U.vb) :
    (p.app U).Short (q.app U) := by
  refine ⟨(h.lex U).injective, (h.lex U).exact, ?_⟩
  obtain ⟨V,W,f,g,s,lift⟩ := h.local_surj U
  intro z
  apply Obj.Hom.mem_range.mp
  rw [← comap_range_ses_of_lex h.lex U V ha s]
  exact lift ((H.map U V f).range_mem z)

/-- Criterion for acyclicity of the first term at bundles acyclic for the middle. -/
theorem acyclic_iff (h : Short p q) (U : S.Obj) (ha : G.Acyclic U.vb) :
    F.Acyclic U.vb ↔ Function.Surjective (q.app U) :=
  ⟨fun a => (h.app U a).surjective, acyclic_of_lex_of_surjective h.lex U ha⟩

/-- Local surjectivity gives cancellation. -/
theorem cancel {K : LexMod S C} (h : Short p q) {r s : H.Hom K} (e : r.comp q = s.comp q) :
    r = s := by
  refine Hom.ext fun U => Obj.Hom.ext fun z => ?_
  obtain ⟨V,W,f,g,t,lift⟩ := h.local_surj U
  obtain ⟨y,hy⟩ := Obj.Hom.mem_range.mp (lift ((H.map U V f).range_mem z))
  apply (K.map_ses U V W t).injective
  rw [← r.naturality_apply, ← s.naturality_apply, ← hy]
  exact congrArg (fun u : G.Hom K => u.app V y) e

theorem image_eq_top [C.Full] (h : Short p q) : q.image = ⊤ := by
  apply top_unique
  intro U z _
  obtain ⟨V,W,f,g,t,lift⟩ := h.local_surj U
  rw [← q.image.comap_eq_ses U V t]
  exact q.le_image_obj V (lift ((H.map U V f).range_mem z))

/-- Acyclicity passes to the quotient if the first term is exact. -/
theorem acyclic_of_exact (h : Short p q) (hF : F.Exact) {U : VB S.X}
    (hG : G.Acyclic U) : H.Acyclic U :=
  hG.of_surjective q (fun U => (h.app (.ofVB U) (hF U)).surjective)

theorem exact_of_exact (h : Short p q) (hF : F.Exact) (hG : G.Exact) : H.Exact :=
  fun U => h.acyclic_of_exact hF (hG U)

end Short

namespace Cut

variable (X : F.Cut)

/-- Pointwise quotient action on maps. -/
def qmap (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (X.obj U).quot ⟶ₒ (X.obj V).quot :=
  (F.map U V f).quotMap _ _ (X.map_le U V f)

@[simp] theorem qmap_proj (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) (x : F.obj U) :
    X.qmap U V f ((X.obj U).proj x) = (X.obj V).proj (F.map U V f x) := rfl

@[simp] theorem qmap_id (U : S.Obj) : X.qmap U U U.vb.id = (X.obj U).quot.id := by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (X.obj U).proj_surjective x
  rw [qmap_proj, map_id, Obj.id_apply, Obj.id_apply]

theorem qmap_comp (U V W : S.Obj) (g : V.vb ⟶ᵥ W.vb) (f : U.vb ⟶ᵥ V.vb) :
    X.qmap U W (g.comp f) = X.qmap V W g ∘ₒ X.qmap U V f := by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (X.obj U).proj_surjective x
  rw [Obj.Hom.comp_apply, qmap_proj, qmap_proj, qmap_proj, F.map_comp U V W]
  rfl

@[simp] theorem qmap_add (U V : S.Obj) (f g : U.vb ⟶ᵥ V.vb) :
    X.qmap U V (f + g) = X.qmap U V f + X.qmap U V g := by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (X.obj U).proj_surjective x
  simp

theorem qmap_injective (U V : S.Obj) {W : VB S.X} {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W}
    (s : VB.SES f g) : Function.Injective (X.qmap U V f) := by
  apply Obj.Hom.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  obtain ⟨x,rfl⟩ := (X.obj U).proj_surjective x
  rw [Obj.Hom.mem_ker, qmap_proj, Obj.Cut.proj_eq_zero] at hx
  rw [Obj.Cut.mem_bot, Obj.Cut.proj_eq_zero, ← X.comap_eq_ses U V s]
  exact hx

theorem qmap_ses (U V W : S.Obj) {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb}
    (ha : X.Acyclic U.vb) (s : VB.SES f g) :
    (X.qmap U V f).LExact (X.qmap V W g) := by
  have e := F.map_ses U V W s
  refine ⟨X.qmap_injective U V s, Obj.Hom.exact_iff.mpr fun y => ?_⟩
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := (X.obj U).proj_surjective x
    rw [qmap_proj, qmap_proj, e.exact.apply_eq_zero, _root_.map_zero]
  · obtain ⟨y,rfl⟩ := (X.obj V).proj_surjective y
    rw [qmap_proj, Obj.Cut.proj_eq_zero]
    intro hy
    obtain ⟨z,hz⟩ := (ha.map_ses U V W s).surjective ⟨_,hy⟩
    have hz' : F.map V W g z.1 = F.map V W g y :=
      congrArg (X.obj W).incl hz
    have hy' : F.map V W g (y - z.1) = 0 := by rw [_root_.map_sub, hz', sub_self]
    obtain ⟨x,hx⟩ := e.exact.exists_eq hy'
    refine ⟨(X.obj U).proj x, ?_⟩
    rw [qmap_proj, hx, _root_.map_sub, ((X.obj V).proj_eq_zero _).mpr z.2, sub_zero]

/-- Strict quotient by an exact cut. -/
@[implicit_reducible] def quotStrict (h : X.Exact) : LexMod S C where
  obj U := (X.obj U).quot
  map := X.qmap
  map_id := X.qmap_id
  map_comp := X.qmap_comp
  map_add := X.qmap_add
  map_ses U V W _ _ := X.qmap_ses U V W (h _)

variable (h : X.Exact)

theorem quotStrict_obj (U : S.Obj) : (X.quotStrict h).obj U = (X.obj U).quot := rfl
theorem quotStrict_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (X.quotStrict h).map U V f = X.qmap U V f := rfl

def projStrict (h : X.Exact) : F.Hom (X.quotStrict h) where
  app U := (X.obj U).proj
  naturality _ _ _ := rfl

theorem projStrict_app (U : S.Obj) : (X.projStrict h).app U = (X.obj U).proj := rfl

theorem short_strict : Short X.incl (X.projStrict h) :=
  Short.of_pointwise (fun U => (X.obj U).short)

theorem hasQuot_of_exact (h : X.Exact) : X.HasQuot :=
  ⟨_,_,X.short_strict h⟩

theorem quotStrict_exact (hF : F.Exact) : (X.quotStrict h).Exact :=
  (X.short_strict h).exact_of_exact h hF

end Cut

namespace Hom

variable (p : F.Hom G) (X : F.Cut) (hX : X.Exact)

/-- Descend a map to a strict quotient. -/
def descendStrict (hX : X.Exact) (h : X ≤ p.ker) :
    (X.quotStrict hX).Hom G where
  app U := (p.app U).descend _ (h U)
  naturality U V f := by
    refine Obj.Hom.ext fun x => ?_
    obtain ⟨x,rfl⟩ := (X.obj U).proj_surjective x
    exact p.naturality_apply U V f x

@[simp] theorem descendStrict_proj (h) :
    (p.descendStrict X hX h).comp (X.projStrict hX) = p := rfl

variable (Y : G.Cut) (hY : Y.Exact)

def quotStrictMap (X : F.Cut) (Y : G.Cut) (hX : X.Exact) (hY : Y.Exact)
    (h : X ≤ p.comap Y) : (X.quotStrict hX).Hom (Y.quotStrict hY) :=
  ((Y.projStrict hY).comp p).descendStrict X hX (fun U _ hx =>
    ((Y.obj U).proj_eq_zero _).mpr (h U hx))

@[simp] theorem quotStrictMap_proj (h) :
    (p.quotStrictMap X Y hX hY h).comp (X.projStrict hX) =
    (Y.projStrict hY).comp p := rfl

theorem quotStrictMap_app (h) (U : S.Obj) :
    (p.quotStrictMap X Y hX hY h).app U =
    (p.app U).quotMap _ _ (le_comap_iff.mp h U) := rfl

/-- Identify the strict quotient with the target of a pointwise surjection. -/
def quotStrictIso (hp : ∀ U, Function.Surjective (p.app U)) (h : p.ker = X) :
    (X.quotStrict hX).Iso G where
  app U := (p.app U).quotIso (hp U) (congrArg (·.obj U) h)
  naturality := (p.descendStrict X hX h.ge).naturality

@[simp] theorem quotStrictIso_proj (hp h) :
    (p.quotStrictIso X hX hp h).hom.comp (X.projStrict hX) = p := rfl

end Hom

namespace Cut.HasQuot

variable {X : F.Cut}

theorem ker_proj (h : X.HasQuot) : X.proj.ker = X :=
  h.short.range.symm.trans X.range_incl

/-- Identify a quotient value at any acyclic bundle for the cut. -/
def quotObj (h : X.HasQuot) (U : S.Obj) (ha : X.Acyclic U.vb) :
    (X.obj U).quot ≅ₒ X.quot.obj U :=
  (X.proj.app U).quotIso (h.short.app U ha).surjective
    (congrArg (·.obj U) h.ker_proj)

@[simp] theorem quotObj_proj (h : X.HasQuot) (U : S.Obj) (ha : X.Acyclic U.vb)
    (x : F.obj U) :
    h.quotObj U ha ((X.obj U).proj x) = X.proj.app U x := rfl

theorem quotObj_nat (h : X.HasQuot) (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb)
    (ha : X.Acyclic U.vb) (hb : X.Acyclic V.vb) :
    (h.quotObj V hb).hom ∘ₒ X.qmap U V f =
    X.quot.map U V f ∘ₒ (h.quotObj U ha).hom := by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (X.obj U).proj_surjective x
  exact X.proj.naturality_apply U V f x

end Cut.HasQuot

namespace Cut

variable (X : F.Cut)

def quotStrictIso (h : X.Exact) : (X.quotStrict h).Iso X.quot :=
  let hq := X.hasQuot_of_exact h
  X.proj.quotStrictIso X h (fun U => (hq.short.app U (h _)).surjective) hq.ker_proj

@[simp] theorem quotStrictIso_proj (h : X.Exact) :
    (X.quotStrictIso h).hom.comp (X.projStrict h) = X.proj := rfl

end Cut
end OAI.NumberTheory.BSD.LexMod
