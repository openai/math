module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Red
public import OAI.NumberTheory.EllipticRank.Oracle.Context

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {I : Obj} {a b : I → z.sig.Wire}

def Framed (a : I → z.sig.Wire) := IsInternal (fun i => (a i).val)

theorem Framed.pack (ha : Framed a) :
    ∃ (w : I ⟶ᵢ z.shapes) (h : ∀ i, z.G.Mod (z.vol (w i))),
      a = (fun i => ⟨w i,h i⟩) := by
  obtain ⟨w,e⟩ := ha
  exact ⟨w,fun i => congrFun e i ▸ (a i).property,
    funext fun i => Subtype.ext (congrFun e i)⟩

theorem local_frame [Testable I] (ha : Legal a) : Framed a :=
  (show Legal (fun i => (a i).val) by legal).internal

theorem Framed.legal (ha : Framed a) : Legal a := by
  exact legal_fun fun _ _ hr => (plot_internal _).mpr (ha.comp hr.internal)

theorem Framed.pull (ha : Framed a) {J : Obj} {g : J → I} (hg : IsInternal g) :
    Framed (fun j => a (g j)) :=
  IsInternal.comp ha hg

theorem Framed.prod (ha : Framed a) (hb : Framed b) :
    Framed (fun i => prod (a i) (b i)) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hb.pack
  unfold Framed
  is_internal

/-- Internal plan data over domain not necessarily short.
(Use over `Framed` wires.) -/
structure Wide (E : ∀ i, Plan (a i)) : Prop where
  g : IsInternal (fun i => (E i).g)
  x : Boxed (fun i => (E i).x)

variable {E : ∀ i, Plan (a i)} {F : ∀ i, Plan (b i)}

theorem local_wide [Testable I] (ha : Legal a) (h : Legal E) : Wide E :=
  ⟨Legal.internal (by legal), Legal.isBoxed (by legal)⟩

namespace Wide

theorem pull (h : Wide E) {J : Obj} {g : J → I} (hg : IsInternal g) :
    Wide (fun j => E (g j)) :=
  ⟨h.g.comp hg,h.x.pull hg⟩

theorem unwrap (h : Wide E) :
    ∃ (g : I ⟶ᵢ HFinset (claims (abc z))) (x : ISections (fun i => exprs (socket (a i))))
      (d : IsInternal (fun i => exprs (socket (a i)))) (u : ∀ i, (stock z).Ok (g i))
      (v : ∀ i, (stock z).Good (d.sec x i)),
      E = fun i => ⟨g i, d.sec x i,u i,v i⟩ := by
  obtain ⟨g,f⟩ := h.g
  obtain ⟨x,d,r⟩ := h.x.sections
  refine ⟨g,x,d,fun i => (congrFun f i) ▸ (E i).ok,fun i => (congrFun r i) ▸ (E i).good,?_⟩
  exact funext fun i => Card.ext (congrFun f i) (congrFun r i)

theorem legal (ha : Legal a) (h : Wide E) : Legal E := by
  obtain ⟨g, x, d, u, v, rfl⟩ := h.unwrap
  have hx : Legal (fun i => d.sec x i) := h.x.legal
  legal

abbrev sends {w v : z.sig.Wire} (f : z.sig.Arr w v) (x : Expr (socket w)) : Expr (socket v) :=
  (patch f).map x

theorem send (ha : Framed a) (hb : Framed b) {f : ∀ i, z.sig.Arr (a i) (b i)}
    {x : ∀ i, Expr (socket (a i))} (hx : Boxed x) (hf : Boxed f) :
    Boxed (fun i => sends (f i) (x i)) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hb.pack
  obtain ⟨_,_,rfl⟩ := hx.sections
  obtain ⟨_,_,rfl⟩ := hf.sections
  unfold Boxed sends; is_internal

theorem map (ha : Framed a) (hb : Framed b) (h : Wide E)
    {f : ∀ i, z.sig.Arr (a i) (b i)} (hf : Boxed f) :
    Wide (fun i => (E i).map (f i)) :=
  ⟨h.g,send ha hb h.x hf⟩

theorem enter_guard {g : I → Guard (abc z)} (hg : IsInternal g)
    {k : I → Socket (abc z)} (hk : IsInternal k) :
    IsInternal (fun i => plug (k i) ▷ g i) := by
  obtain ⟨_,rfl⟩ := hg
  obtain ⟨_,rfl⟩ := hk
  is_internal

private theorem both_guard {g k : I → Guard (abc z)} (hg : IsInternal g) (hk : IsInternal k) :
    IsInternal (fun i => g i ⊔ k i) := by
  obtain ⟨_,rfl⟩ := hg
  obtain ⟨_,rfl⟩ := hk
  is_internal

variable (ha : Framed a)
include ha

theorem enter {x : ∀ i, Expr (socket (a i))} (hx : Boxed x)
    {k : I → Socket (abc z)} (hk : IsInternal k) :
    Boxed (fun i => plug (k i) ⋆ₑ x i) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hx.sections
  obtain ⟨_,rfl⟩ := hk
  unfold Boxed; is_internal

private theorem addExpr {x y : ∀ i, Expr (socket (a i))} (hx : Boxed x) (hy : Boxed y) :
    Boxed (fun i => x i + y i) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hx.sections
  obtain ⟨_,_,rfl⟩ := hy.sections
  unfold Boxed; is_internal

theorem pair (hb : Framed b) (h : Wide E) (k : Wide F) : Wide (fun i => (E i).pair (F i)) := by
  have l : IsInternal (fun _ : I => L (abc z)) := by is_internal
  have r : IsInternal (fun _ : I => R (abc z)) := by is_internal
  refine ⟨both_guard (enter_guard h.g l) (enter_guard k.g r),?_⟩
  have c := ha.prod hb
  refine addExpr c (send ha c (enter ha h.x l) (f := fun _ => inl _ _) ?_)
    (send hb c (enter hb k.x r) (f := fun _ => inr _ _) ?_)
  all_goals
    obtain ⟨_,_,rfl⟩ := ha.pack
    obtain ⟨_,_,rfl⟩ := hb.pack
    unfold Boxed
    is_internal

private theorem eye {x : ∀ i, Expr (socket (a i))} (hx : Boxed x)
    {d : I → ℝˢ} (hd : IsInternal d) :
    IsInternal (fun i => ({see (seeAll _) (d i) (x i)} : Guard (abc z))) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hx.sections
  obtain ⟨_,rfl⟩ := hd
  is_internal

theorem ker (hb : Framed b) (h : Wide E) {f : ∀ i, z.sig.Arr (a i) (b i)} (hf : Boxed f) :
    Wide (fun i => (E i).ker (f i)) :=
  ⟨both_guard h.g (eye hb (send ha hb h.x hf) (d := fun _ => 0) (by is_internal)),h.x⟩

theorem lockup (h : Wide E) : IsInternal (fun i => (E i).lockup) :=
  both_guard h.g (eye ha h.x (d := fun _ => 0) (by is_internal))

theorem lost (h : Wide E) {d : I → Tick z.G} (hd : IsInternal (fun i => -(d i).val)) :
    Wide (fun i => (E i).lost (d i)) :=
  ⟨both_guard h.g (eye ha h.x hd),h.x⟩
