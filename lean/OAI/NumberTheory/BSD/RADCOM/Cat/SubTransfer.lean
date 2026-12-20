module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Transferring Reg, Coker along an embedding

To equip C with subobjects, given embedding F : C → D, just give
for each object X and cut U on F(X) a new label Y in C together with
an inclusion arrow F(Y) → F(X) modeling U.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Arr Ob

variable {C D : Sheet} (F : C.Map D)

structure SubData where
  sub : C.Ob → D.Cut → C.Ob
  incl : C.Ob → D.Cut → D.Arr
  on_incl {X U} : U ≤ (F.ob X).full → incl X U :ₒ F.ob (sub X U) ⟶ F.ob X
  mono_incl {X U} : U ≤ (F.ob X).full → (incl X U).Mono
  im_incl {X U} : U ≤ (F.ob X).full → (incl X U).im = U

structure QuotData where
  quot : C.Ob → D.Cut → C.Ob
  proj : C.Ob → D.Cut → D.Arr
  on_proj {X U} : U ≤ (F.ob X).full → proj X U :ₒ F.ob X ⟶ F.ob (quot X U)
  epi_proj {X U} : U ≤ (F.ob X).full → (proj X U).Epi
  ker_proj {X U} : U ≤ (F.ob X).full → (proj X U).ker = U

def SubData.ofStrict [D.Reg] (s : C.Ob → D.Cut → C.Ob)
    (h : ∀ X U, U ≤ (F.ob X).full → F.ob (s X U) = (F.ob X).sub U) :
    F.SubData where
  sub := s
  incl X U := (F.ob X).incl U
  on_incl hu := (h _ _ hu).symm ▸ incl_on ..
  mono_incl _ := Ob.mono_incl ..
  im_incl hu := Ob.im_incl hu

def QuotData.ofStrict [D.Coker] (q : C.Ob → D.Cut → C.Ob)
    (h : ∀ X U, U ≤ (F.ob X).full → F.ob (q X U) = (F.ob X).quot U) :
    F.QuotData where
  quot := q
  proj X U := (F.ob X).proj U
  on_proj hu := (h _ _ hu).symm ▸ proj_on ..
  epi_proj _ := Ob.epi_proj ..
  ker_proj hu := Ob.ker_proj hu

theorem exists_normal_subData [D.Reg] [F.EssSurj] :
    ∃ d : F.SubData, ∀ X, d.sub X (F.ob X).full = X ∧
      d.incl X (F.ob X).full = (F.ob X).id := by
  have h (X : C.Ob) (U : D.Cut) : ∃ Y i,
      (U ≤ (F.ob X).full →
        (i :ₒ F.ob Y ⟶ F.ob X) ∧ i.Mono ∧ i.im = U) ∧
      (U = (F.ob X).full → Y = X ∧ i = (F.ob X).id) := by

    by_cases e : U = (F.ob X).full
    · subst U
      exact ⟨X, (F.ob X).id, fun _ => ⟨by wt, by wt, im_id _⟩, fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨l,hl⟩ := EssSurj.ess_surj (F := F) ((F.ob X).sub U)
    have hi := l.iso_on
    have hh := l.isIso
    refine ⟨l.src, (F.ob X).incl U ⊚ l.iso, fun hu => ⟨by wt, by wt,
      (hh.epi.im_comp (by wt)).trans (im_incl hu)⟩, fun e' => (e e').elim⟩
  choose s i h using h
  exact ⟨⟨s,i, fun hu => ((h _ _).1 hu).1, fun hu => ((h _ _).1 hu).2.1,
    fun hu => ((h _ _).1 hu).2.2⟩, fun X => (h X _).2 rfl⟩

theorem exists_normal_quotData [D.Coker] [F.EssSurj] :
    ∃ d : F.QuotData, ∀ X, d.quot X ⊥ = X ∧ d.proj X ⊥ = (F.ob X).id := by
  have h (X : C.Ob) (U : D.Cut) : ∃ Y i,
      (U ≤ (F.ob X).full →
        (i :ₒ F.ob X ⟶ F.ob Y) ∧ i.Epi ∧ i.ker = U) ∧
      (U = ⊥ → Y = X ∧ i = (F.ob X).id) := by
    by_cases e : U = ⊥
    · subst U
      exact ⟨X, (F.ob X).id, fun _ => ⟨by wt, by wt, ker_id _⟩, fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨l,hl⟩ := EssSurj.ess_surj (F := F) ((F.ob X).quot U)
    have hi := l.iso_on
    have hh := l.isIso
    refine ⟨l.src, l.iso.inv ⊚ (F.ob X).proj U, fun hu => ⟨by wt, by wt,
      (hh.inv.mono.ker_comp (by wt)).trans (ker_proj hu)⟩, fun e' => (e e').elim⟩
  choose s i h using h
  exact ⟨⟨s,i, fun hu => ((h _ _).1 hu).1, fun hu => ((h _ _).1 hu).2.1,
    fun hu => ((h _ _).1 hu).2.2⟩, fun X => (h X _).2 rfl⟩

section Aux
-- Small private facts here to keep imports light.
variable [F.PP] [F.Total]

private theorem leFull {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    F.cut U ≤ (F.ob X).full := by
  change PP.cut (F := F) U ≤ _
  rw [← PP.full X (F.dom_all _), ← sup_eq_right, ← PP.sup, sup_of_le_right hu]

private theorem injCut [F.Reflects] {X : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ X.full) (e : F.cut U = F.cut V) : U = V :=
  le_antisymm (Reflects.le_of (F.dom_all _) hu hv e.le)
    (Reflects.le_of (F.dom_all _) hv hu e.ge)

private theorem imCut (f : C.Arr) : F.cut f.im = (F.arr f).im := by
  unfold cut Arr.im
  rw [PP.map f _ (F.dom_all _) (F.dom_all _) le_rfl, PP.full _ (F.dom_all _), F.src_arr]

private theorem kerCut (f : C.Arr) : F.cut f.ker = (F.arr f).ker := by
  unfold cut Arr.ker
  rw [PP.comap f _ (F.dom_all _) (F.dom_all _) bot_le, PP.bot]

end Aux

variable {F} [F.PP] [F.Total] [F.Reflects] [F.Full]

namespace SubData

variable (d : F.SubData)

theorem exists_incl {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    ∃ f : C.Arr, (f :ₒ d.sub X (F.cut U) ⟶ X) ∧ F.arr f = d.incl X (F.cut U) ∧
      f.Mono ∧ f.im = U := by
  have hv := leFull F hu
  obtain ⟨f,hf,e⟩ := Full.surj _ _ (F.dom_all _) (F.dom_all _) _ (d.on_incl hv)
  refine ⟨f,hf,e,injCut F (f.ker_le_full) bot_le ?_,injCut F (by wt) hu ?_⟩
  · rw [kerCut, e, (d.mono_incl hv).ker]
    exact PP.bot.symm
  · rw [imCut, e, d.im_incl hv]

@[instance_reducible] def reg : C.Reg where
  incl _ _ hu := (d.exists_incl hu).choose
  incl_tgt _ _ hu := (d.exists_incl hu).choose_spec.1.tgt
  incl_mono _ _ hu := (d.exists_incl hu).choose_spec.2.2.1
  incl_im _ _ hu := (d.exists_incl hu).choose_spec.2.2.2

theorem sub_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.reg; X.sub U = d.sub X (F.cut U) :=
  ((d.exists_incl inf_le_right).choose_spec.1.src).trans
    (congrArg (fun W => d.sub X (F.cut W)) (inf_of_le_left hu))

theorem incl_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.reg; F.arr (X.incl U) = d.incl X (F.cut U) :=
  ((d.exists_incl inf_le_right).choose_spec.2.1).trans
    (congrArg (fun W => d.incl X (F.cut W)) (inf_of_le_left hu))

theorem strictSub [D.Reg]
    (h : ∀ X V, V ≤ (F.ob X).full → d.incl X V = (F.ob X).incl V) :
    letI := d.reg; F.StrictSub := by
  let := d.reg
  exact ⟨fun _ _ _ _ hu => (d.incl_eq hu).trans (h _ _ (leFull F hu))⟩

theorem incl_full [F.Faithful] (X : C.Ob)
    (h : d.sub X (F.ob X).full = X) (g : d.incl X (F.ob X).full = (F.ob X).id) :
    letI := d.reg; X.incl X.full = X.id := by
  let := d.reg
  have he : F.cut X.full = (F.ob X).full := PP.full _ (F.dom_all _)
  have s : X.sub X.full = X := by rw [d.sub_eq le_rfl, he, h]
  exact Faithful.inj (by wt) (F.dom_all _) (F.dom_all _)
    (by rw [d.incl_eq le_rfl, he, g, F.arr_id (F.dom_all _)])

end SubData

namespace QuotData

variable (d : F.QuotData)

theorem exists_proj {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    ∃ f : C.Arr, (f :ₒ X ⟶ d.quot X (F.cut U)) ∧ F.arr f = d.proj X (F.cut U) ∧
      f.Epi ∧ f.ker = U := by
  have hv := leFull F hu
  obtain ⟨f,hf,e⟩ := Full.surj _ _ (F.dom_all _) (F.dom_all _) _ (d.on_proj hv)
  refine ⟨f,hf,e,injCut F (f.im_le_full) le_rfl ?_,injCut F (by wt) hu ?_⟩
  · have epi : (F.arr f).Epi := e.symm ▸ d.epi_proj hv
    rw [imCut, epi.im, F.tgt_arr]
    exact (PP.full _ (F.dom_all _)).symm
  · rw [kerCut, e, d.ker_proj hv]

@[instance_reducible] def coker : C.Coker where
  proj _ _ hu := (d.exists_proj hu).choose
  proj_src _ _ hu := (d.exists_proj hu).choose_spec.1.src
  proj_epi _ _ hu := (d.exists_proj hu).choose_spec.2.2.1
  proj_ker _ _ hu := (d.exists_proj hu).choose_spec.2.2.2

theorem quot_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.coker; X.quot U = d.quot X (F.cut U) :=
  ((d.exists_proj inf_le_right).choose_spec.1.tgt).trans
    (congrArg (fun W => d.quot X (F.cut W)) (inf_of_le_left hu))

theorem proj_eq {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) :
    letI := d.coker; F.arr (X.proj U) = d.proj X (F.cut U) :=
  ((d.exists_proj inf_le_right).choose_spec.2.1).trans
    (congrArg (fun W => d.proj X (F.cut W)) (inf_of_le_left hu))

theorem strictQuot [D.Coker]
    (h : ∀ X V, V ≤ (F.ob X).full → d.proj X V = (F.ob X).proj V) :
    letI := d.coker; F.StrictQuot := by
  let := d.coker
  exact ⟨fun _ _ _ _ hu => (d.proj_eq hu).trans (h _ _ (leFull F hu))⟩

theorem proj_bot [F.Faithful] (X : C.Ob)
    (h : d.quot X ⊥ = X) (g : d.proj X ⊥ = (F.ob X).id) :
    letI := d.coker; X.proj ⊥ = X.id := by
  let := d.coker
  have he : F.cut ⊥ = ⊥ := PP.bot
  have s : X.quot ⊥ = X := by rw [d.quot_eq bot_le, he, h]
  exact Faithful.inj (by wt) (F.dom_all _) (F.dom_all _)
    (by rw [d.proj_eq bot_le, he, g, F.arr_id (F.dom_all _)])

end QuotData

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
