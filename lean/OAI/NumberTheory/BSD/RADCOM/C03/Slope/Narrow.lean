module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Image
import OAI.NumberTheory.BSD.RADCOM.Cat.Cut

/-!
# Wide subcategories

A predicate `P` on objects of an abelian sheet `C` is `Wide` if closed under
the chosen zero, biproducts, kernels and cokernels. (No hypothesis of
saturation under isomorphism.) The full subcategory is `C.narrow P`, a
sheet on the same elements with objects a subtype. Its cut lattice embeds
in the ambient cut lattice; on each fiber these are just the cuts whose
subobject lies in the subcategory, equivalently whose quotient does.

Operations: `widen` from narrow objects/arrows/cuts to ambient;
`narrow` conversely with proof argument. Widen strictly preserves all
constructors definitionally.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr Cut

variable {C : Sheet} [C.Ab]

class Wide (P : C.Ob → Prop) : Prop where
  zero : P 0
  plus {X Y} : P X → P Y → P (X ⊞ Y)
  kernel (f : C.Arr) : P f.src → P f.tgt → P (f.src.sub f.ker)
  cokernel (f : C.Arr) : P f.src → P f.tgt → P (f.tgt.quot f.im)

/-- Predicate on ambient cuts that they are cuts of the subcategory on `P`. -/
structure Cut.Narrow (P : C.Ob → Prop) (U : C.Cut) : Prop where
  out (X : C.Ob) : ¬ P X → U ⊓ X.full = ⊥
  sub {X} : P X → P (X.sub U)

variable {P : C.Ob → Prop} [Wide P]
  {X Y : C.Ob} {U V : C.Cut}

private theorem incl_tgt (X : C.Ob) (U) : (X.incl U).tgt = X := Reg.incl_tgt ..
private theorem proj_src (X : C.Ob) (U) : (X.proj U).src = X := Coker.proj_src ..
private theorem incl_im (X : C.Ob) (U) : (X.incl U).im = U ⊓ X.full := Reg.incl_im ..
private theorem proj_ker (X : C.Ob) (U) : (X.proj U).ker = U ⊓ X.full := Coker.proj_ker ..

private theorem incl_restrict (X : C.Ob) (U) : X.incl (U ⊓ X.full) = X.incl U := by
  unfold Ob.incl
  congr 1
  exact inf_of_le_left inf_le_right

private theorem proj_restrict (X : C.Ob) (U) : X.proj (U ⊓ X.full) = X.proj U := by
  unfold Ob.proj
  congr 1
  exact inf_of_le_left inf_le_right

theorem Wide.sub_iff_quot (p : P X) : P (X.sub U) ↔ P (X.quot U) := by
  constructor <;> intro h
  · have := Wide.cokernel (X.incl U) h (by rwa [incl_tgt])
    rwa [incl_tgt, incl_im, quot, proj_restrict] at this
  · have := Wide.kernel (X.proj U) (by rwa [proj_src]) h
    rwa [proj_src, proj_ker, Ob.sub, incl_restrict] at this

namespace Cut

theorem Narrow.quot (h : U.Narrow P) (p : P X) : P (X.quot U) :=
  (Wide.sub_iff_quot p).mp (h.sub p)

private theorem sub_bot (p : P X) : P (X.sub ⊥) := by
  simpa using Wide.kernel X.id p p

theorem narrow_bot : (⊥ : C.Cut).Narrow P where
  out _ _ := bot_inf_eq _
  sub := sub_bot

private theorem sub_restrict (X : C.Ob) (U) : X.sub (U ⊓ X.full) = X.sub U :=
  congrArg Arr.src (incl_restrict X U)

theorem narrow_iff (p : P X) (hu : U ≤ X.full) : U.Narrow P ↔ P (X.sub U) := by
  refine ⟨fun h => h.sub p, fun h => ⟨?_, ?_⟩⟩
  · exact fun Y hn => inf_full_ne hu (by rintro rfl; contradiction)
  · intro Y q
    by_cases e : X = Y
    · subst Y; exact h
    · rw [← sub_restrict, inf_full_ne hu e]
      exact sub_bot q

theorem narrow_full (p : P X) : X.full.Narrow P :=
  (narrow_iff p le_rfl).mpr (by simpa using Wide.kernel (X.zero X) p p)

theorem narrow_im (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : f.im.Narrow P := by
  rw [narrow_iff pt f.im_le_full, Wide.sub_iff_quot pt]
  exact Wide.cokernel _ ps pt

theorem narrow_ker (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : f.ker.Narrow P :=
  (narrow_iff ps f.ker_le_full).mpr (Wide.kernel _ ps pt)

namespace Narrow

theorem map (h : U.Narrow P) (f : C.Arr) (ps : P f.src) (pt : P f.tgt) :
    (f.map U).Narrow P := by
  have := narrow_im (f ⊚ f.src.incl U) (h.sub ps) pt
  rwa [im_comp, incl_im, map_inf_src] at this

theorem comap (h : U.Narrow P) (f : C.Arr) (ps : P f.src) (pt : P f.tgt) :
    (f.comap U).Narrow P := by
  have := narrow_ker (f.tgt.proj U ⊚ f) ps (h.quot pt)
  rwa [ker_comp (proj_src _ _).symm, proj_ker, comap_inf_tgt] at this

theorem inf (h : U.Narrow P) (k : V.Narrow P) : (U ⊓ V).Narrow P where
  out X hn := by rw [inf_right_comm, h.out _ hn, bot_inf_eq]
  sub {X} p := by
    have ps : P (X.incl U).src := h.sub p
    have pt : P (X.incl U).tgt := by rwa [incl_tgt]
    have := ((k.comap _ ps pt).map _ ps pt).sub p
    rwa [map_comap, incl_im, inf_right_comm, sub_restrict] at this

theorem sup (h : U.Narrow P) (k : V.Narrow P) : (U ⊔ V).Narrow P where
  out X hn := by rw [sup_inf_full_distrib, h.out _ hn, k.out _ hn, sup_idem]
  sub {X} p := by
    have ps : P (X.proj U).src := by rwa [proj_src]
    have pt : P (X.proj U).tgt := h.quot p
    have := ((k.map _ ps pt).comap _ ps pt).sub p
    rwa [comap_map, proj_src, proj_ker, ← sup_inf_full_distrib, sub_restrict] at this

omit [Wide P] in
theorem finite (h : U.Narrow P) :
    ∃ s : Finset (Subtype P), ∀ x ∈ U, ∑ X ∈ s, C.pr X.val x = x := by
  classical
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  refine ⟨s.subtype P, fun x hx => ?_⟩
  rw [Finset.sum_subtype_eq_sum_filter (fun X => C.pr X x), Finset.sum_filter_of_ne, hs x hx]
  intro X _ ne
  by_contra hn
  exact ne <| mem_bot.mp <| (h.out X hn).le (mem_inf.mpr ⟨X.id_mem_of_mem hx, X.id_mem x⟩)

end Narrow
end Cut

/-- Full exact subcategory on a wide class. -/
def narrow (C : Sheet) [C.Ab] (P : C.Ob → Prop) [Wide P] : Sheet where
  Ob := Subtype P
  El := C.El
  adm U := ∃ h : C.adm U, Cut.Narrow P ⟨U, h⟩
  fiber X := C.fiber X.val
  pr X := C.pr X.val
  arrows X Y := C.arrows X.val Y.val
  zero := ⟨0, Wide.zero⟩
  plus X Y := ⟨X.val ⊞ Y.val, Wide.plus X.property Y.property⟩
  fst X Y := C.fst X.val Y.val
  snd X Y := C.snd X.val Y.val
  inl X Y := C.inl X.val Y.val
  inr X Y := C.inr X.val Y.val
  adm_bot := ⟨C.adm_bot, narrow_bot⟩
  adm_inf := by
    rintro U V ⟨a, h⟩ ⟨b, k⟩
    have hh := h.inf k
    exact ⟨C.adm_inf a b, hh⟩
  adm_sup := by
    rintro U V ⟨a, h⟩ ⟨b, k⟩
    have hh := h.sup k
    exact ⟨C.adm_sup a b, hh⟩
  adm_fiber X := ⟨C.adm_fiber _, narrow_full X.property⟩
  pr_mem X := C.pr_mem _
  pr_self X := C.pr_self _
  pr_ne h := C.pr_ne (fun e => h <| Subtype.ext e)
  adm_closed hu X := C.adm_closed hu.choose _
  adm_finite hu := hu.choose_spec.finite
  src_rule := C.src_rule
  tgt_rule := C.tgt_rule
  adm_map := by
    rintro X Y f U hf ⟨a, h⟩
    have hh := h.map ⟨_, _, _, hf⟩ X.property Y.property
    exact ⟨C.adm_map hf a, hh⟩
  adm_comap := by
    rintro X Y f V hf ⟨a, h⟩
    have hh := h.comap ⟨_, _, _, hf⟩ X.property Y.property
    exact ⟨C.adm_comap hf a, hh⟩
  id_rule _ := C.id_rule _
  comp_rule := C.comp_rule
  fiber_zero := C.fiber_zero
  fst_rule _ _ := C.fst_rule ..
  snd_rule _ _ := C.snd_rule ..
  inl_rule _ _ := C.inl_rule ..
  inr_rule _ _ := C.inr_rule ..
  fst_pair _ _ := C.fst_pair _ _
  snd_pair _ _ := C.snd_pair _ _
  pair_fst_snd _ _ := C.pair_fst_snd _ _
  graph_rule X Y f s t h := C.graph_rule _ _ f s t h.choose

local notation "D" => C.narrow P

def Ob.widen (X : (D).Ob) : C.Ob := X.1
def Arr.widen (f : (D).Arr) : C.Arr := ⟨f.src.widen, f.tgt.widen, f.run, f.good⟩
def Cut.widen (U : (D).Cut) : C.Cut := ⟨U.sg, U.adm.choose⟩

def Ob.narrow (X : C.Ob) (p : P X) : (D).Ob := ⟨X, p⟩
def Arr.narrow (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : (D).Arr :=
  ⟨f.src.narrow ps, f.tgt.narrow pt, f.run, f.good⟩
def Cut.narrow (U : C.Cut) (h : U.Narrow P) : (D).Cut := ⟨U.sg, ⟨U.adm, h⟩⟩

theorem Ob.widen_property (X : (D).Ob) : P X.widen := X.2
theorem Cut.widen_property (U : (D).Cut) : U.widen.Narrow P := U.adm.choose_spec

@[simp] theorem Ob.widen_zero : (0 : (D).Ob).widen = 0 := rfl
@[simp] theorem Ob.widen_plus (X : (D).Ob) (Y : (D).Ob) : (X ⊞ Y).widen = X.widen ⊞ Y.widen := rfl
@[simp] theorem Ob.widen_full (X : (D).Ob) : X.full.widen = X.widen.full := rfl
@[simp] theorem Ob.widen_id (X : (D).Ob) : X.id.widen = X.widen.id := rfl
@[simp] theorem Ob.widen_zero_arr (X : (D).Ob) (Y : (D).Ob) :
    (X.zero Y).widen = X.widen.zero Y.widen := rfl
@[simp] theorem Ob.widen_fst (X : (D).Ob) (Y : (D).Ob) :
    (X.fst Y).widen = X.widen.fst Y.widen := rfl
@[simp] theorem Ob.widen_snd (X : (D).Ob) (Y : (D).Ob) :
    (X.snd Y).widen = X.widen.snd Y.widen := rfl
@[simp] theorem Ob.widen_inl (X : (D).Ob) (Y : (D).Ob) :
    (X.inl Y).widen = X.widen.inl Y.widen := rfl
@[simp] theorem Ob.widen_inr (X : (D).Ob) (Y : (D).Ob) :
    (X.inr Y).widen = X.widen.inr Y.widen := rfl
@[simp] theorem Ob.widen_box (X : (D).Ob) (Y : (D).Ob) (U : (D).Cut) (V : (D).Cut) :
    (X.box Y U V).widen = X.widen.box Y.widen U.widen V.widen := rfl
@[simp] theorem Cut.widen_bot : (⊥ : (D).Cut).widen = ⊥ := rfl
@[simp] theorem Cut.widen_inf (U : (D).Cut) (V : (D).Cut) :
    (U ⊓ V).widen = U.widen ⊓ V.widen := rfl
@[simp] theorem Cut.widen_sup (U : (D).Cut) (V : (D).Cut) :
    (U ⊔ V).widen = U.widen ⊔ V.widen := rfl
@[simp] theorem Arr.widen_src (f : (D).Arr) : f.src.widen = f.widen.src := rfl
@[simp] theorem Arr.widen_tgt (f : (D).Arr) : f.tgt.widen = f.widen.tgt := rfl
@[simp] theorem Arr.widen_comp (g : (D).Arr) (f : (D).Arr) :
    (g ⊚ f).widen = g.widen ⊚ f.widen := rfl
@[simp] theorem Arr.widen_plus (f : (D).Arr) (g : (D).Arr) :
    (f ⊞ g).widen = f.widen ⊞ g.widen := rfl
@[simp] theorem Arr.widen_pair (f : (D).Arr) (g : (D).Arr) :
    (f.pair g).widen = f.widen.pair g.widen := rfl
@[simp] theorem Arr.widen_copair (f : (D).Arr) (g : (D).Arr) :
    (f.copair g).widen = f.widen.copair g.widen := rfl
@[simp] theorem Arr.widen_add (f : (D).Arr) (g : (D).Arr) :
    (f + g).widen = f.widen + g.widen := rfl
@[simp] theorem Arr.widen_neg (f : (D).Arr) : (-f).widen = -f.widen := rfl
@[simp] theorem Arr.widen_sub (f : (D).Arr) (g : (D).Arr) :
    (f - g).widen = f.widen - g.widen := rfl
@[simp] theorem Arr.widen_map (f : (D).Arr) (U : (D).Cut) :
    (f.map U).widen = f.widen.map U.widen := rfl
@[simp] theorem Arr.widen_comap (f : (D).Arr) (U : (D).Cut) :
    (f.comap U).widen = f.widen.comap U.widen := rfl
@[simp] theorem Arr.widen_ker (f : (D).Arr) : f.ker.widen = f.widen.ker := rfl
@[simp] theorem Arr.widen_im (f : (D).Arr) : f.im.widen = f.widen.im := rfl
@[simp] theorem Arr.widen_graph (f : (D).Arr) : f.graph.widen = f.widen.graph := rfl

@[simp] theorem Ob.widen_narrow (p : P X) : (X.narrow p).widen = X := rfl
@[simp] theorem Cut.widen_narrow (h : U.Narrow P) : (U.narrow h).widen = U := rfl
@[simp] theorem Arr.widen_narrow (f : C.Arr) (ps : P f.src) (pt) :
    (f.narrow ps pt).widen = f := rfl

variable {A B : (C.narrow P).Ob} {S T : (C.narrow P).Cut} {f g : (C.narrow P).Arr}

@[simp] theorem Ob.narrow_widen (p : P A.widen) : A.widen.narrow p = A := rfl
@[simp] theorem Cut.narrow_widen (h : S.widen.Narrow P) : S.widen.narrow h = S := rfl
@[simp] theorem Arr.narrow_widen (ps : P f.widen.src) (pt : P f.widen.tgt) :
    f.widen.narrow ps pt = f := rfl

theorem Ob.widen_injective : Function.Injective (Ob.widen (P := P)) :=
  Subtype.val_injective

theorem Cut.widen_injective : Function.Injective (Cut.widen (P := P)) :=
  fun _ _ h => sg_injective (congrArg (Cut.sg (C := C)) h)

theorem Arr.widen_injective : Function.Injective (Arr.widen (P := P)) :=
  fun _ _ h => Arr.ext (Ob.widen_injective (congrArg (Arr.src (C := C)) h))
    (Ob.widen_injective (congrArg (Arr.tgt (C := C)) h)) (Arr.congr_apply (C := C) h)

@[simp] theorem Ob.widen_inj : A.widen = B.widen ↔ A = B := (Ob.widen_injective (P := P)).eq_iff
@[simp] theorem Cut.widen_inj : S.widen = T.widen ↔ S = T := (Cut.widen_injective (P := P)).eq_iff
@[simp] theorem Arr.widen_inj : f.widen = g.widen ↔ f = g := (Arr.widen_injective (P := P)).eq_iff

@[simp] theorem Cut.widen_le_widen : S.widen ≤ T.widen ↔ S ≤ T := Iff.rfl
theorem Cut.mem_widen (x : C.El) : x ∈ S.widen ↔ (show (D).El from x) ∈ S := Iff.rfl

theorem Arr.widen_on :
    (f.widen :ₒ A.widen ⟶ B.widen) ↔ (f :ₒ A ⟶ B) := by
  rw [on_iff, on_iff, ← widen_src, ← widen_tgt, Ob.widen_inj, Ob.widen_inj]

@[simp] theorem Arr.widen_mono : f.widen.Mono ↔ f.Mono := by
  rw [Mono, Mono, ← widen_ker, ← Cut.widen_bot (P := P), Cut.widen_inj]

@[simp] theorem Arr.widen_epi : f.widen.Epi ↔ f.Epi := by
  rw [Epi, Epi, ← widen_im, ← widen_tgt, ← widen_full, Cut.widen_inj]

@[simp] theorem Arr.widen_iso : f.widen.Iso ↔ f.Iso := and_congr widen_mono widen_epi

@[simp] theorem widen_exact : Exact f.widen g.widen ↔ Exact f g :=
  ⟨fun h => ⟨Ob.widen_injective h.mid, Cut.widen_injective h.eq⟩,
    fun h => ⟨congrArg Ob.widen h.mid, congrArg Cut.widen h.eq⟩⟩

@[simp] theorem widen_shortExact : ShortExact f.widen g.widen ↔ ShortExact f g :=
  ⟨fun h => ⟨widen_exact.mp h.toExact, widen_mono.mp h.mono, widen_epi.mp h.epi⟩,
    fun h => ⟨widen_exact.mpr h.toExact, widen_mono.mpr h.mono, widen_epi.mpr h.epi⟩⟩

theorem reg_narrow (A : (D).Ob) (S : (D).Cut) (h : S ≤ A.full) :
    P (Reg.incl A.widen S.widen h).src ∧ P (Reg.incl A.widen S.widen h).tgt := by
  constructor
  · have := S.widen_property.sub A.widen_property
    unfold Ob.sub Ob.incl at this
    have e : S.widen ⊓ A.widen.full = S.widen := inf_of_le_left h
    simpa only [e] using this
  · rw [Reg.incl_tgt]
    exact A.widen_property

theorem coker_narrow (A : (D).Ob) (S : (D).Cut) (h : S ≤ A.full) :
    P (Coker.proj A.widen S.widen h).src ∧ P (Coker.proj A.widen S.widen h).tgt := by
  constructor
  · rw [Coker.proj_src]
    exact A.widen_property
  · have := S.widen_property.quot A.widen_property
    unfold Ob.quot Ob.proj at this
    have e : S.widen ⊓ A.widen.full = S.widen := inf_of_le_left h
    simpa only [e] using this

instance : (D).Ab where
  incl A S h := (Reg.incl A.widen S.widen h).narrow (reg_narrow A S h).1 (reg_narrow A S h).2
  incl_tgt A S h := Ob.widen_injective (Reg.incl_tgt A.widen S.widen h)
  incl_mono A S h := widen_mono.mp (Reg.incl_mono A.widen S.widen h)
  incl_im A S h := Cut.widen_injective (Reg.incl_im A.widen S.widen h)
  proj A S h :=
    (Coker.proj A.widen S.widen h).narrow (coker_narrow A S h).1 (coker_narrow A S h).2
  proj_src A S h := Ob.widen_injective (Coker.proj_src A.widen S.widen h)
  proj_epi A S h := widen_epi.mp (Coker.proj_epi A.widen S.widen h)
  proj_ker A S h := Cut.widen_injective (Coker.proj_ker A.widen S.widen h)

@[simp] theorem Ob.widen_incl (X : (D).Ob) (U : (D).Cut) :
    (X.incl U).widen = X.widen.incl U.widen := rfl
@[simp] theorem Ob.widen_sub (X : (D).Ob) (U : (D).Cut) :
    (X.sub U).widen = X.widen.sub U.widen := rfl
@[simp] theorem Ob.widen_proj (X : (D).Ob) (U : (D).Cut) :
    (X.proj U).widen = X.widen.proj U.widen := rfl
@[simp] theorem Ob.widen_quot (X : (D).Ob) (U : (D).Cut) :
    (X.quot U).widen = X.widen.quot U.widen := rfl
@[simp] theorem Ob.widen_cell (X : (D).Ob) (U : (D).Cut) (V : (D).Cut) :
    (X.cell U V).widen = X.widen.cell U.widen V.widen := rfl
@[simp] theorem Ob.widen_cls (X : (D).Ob) (U : (D).Cut) (V : (D).Cut) :
    (X.cls U V).widen = X.widen.cls U.widen V.widen := rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet
