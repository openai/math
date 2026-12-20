module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Mirror
import OAI.NumberTheory.BSD.RADCOM.Cat.Sub
import OAI.NumberTheory.BSD.RADCOM.Cat.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-! Duality API. Laws here assume the service `[BackAPI]`. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}

theorem Ob.back_injective : Function.Injective (Ob.back : C.Ob → _) :=
  C.backKit.ob.injective

theorem Ob.back_surjective : Function.Surjective (Ob.back : C.Ob → _) :=
  C.backKit.ob.surjective

@[simp] theorem Ob.back_inj {x y : C.Ob} : x.back = y.back ↔ x = y :=
  Ob.back_injective.eq_iff

theorem Ob.back_eq_iff {x : C.Ob} {y} : x.back = y ↔ x = y.front :=
  ⟨fun e => by rw [← e, front_back], fun e => by rw [e, back_front]⟩

theorem Ob.front_injective : Function.Injective (Ob.front : C.Back.Ob → _) :=
  C.backKit.ob.symm.injective

theorem Ob.front_surjective : Function.Surjective (Ob.front : C.Back.Ob → _) :=
  C.backKit.ob.symm.surjective

@[simp] theorem Ob.front_inj {x y : C.Back.Ob} : x.front = y.front ↔ x = y :=
  Ob.front_injective.eq_iff

theorem Ob.front_eq_iff {x : C.Back.Ob} {y} : x.front = y ↔ x = y.back :=
  ⟨fun e => by rw [← e, back_front], fun e => by rw [e, front_back]⟩

theorem Arr.back_injective : Function.Injective (Arr.back : C.Arr → _) :=
  C.backKit.arr.injective

theorem Arr.back_surjective : Function.Surjective (Arr.back : C.Arr → _) :=
  C.backKit.arr.surjective

@[simp] theorem Arr.back_inj {x y : C.Arr} : x.back = y.back ↔ x = y :=
  Arr.back_injective.eq_iff

theorem Arr.back_eq_iff {x : C.Arr} {y} : x.back = y ↔ x = y.front :=
  ⟨fun e => by rw [← e, front_back], fun e => by rw [e, back_front]⟩

theorem Arr.front_injective : Function.Injective (Arr.front : C.Back.Arr → _) :=
  C.backKit.arr.symm.injective

theorem Arr.front_surjective : Function.Surjective (Arr.front : C.Back.Arr → _) :=
  C.backKit.arr.symm.surjective

@[simp] theorem Arr.front_inj {x y : C.Back.Arr} : x.front = y.front ↔ x = y :=
  Arr.front_injective.eq_iff

theorem Arr.front_eq_iff {x : C.Back.Arr} {y} : x.front = y ↔ x = y.back :=
  ⟨fun e => by rw [← e, back_front], fun e => by rw [e, front_back]⟩

variable [BackAPI]

theorem Arr.par_back (f g : C.Arr) : f.back.Par g.back ↔ f.Par g :=
  (BackAPI.laws C).toLaws.back_par f g

@[simp] theorem Ob.perp_inf_full (X : C.Ob) (U) : X.perp (U ⊓ X.full) = X.perp U :=
  (BackAPI.laws C).toLaws.perp_inf_full X U

@[simp] theorem Ob.orth_inf_full (X : C.Ob) (V) :
    X.orth (V ⊓ X.back.full) = X.orth V :=
  (BackAPI.laws C).toLaws.orth_inf_full X V

theorem Ob.perp_le_iff {X : C.Ob} {U V} : X.perp U ≤ V ↔ X.orth V ≤ U :=
  (BackAPI.laws C).toLaws.perp_le_iff

theorem Ob.le_perp_iff {X : C.Ob} {U V} (hu : U ≤ X.full) (hv : V ≤ X.back.full) :
    V ≤ X.perp U ↔ U ≤ X.orth V :=
  (BackAPI.laws C).toLaws.le_perp_iff hu hv

theorem Ob.perp_le_perp_iff {X : C.Ob} {U U'} (hu : U' ≤ X.full) :
    X.perp U ≤ X.perp U' ↔ U' ≤ U :=
  (BackAPI.laws C).toLaws.perp_le_perp_iff hu

theorem Ob.orth_le_orth_iff {X : C.Ob} {V V'} (hv : V' ≤ X.back.full) :
    X.orth V ≤ X.orth V' ↔ V' ≤ V :=
  (BackAPI.laws C).toLaws.orth_le_orth_iff hv

theorem Ob.perp_inj {X : C.Ob} {U U'} (hu : U ≤ X.full) (hu' : U' ≤ X.full) :
    X.perp U = X.perp U' ↔ U = U' :=
  (BackAPI.laws C).toLaws.perp_inj hu hu'

theorem Ob.orth_inj {X : C.Ob} {V V'} (hv : V ≤ X.back.full) (hv' : V' ≤ X.back.full) :
    X.orth V = X.orth V' ↔ V = V' :=
  (BackAPI.laws C).toLaws.orth_inj hv hv'

@[simp] theorem Ob.perp_full (X : C.Ob) : X.perp X.full = ⊥ :=
  (BackAPI.laws C).toLaws.perp_full X

@[simp] theorem Ob.orth_full (X : C.Ob) : X.orth X.back.full = ⊥ :=
  (BackAPI.laws C).toLaws.orth_full X

@[simp] theorem Ob.perp_bot (X : C.Ob) : X.perp ⊥ = X.back.full :=
  (BackAPI.laws C).toLaws.perp_bot X

@[simp] theorem Ob.orth_bot (X : C.Ob) : X.orth ⊥ = X.full :=
  (BackAPI.laws C).toLaws.orth_bot X

theorem Ob.perp_inf (X : C.Ob) (U U') :
    X.perp (U ⊓ U') = X.perp U ⊔ X.perp U' :=
  (BackAPI.laws C).toLaws.perp_inf X U U'

theorem Ob.orth_inf (X : C.Ob) (V V') :
    X.orth (V ⊓ V') = X.orth V ⊔ X.orth V' :=
  (BackAPI.laws C).toLaws.orth_inf X V V'

theorem Ob.perp_sup (X : C.Ob) (U U') :
    X.perp (U ⊔ U') = X.perp U ⊓ X.perp U' :=
  (BackAPI.laws C).toLaws.perp_sup X U U'

theorem Ob.orth_sup (X : C.Ob) (V V') :
    X.orth (V ⊔ V') = X.orth V ⊓ X.orth V' :=
  (BackAPI.laws C).toLaws.orth_sup X V V'

theorem Arr.perp_comap (f : C.Arr) (U) :
    f.src.perp (f.comap U) = f.back.map (f.tgt.perp U) :=
  (BackAPI.laws C).toLaws.perp_comap_all f U

theorem Arr.orth_map (f : C.Arr) (V) :
    f.src.orth (f.back.map V) = f.comap (f.tgt.orth V) :=
  (BackAPI.laws C).toLaws.orth_map f V

theorem Arr.perp_map (f : C.Arr) (U) :
    f.tgt.perp (f.map U) = f.back.comap (f.src.perp U) :=
  (BackAPI.laws C).toLaws.perp_map f U

theorem Arr.orth_comap (f : C.Arr) (V) :
    f.tgt.orth (f.back.comap V) = f.map (f.src.orth V) :=
  (BackAPI.laws C).toLaws.orth_comap f V

theorem Arr.perp_im (f : C.Arr) : f.tgt.perp f.im = f.back.ker :=
  (BackAPI.laws C).toLaws.perp_im f

theorem Arr.perp_ker (f : C.Arr) : f.src.perp f.ker = f.back.im :=
  (BackAPI.laws C).toLaws.perp_ker f

theorem Arr.orth_im (f : C.Arr) : f.src.orth f.back.im = f.ker :=
  (BackAPI.laws C).toLaws.orth_im f

theorem Arr.orth_ker (f : C.Arr) : f.tgt.orth f.back.ker = f.im :=
  (BackAPI.laws C).toLaws.orth_ker f

@[simp] theorem Arr.mono_back (f : C.Arr) : f.back.Mono ↔ f.Epi :=
  (BackAPI.laws C).toLaws.mono_back f

@[simp] theorem Arr.epi_back (f : C.Arr) : f.back.Epi ↔ f.Mono :=
  (BackAPI.laws C).toLaws.epi_back f

@[simp] theorem Arr.exact_back (f g : C.Arr) : Exact g.back f.back ↔ Exact f g :=
  (BackAPI.laws C).toLaws.exact_back f g

@[simp] theorem Ob.back_zero_arr (X Y : C.Ob) :
    (X.zero Y).back = Y.back.zero X.back :=
  (BackAPI.laws C).toLaws.back_zero_arr X Y

theorem Arr.back_comp (g f : C.Arr) : (g ⊚ f).back = f.back ⊚ g.back :=
  (BackAPI.laws C).toLaws.back_comp g f

namespace Arr

@[simp] theorem iso_back (f : C.Arr) : f.back.Iso ↔ f.Iso := by
  rw [Iso, mono_back, epi_back, Iso, and_comm]

@[simp] theorem shortExact_back (f g : C.Arr) :
    ShortExact g.back f.back ↔ ShortExact f g :=
  ⟨fun e => ⟨(exact_back ..).mp e.toExact, (epi_back _).mp e.epi, (mono_back _).mp e.mono⟩,
   fun e => ⟨(exact_back ..).mpr e.toExact, (mono_back _).mpr e.epi, (epi_back _).mpr e.mono⟩⟩

omit [BackAPI] in
private theorem add_unpaired {f g : C.Arr} (h : ¬ f.Par g) : f + g = f := by
  have e : f.tgt.id ⊚ g ⊚ f.src.id = f.src.zero f.tgt := by
    by_cases s : g.src = f.src
    · exact comp_of_ne (fun t => h ⟨s.symm, t⟩)
    rw [comp_of_ne (show g.src ≠ f.src.id.tgt from s), comp_zero]
    rfl
  refine ext rfl rfl fun x => ?_
  change f x + (f.tgt.id ⊚ g ⊚ f.src.id) x = f x
  rw [e, Ob.zero_apply, add_zero]

theorem back_add (f g : C.Arr) : (f + g).back = f.back + g.back := by
  by_cases h : f.Par g
  · exact back_add_of_par h
  rw [add_unpaired h, add_unpaired ((par_back ..).not.mpr h)]

theorem back_neg (f : C.Arr) : (-f).back = -f.back := by
  have p := (par_back f (-f)).mpr ⟨rfl, rfl⟩
  refine ext p.symm.src p.symm.tgt fun x => ?_
  have e : f.back + (-f).back = f.tgt.back.zero f.src.back := by
    rw [← back_add, add_neg_arr, Ob.back_zero_arr]
  rw [neg_apply, eq_neg_iff_add_eq_zero, add_comm, ← add_apply p, e, Ob.zero_apply]

theorem back_sub (f g : C.Arr) : (f - g).back = f.back - g.back := by
  change (_ + -g).back = _ + -g.back
  rw [back_add, back_neg]

@[simp] theorem src_front (f : C.Back.Arr) : f.front.src = f.tgt.front :=
  Ob.back_injective (by rw [← tgt_back, back_front, Ob.back_front])

@[simp] theorem tgt_front (f : C.Back.Arr) : f.front.tgt = f.src.front :=
  Ob.back_injective (by rw [← src_back, back_front, Ob.back_front])

theorem front_on (f : C.Back.Arr) : f.front :ₒ f.tgt.front ⟶ f.src.front :=
  ⟨src_front _, tgt_front _⟩

theorem On.back {f : C.Arr} {X Y} (hf : f :ₒ X ⟶ Y) :
    f.back :ₒ Y.back ⟶ X.back :=
  hf.src ▸ hf.tgt ▸ f.back_on

theorem On.back_eq {f : C.Arr} {X Y : C.Back.Ob} (hf : f :ₒ X.front ⟶ Y.front) :
    f.back :ₒ Y ⟶ X := by
  simpa only [Ob.back_front] using hf.back

theorem On.front {f : C.Back.Arr} {X Y} (hf : f :ₒ X ⟶ Y) :
    f.front :ₒ Y.front ⟶ X.front :=
  hf.src ▸ hf.tgt ▸ f.front_on

theorem On.front_eq {f : C.Back.Arr} {X Y : C.Ob} (hf : f :ₒ X.back ⟶ Y.back) :
    f.front :ₒ Y ⟶ X := by
  simpa only [Ob.front_back] using hf.front

end Arr

namespace Ob

theorem back_inl (X Y : C.Ob) : (X.inl Y).back = X.back.fst Y.back := by
  refine Arr.src_plus_ext (by simp) rfl ?_ ?_
  · rw [fst_inl, ← back_fst, ← Arr.back_comp, fst_inl, back_id]
  · rw [fst_inr, ← back_snd, ← Arr.back_comp, snd_inl, back_zero_arr]

theorem back_inr (X Y : C.Ob) : (X.inr Y).back = X.back.snd Y.back := by
  refine Arr.src_plus_ext (by simp) rfl ?_ ?_
  · rw [snd_inl, ← back_fst, ← Arr.back_comp, fst_inr, back_zero_arr]
  · rw [snd_inr, ← back_snd, ← Arr.back_comp, snd_inr, back_id]

theorem back_sub [C.Ab] (X : C.Ob) (U) :
    (X.sub U).back = X.back.quot (X.perp U) := by
  rw [sub, ← Arr.tgt_back, back_incl]; rfl

theorem back_quot [C.Ab] (X : C.Ob) (U) :
    (X.quot U).back = X.back.sub (X.perp U) := by
  rw [quot, ← Arr.src_back, back_proj]; rfl

end Ob

namespace Arr

theorem back_pair (f g : C.Arr) : (f.pair g).back = f.back.copair g.back := by
  rw [pair, back_add, back_comp, back_comp, Ob.back_inl, Ob.back_inr,
    copair, src_back, src_back]

theorem back_copair (f g : C.Arr) : (f.copair g).back = f.back.pair g.back := by
  rw [copair, back_add, back_comp, back_comp, Ob.back_fst, Ob.back_snd,
    pair, tgt_back, tgt_back]

theorem back_plus (f g : C.Arr) : (f ⊞ g).back = f.back ⊞ g.back := by
  rw [plus_eq_copair, plus_eq_pair, back_copair, back_comp, back_comp,
    Ob.back_inl, Ob.back_inr, src_back, src_back]

@[simp] theorem mono_front (f : C.Back.Arr) : f.front.Mono ↔ f.Epi := by
  rw [← epi_back, back_front]

@[simp] theorem epi_front (f : C.Back.Arr) : f.front.Epi ↔ f.Mono := by
  rw [← mono_back, back_front]

@[simp] theorem iso_front (f : C.Back.Arr) : f.front.Iso ↔ f.Iso := by
  rw [← iso_back, back_front]

theorem par_front (f g : C.Back.Arr) :
    f.front.Par g.front ↔ f.Par g := by
  rw [← par_back, back_front, back_front]

@[simp] theorem exact_front (f g : C.Back.Arr) :
    Exact g.front f.front ↔ Exact f g := by
  rw [← exact_back, back_front, back_front]

@[simp] theorem shortExact_front (f g : C.Back.Arr) :
    ShortExact g.front f.front ↔ ShortExact f g := by
  rw [← shortExact_back, back_front, back_front]

section

variable {X Y : C.Ob} {f : C.Arr} {g : C.Back.Arr}

theorem On.perp_map (h : f :ₒ X ⟶ Y) (U) :
    Y.perp (f.map U) = f.back.comap (X.perp U) :=
  h.src ▸ h.tgt ▸ f.perp_map U

theorem On.perp_map_front (h : g :ₒ Y.back ⟶ X.back) (U) :
    Y.perp (g.front.map U) = g.comap (X.perp U) := by
  simpa only [back_front] using h.front_eq.perp_map U

theorem On.perp_comap (h : f :ₒ X ⟶ Y) (U) :
    X.perp (f.comap U) = f.back.map (Y.perp U) :=
  h.src ▸ h.tgt ▸ f.perp_comap U

theorem On.perp_comap_front (h : g :ₒ Y.back ⟶ X.back) (U) :
    X.perp (g.front.comap U) = g.map (Y.perp U) := by
  simpa only [back_front] using h.front_eq.perp_comap U

theorem On.orth_map (h : f :ₒ X ⟶ Y) (U) :
    X.orth (f.back.map U) = f.comap (Y.orth U) :=
  h.src ▸ h.tgt ▸ f.orth_map U

theorem On.orth_map_front (h : g :ₒ Y.back ⟶ X.back) (U) :
    X.orth (g.map U) = g.front.comap (Y.orth U) := by
  simpa only [back_front] using h.front_eq.orth_map U

theorem On.orth_comap (h : f :ₒ X ⟶ Y) (U) :
    Y.orth (f.back.comap U) = f.map (X.orth U) :=
  h.src ▸ h.tgt ▸ f.orth_comap U

theorem On.orth_comap_front (h : g :ₒ Y.back ⟶ X.back) (U) :
    Y.orth (g.comap U) = g.front.map (X.orth U) := by
  simpa only [back_front] using h.front_eq.orth_comap U

theorem On.perp_im (h : f :ₒ X ⟶ Y) :
    Y.perp f.im = f.back.ker :=
  h.tgt ▸ f.perp_im

theorem On.perp_im_front (h : g :ₒ Y.back ⟶ X.back) :
    Y.perp g.front.im = g.ker := by
  simpa only [back_front] using h.front_eq.perp_im

theorem On.perp_ker (h : f :ₒ X ⟶ Y) :
    X.perp f.ker = f.back.im :=
  h.src ▸ f.perp_ker

theorem On.perp_ker_front (h : g :ₒ Y.back ⟶ X.back) :
    X.perp g.front.ker = g.im := by
  simpa only [back_front] using h.front_eq.perp_ker

theorem On.orth_im (h : f :ₒ X ⟶ Y) :
    X.orth f.back.im = f.ker :=
  h.src ▸ f.orth_im

theorem On.orth_im_front (h : g :ₒ Y.back ⟶ X.back) :
    X.orth g.im = g.front.ker := by
  simpa only [back_front] using h.front_eq.orth_im

theorem On.orth_ker (h : f :ₒ X ⟶ Y) :
    Y.orth f.back.ker = f.im :=
  h.tgt ▸ f.orth_ker

theorem On.orth_ker_front (h : g :ₒ Y.back ⟶ X.back) :
    Y.orth g.ker = g.front.im := by
  simpa only [back_front] using h.front_eq.orth_ker

end

theorem front_comp (g f : C.Back.Arr) : (g ⊚ f).front = f.front ⊚ g.front :=
  front_eq_iff.mpr (by rw [back_comp, back_front, back_front])

theorem front_add (f g : C.Back.Arr) : (f + g).front = f.front + g.front :=
  front_eq_iff.mpr (by rw [back_add, back_front, back_front])

theorem front_neg (f : C.Back.Arr) : (-f).front = -f.front :=
  front_eq_iff.mpr (by rw [back_neg, back_front])

theorem front_sub (f g : C.Back.Arr) : (f - g).front = f.front - g.front :=
  front_eq_iff.mpr (by rw [back_sub, back_front, back_front])

theorem front_pair (f g : C.Back.Arr) : (f.pair g).front = f.front.copair g.front :=
  front_eq_iff.mpr (by rw [back_copair, back_front, back_front])

theorem front_copair (f g : C.Back.Arr) : (f.copair g).front = f.front.pair g.front :=
  front_eq_iff.mpr (by rw [back_pair, back_front, back_front])

theorem front_plus (f g : C.Back.Arr) : (f ⊞ g).front = f.front ⊞ g.front :=
  front_eq_iff.mpr (by rw [back_plus, back_front, back_front])

theorem front_mul [C.Tensor] (f g : C.Back.Arr) : (f * g).front = f.front * g.front :=
  front_eq_iff.mpr (by rw [back_mul, back_front, back_front])

end Arr

namespace Ob

@[simp] theorem front_zero : (0 : C.Back.Ob).front = 0 :=
  front_eq_iff.mpr back_zero.symm

@[simp] theorem front_one [C.Tensor] : (1 : C.Back.Ob).front = 1 :=
  front_eq_iff.mpr back_one.symm

@[simp] theorem front_plus (X Y : C.Back.Ob) : (X ⊞ Y).front = X.front ⊞ Y.front :=
  front_eq_iff.mpr (by rw [back_plus, back_front, back_front])

theorem front_mul [C.Tensor] (X Y : C.Back.Ob) : (X * Y).front = X.front * Y.front :=
  front_eq_iff.mpr (by rw [back_mul, back_front, back_front])

@[simp] theorem front_id (X : C.Back.Ob) : X.id.front = X.front.id :=
  Arr.front_eq_iff.mpr (by rw [back_id, back_front])

@[simp] theorem front_zero_arr (X Y : C.Back.Ob) :
    (X.zero Y).front = Y.front.zero X.front :=
  Arr.front_eq_iff.mpr (by rw [back_zero_arr, back_front, back_front])

theorem front_fst (X Y : C.Back.Ob) :
    (X.fst Y).front = X.front.inl Y.front :=
  Arr.front_eq_iff.mpr (by rw [back_inl, back_front, back_front])

theorem front_inl (X Y : C.Back.Ob) :
    (X.inl Y).front = X.front.fst Y.front :=
  Arr.front_eq_iff.mpr (by rw [back_fst, back_front, back_front])

theorem front_snd (X Y : C.Back.Ob) :
    (X.snd Y).front = X.front.inr Y.front :=
  Arr.front_eq_iff.mpr (by rw [back_inr, back_front, back_front])

theorem front_inr (X Y : C.Back.Ob) :
    (X.inr Y).front = X.front.snd Y.front :=
  Arr.front_eq_iff.mpr (by rw [back_snd, back_front, back_front])

theorem front_swap [C.Tensor] (X Y : C.Back.Ob) :
    (X.swap Y).front = Y.front.swap X.front :=
  Arr.front_eq_iff.mpr (by rw [back_swap, back_front, back_front])

theorem front_incl [C.Ab] (X : C.Back.Ob) (V) :
    (X.incl V).front = X.front.proj (X.front.orth V) :=
  Arr.front_eq_iff.mpr (by rw [back_proj, perp_orth_inf, back_front, incl_inf])

theorem front_proj [C.Ab] (X : C.Back.Ob) (V) :
    (X.proj V).front = X.front.incl (X.front.orth V) :=
  Arr.front_eq_iff.mpr (by rw [back_incl, perp_orth_inf, back_front, proj_inf])

theorem front_sub [C.Ab] (X : C.Back.Ob) (V) :
    (X.sub V).front = X.front.quot (X.front.orth V) :=
  front_eq_iff.mpr (by rw [back_quot, perp_orth_inf, back_front, sub_inf])

theorem front_quot [C.Ab] (X : C.Back.Ob) (V) :
    (X.quot V).front = X.front.sub (X.front.orth V) :=
  front_eq_iff.mpr (by rw [back_sub, perp_orth_inf, back_front, quot_inf])

end Ob

namespace Charge

variable (q : C.Charge) {X : C.Ob}

@[simp] theorem back_obj (X : C.Ob) : q.back.obj X.back = q.obj X := by
  rw [obj, ← Ob.perp_bot, back_perp q bot_le, q.zero, sub_zero]

@[simp] theorem back_arr (f : C.Arr) : q.back.arr f.back = q.arr f := by
  rw [arr, ← Arr.perp_ker, back_perp q f.ker_le_full,
    ← arr_add_ker q f, add_sub_cancel_right]

theorem back_eval {V} (h : V ≤ X.back.full) :
    q.back V = q.obj X - q (X.orth V) := by
  rw [← q.back_perp (X.orth_le _), Ob.perp_orth h]

theorem orth {V} (h : V ≤ X.back.full) :
    q (X.orth V) = q.obj X - q.back V := by
  rw [back_eval q h, sub_sub_cancel]

theorem back_gap_perp (U') {U} (h : U ≤ X.full) :
    q.back.gap (X.perp U') (X.perp U) = q.gap U U' := by
  rw [gap_eq_sup, sup_comm, ← Ob.perp_inf, back_perp q (inf_le_of_left_le h),
    back_perp q h, sub_sub_sub_cancel_left, gap]

theorem gap_orth (V') {V} (h : V ≤ X.back.full) :
    q.gap (X.orth V') (X.orth V) = q.back.gap V V' := by
  rw [gap_eq_sup, sup_comm, ← Ob.orth_inf, orth q (inf_le_of_left_le h),
    orth q h, sub_sub_sub_cancel_left, gap]

end Charge

section

open OAI.NumberTheory.HeckeWeil.AR
variable [C.Length]

@[simp] theorem Arr.len_back (f : C.Arr) : len f.back = len f := by
  rw [← len_im, ← perp_ker, Ob.len_perp f.ker_le_full, ← f.len_add_ker, add_sub_cancel_right]

@[simp] theorem Arr.len_front (f : C.Back.Arr) : len f.front = len f := by
  rw [← len_back, back_front]

namespace Ob

@[simp] theorem rk_back (X : C.Ob) : X.back.rk = X.rk := by
  rw [← len_full, ← perp_bot, len_perp bot_le, Cut.len_bot, sub_zero]

@[simp] theorem rk_front (X : C.Back.Ob) : X.front.rk = X.rk := by
  rw [← rk_back, back_front]

variable {X : C.Ob}

theorem len_orth {V} (h : V ≤ X.back.full) :
    len (X.orth V) = X.rk - len V := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  rw [← len_perp (X.orth_le _), perp_orth h]

theorem gap_perp (U') {U} (h : U ≤ X.full) :
    gap (X.perp U') (X.perp U) = gap U U' := by
  rw [gap_eq_sup, sup_comm, ← perp_inf, len_perp (inf_le_of_left_le h),
    len_perp h, sub_sub_sub_cancel_left, gap]

theorem dist_perp {U U'} (h : U ≤ X.full) (h' : U' ≤ X.full) :
    dist (X.perp U) (X.perp U') = dist U U' := by
  rw [Cut.dist_eq, d1_eq, gap_perp _ h', gap_perp _ h, add_comm, Cut.dist_eq, d1_eq]

theorem lipschitz_perp (X : C.Ob) : LipschitzWith 1 X.perp := by
  refine LipschitzWith.of_dist_le_mul fun U U' => ?_
  rw [← perp_inf_full X U, ← perp_inf_full X U',
    dist_perp inf_le_right inf_le_right, NNReal.coe_one, one_mul]
  exact d1_inf_right_le ..

theorem continuous_perp (X : C.Ob) : Continuous X.perp :=
  X.lipschitz_perp.continuous

theorem gap_orth (U') {U} (h : U ≤ X.back.full) :
    gap (X.orth U') (X.orth U) = gap U U' := by
  rw [gap_eq_sup, sup_comm, ← orth_inf, len_orth (inf_le_of_left_le h),
    len_orth h, sub_sub_sub_cancel_left, gap]

theorem dist_orth {U U'} (h : U ≤ X.back.full) (h' : U' ≤ X.back.full) :
    dist (X.orth U) (X.orth U') = dist U U' := by
  rw [Cut.dist_eq, d1_eq, gap_orth _ h', gap_orth _ h, add_comm, Cut.dist_eq, d1_eq]

theorem lipschitz_orth (X : C.Ob) : LipschitzWith 1 X.orth := by
  refine LipschitzWith.of_dist_le_mul fun U U' => ?_
  rw [← orth_inf_full X U, ← orth_inf_full X U',
    dist_orth inf_le_right inf_le_right, NNReal.coe_one, one_mul]
  exact d1_inf_right_le ..

theorem continuous_orth (X : C.Ob) : Continuous X.orth :=
  X.lipschitz_orth.continuous

end Ob
end

namespace Ob

variable [C.Tensor]

theorem Apart.back {X Y : C.Ob} (h : X.Apart Y) : X.back.Apart Y.back := by
  rw [Apart, ← back_swap, h.symm.swap, h.symm.eq, back_id, back_mul]

theorem Apart.front {X Y : C.Back.Ob} (h : X.Apart Y) : X.front.Apart Y.front := by
  rw [Apart, ← front_swap, h.symm.swap, h.symm.eq, front_id, front_mul]

@[simp] theorem apart_back (X Y : C.Ob) : X.back.Apart Y.back ↔ X.Apart Y :=
  ⟨fun h => by simpa only [front_back] using h.front, Apart.back⟩

@[simp] theorem apart_front (X Y : C.Back.Ob) : X.front.Apart Y.front ↔ X.Apart Y := by
  rw [← apart_back, back_front, back_front]

@[simp] theorem flat_back (X : C.Ob) : X.back.Flat ↔ X.Flat := by
  constructor
  · intro h f g e
    rw [← Arr.exact_back, Arr.back_mul, Arr.back_mul, back_id]
    exact h ((Arr.exact_back ..).mpr e)
  · intro h f g e
    rw [← Arr.exact_front, Arr.front_mul, Arr.front_mul, front_id, front_back]
    exact h ((Arr.exact_front ..).mpr e)

@[simp] theorem flat_front (X : C.Back.Ob) : X.front.Flat ↔ X.Flat := by
  rw [← flat_back, back_front]

end Ob

instance [C.Ab] [C.StrictZero] : C.Back.StrictZero where
  eq_zero X h := Ob.front_injective (by
    rw [Ob.front_zero]
    refine StrictZero.eq_zero _ ?_
    simpa only [Ob.back_front, h, Ob.orth_bot] using X.front.orth_full)
  incl_full X := Arr.front_injective (by
    rw [Ob.front_incl, Ob.front_id]
    have e := X.front.orth_full
    rw [Ob.back_front] at e
    rw [e, StrictZero.proj_bot])
  proj_bot X := Arr.front_injective (by
    rw [Ob.front_proj, Ob.front_id, Ob.orth_bot, StrictZero.incl_full])

namespace Arr.On
variable {X Y : C.Ob} {f : C.Arr} {g : C.Back.Arr}

theorem back_map_le_iff (hf : f :ₒ X ⟶ Y) (U V) :
    f.back.map (Y.perp V) ≤ X.perp U ↔ f.map U ≤ V := by
  rw [← hf.perp_comap, Ob.perp_le_iff, Ob.orth_perp_inf,
    map_le_iff_inf_le_comap, hf.src]

theorem map_le_orth_iff (hf : f :ₒ X ⟶ Y) (Q P) :
    f.map (X.orth Q) ≤ Y.orth P ↔ f.back.map P ≤ Q := by
  rw [← hf.orth_comap, ← Ob.perp_le_iff, Ob.perp_orth_inf,
    map_le_iff_inf_le_comap, hf.back.src]

theorem front_map_le_iff (hg : g :ₒ Y.back ⟶ X.back) (Q P) :
    g.front.map (X.orth Q) ≤ Y.orth P ↔ g.map P ≤ Q := by
  simpa only [back_front] using hg.front_eq.map_le_orth_iff Q P

theorem map_le_perp_iff (hg : g :ₒ Y.back ⟶ X.back) (V U) :
    g.map (Y.perp V) ≤ X.perp U ↔ g.front.map U ≤ V := by
  simpa only [back_front] using hg.front_eq.back_map_le_iff U V

end Arr.On

end OAI.NumberTheory.BSD.RADCOM.Sheet
