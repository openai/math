module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceValid
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.Cat.Mat.Link
public import OAI.NumberTheory.BSD.Cat.Sq

/-!
# Transporting validity of voices

Preservation and reflection along additive functors; criterion via
intertwining isomorphisms.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable {C D : Stage} {E : Geo} {K : C.Scalars Kalg} {L : D.Scalars Kalg}
variable {x z : Axis} {p r : Set ℚ} {F : AddFun C D}

attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instModuleSubtypeMem

namespace Voice

variable {X Y : ℚ → C.Obj} {v : Voice X} {w : Voice Y}

theorem Intertwines.sq {f} (h : v.Intertwines w E x p f)
    {a b} (ha : a ∈ p) (hb : b ∈ p) {s} (hs : s ∈ marks E (x.w (b-a))) :
    Sq (f a) (f b) (v.op a b s) (w.op a b s) :=
  ⟨h ha hb hs⟩

theorem Intertwines.push {f} (h : v.Intertwines w E x p f) (F : AddFun C D) :
    (v.push F).Intertwines (w.push F) E x p (fun d => F.map (f d)) := by
  intro a ha b hb s hs
  exact ((h.sq ha hb hs).map F).w

theorem Intertwines.of_push [F.Faithful] {f : ∀ d, X d ⟶ₒ Y d}
    (h : (v.push F).Intertwines (w.push F) E x p (fun d => F.map (f d))) :
    v.Intertwines w E x p f := by
  intro a ha b hb s hs
  exact ((Sq.map_iff F).mp (h.sq ha hb hs)).w

variable {s t : MarkVal} {a b c : ℚ}

theorem Pencil.map [F.LExact] [F.RExact]
    {X' : ℚ → D.Obj} {v' : Voice X'}
    {l : F.Link (X a) (X' a)} {m : F.Link (X b) (X' b)} {n : F.Link (X c) (X' c)}
    (h : v.Pencil s t a b c)
    (h₁ : l.relHom m (v.op a b s) (v'.op a b s))
    (h₂ : l.relHom m (v.op a b t) (v'.op a b t))
    (h₃ : m.relHom n (v.op b c s) (v'.op b c s))
    (h₄ : m.relHom n (v.op b c t) (v'.op b c t)) :
    v'.Pencil s t a b c :=
  (h₁.prod h₂).short (h₄.neg.desc h₃) h

theorem Pencil.push (h : v.Pencil s t a b c) (F : AddFun C D) [F.LExact] [F.RExact] :
    (v.push F).Pencil s t a b c :=
  h.map (F.root_rel_map _) (F.root_rel_map _) (F.root_rel_map _) (F.root_rel_map _)

theorem Pencil.of_push [F.Faithful] (h : (v.push F).Pencil s t a b c) :
    v.Pencil s t a b c :=
  let hl := (F.root_rel_map (v.op a b s)).prod (F.root_rel_map (v.op a b t))
  let hr := (F.root_rel_map (v.op b c t)).neg.desc (F.root_rel_map (v.op b c s))
  ⟨hl.reflect_injective h.1, hl.reflect_exact hr h.2.1, hr.reflect_surjective h.2.2⟩

theorem Valid.push (hv : v.Valid E K x p) [F.LExact] [F.RExact] (h : F.Linear K L) :
    (v.push F).Valid E L x p where
  div := hv.div
  nonempty := hv.nonempty
  upper := hv.upper
  one ha := by rw [push_op, hv.one ha, F.map_id]
  add ha hb hs ht := by rw [push_op, hv.add ha hb hs ht, F.map_add]; rfl
  smul ha hb r hs := by rw [push_op, hv.smul ha hb r hs, h.map_act]; rfl
  mul ha hb hc ht hs := by rw [push_op, hv.mul ha hb hc ht hs, F.map_comp]; rfl
  basic ha := (hv.basic ha).push F

theorem Valid.of_push [F.Faithful] (hv : (v.push F).Valid E L x p) (h : F.Linear K L) :
    v.Valid E K x p where
  div := hv.div
  nonempty := hv.nonempty
  upper := hv.upper
  one ha := F.injective_map (by rw [F.map_id]; exact hv.one ha)
  add ha hb hs ht := F.injective_map (by rw [F.map_add]; exact hv.add ha hb hs ht)
  smul ha hb r hs := F.injective_map (by rw [h.map_act]; exact hv.smul ha hb r hs)
  mul ha hb hc ht hs := F.injective_map (by rw [F.map_comp]; exact hv.mul ha hb hc ht hs)
  basic ha := (hv.basic ha).of_push

section
variable [MarkAPI]

theorem one_mem : (1 : MarkVal) ∈ marks E (x.w (a-a)) := by
  rw [sub_self, Axis.w_zero]
  exact one_mem_sections E true

theorem mul_mem (ht : t ∈ marks E (x.w (c-b))) (hs : s ∈ marks E (x.w (b-a))) :
    t * s ∈ marks E (x.w (c-a)) := by
  rw [← sub_add_sub_cancel c b a, Axis.w_add]
  exact mul_mem_sections ht hs

theorem basic_mem₁ : markZ E x ^ 2 ∈ marks E (x.w (a+2-a)) := by
  rw [add_sub_cancel_left, Axis.w_two]
  exact pow_mem_sections (markZ_mem E true x) 2

theorem basic_mem₂ : markX E x ∈ marks E (x.w (a+2-a)) := by
  rw [add_sub_cancel_left, Axis.w_two]
  exact markX_mem E true x

/-- A linked voice is valid. -/
theorem Valid.map [F.LExact] [F.RExact] {X' : ℚ → D.Obj} {v' : Voice X'}
    (hv : v.Valid E K x p) (hF : F.Linear K L)
    (l : ∀ d ∈ p, F.Link (X d) (X' d))
    (h : ∀ {a b s} (ha : a ∈ p) (hb : b ∈ p), s ∈ marks E (x.w (b-a)) →
      (l a ha).relHom (l b hb) (v.op a b s) (v'.op a b s)) :
    v'.Valid E L x p where
  div := hv.div
  nonempty := hv.nonempty
  upper := hv.upper
  one ha := (h ha ha one_mem).congr_eq (l _ ha).rel_id (hv.one ha)
  add ha hb hs ht :=
    (h ha hb (Submodule.add_mem _ hs ht)).congr_eq ((h ha hb hs).add (h ha hb ht))
      (hv.add ha hb hs ht)
  smul ha hb r hs :=
    (h ha hb (Submodule.smul_mem _ r hs)).congr_eq
      ((hF.rel_scalar (l _ hb) r).comp (h ha hb hs)) (hv.smul ha hb r hs)
  mul ha hb hc ht hs :=
    (h ha hc (mul_mem ht hs)).congr_eq ((h hb hc ht).comp (h ha hb hs)) (hv.mul ha hb hc ht hs)
  basic {a} ha :=
    have hb : a+2 ∈ p := hv.upper (le_add_of_nonneg_right zero_le_two) ha
    have hc : a+2+2 ∈ p := hv.upper (le_add_of_nonneg_right zero_le_two) hb
    (hv.basic ha).map (h ha hb basic_mem₁) (h ha hb basic_mem₂)
      (h hb hc basic_mem₁) (h hb hc basic_mem₂)

/-- Validity transports along a pointwise isomorphism intertwining the actions. -/
theorem Valid.of_intertwines (hv : v.Valid E K x p)
    {f} (hf : v.Intertwines w E x p f) (bij : ∀ d ∈ p, Bijective (f d)) :
    w.Valid E K x p :=
  hv.map (F := AddFun.id C) .id (fun d hd => ⟨⟨f d, bij d hd⟩⟩)
    fun ha hb hs => (AddFun.Link.relHom_iff_sq ..).mpr (hf.sq ha hb hs)

end

variable {X' Y' : ℚ → C.Obj} {v' : Voice X'} {w' : Voice Y'}
variable {f : ∀ d, X d ⟶ₒ Y d} {f' : ∀ d, X' d ⟶ₒ Y' d}

theorem Intertwines.cancel_left {t : ∀ d, Y d ⟶ₒ Y' d}
    (h : v.Intertwines w' E x p (fun d => t d ∘ₒ f d))
    (ht : w.Intertwines w' E x p t) (inj : ∀ d ∈ p, Injective (t d)) :
    v.Intertwines w E x p f := by
  intro a ha b hb s hs
  exact ((h.sq ha hb hs).of_bot (ht.sq ha hb hs) (inj b hb)).w

theorem Intertwines.cancel_right {t : ∀ d, X' d ⟶ₒ X d}
    (h : v'.Intertwines w E x p (fun d => f d ∘ₒ t d))
    (ht : v'.Intertwines v E x p t) (surj : ∀ d ∈ p, Surjective (t d)) :
    v.Intertwines w E x p f := by
  intro a ha b hb s hs
  exact ((h.sq ha hb hs).of_top (ht.sq ha hb hs) (surj a ha)).w

theorem inter_changeObj (v : Voice X) (e : ∀ d, X d ≅ₒ Y d) :
    v.Intertwines (v.changeObj e) E x p (fun d => (e d).hom) := by
  intro a _ b _ s _
  rw [changeObj_op]
  apply Hom.ext
  intro u
  simp

/-- Transport intertwining forward, using a pointwise epi at the source voice. -/
theorem Intertwines.transfer {s : ∀ d, X d ⟶ₒ X' d} {t : ∀ d, Y d ⟶ₒ Y' d}
    (h : v.Intertwines w E x p f)
    (hs : v.Intertwines v' E x p s) (ht : w.Intertwines w' E x p t)
    (surj : ∀ d ∈ p, Surjective (s d))
    (sq : ∀ d ∈ p, Sq (s d) (t d) (f d) (f' d)) :
    v'.Intertwines w' E x p f' :=
  ((ht.comp h).congr fun d hd => (sq d hd).w).cancel_right hs surj

theorem Intertwines.inv {e : ∀ d, X d ≅ₒ Y d}
    (h : v.Intertwines w E x p (fun d => (e d).hom)) :
    w.Intertwines v E x p (fun d => (e d).symm.hom) := by
  intro _ ha _ hb _ hs
  exact (h.sq ha hb hs).vinv.w

theorem Intertwines.shift (h : v.Intertwines w E x p f) (d : ℚ) :
    (v.shift d).Intertwines (w.shift d) E x {a | a+d ∈ p} (fun a => f (a+d)) := by
  intro a ha b hb s hs
  exact h ha hb (by rwa [add_sub_add_right_eq_sub])

theorem inter_push (v : Voice X) {F' : AddFun C D} (η : F.NatIso F') :
    (v.push F).Intertwines (v.push F') E x p (fun d => (η.app (X d)).hom) := by
  intro _ _ _ _ _ _
  exact η.naturality _

end Voice

namespace Duet

variable {X Y : ℚ → ℚ → C.Obj} {u : Duet X} {v : Duet Y}

theorem Intertwines.push {f} (h : u.Intertwines v E x z p r f) (F : AddFun C D) :
    (u.push F).Intertwines (v.push F) E x z p r (fun d e => F.map (f d e)) where
  a he := (h.a he).push F
  b hd := (h.b hd).push F

theorem Intertwines.of_push [F.Faithful] {f : ∀ d e, X d e ⟶ₒ Y d e}
    (h : (u.push F).Intertwines (v.push F) E x z p r (fun d e => F.map (f d e))) :
    u.Intertwines v E x z p r f where
  a he := Voice.Intertwines.of_push (F := F) (h.a he)
  b hd := Voice.Intertwines.of_push (F := F) (h.b hd)

theorem Valid.push (hu : u.Valid E K x z p r) [F.LExact] [F.RExact] (h : F.Linear K L) :
    (u.push F).Valid E L x z p r where
  pne := hu.pne
  qne := hu.qne
  a he := (hu.a he).push h
  b hd := (hu.b hd).push h
  comm hd hd' he he' hs ht := (hu.inter_a hd hd' hs).push F he he' ht

theorem Valid.of_push [F.Faithful] (hu : (u.push F).Valid E L x z p r) (h : F.Linear K L) :
    u.Valid E K x z p r where
  pne := hu.pne
  qne := hu.qne
  a he := Voice.Valid.of_push (hu.a he) h
  b hd := Voice.Valid.of_push (hu.b hd) h
  comm hd hd' he he' hs ht := by
    apply F.injective_map
    rw [F.map_comp, F.map_comp]
    exact hu.comm hd hd' he he' hs ht

theorem Valid.of_intertwines [MarkAPI]
    (hu : u.Valid E K x z p r)
    {f} (hf : u.Intertwines v E x z p r f) (bij : ∀ d ∈ p, ∀ e ∈ r, Bijective (f d e)) :
    v.Valid E K x z p r where
  pne := hu.pne
  qne := hu.qne
  a he := (hu.a he).of_intertwines (hf.a he) fun _ hd => bij _ hd _ he
  b hd := (hu.b hd).of_intertwines (hf.b hd) (bij _ hd)
  comm hd hd' he he' hs ht :=
    (hu.inter_a hd hd' hs).transfer (hf.b hd) (hf.b hd') (fun _ h => (bij _ hd _ h).2)
      (fun _ h => (hf.a h).sq hd hd' hs) he he' ht

end Duet
end OAI.NumberTheory.BSD.C07
