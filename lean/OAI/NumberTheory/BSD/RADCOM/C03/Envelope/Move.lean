module
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Transport
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Spec
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Signature
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Realization
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.RegPP
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.StrictBuilder
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

-- uniform strict setup throughout
set_option linter.unusedSectionVars false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Envelope
open Sheet Sheet.Arr Sheet.Ob

namespace Move

variable {W V : Coh} [W.Strict] [V.Strict]
  (g : W.G.Map V.G) [g.Total] [g.PP] [g.Sym] [g.Strict]
  {R : W.C.Ob → V.C.Ob → Prop}

/-- A degree-preserving relation covering every bundle in the source. -/
structure Route where
  rel : W.C.Ob → V.C.Ob → Prop
  book : Logbook W V g rel
  deg {A B X} : rel A B → W.Reg A X →
    V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X
  total {A} : W.Bundle A → ∃ B, rel A B

variable {g}

theorem enlarge (h : Logbook W V g R)
    (pres : ∀ ⦃A B X⦄, R A B → W.Reg A X →
      V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X) :
    ∃ r : Route g, ∀ ⦃A B⦄, R A B → r.rel A B := by
  let t (A B) := ∃ P Q i, R P Q ∧ W.Isom P A i ∧ V.Isom Q B (g.arr i)
  have incl {A B} (a : R A B) : t A B := by
    refine ⟨_,_,_,a,W.isom_id (h.left a),?_⟩
    rw [g.arr_idT, ← h.eta a]
    exact V.isom_id (h.right a)
  have book : Logbook W V g t := by
    refine ⟨?_, ?_, ?_, incl h.one, ?_, ?_, ?_⟩
    · rintro A B ⟨_,_,_,_,m,_⟩; exact m.right
    · rintro A B ⟨_,_,_,_,_,n⟩; exact n.right
    · rintro A B ⟨_,_,_,_,m,n⟩
      rw [← n.on.tgt, g.tgt_arr, m.on.tgt]
    · rintro A B A' B' ⟨_,_,_,p,m,n⟩ ⟨_,_,_,q,k,l⟩
      exact ⟨_,_,_,h.mul p q,m.mul k, by rw [g.arr_mulT]; exact n.mul l⟩
    · rintro A B A' B' ⟨_,_,_,p,m,n⟩ ⟨_,_,_,q,k,l⟩
      exact ⟨_,_,_,h.plus p q,m.plus k, by rw [g.arr_plusT]; exact n.plus l⟩
    · intro A a
      obtain ⟨P,Q,p,i⟩ := h.covers a
      exact ⟨P,Q,incl p,i⟩
  refine ⟨⟨t,book,?_,?_⟩, fun _ _ => incl⟩
  · rintro A B X ⟨P,Q,i,p,m,n⟩ x
    have u := m.reg_comap x
    have e := m.iso.epi.map_comap (m.on.tgt.symm ▸ x.le)
    obtain ⟨y,d⟩ := pres p u
    have f : (g.arr i).map (g.cut (i.comap X)) = g.cut X := by
      rwₒ [← g.cut_mapT, e]
    refine ⟨f ▸ n.reg_map y, ?_⟩
    rw [← f, n.deg_map y, d, ← m.deg_map u, e]
  · intro A a
    obtain ⟨P,Q,p,f,hf,i⟩ := h.covers a
    have m := (W.isom_eta a hf i).inv
    exact ⟨_, P, Q, _, p, m, V.transport_isom (h.right p)
      (by rw [g.src_arr, m.on.src, h.eta p]) (g.iso_arrT m.iso)⟩

namespace Route

variable (r : Route g)
  {A C : W.C.Ob} {B D : V.C.Ob}

theorem d (a : r.rel A B) : V.d B = W.d A := by
  have e := (r.deg a (r.book.left a).reg_full).2
  rwa [g.cut_fullT, ← r.book.eta a, V.deg_full, W.deg_full] at e

theorem integral (a : r.rel A B) (c : r.rel C D) {f} (h : W.Integral A C f) :
    V.Integral B D (g.arr f) := by
  have ⟨x,e⟩ := r.deg (r.book.plus a c) h.rational.graph
  rw [g.cut_graphT] at x e
  have hf := h.on
  have q : V.Rational B D (g.arr f) :=
    ⟨r.book.right a, r.book.right c, by rw [r.book.eta a, r.book.eta c]; wt, x⟩
  apply q.pole_zero_iff.mp
  rw [Coh.pole, e, r.d a]
  exact h.pole_zero

theorem uniq (a : r.rel A B) (b : r.rel A D) : B = D := by
  have i := r.integral a b (W.integral_id (r.book.left a))
  rw [g.arr_idT, ← r.book.eta a] at i
  exact (i.isom (iso_id _) (by rw [r.d a, r.d b])).eq

def obj (A : W.C.Ob) : V.C.Ob :=
  have : Nonempty V.C.Ob := ⟨0⟩
  Classical.epsilon (r.rel A)

theorem graph (a : W.Bundle A) : r.rel A (r.obj A) :=
  Classical.epsilon_spec (r.total a)

theorem bundle (a : W.Bundle A) : V.Bundle (r.obj A) :=
  r.book.right (r.graph a)

theorem eta (a : W.Bundle A) : V.η.ob (r.obj A) = g.ob (W.η.ob A) :=
  r.book.eta (r.graph a)

theorem eq (a : r.rel A B) : r.obj A = B :=
  r.uniq (r.graph (r.book.left a)) a

theorem mul (a : W.Bundle A) (c : W.Bundle C) :
    r.obj (A * C) = r.obj A * r.obj C :=
  r.eq (r.book.mul (r.graph a) (r.graph c))

def arr (f : W.C.Arr) : V.C.Arr :=
  V.lift (r.obj f.src) (r.obj f.tgt) (g.arr (W.η.arr f))

@[local wt] theorem src (f) : (r.arr f).src = r.obj f.src := V.src_lift ..
@[local wt] theorem tgt (f) : (r.arr f).tgt = r.obj f.tgt := V.tgt_lift ..

theorem shadow {f : W.C.Arr} (a : W.Bundle f.src) (c : W.Bundle f.tgt) :
    V.η.arr (r.arr f) = g.arr (W.η.arr f) :=
  (r.integral (r.graph a) (r.graph c) (W.integral_eta a c (by wt))).eta_lift

theorem arr_eq {f : W.C.Arr} {i : V.C.Arr} (a : W.Bundle f.src) (c : W.Bundle f.tgt)
    (hi : i :ₒ r.obj f.src ⟶ r.obj f.tgt)
    (e : V.η.arr i = g.arr (W.η.arr f)) :
    r.arr f = i :=
  V.lift_eq (r.bundle a) (r.bundle c) hi e

def F : W.C.Map V.C where
  Dom := W.Bundle
  dom_zero := W.bundle_zero
  dom_plus := Coh.Bundle.plus
  dom_iso i a := a.of_iso (by wt) i
  ob := r.obj
  arr := r.arr
  src_arr := r.src
  tgt_arr := r.tgt
  arr_id' A a := by
    apply r.arr_eq (by wt) (by wt) (by wt)
    rw [V.η.arr_idT, W.η.arr_idT, g.arr_idT, r.eta a]
  arr_add' f l p a c := by
    apply r.arr_eq (by wt) (by wt) (by wt)
    have la : W.Bundle l.src := p.1 ▸ a
    have lc : W.Bundle l.tgt := p.2 ▸ c
    rwₒ [V.η.arr_addT, r.shadow, r.shadow, W.η.arr_addT, g.arr_addT]
  arr_comp' f l p a b c := by
    apply r.arr_eq (by wt) (by wt) (by wt)
    have fb : W.Bundle f.src := p ▸ b
    rwₒ [V.η.arr_compT, r.shadow, r.shadow, W.η.arr_compT, g.arr_compT]

theorem strictData : r.F.StrictData where
  dom_one := W.bundle_one
  dom_mul := Coh.Bundle.mul
  ob_one := r.eq r.book.one
  arr_mul f l a b c d := by
    change W.Bundle _ at a b c d
    change r.arr _ = r.arr f * r.arr l
    apply r.arr_eq (by wt) (by wt)
    · rw [src_mul, tgt_mul, r.mul a c, r.mul b d]; wt
    rwₒ [V.η.arr_mulT, r.shadow, r.shadow, W.η.arr_mulT, g.arr_mulT]
  arr_swap X Y x y := by
    change W.Bundle _ at x y
    change r.arr _ = (r.obj _).swap (r.obj _)
    apply r.arr_eq (by wt) (by wt)
    · rw [src_swap, tgt_swap, r.mul x y, r.mul y x]; wt
    rw [V.η.arr_swapT, W.η.arr_swapT, g.arr_swapT, r.eta x, r.eta y]

local instance : r.F.Sym := r.strictData.sym
local instance : r.F.StrictMul := r.strictData.strictMul

theorem saturated {f : W.C.Arr} (a : W.Bundle f.src) (b : W.Bundle f.tgt)
    (s : W.Saturated f.tgt f.im) :
    V.Saturated (r.obj f.tgt) (r.arr f).im := by
  rw [W.saturated_im_iff (show f :ₒ f.src ⟶ f.tgt by wt) b] at s
  rw [V.saturated_im_iff (show r.arr f :ₒ r.obj f.src ⟶ _ by wt) (r.bundle b),
    r.shadow a b, ← g.cut_kerT, ← g.cut_imT,
    (r.deg (r.graph a) (a.reg_ker rfl)).2, (r.deg (r.graph b) (b.reg_im rfl)).2, r.d (r.graph a)]
  exact s

local instance : r.F.MidExact where
  mid {f l} h a b c := by
    change W.Bundle _ at a b c
    have m := h.mid
    have lb : W.Bundle l.src := m ▸ b
    have s : W.Saturated f.tgt f.im := by
      rw [m, h.eq]; exact c.saturated_ker (by wt)
    change Exact (r.arr f) (r.arr l)
    refine ⟨by wt, (r.saturated a b s).eq_of_eta ((r.bundle c).saturated_ker (by wt)) ?_⟩
    rw [V.η.cut_imT, V.η.cut_kerT, r.shadow a b, r.shadow lb c]
    exact (g.exact_arrT (W.η.exact_arrT h)).eq

local instance : r.F.ClosedSub where
  sub_closed m b := Coh.Bundle.of_mono b (by wt) m

local instance : r.F.PP := r.F.regPP

local instance : r.F.FlatImage where
  flat_sub a hi m := ((r.bundle a).of_mono hi m).flat

local instance : AdditiveDomain W.Bundle :=
  ⟨W.bundle_zero, Coh.Bundle.plus, fun i a => a.of_iso (by wt) i⟩

local instance : TensorDomain W.Bundle := ⟨W.bundle_one, Coh.Bundle.mul⟩

abbrev j (W : Coh) [W.Strict] := Map.inclusion W.Bundle

local instance : (j W).Spans where
  presents A := by
    obtain ⟨p, rfl, a, e⟩ := W.exists_cover A
    exact ⟨p.src, a, p.src, p.src.id, p, ⟨src_id _, tgt_id _⟩, by wt, by wt, e⟩

local instance : (j W).FlatImage where
  flat_sub a hi m := (Coh.Bundle.of_mono a hi m).flat

structure Good (H : W.C.Map V.C) [H.Sym] : Prop where
  obj {A : W.C.Ob} : W.Bundle A → H.ob A = r.obj A
  arr {f : W.C.Arr} : W.Bundle f.src → W.Bundle f.tgt → H.arr f = r.arr f
  unit : H.unit = 1
  split {A B : W.C.Ob} : W.Bundle A → W.Bundle B → H.split A B = (H.ob A * H.ob B).id

open AbelTheory

theorem good [AbelTheory] :
    ∃ (H : W.C.Map V.C) (_ : H.Total) (_ : H.PP) (_ : H.Sym), r.Good H := by
  obtain ⟨H, _, _, h⟩ := AbelTheory.extend (j W) r.F
    (fun _ _ _ _ e => e) (fun _ d => d)
  obtain ⟨_, k⟩ := AbelTheory.extend_sym h
  have o {A : W.C.Ob} (a : W.Bundle A) : H.ob A = r.F.ob A := h.ob A a
  refine ⟨H, inferInstance, inferInstance, inferInstance,
    ⟨o, fun {f} => h.arr f, ?_, ?_⟩⟩
  · have e := k.unit
    rw [(j W).unit_eq_one, ← id_one] at e
    rwa [H.arr_idT, comp_id (by wt), r.F.unit_eq_one] at e
  · intro A B a b
    have e := k.split A B a b
    change H.split A B ⊚ H.arr (A * B).id = _ at e
    rw [o a, o b]
    rwa [H.arr_idT, comp_id (by wt), r.F.split_id a b] at e

namespace Good

variable {r} {H : W.C.Map V.C} [H.Total] [H.PP] [H.Sym] (h : r.Good H)
include h

theorem bundle (a : W.Bundle A) : V.Bundle (H.ob A) := by
  rw [h.obj a]; exact r.bundle a

theorem d0 (a : W.Bundle A) : V.d (H.ob A) = W.d A := by
  rw [h.obj a]; exact r.d (r.graph a)

theorem d (A) : V.d (H.ob A) = W.d A := by
  obtain ⟨p, rfl, b, e⟩ := W.exists_cover A
  let i := p.src.incl p.ker
  have s : ShortExact i p := ⟨⟨tgt_incl .., im_incl p.ker_le_full⟩, mono_incl .., e⟩
  have l := V.d_shortExact (H.shortExact_arrT s)
  have t : W.Bundle i.tgt := s.mid.symm ▸ b
  have x := t.of_mono (show i :ₒ i.src ⟶ i.tgt by wt) s.mono
  rw [H.tgt_arr, H.src_arr, H.tgt_arr, h.d0 t, h.d0 x, W.d_shortExact s] at l
  exact add_left_cancel l.symm

theorem eta (a : W.Bundle A) :
    (V.η.comp H).ob A = (g.comp W.η).ob A := by
  rw [Map.comp_ob, h.obj a]; exact r.eta a

theorem shadow {f : W.C.Arr} (a : W.Bundle f.src) (b : W.Bundle f.tgt) :
    (V.η.comp H).arr f = (g.comp W.η).arr f := by
  rw [Map.comp_arr, h.arr a b]; exact r.shadow a b

theorem genIso : (j W).GeneratorIso (V.η.comp H) (g.comp W.η)
    (fun X => ((V.η.comp H).ob X).id) where
  on X a := ⟨src_id _, (tgt_id _).trans (h.eta a)⟩
  iso _ _ := iso_id _
  natural f a b := by
    change (g.comp W.η).arr f ⊚ _ = _ ⊚ (V.η.comp H).arr f
    rwₒ [← h.shadow a b, comp_id, id_comp]
  cuts X x U u := by
    change U ≤ X.full at u
    change W.Bundle X at x
    have a : W.Bundle (X.incl U).src := (src_incl X U).symm ▸ x.sub U
    have b : W.Bundle (X.incl U).tgt := (tgt_incl X U).symm ▸ x
    rw [map_id, inf_eq_left.mpr ((V.η.comp H).cut_le_fullT u),
      ← im_incl u, Map.cut_imT, Map.cut_imT, h.shadow a b]

omit h in
theorem unit_eta : (V.η.comp H).unit = V.η.arr H.unit := by
  rwₒ [Map.comp_unit, V.η.unit_eq_one, ← id_one, id_comp]

omit h in
theorem split_eta (A B : W.C.Ob) :
    (V.η.comp H).split A B = V.η.arr (H.split A B) := by
  rwₒ [Map.comp_split, V.η.split_idT, id_comp]

theorem unit_one : (V.η.comp H).unit = 1 := by
  rw [unit_eta, h.unit, V.η.arr_one]

theorem split_id {A B : W.C.Ob} (a : W.Bundle A) (b : W.Bundle B) :
    (V.η.comp H).split A B = ((V.η.comp H).ob A * (V.η.comp H).ob B).id := by
  rw [split_eta, h.split a b, V.η.arr_idT, V.η.ob_mulT]
  rfl

theorem monoidal [AbelTheory] (n : (V.η.comp H).Trans (g.comp W.η))
    (e : ∀ A, W.Bundle A → n.app A = ((V.η.comp H).ob A).id) :
    n.Monoidal := by
  apply AbelTheory.monoidal (j W) n
  · rw [e _ W.bundle_one, h.eta W.bundle_one, (g.comp W.η).unit_eq_one,
      (g.comp W.η).ob_one, h.unit_one, ← id_one, comp_id (by wt)]
  · intro X Y x y
    rw [show (j W).ob X = X from rfl, show (j W).ob Y = Y from rfl]
    change W.Bundle X at x
    change W.Bundle Y at y
    rw [(g.comp W.η).split_idT, h.split_id x y, e _ (x.mul y), e _ x, e _ y,
      h.eta (x.mul y), h.eta x, h.eta y, (g.comp W.η).ob_mulT, ← id_mul]

theorem adjust [AbelTheory] (rk : ∀ X, (g.ob X).rk = X.rk) :
    ∃ i, Coh.CanAdjust H g i ∧ ∀ A, W.Bundle A → i A = (V.η.ob (H.ob A)).id := by
  obtain ⟨n, iso, e⟩ := AbelTheory.extend_iso h.genIso
  have m := h.monoidal n e
  refine ⟨n.app, ⟨rk, h.bundle, h.d, n.on, fun A => iso _ (by wt),
    fun f => (n.natural' f (by wt) (by wt)).symm, ?_, ?_⟩, e⟩
  · rw [← unit_eta, ← m.unit]
    rwₒ [(g.comp W.η).unit_eq_one, ← id_one,
      id_comp ((n.on _).tgt.trans (g.comp W.η).ob_one)]
  · intro A B
    rwₒ [← split_eta, ← m.split, (g.comp W.η).split_idT,
      id_comp ((n.on _).tgt.trans ((g.comp W.η).ob_mulT _ _))]

end Good

theorem move [AbelTheory] [Coh.Strictifier] (rk : ∀ X, (g.ob X).rk = X.rk) :
    ∃ K : W.Map V, K.Over g ∧ ∀ ⦃A B⦄, r.rel A B → K.c.ob A = B := by
  obtain ⟨H, _, _, _, h⟩ := r.good
  obtain ⟨i, k, id⟩ := h.adjust rk
  obtain ⟨K, τ, over, iso, _, e⟩ := Coh.Strictifier.adjust k
  refine ⟨K, over, ?_⟩
  intro A B p
  have a := r.book.left p
  rw [← r.eq p, ← h.obj a]
  exact (V.isom (h.bundle a) (τ.on A) (iso A (by wt))
    ((e A).trans (id A a))).eq.symm

end Route
end Move

public section

theorem transports [Sheet.AbelTheory] [Coh.Strictifier] : Transports where
  extend h rk pres := by
    obtain ⟨r, incl⟩ := Move.enlarge h pres
    obtain ⟨K, over, eq⟩ := r.move rk
    exact ⟨K, over, fun _ _ p => eq (incl p)⟩

end
end OAI.NumberTheory.BSD.RADCOM.Envelope
