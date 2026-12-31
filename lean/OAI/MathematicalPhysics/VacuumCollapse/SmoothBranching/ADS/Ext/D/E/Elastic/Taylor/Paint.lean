module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Machine

/-!
# A differential-polynomial stencil rack

Concrete backend for the stencil algebras used in the expansion.
The variables are knob values (constant in the active variables) and
the coordinates themselves. Each token contributes a letter; it may
be a derivative (encoded by a word) of the input.

* `Tin` and `Tin.Dye`: generators and generated algebra.
* `Tin.rack`: package it as a stencil rack.
* `Tin.Channel`: primitive hypothesis holds if all tokens travel
  unchanged on a given route.
* `Tin.Dye.encode`: extract the differential polynomial.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix
open Oven Place Family

variable [FrameTheory] {F : Family} {V T : Type}

/-- Indexing derivatives: active input uses the first component,
ray-label input the second. -/
abbrev Word := List (Fin 3) × List (Fin 2)

/-- Generators. -/
structure Tin (F : Family) (V T : Type) where
  value (z : Zoom) (i : F.Case z) : V → K
  token : T → Word → F.Gas

namespace Tin
variable (t : Tin F V T)

def knob (v : V) : F.Gas := fun z i _ => t.value z i v

def coord (F : Family) (j : Fin 3) : F.Gas := fun _ _ x => x j

/-- Inside the stencil ring, with the given token mask. -/
inductive Dye : Set T → F.Gas → Prop
  | zero {I} : Dye I 0
  | sub {I f g} : Dye I f → Dye I g → Dye I (f-g)
  | mul {I J f g} : Dye I f → Dye J g → Disjoint I J → Dye (I ∪ J) (f*g)
  | congr {I f g} : Dye I f → F.Agree f g → Dye I g
  | cplx (a : ℂ) : Dye ∅ (F.cplx a)
  | knob (v) : Dye ∅ (t.knob v)
  | coord (j) : Dye ∅ (coord F j)
  | token (j w) : Dye {j} (t.token j w)

structure Safe : Prop where
  fee (v) : F.Err 0 (t.knob v)
  tau : t.Dye ∅ F.tau
  token (j w) : F.Err 0 (t.token j w)
  token_part (j w k) : t.Dye {j} (part k (t.token j w))

variable {t} {I J : Set T} {f g : F.Gas}

namespace Dye

theorem neg (h : t.Dye I f) : t.Dye I (-f) := by simpa using zero.sub h

theorem add (h : t.Dye I f) (k : t.Dye I g) : t.Dye I (f+g) := by simpa using h.sub k.neg

theorem act (h : t.Dye ∅ f) (k : t.Dye I g) : t.Dye I (f*g) := by
  simpa using h.mul k (by simp)

theorem one : t.Dye ∅ 1 := (cplx 1).congr (Area.of_all fun _ _ _ _ => map_one _)

theorem pow (h : t.Dye ∅ f) (n : ℕ) : t.Dye ∅ (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.act h

theorem cost (s : t.Safe) (h : t.Dye I f) : F.Err 0 f := by
  induction h with
  | zero => exact .zero
  | sub _ _ h k => exact h.sub k
  | mul _ _ _ h k => exact h.act k
  | congr _ e h => exact h.congr e
  | cplx a =>
    exact .of_holds (Area.of_all fun _ _ _ _ => Hol.const _)
      (Area.of_all fun _ _ _ _ => Price.complex a)
  | knob v => exact s.fee v
  | coord j =>
    exact .of_holds (Area.of_all fun _ _ _ _ => ((Hol.id (A:=Pnt)).apply j).linear (Algebra.linearMap K KC))
      (Area.of_all fun _ i x hx => ((F.sound i).box x hx j).ofK)
  | token j w => exact s.token j w

variable [ArcTheory]

omit [FrameTheory] in
theorem coord_der [Zoom] (x v : Pnt) (j : Fin 3) :
    difZ (fun y : Pnt => (y j : KC)) x v = v j := by
  let L : Pnt →ₗ[K] KC := (Algebra.linearMap K KC).comp (LinearMap.proj j)
  exact ((HolAt.id (x:=x)).difZ_linear L v).trans (congrArg L (difZ_id ..))

theorem partials (s : t.Safe) (h : t.Dye I f) (j) : t.Dye I (part j f) := by
  induction h with
  | zero => exact zero.congr (Area.of_all fun _ _ _ _ => (difZ_const ..).symm)
  | sub a b ha hb =>
    refine (ha.sub hb).congr ?_
    exact Area.mp (part_sub (a.cost s).warm (b.cost s).warm j) fun _ _ _ => Eq.symm
  | mul a b d ha hb =>
    refine ((ha.mul b d).add (a.mul hb d)).congr ?_
    exact Area.mp (part_mul (a.cost s).warm (b.cost s).warm j) fun _ _ _ => Eq.symm
  | congr _ e h =>
    exact h.congr ((Area.near e).mp fun _ _ _ g => difZ_congr g _)
  | cplx _ => exact zero.congr (Area.of_all fun _ _ _ _ => (difZ_const ..).symm)
  | knob _ => exact zero.congr (Area.of_all fun _ _ _ _ => (difZ_const ..).symm)
  | coord k =>
    unfold part Tin.coord
    simp only [coord_der,Pi.single_apply]
    split
    · simp only [KC.ofK_one]; exact one
    · simp only [KC.ofK_zero]; exact zero
  | token k w => exact s.token_part k w j

end Dye

def rack [ArcTheory] (t : Tin F V T) (s : t.Safe) (H : ℕ) : Rack F T where
  cut := H + 1
  pos := Nat.succ_pos _
  ink := t.Dye
  cost := Dye.cost s
  zero := Dye.zero
  neg := Dye.neg
  add := Dye.add
  mul := Dye.mul
  cplx := Dye.cplx
  tau := s.tau
  partials := Dye.partials s
  congr := Dye.congr

/-! ## Reindexing singleton ink -/

section
variable {Case' : Zoom → Type} {e : ∀ z : Zoom, Case' z → F.Case z}
  {V' T' : Type} {t' : Tin (F.reindex e) V' T'}

theorem Dye.reindex (h : t.Dye I f) (map : T → T') (inj : Function.Injective map)
    (k : ∀ v, t'.Dye ∅ (fun z i => t.knob v z (e z i)))
    (u : ∀ j w, t'.Dye {map j} (fun z i => t.token j w z (e z i))) :
    t'.Dye (map '' I) (fun z i => f z (e z i)) := by
  induction h with
  | zero => exact .zero
  | sub _ _ h g => exact h.sub g
  | mul _ _ d h g =>
    rw [Set.image_union]
    exact h.mul g (Set.disjoint_image_of_injective inj d)
  | congr _ d h => exact h.congr (Area.reindex e d)
  | cplx a => rw [Set.image_empty]; exact .cplx a
  | knob v => rw [Set.image_empty]; exact k v
  | coord j => rw [Set.image_empty]; exact .coord j
  | token j w => rw [Set.image_singleton]; exact u j w
end

/-! ## Extracting normal forms -/

abbrev Shape (F : Family) (T : Type) := Set T → F.Gas → Prop

/-- Additive span, allowing changes outside the price/area regime. -/
inductive Span (p : Shape F T) (I : Set T) : F.Gas → Prop
  | zero : Span p I 0
  | sub {f g : F.Gas} : Span p I f → Span p I g → Span p I (f-g)
  | congr {f g : F.Gas} : Span p I f → F.Agree f g → Span p I g
  | term {f : F.Gas} : p I f → Span p I f

variable {p : Shape F T}

theorem Span.add (a : Span p I f) (b : Span p I g) : Span p I (f+g) := by
  simpa using a.sub (Span.zero.sub b)

structure Normal (t : Tin F V T) (p : Shape F T) : Prop where
  mul {I J : Set T} {f g : F.Gas} : p I f → p J g → Disjoint I J → Span p (I ∪ J) (f*g)
  cplx (a) : Span p ∅ (F.cplx a)
  knob (v) : Span p ∅ (t.knob v)
  coord (j) : Span p ∅ (coord F j)
  token (j w) : Span p {j} (t.token j w)

theorem Span.mul (n : t.Normal p) (a : Span p I f) (b : Span p J g) (d : Disjoint I J) :
    Span p (I ∪ J) (f*g) := by
  induction a with
  | zero => rw [zero_mul]; exact .zero
  | sub _ _ a h => rw [sub_mul]; exact a.sub h
  | congr _ e a => exact a.congr (Area.mp e fun _ _ _ e => congrArg₂ (· * ·) e rfl)
  | term a =>
    induction b with
    | zero => rw [mul_zero]; exact .zero
    | sub _ _ b h => rw [mul_sub]; exact b.sub h
    | congr _ e b => exact b.congr (Area.mp e fun _ _ _ e => congrArg₂ (· * ·) rfl e)
    | term b => exact n.mul a b d

theorem Dye.span (n : t.Normal p) (a : t.Dye I f) : Span p I f := by
  induction a with
  | zero => exact .zero
  | sub _ _ a b => exact a.sub b
  | mul _ _ d a b => exact Span.mul n a b d
  | congr _ e a => exact a.congr e
  | cplx v => exact n.cplx v
  | knob v => exact n.knob v
  | coord j => exact n.coord j
  | token j w => exact n.token j w

/-! ## Primitive -/

variable {N : ℕ}

def Still (l : Route F N) (f : F.Gas) :=
  F.Agree (l.drift f) 0

def LineLift (l : Route F N) (f : F.Gas) :=
  F.Area fun z i x => LiftsOn
    (fun a => f z i ((l.rail z i).track (F.scene i) x a)) (Set.Icc 0 1)

structure Channel (t : Tin F V T) (l : Route F N) : Prop where
  ray (j) : t.Dye ∅ (fun z i x => (l.ray z i x j : KC))
  still (j w) : Still l (t.token j w)
  lift (j w) : LineLift l (t.token j w)

variable {l : Route F N}

theorem Dye.lift (c : t.Channel l) (a : t.Dye I f) : LineLift l f := by
  induction a with
  | zero => exact Area.of_all fun _ _ _ _ => .const _
  | sub _ _ a b => exact Area.pair a b fun _ _ _ => LiftsOn.sub
  | mul _ _ _ a b => exact Area.pair a b fun _ _ _ => LiftsOn.mul
  | congr _ e a =>
    refine Ev.pair e a fun z i e h x hx => (h x hx).congr ?_
    exact fun _ ha => e _ ((l.valid _).track hx ha)
  | cplx _ => exact Area.of_all fun _ _ _ _ => .const _
  | knob _ => exact Area.of_all fun _ _ _ _ => .const _
  | coord j =>
    refine Area.of_all fun z i x _ => LiftsOn.ofK ?_
    have w : LiftsOn ((l.rail z i).track (F.scene i) x) (Set.Icc 0 1) :=
      (LiftsOn.const _).add (.smul .id (.const _))
    exact w.apply j
  | token j w => exact c.lift j w

theorem travel (c : t.Channel l) {b : F.Spin}
    (h : ∀ j, t.Dye I (fun z i x => b z i x j)) :
    F.Ev fun z i => (l.rail z i).Travel (F.scene i) (b z i) :=
  (area_finite fun j => (h j).lift c).mp fun _ _ _ hb => LiftsOn.pi hb

namespace Channel

private def mono (t : Tin F V T) (l : Route F N) : Shape F T :=
  fun I f => ∃ (n : ℕ) (g : F.Gas), t.Dye I g ∧ Still l g ∧ f = g * coord F 2 ^ n

private theorem constant (a : t.Dye I f) (h : Still l f) :
    Span (mono t l) I f :=
  .term ⟨0,f,a,h,by rw [pow_zero,mul_one]⟩

variable [ArcTheory]

private theorem still_mul (s : t.Safe) (a : t.Dye I f) (b : t.Dye J g)
    (h : Still l f) (k : Still l g) :
    Still l (f*g) := by
  refine ((a.cost s).warm.at.and (b.cost s).warm.at).pair (Area.and h k) ?_
  rintro z i x ⟨u,v⟩ ⟨h,k⟩
  unfold Route.drift at *
  change difZ (fun y => f z i y * g z i y) x _ = 0
  rw [u.difZ_mul v,h,k]
  simp

private theorem height (z : Zoom) (i) (x) :
    difZ (coord F 2 z i) x (l.ray z i x) = 1 :=
  (Dye.coord_der ..).trans KC.ofK_one

private theorem coord_form (s : t.Safe) (c : t.Channel l) (j) :
    Span (mono t l) ∅ (coord F j) := by
  let f : F.Gas := fun z i x => (l.ray z i x j : KC)
  let g := coord F j - f * coord F 2
  have hf : t.Dye ∅ f := c.ray j
  have h₁ : t.Dye ∅ (coord F j) := .coord j
  have h₂ : t.Dye ∅ (coord F 2) := .coord 2
  have k : Span (mono t l) ∅ (f * coord F 2) :=
    .term ⟨1,f,hf,Area.of_all fun z i x _ => difZ_const (f z i x) x _,by rw [pow_one]⟩
  have u : Still l g := by
    refine (h₁.cost s).warm.at.pair (h₂.cost s).warm.at fun z i x a b => ?_
    let v := l.ray z i x
    let w : KC := v j
    change difZ (fun y => coord F j z i y - w * coord F 2 z i y) x v = 0
    rw [a.difZ_sub ((HolAt.const w).mul b),(HolAt.const w).difZ_mul b,
      difZ_const,height,zero_mul,mul_one,zero_add]
    exact sub_eq_zero.mpr (Dye.coord_der ..)
  simpa only [sub_add_cancel] using ((constant (h₁.sub (hf.act h₂)) u).add k)

private theorem normal (s : t.Safe) (c : t.Channel l) : t.Normal (mono t l) where
  mul := by
    rintro I J _ _ ⟨n,f,a,h,rfl⟩ ⟨m,g,b,k,rfl⟩ d
    exact .term ⟨n+m,f*g,a.mul b d,still_mul s a b h k,by rw [pow_add,mul_mul_mul_comm]⟩
  cplx _ := constant (.cplx _) (Area.of_all fun _ _ _ _ => difZ_const ..)
  knob _ := constant (.knob _) (Area.of_all fun _ _ _ _ => difZ_const ..)
  coord := coord_form s c
  token _ _ := constant (.token ..) (c.still ..)

/-- Primitive of an ink monomial. -/
private theorem primitive_one (s : t.Safe) (m : mono t l I f) :
    ∃ g, t.Dye I g ∧ F.Agree f (l.drift g) := by
  obtain ⟨n,f,a,h,rfl⟩ := m
  have b : t.Dye ∅ (coord F 2) := .coord 2
  refine ⟨_, (Dye.cplx ((n:ℂ)+1)⁻¹).act ((b.pow (n+1)).act a), ?_⟩
  refine (((a.cost s).warm.at).and ((b.cost s).warm.at)).pair h ?_
  rintro z i x ⟨u,v⟩ w
  change difZ _ _ _ = 0 at w
  let c := KC.complex ((n:ℂ)+1)⁻¹
  change _ * _ ^ n = difZ (fun y => c * ((coord F 2 z i y)^(n+1) * f z i y)) x _
  rw [(HolAt.const c).difZ_mul ((v.pow _).mul u),difZ_const,(v.pow _).difZ_mul u,
    v.difZ_pow,height,w]
  have hc : c * (↑(n+1 : ℕ)) = 1 := by
    rw [show c = (↑(n+1 : ℕ) : KC)⁻¹ by simp [c]]
    exact inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n)
  rw [zero_mul,zero_add,mul_zero,add_zero,mul_one,Nat.add_sub_cancel,
    mul_assoc,← mul_assoc c,hc,one_mul,mul_comm]

/-- Primitive hypothesis. -/
theorem primitive (c : t.Channel l) (s : t.Safe) (H : ℕ) (I) :
    (t.rack s H).Primitive l I := by
  intro f h
  have m := Dye.span (normal s c) h
  clear h
  induction m with
  | zero =>
    exact ⟨0,Dye.zero,Area.of_all fun _ _ _ _ => (difZ_const ..).symm⟩
  | sub _ _ a b =>
    obtain ⟨f,u,h⟩ := a
    obtain ⟨g,v,k⟩ := b
    refine ⟨f-g,Dye.sub u v,?_⟩
    refine (Area.and h k).pair (((Dye.cost s u).warm.at).and ((Dye.cost s v).warm.at)) ?_
    rintro z i x ⟨h,k⟩ ⟨u,v⟩
    exact (congrArg₂ (· - ·) h k).trans (u.difZ_sub v _).symm
  | congr _ e a =>
    obtain ⟨f,u,h⟩ := a
    exact ⟨f,u,Area.pair e h fun _ _ _ e => e.symm.trans⟩
  | term m => exact primitive_one s m

end Channel

/-! ## Encoding -/

section
variable [Fintype T]
open MvPolynomial
open scoped Classical

abbrev Poly (V : Type) := MvPolynomial (V ⊕ Fin 3) ℂ

def pigment (t : Tin F V T) (z : Zoom) (i : F.Case z) (x : Pnt) : Poly V →+* KC :=
  eval₂Hom KC.complex (KC.ofK ∘ Sum.elim (t.value z i) x)

def factor (t : Tin F V T) (I : Set T) (w : T → Word) : F.Gas :=
  fun z i x => ∏ j ∈ I.toFinset, t.token j (w j) z i x

def stroke (t : Tin F V T) (I : Set T) (w : T → Word) (p : Poly V) : F.Gas :=
  fun z i x => t.pigment z i x p * t.factor I w z i x

def paper (t : Tin F V T) : Shape F T :=
  fun I f => ∃ w p, f = t.stroke I w p

theorem factor_mul (t : Tin F V T) (w u : T → Word) (d : Disjoint I J) (z : Zoom) (i) (x) :
    t.factor I w z i x * t.factor J u z i x =
      t.factor (I ∪ J) (I.piecewise w u) z i x := by
  unfold factor
  rw [Set.toFinset_union,Finset.prod_union]
  · refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j e => ?_)
      (Finset.prod_congr rfl fun j e => ?_)
    · rw [Set.piecewise_eq_of_mem _ _ _ (Set.mem_toFinset.mp e)]
    · rw [Set.piecewise_eq_of_notMem _ _ _ (d.notMem_of_mem_right (Set.mem_toFinset.mp e))]
  · simpa using d

theorem normal_paper (t : Tin F V T) : t.Normal t.paper where
  mul := by
    rintro I J _ _ ⟨w,p,rfl⟩ ⟨u,q,rfl⟩ d
    refine .term ⟨I.piecewise w u,p*q,?_⟩
    funext z i x
    dsimp [stroke]
    rw [map_mul,← factor_mul _ _ _ d,mul_mul_mul_comm]
  cplx a := .term ⟨default,C a, by
    funext z i x; simp [stroke,pigment,factor,cplx]⟩
  knob v := .term ⟨default,X (.inl v), by
    funext z i x; simp [stroke,pigment,factor,knob]⟩
  coord j := .term ⟨default,X (.inr j), by
    funext z i x; simp [stroke,pigment,factor,coord]⟩
  token j w := .term ⟨fun _ => w,1,by funext z i x; simp [stroke,factor]⟩

theorem Dye.encode (a : t.Dye I f) : Span t.paper I f :=
  a.span t.normal_paper

end

end Tin

/-! ## Payloads

We can build tokens from either of two inputs:

* a function of the active variables,
* a launch function of the two transverse labels.

In both cases the token can address its partial derivatives.
-/

variable {N : ℕ}

namespace Tin
variable (t : Tin F V T)

structure Color (j : T) : Prop where
  token (w) : F.Err 0 (t.token j w)
  token_part (w k) : t.Dye {j} (part k (t.token j w))

def Bright (l : Route F N) :=
  ∀ k, t.Dye ∅ (fun z i _ => ((l.rail z i).knows (F.scene i) N k : KC))

variable {t} {l : Route F N}

theorem safe (fee : ∀ v, F.Err 0 (t.knob v)) (tau : t.Dye ∅ F.tau) (h : ∀ j, t.Color j) :
    t.Safe :=
  ⟨fee,tau,fun j => (h j).token,fun j => (h j).token_part⟩

namespace Bright

theorem mounted [ArcTheory] (b : t.Bright l) (s : t.Safe) (H : ℕ) :
    (t.rack s H).Mounted l :=
  ⟨⟨fun j => b (.germ j),fun j => Dye.coord j⟩,b⟩

theorem tau (b : t.Bright l) : t.Dye ∅ F.tau := b .tau

theorem tilt (b : t.Bright l) : t.Dye ∅
    (fun z i _ => ((l.rail z i).tilt (F.scene i) : KC)) := by
  refine ((b .z).sub ((b.tau.pow 3).act
    ((((b .z).pow 2).add ((b .x).pow 2)).act (.cplx 2⁻¹)))).congr ?_
  refine Area.of_all fun z i x _ => ?_
  simp [Rail.knows,Rail.tilt,Rail.cost,(F.sound i).shift,Family.tau,cplx,div_eq_mul_inv,map_ofNat]

theorem ray (b : t.Bright l) (j) : t.Dye ∅ (fun z i x => (l.ray z i x j : KC)) := by
  fin_cases j
  · exact b.tilt
  · exact b .x
  · simp [Route.ray,Rail.ray]
    exact .one

end Bright
end Tin

namespace Family

omit [FrameTheory] in
/-- Iterated partial, outermost index first. -/
def letter [Zoom] {n : ℕ} (f : KV n → KC) : List (Fin n) → KV n → KC
  | [] => f
  | j :: w => fun x => difZ (letter f w) x (Pi.single j 1)

def markX (F : Family) (f : F.Gas) (w : Word) : F.Gas :=
  fun z i => letter (f z i) w.1

abbrev Launch (F : Family) := ∀ z : Zoom, F.Case z → KV 2 → KC

end Family

namespace Tin
variable {t : Tin F V T} {j : T}

def Local (t : Tin F V T) (j : T) (f : F.Gas) : Prop :=
  t.token j = F.markX f

theorem Local.dye {f} (h : t.Local j f) : t.Dye {j} f := by
  have a := Dye.token (t:=t) j ([],[])
  rw [show t.token j = _ from h] at a
  exact a

theorem Local.color [ArcTheory] {f} (h : t.Local j f) (a : F.Err 0 f) : t.Color j := by
  unfold Local at h
  constructor
  · rintro ⟨r,s⟩
    rw [h]
    induction r with
    | nil => exact a
    | cons k r ih => exact ih.part k
  · rintro ⟨r,s⟩ k
    have g := Dye.token (t:=t) j (k::r,s)
    rw [h] at g ⊢
    exact g

end Tin

namespace Route

variable (l : Route F N)

def along (f : F.Launch) : F.Gas :=
  fun z i x => f z i ((l.rail z i).Y (F.scene i) x)

def markY (f : F.Launch) (w : Word) : F.Gas :=
  l.along (fun z i => letter (f z i) w.2)

end Route

namespace Rail

variable [Zoom] (l : Rail) (s : Scene)

omit [FrameTheory] in
section

def label : Pnt →ₗ[K] KV 2 where
  toFun := l.Y s
  map_add' := by intro x y; ext j; fin_cases j <;> simp [Y] <;> ring
  map_smul' := by intro c x; ext j; fin_cases j <;> simp [Y] <;> ring

theorem label_ray : l.label s (l.ray s) = 0 := by
  change l.Y _ _ = _
  ext j; fin_cases j <;> simp [Y,ray]

theorem label_der (f : KV 2 → KC) (x v) :
    difZ (fun y => f (l.Y s y)) x v = difZ f (l.Y s x) (l.label s v) := by
  change difZ (fun y => f (l.label s y)) x v = _
  rw [← difZ_line]
  simp only [map_add,map_smul]
  exact difZ_line

theorem track_same (x u) :
    l.Y s (l.track s x u) = l.Y s x := by
  change l.label _ _ = _
  rw [track,map_add,map_smul,map_smul,label_ray,smul_zero,smul_zero,add_zero]
  rfl

def turn : Fin 2 → Fin 3 := ![1,0]

theorem at_turn (j) : l.label s (Pi.single (turn j) 1) = Pi.single j 1 := by
  change l.Y _ _ = _
  ext k
  fin_cases j <;> fin_cases k <;> simp [Y,turn]

end

variable {l s}

theorem Valid.maps (a : l.Valid s N) (b : s.Sound) (p : 0 ≤ s.d/5) (x : Pnt) :
    Set.MapsTo (l.Y s) (disc s.w x) (disc s.w (l.Y s x)) := by
  have ν : Price 0 s.ν := by rw [b.shift]; simpa using (b.tau.price.mono p).pow 3
  have c : Price 0 l.cost := by
    have h : Price 0 (2⁻¹ : K) := by simpa [map_ofNat] using Price.real 2⁻¹
    simpa [cost,div_eq_mul_inv] using ((a.z.pow 2).add (a.x.pow 2)).mul h
  have t : Price 0 (l.tilt s) := a.z.sub (by simpa using ν.mul c)
  intro y hy
  change High _ (l.label s y - l.label s x)
  rw [← map_sub]
  have k := high_pi_iff.mp hy
  refine high_pi_iff.mpr fun j => ?_
  fin_cases j
  · exact (k 1).sub (by simpa using a.x.mul_high (k 2))
  · exact (k 0).sub (by simpa using t.mul_high (k 2))

end Rail

namespace Route

variable (l : Route F N)

theorem along_err {f : F.Launch}
    (h : ∀ (z : Zoom) (i) (x), x ∈ (F.scene i).area →
      Hol (f z i) (disc (F.w i) ((l.rail z i).Y (F.scene i) x)) ∧
      Price (-F.w i) (l.along f z i x)) :
    F.Err 0 (l.along f) := by
  refine ⟨F.dp.mp (fun z i p x hx =>
    (h z i x hx).1.comp (Hol.id.linear ((l.rail z i).label _))
      ((l.valid i).maps (F.sound i) p.le x)),
    1, Area.of_all fun z i x hx => ?_⟩
  simpa using (h z i x hx).2

theorem still (f) : Tin.Still l (l.along f) :=
  Area.of_all fun _ _ _ _ => by
    unfold drift ray along
    rw [Rail.label_der,Rail.label_ray,difZ_dir_zero]
    rfl

theorem lift (f) : Tin.LineLift l (l.along f) := by
  refine Area.of_all fun z i x _ => ?_
  simp only [along, Rail.track_same]
  exact LiftsOn.const _

theorem turn (f) (j w) :
    part (Rail.turn j) (l.markY f w) = l.markY f (w.1, j::w.2) := by
  funext z i x
  unfold part markY along
  rw [Rail.label_der,Rail.at_turn]
  rfl

theorem markY_err [ArcTheory] {f} (h : F.Err 0 (l.along f)) (w) :
    F.Err 0 (l.markY f w) := by
  obtain ⟨r,s⟩ := w
  induction s with
  | nil => exact h
  | cons j s ih =>
    rw [← turn _ _ j (r,s)]
    exact ih.part _

end Route

namespace Tin

variable {t : Tin F V T} {l : Route F N} {j : T}

private theorem all_parts [ArcTheory] (b : t.Bright l) {I f}
    (h : F.Warm f) (s : Still l f)
    (a : ∀ j, t.Dye I (part (Rail.turn j) f)) (k : Fin 3) :
    t.Dye I (part k f) := by
  fin_cases k
  · exact a 1
  · exact a 0
  · refine ((((b.ray 0).act (a 1)).add ((b.ray 1).act (a 0))).neg).congr ?_
    refine h.at.pair s fun z i x hf hs => ?_
    unfold Route.drift at hs
    rw [← steer hf,Fin.sum_univ_three] at hs
    rw [show l.ray z i x 2 = 1 from rfl, KC.ofK_one, one_mul] at hs
    exact (eq_neg_of_add_eq_zero_right hs).symm

def Flying (t : Tin F V T) (l : Route F N) (j : T) (f : F.Launch) :=
  t.token j = l.markY f

namespace Flying

variable {f : F.Launch}

theorem dye_mark (h : t.Flying l j f) (w) : t.Dye {j} (l.markY f w) := by
  rw [← show _ = l.markY f from h]; exact .token ..

theorem dye (h : t.Flying l j f) : t.Dye {j} (l.along f) :=
  h.dye_mark ([],[])

theorem channel [Subsingleton T] (h : t.Flying l j f) (b : t.Bright l) :
    t.Channel l := by
  unfold Flying at h
  refine ⟨b.ray,fun k w => ?_,fun k w => ?_⟩
  · rw [Subsingleton.elim k j,h]; exact l.still _
  · rw [Subsingleton.elim k j,h]; exact l.lift _

theorem color [ArcTheory] (h : t.Flying l j f) (b : t.Bright l) (e : F.Err 0 (l.along f)) :
    t.Color j := by
  have g := h.dye_mark
  unfold Flying at h
  constructor
  · rw [h]; exact l.markY_err e
  · intro w k
    rw [h]
    refine all_parts b (l.markY_err e w).warm (l.still _) (fun u => ?_) k
    rw [Route.turn]
    exact g _

end Flying
end Tin

namespace Family

abbrev Knob (F : Family) := ∀ z : Zoom, F.Case z → K

def Paints (F : Family) (k : F.Knob) :=
  F.Err 0 (fun z i _ => (k z i : KC))

theorem paints {k : F.Knob} (h : ∀ (z : Zoom) (i), Price (-F.w i) (k z i)) :
    F.Paints k :=
  ⟨Area.of_all fun _ _ _ _ => Hol.const _,
   1, Area.of_all fun z i _ _ => by simpa using (h z i).ofK⟩

theorem paints_germ (v) : F.Paints (fun _ i => (F.scene i).germ v) :=
  ⟨Area.of_all fun _ _ _ _ => Hol.const _,
   germFee v, Area.of_all fun _ i _ _ => by simpa [w] using ((F.sound i).germ v).ofK⟩

theorem paints_tau : F.Paints (fun _ i => (F.scene i).τ) :=
  tau_err.mono (F.dp.mp fun _ _ => le_of_lt)

end Family

theorem Route.paints (l : Route F N) (v) :
    F.Paints (fun z i => (l.rail z i).knows (F.scene i) N v) := by
  cases v with
  | germ v => exact paints_germ v
  | tau => exact paints_tau
  | x => exact Family.paints fun _ i => (l.valid i).x.mono (neg_nonpos.mpr (F.wn i))
  | z => exact Family.paints fun _ i => (l.valid i).z.mono (neg_nonpos.mpr (F.wn i))
  | weight => exact Family.paints fun _ i => (l.valid i).weight
  | invWeight => exact Family.paints fun _ i => (l.valid i).low.inv
  | shearA => exact Family.paints fun _ i => (l.valid i).shearA
  | shearX => exact Family.paints fun _ i => (l.valid i).shearX
  | curve r v =>
    refine Family.paints fun z i => ?_
    rw [Rail.knows]
    split
    · rename_i h
      exact (l.valid i).curve h.1 h.2 v
    · exact Price.zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor
