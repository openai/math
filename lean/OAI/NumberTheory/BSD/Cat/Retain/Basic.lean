module

public import OAI.NumberTheory.BSD.Cat.Seed
public import OAI.NumberTheory.BSD.Cat.Compose

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model

open Stage Stage.Obj

variable {S : AddSeed} {G : Stage} {M : S.Model G}

/-- Choice of subobjects of seed objects to retain. -/
structure Retain (M : S.Model G) where
  ok (a : S.Obj) : (M.obj a).Cut → Prop
  top (a) : ok a ⊤
  bot (a) : ok a ⊥
  inf {a U V} : ok a U → ok a V → ok a (U ⊓ V)
  map {a b} (f : a ⟶ₚ b) {U} : ok a U → ok b ((M.map f).map U)
  comap {a b} (f : a ⟶ₚ b) {V} : ok b V → ok a ((M.map f).comap V)

namespace Retain

variable {a b c : S.Obj} {X Y Z : G.Obj}
variable (R : M.Retain)

/-! ## PP logic -/

def Has (a : S.Obj) (P : M.obj a → Prop) : Prop :=
  ∃ U, R.ok a U ∧ ∀ z, z ∈ U ↔ P z

theorem has_mem {U} : R.ok a U → R.Has a (· ∈ U) := fun hu => ⟨U, hu, fun _ => .rfl⟩

theorem has_eq (f g : a ⟶ₚ b) : R.Has a fun z => M.map f z = M.map g z := by
  refine ⟨_, R.comap (f-g) (R.bot b), ?_⟩
  simp [sub_eq_zero]

namespace Has

variable {R}
variable {P Q : M.obj a → Prop}

theorem congr (h : R.Has a P) (e : ∀ z, P z ↔ Q z) : R.Has a Q :=
  (funext fun z => propext (e z)) ▸ h

theorem and (h : R.Has a P) (k : R.Has a Q) : R.Has a (fun z => P z ∧ Q z) := by
  obtain ⟨_,hu,eu⟩ := h
  obtain ⟨_,hv,ev⟩ := k
  exact ⟨_, R.inf hu hv, fun z => and_congr (eu z) (ev z)⟩

theorem ok {U : (M.obj a).Cut} (h : R.Has a (· ∈ U)) : R.ok a U := by
  obtain ⟨V,hv,e⟩ := h
  have : V = U := Cut.ext e
  exact this ▸ hv

theorem pull (h : R.Has a P) (f : b ⟶ₚ a) : R.Has b fun z => P (M.map f z) := by
  obtain ⟨_,hu,e⟩ := h
  exact ⟨_, R.comap f hu, fun _ => e _⟩

theorem push (h : R.Has a P) (f : a ⟶ₚ b) :
    R.Has b fun z => ∃ y, P y ∧ M.map f y = z := by
  obtain ⟨_,hu,e⟩ := h
  exact ⟨_, R.map f hu, by simp only [Hom.mem_map, e, implies_true]⟩

theorem ex {P : M.obj a → M.obj b → Prop}
    (h : R.Has (S.prod a b) fun z => P (M.map (S.fst a b) z) (M.map (S.snd a b) z)) :
    R.Has a (fun z => ∃ y, P z y) := by
  refine (h.push (S.fst ..)).congr ?_
  intro z
  constructor
  · rintro ⟨_,hz,rfl⟩
    exact ⟨_,hz⟩
  · rintro ⟨y,hy⟩
    obtain ⟨u,hu⟩ := (M.prodIso a b).surjective (z,y)
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hu
    exact ⟨u,hy,rfl⟩

end Has

/-! ## Interval presentations and graphs -/

/-- Present a generic object as an interval in a seed object. -/
structure Rep (a : S.Obj) (X : G.Obj) where
  C : G.Obj
  i : C ⟶ₒ M.obj a
  p : C ⟶ₒ X
  inj : Function.Injective i
  surj : Function.Surjective p
  ok_dom : R.ok a i.range
  ok_null : R.ok a (i.map p.ker)

namespace Rep

variable {R}

def Graph (x : R.Rep a X) (y : R.Rep b Y) (f : X ⟶ₒ Y)
    (u : M.obj a) (v : M.obj b) : Prop :=
  ∃ s t, x.i s = u ∧ y.i t = v ∧ f (x.p s) = y.p t

def Wire (x : R.Rep a X) (y : R.Rep b Y) (f : X ⟶ₒ Y) : Prop :=
  R.Has (S.prod a b) fun z => x.Graph y f (M.map (S.fst ..) z) (M.map (S.snd ..) z)

variable {x : R.Rep a X} {y : R.Rep b Y} {z : R.Rep c Z} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}

theorem Wire.test (h : x.Wire y f) {w : S.Obj} (α : w ⟶ₚ a) (β : w ⟶ₚ b) :
    R.Has w fun v => x.Graph y f (M.map α v) (M.map β v) := by
  refine (Has.pull h (S.pair α β)).congr ?_
  intro v
  rw [← Hom.comp_apply, ← M.map_comp, S.fst_pair,
      ← Hom.comp_apply (M.map (S.snd ..)), ← M.map_comp, S.snd_pair]

theorem Wire.comp (hg : y.Wire z g) (hf : x.Wire y f) : x.Wire z (g ∘ₒ f) := by
  have ex : R.Has (S.prod a c) fun v =>
      ∃ u, x.Graph y f (M.map (S.fst ..) v) u ∧ y.Graph z g u (M.map (S.snd ..) v) := by
    apply Has.ex
    simpa only [map_comp, Hom.comp_apply] using
      (hf.test (S.fst a c ∘ₚ S.fst ..) (S.snd ..)).and
        (hg.test (S.snd ..) (S.snd .. ∘ₚ S.fst ..))
  refine ex.congr (fun v => ?_)
  constructor
  · rintro ⟨_, ⟨s,t,hs,rfl,e⟩, t', w, et, hw, d⟩
    cases y.inj et
    exact ⟨s,w,hs,hw,(congrArg g e).trans d⟩
  · rintro ⟨s,w,hs,hw,e⟩
    obtain ⟨t,ht⟩ := y.surj (f (x.p s))
    exact ⟨y.i t, ⟨s,t,hs,rfl,ht.symm⟩, t,w,rfl,hw,(congrArg g ht).trans e⟩

theorem Wire.symm (e : X ≅ₒ Y) (h : x.Wire y e.hom) : y.Wire x e.symm.hom := by
  refine (h.test (S.snd b a) (S.fst ..)).congr (fun v => ?_)
  constructor
  · rintro ⟨s,t,hs,ht,h⟩
    exact ⟨t,s,ht,hs,h ▸ e.symm_apply_apply _⟩
  · rintro ⟨t,s,ht,hs,h⟩
    exact ⟨s,t,hs,ht,h ▸ e.apply_symm_apply _⟩

/-- A spanning witness for a wire: enough pairs to cover the domain. -/
structure Span (x : R.Rep a X) (y : R.Rep b Y) (f : X ⟶ₒ Y) where
  d : S.Obj
  D : G.Obj
  j : D ⟶ₒ M.obj d
  α : d ⟶ₚ a
  β : d ⟶ₚ b
  s : D ⟶ₒ x.C
  t : D ⟶ₒ y.C
  ok : R.ok d j.range
  surj : Function.Surjective s
  left : x.i ∘ₒ s = M.map α ∘ₒ j
  right : y.i ∘ₒ t = M.map β ∘ₒ j
  comm : f ∘ₒ x.p ∘ₒ s = y.p ∘ₒ t

theorem Span.wire (w : x.Span y f) : x.Wire y f := by
  let k := S.prod a b
  have ex : R.Has k fun v => ∃ u ∈ w.j.range,
      M.map w.α u = M.map (S.fst ..) v ∧
      M.map (S.snd ..) v - M.map w.β u ∈ y.i.map y.p.ker := by
    apply Has.ex
    have h1 := (R.has_mem w.ok).pull (S.snd k w.d)
    have h2 := R.has_eq (w.α ∘ₚ S.snd k w.d) (S.fst .. ∘ₚ S.fst ..)
    have h3 := (R.has_mem y.ok_null).pull ((S.snd .. ∘ₚ S.fst k w.d) - w.β ∘ₚ S.snd ..)
    simpa only [map_sub, map_comp, Hom.sub_apply, Hom.comp_apply] using h1.and (h2.and h3)
  have L (d : w.D) : x.i (w.s d) = M.map w.α (w.j d) := DFunLike.congr_fun w.left d
  have R' (d : w.D) : y.i (w.t d) = M.map w.β (w.j d) := DFunLike.congr_fun w.right d
  have C (d : w.D) : f (x.p (w.s d)) = y.p (w.t d) := DFunLike.congr_fun w.comm d
  refine ex.congr (fun v => ?_)
  constructor
  · rintro ⟨u,hu,h,e⟩
    obtain ⟨d,rfl⟩ := Hom.mem_range.mp hu
    obtain ⟨t,ht,et⟩ := Hom.mem_map.mp e
    refine ⟨w.s d, t + w.t d, (L d).trans h, ?_, ?_⟩
    · rw [_root_.map_add, et, R', sub_add_cancel]
    · rw [_root_.map_add, Hom.mem_ker.mp ht, zero_add, C]
  · rintro ⟨s,t,hs,ht,e⟩
    obtain ⟨d,rfl⟩ := w.surj s
    refine ⟨w.j d, w.j.range_mem d, (L d).symm.trans hs, Hom.mem_map.mpr ⟨t-w.t d, ?_, ?_⟩⟩
    · rw [Hom.mem_ker, _root_.map_sub, ← e, C, sub_self]
    · rw [_root_.map_sub, ht, R']

/-- A seed arrow acting on intervals induces a wire. -/
theorem Wire.of_map (x : R.Rep a X) (y : R.Rep b Y) (f : X ⟶ₒ Y)
    (α : a ⟶ₚ b) (g : x.C ⟶ₒ y.C)
    (h : y.i ∘ₒ g = M.map α ∘ₒ x.i)
    (e : f ∘ₒ x.p = y.p ∘ₒ g) : x.Wire y f :=
  Span.wire ⟨a, x.C, x.i, S.id a, α, x.C.id, g,
    x.ok_dom, Function.surjective_id, by rw [M.map_id]; rfl, h, e⟩

theorem Wire.span (h : x.Wire y f) : Nonempty (x.Span y f) := by
  let s := x.C.fst y.C
  let t := x.C.snd y.C
  let U := (f ∘ₒ x.p ∘ₒ s - y.p ∘ₒ t).ker
  have hm (d : x.C ×ₒ y.C) : d ∈ U ↔ f (x.p d.1) = y.p d.2 := sub_eq_zero
  let j := (M.prodIso a b).symm.hom ∘ₒ x.i.prodMap y.i ∘ₒ U.incl
  have ej (d : U.sub) :
      M.prodIso a b (j d) = (x.i d.1.1, y.i d.1.2) :=
    (M.prodIso a b).apply_symm_apply _
  have L (d : U.sub) : x.i d.1.1 = M.map (S.fst ..) (j d) := congrArg Prod.fst (ej d).symm
  have R' (d : U.sub) : y.i d.1.2 = M.map (S.snd ..) (j d) := congrArg Prod.snd (ej d).symm
  refine ⟨⟨S.prod a b, U.sub, j, S.fst .., S.snd .., s ∘ₒ U.incl, t ∘ₒ U.incl, ?_, ?_,
    Hom.ext L, Hom.ext R', Hom.ext fun d => (hm _).mp d.2⟩⟩
  · refine Has.ok (Has.congr h (fun v => ?_))
    rw [Hom.mem_range]
    constructor
    · rintro ⟨s,t,hs,ht,e⟩
      refine ⟨⟨(s,t), (hm _).mpr e⟩, (M.prodIso a b).injective ?_⟩
      exact (ej _).trans (Prod.ext hs ht)
    · rintro ⟨d,rfl⟩
      exact ⟨_,_,L d,R' d,(hm _).mp d.2⟩
  · intro s
    obtain ⟨t,ht⟩ := y.surj (f (x.p s))
    exact ⟨⟨(s,t), (hm _).mpr ht.symm⟩, rfl⟩

theorem wire_id (x : R.Rep a X) : x.Wire x X.id :=
  Wire.of_map x x X.id (S.id a) x.C.id (by rw [M.map_id]; rfl) rfl

theorem wire_zero (x : R.Rep a X) (y : R.Rep b Y) : x.Wire y 0 :=
  Wire.of_map x y 0 0 0 (by ext; simp) (by ext; simp)

theorem Wire.sub {g : X ⟶ₒ Y} (hf : x.Wire y f) (hg : x.Wire y g) :
    x.Wire y (f - g) := by
  have ex : R.Has (S.prod a b) fun v =>
      ∃ u, x.Graph y f (M.map (S.fst ..) v) (M.map (S.snd ..) v + u) ∧
           x.Graph y g (M.map (S.fst ..) v) u := by
    apply Has.ex
    have h := (hf.test (S.fst a b ∘ₚ S.fst ..) ((S.snd a b ∘ₚ S.fst ..) + S.snd ..)).and
        (hg.test (S.fst .. ∘ₚ S.fst ..) (S.snd ..))
    rw [M.map_add] at h
    simpa only [map_comp, Hom.add_apply, Hom.comp_apply] using h
  refine ex.congr (fun v => ?_)
  constructor
  · rintro ⟨_,⟨s,t,hs,ht,e⟩,s',u,hs',rfl,d⟩
    cases x.inj (hs.trans hs'.symm)
    refine ⟨s,t-u,hs,?_,?_⟩
    · rw [_root_.map_sub, ht, add_sub_cancel_right]
    · rw [_root_.map_sub, Hom.sub_apply, e, d]
  · rintro ⟨s,t,hs,ht,e⟩
    obtain ⟨u,hu⟩ := y.surj (g (x.p s))
    refine ⟨y.i u, ⟨s,t+u,hs,?_,?_⟩, s,u,hs,rfl,hu.symm⟩
    · rw [_root_.map_add, ht]
    · rw [_root_.map_add, ← e, Hom.sub_apply, hu, sub_add_cancel]

def wires (x : R.Rep a X) (y : R.Rep b Y) : AddSubgroup (X ⟶ₒ Y) where
  carrier := {f | x.Wire y f}
  zero_mem' := x.wire_zero y
  neg_mem' := by
    intro f hf
    rw [← zero_sub]
    exact (x.wire_zero y).sub hf
  add_mem' := by
    intro f g hf hg
    rw [← sub_neg_eq_add, ← zero_sub g]
    exact Wire.sub hf ((x.wire_zero y).sub hg)

/-! ## Cuts -/

/-- Pull back a cut along the interval presentation. -/
def pull (x : R.Rep a X) (U : X.Cut) : (M.obj a).Cut := x.i.map (x.p.comap U)

def Ok (x : R.Rep a X) (U : X.Cut) : Prop := R.ok a (x.pull U)

theorem Wire.ok_range (h : x.Wire y f) : y.Ok f.range := by
  refine Has.ok ((Has.push h (S.snd a b)).congr (fun v => ?_))
  rw [pull, Hom.mem_map]
  constructor
  · rintro ⟨_,⟨s,t,-,ht,e⟩,rfl⟩
    exact ⟨t, Hom.mem_range.mpr ⟨_,e⟩, ht⟩
  · rintro ⟨t,h,rfl⟩
    obtain ⟨u,hu⟩ := Hom.mem_range.mp (Hom.mem_comap.mp h)
    obtain ⟨s,rfl⟩ := x.surj u
    obtain ⟨z,e⟩ := (M.prodIso a b).surjective (x.i s, y.i t)
    exact ⟨z, ⟨s,t,congrArg Prod.fst e.symm,congrArg Prod.snd e.symm,hu⟩, congrArg Prod.snd e⟩

theorem Wire.ok_ker (h : x.Wire y f) : x.Ok f.ker := by
  refine Has.ok ((h.test (S.id a) 0).congr (fun v => ?_))
  rw [pull, Hom.mem_map, map_id, map_zero, Obj.id_apply, Hom.zero_apply]
  constructor
  · rintro ⟨s,t,hs,ht,e⟩
    have : t = 0 := y.inj (ht.trans (_root_.map_zero y.i).symm)
    exact ⟨s, show f (x.p s) = 0 by simp [e, this], hs⟩
  · rintro ⟨s,h,hs⟩
    exact ⟨s,0,hs,_root_.map_zero _, by rw [_root_.map_zero]; exact h⟩

end Rep
end Retain
end OAI.NumberTheory.ShaFiniteness.AddSeed.Model
