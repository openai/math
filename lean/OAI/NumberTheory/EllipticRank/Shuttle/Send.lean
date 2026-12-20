module
public import OAI.NumberTheory.EllipticRank.Shuttle.Cable
public import OAI.NumberTheory.EllipticRank.HX.Spell
public import OAI.NumberTheory.EllipticRank.HX.Matrix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi
variable {z : Input} {r : Zoom z} {m : Mill z} {M : Mill r.high}

/-- A cable preserving numerator and denominator. -/
structure Shuttle (c : Chute r m M) (X : M.C.Obj) (x : m.C.Obj)
    extends Cable c X.wire x.wire where
  num : toCable.zip X.num = x.num
  den : toCable.zip X.den = x.den

namespace Shuttle
variable {c : Chute r m M}
variable {X Y Z T : M.C.Obj} {x y v t : m.C.Obj}
variable {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]
variable (p : Shuttle c X x) (q : Shuttle c Y y) (k : Shuttle c Z v)

/-- Transfer cuts by zip. -/
def send (U : X.Sub) : x.Sub where
  zone := p.zip U.zone
  lo := p.den ▸ p.mono U.lo
  hi := p.num ▸ p.mono U.hi

@[legal] theorem legal_send : Legal p.send := by unfold send; legal

theorem zone (U : X.Sub) : (p.send U).zone = p.zip U.zone := rfl

@[simp] theorem send_top : p.send ⊤ = ⊤ := Obj.Sub.zone_injective p.num
@[simp] theorem send_bot : p.send ⊥ = ⊥ := Obj.Sub.zone_injective p.den

@[simp] theorem send_inf (U V : X.Sub) :
    p.send (U ⊓ V) = p.send U ⊓ p.send V :=
  Obj.Sub.zone_injective (p.zip_inf _ _)

@[simp] theorem send_sup (U V : X.Sub) :
    p.send (U ⊔ V) = p.send U ⊔ p.send V :=
  Obj.Sub.zone_injective (p.zip_sup _ _)

theorem send_mono : Monotone p.send := fun _ _ h =>
  Obj.Sub.zone_le.mp (p.mono (Obj.Sub.zone_le.mpr h))

theorem ht_send (U : X.Sub) :
    (M.ht U.zone).val =ₐ[z.G.v] (m.ht (p.send U).zone).val :=
  p.ht_zip U.zone

theorem dim_send (U : X.Sub) :
    U.dim.val =ₐ[z.G.v] (p.send U).dim.val := by
  unfold Obj.Sub.dim; rw [zone,←p.den]
  rw [Scale.R.val_sub,Scale.R.val_sub]
  change _ - _ ≺ₐ[z.G.v] 1
  rw [sub_sub_sub_comm]
  trop [p.dim_zip U.zone,p.dim_zip X.den]

def prod : Shuttle c (X ×ₕ Y) (x ×ₕ y) where
  toCable := p.toCable.prod q.toCable
  num := (p.zip_prod _ _ _).trans (by rw [p.num,q.num])
  den := (p.zip_prod _ _ _).trans (by rw [p.den,q.den])

@[simp] theorem send_prod (U : X.Sub) (V : Y.Sub) :
    (p.prod q).send (U.prod V) = (p.send U).prod (q.send V) :=
  Obj.Sub.zone_injective (p.zip_prod _ _ _)

def pow (I : NSA.Obj.{0}) [z.G.Small I] :
    letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    Shuttle c (X.pow I) (x.pow I) := by
  letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
  exact {
    toCable := p.toCable.pow I
    num := by rw [Obj.pi_num, Obj.pi_num, Cable.zip_pow, p.num]
    den := by rw [Obj.pi_den, Obj.pi_den, Cable.zip_pow, p.den] }

@[simp] theorem send_pow (U : X.Sub) :
    letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    (p.pow I).send (U.pow I) = (p.send U).pow I := by
  have : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
  apply Obj.Sub.zone_injective
  rw [zone, Obj.Sub.zone_pi,Obj.Sub.zone_pi]
  exact p.zip_pow

/-- A knot ties wire spellings plainly across this shuttle pair. -/
def Knot (f : X ⟶ₕ Y) (g : x ⟶ₕ y) : Prop :=
  ∃ a : Spell f, ∃ b : Spell g, ∀ u : M.C.Pin ⊤ X.wire,
    M.C.act q.out (M.C.act a.val u) =
      M.C.act (r.upMap b.val) (M.C.act p.out u)

namespace Knot

theorem id : p.Knot p (Hom.id X) (Hom.id x) := by
  refine ⟨Spell.id X, Spell.id x, fun u => ?_⟩
  change M.C.act p.out (M.C.act (Knobs.id _) u) = M.C.act (Knobs.id _) (M.C.act p.out u)
  simp

theorem zero : p.Knot q 0 0 := by
  refine ⟨Spell.zero _ _, Spell.zero _ _, fun u => ?_⟩
  change M.C.act q.out (M.C.act 0 u) = M.C.act 0 (M.C.act p.out u)
  simp

theorem fst : (p.prod q).Knot p (Hom.fst X Y) (Hom.fst x y) := by
  refine ⟨Spell.fst .., Spell.fst .., fun u => ?_⟩
  change M.C.act p.out u.fst = (M.C.act (p.out.prod q.out) u).fst
  simp [act_prod]

theorem snd : (p.prod q).Knot q (Hom.snd X Y) (Hom.snd x y) := by
  refine ⟨Spell.snd .., Spell.snd .., fun u => ?_⟩
  change M.C.act q.out u.snd = (M.C.act (p.out.prod q.out) u).snd
  simp [act_prod]

variable {p q k} {f : X ⟶ₕ Y} {g : x ⟶ₕ y}

theorem comp {f' : Y ⟶ₕ Z} {g' : y ⟶ₕ v} (h' : q.Knot k f' g') (h : p.Knot q f g) :
    p.Knot k (f'.comp f) (g'.comp g) := by
  obtain ⟨a,b,h⟩ := h; obtain ⟨a',b',h'⟩ := h'
  refine ⟨a'.comp a, b'.comp b, fun u => ?_⟩
  change M.C.act k.out (M.C.act (a'.val.comp a.val) u) =
    M.C.act (Knobs.Arr.comp (r.upMap b'.val) (r.upMap b.val)) (M.C.act p.out u)
  rw [act_comp, act_comp, h', h]

theorem pair {f' : X ⟶ₕ Z} {g' : x ⟶ₕ v} (h : p.Knot q f g) (h' : p.Knot k f' g') :
    p.Knot (q.prod k) (f.pair f') (g.pair g') := by
  obtain ⟨a,b,h⟩ := h; obtain ⟨a',b',h'⟩ := h'
  refine ⟨a.pair a', b.pair b', fun u => ?_⟩
  change M.C.act (q.out.prod k.out) (M.C.act (a.val.pair a'.val) u) =
    M.C.act (Knobs.Arr.pair (r.upMap b.val) (r.upMap b'.val)) (M.C.act p.out u)
  simp [act_prod,h,h']

theorem add {f' : X ⟶ₕ Y} {g' : x ⟶ₕ y} (h : p.Knot q f g) (h' : p.Knot q f' g') :
    p.Knot q (f+f') (g+g') := by
  obtain ⟨a,b,h⟩ := h; obtain ⟨a',b',h'⟩ := h'
  refine ⟨a.add a', b.add b', fun u => ?_⟩
  change M.C.act q.out (M.C.act (a.val + a'.val) u) =
    M.C.act (r.upMap b.val + r.upMap b'.val) (M.C.act p.out u)
  erw [M.C.act_add_map a.val, M.C.act_add_map (r.upMap b.val),act_add,h,h']

/-- A knot ensures images transfer. -/
theorem image (h : p.Knot q f g) (U : X.Sub) :
    q.send (f.image U) = g.image (p.send U) := by
  obtain ⟨a,b,h⟩ := h
  apply Obj.Sub.zone_injective
  rw [←a.hom, ←b.hom, zone, Descends.zone_image, Descends.zone_image, zone, Cable.zip_sup, q.den]
  congr 1
  unfold Cable.zip
  rw [←c.drop_image,←Zone.image_comp,←Zone.image_comp]
  congr 1
  ext; simp [hx_mem,h]

end Knot

theorem eval_square (i : I) :
    letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    ∀ u : M.C.Pin ⊤ (X.pow I).wire, M.C.act p.out (u.eval i) =
    M.C.act (r.upMap (Knobs.eval (fun _ => x.wire) i)) (M.C.act (p.pow I).out u) := by
  have : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
  intro u
  change _ = M.C.act (r.upMap (z.eval (fun _ => x.wire) i)) (M.C.act
    (Knobs.Arr.comp (r.fold (fun _ => x.wire)) (Knobs.block (fun _ => p.out))) u)
  rw [act_comp,←act_comp,r.eval_fold i,Pin.act_eval]
  symm
  exact Pin.eval_act_block (C := M.C) (W := fun _ => X.wire) (Z := fun _ => r.up x.wire)

theorem Knot.eval (i : I) :
    letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    (p.pow I).Knot p (Hom.eval (fun _ => X) i) (Hom.eval (fun _ => x) i) :=
  by
    have : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    exact ⟨Spell.eval .., Spell.eval .., p.eval_square i⟩

end Shuttle
end OAI.NumberTheory.EllipticRank.FQ
