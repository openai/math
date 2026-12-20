module
public import OAI.NumberTheory.EllipticRank.FQ.Chute
public import OAI.NumberTheory.EllipticRank.HX.ZoneImage
public import OAI.NumberTheory.RankCircuits.HX.WirePi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi
variable {z : Input} {r : Zoom z} {m : Mill z} {M : Mill r.high}

/-- A cable (a split mono upstairs). -/
structure Cable (_ : Chute r m M) (A : r.high.sig.Wire) (a : z.sig.Wire) where
  out : r.high.sig.Arr A (r.up a)
  back : r.high.sig.Arr (r.up a) A
  clean (p : M.C.Pin ⊤ A) : M.C.act back (M.C.act out p) = p

variable {c : Chute r m M}
variable {X Y Z T : M.C.Obj} {x y v t : m.C.Obj}
variable {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Cable
variable {A B : r.high.sig.Wire} {a b : z.sig.Wire} (p : Cable c A a) (q : Cable c B b)

/-- Transfer upstairs zones by sending into a common wire then dropping. Preserves meets and
joins; lengths and heights compare. -/
def zip (U : M.C.Zone A) := c.drop (U.image p.out)

@[legal] theorem legal_zip : Legal p.zip := by unfold zip; legal

@[simp] theorem zip_bot : p.zip ⊥ = ⊥ := by simp [zip,c.drop_bot]

@[simp] theorem zip_sup (U V : M.C.Zone A) :
    p.zip (U ⊔ V) = p.zip U ⊔ p.zip V := by
  unfold zip; rw [← c.drop_sup]; congr 1
  ext
  simp only [hx_mem]
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,by simp⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,y,hy,rfl⟩,by simp⟩

@[simp] theorem zip_inf (U V : M.C.Zone A) :
    p.zip (U ⊓ V) = p.zip U ⊓ p.zip V := by
  unfold zip; rw [← c.drop_inf]; congr 1
  ext
  simp only [hx_mem, Zone.mem_inf]
  constructor
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,x,hy,rfl⟩
  · rintro ⟨⟨x,hx,rfl⟩,y,hy,h⟩
    have := congrArg (M.C.act p.back) h
    rw [p.clean,p.clean] at this
    subst y; exact ⟨x,⟨hx,hy⟩,rfl⟩

theorem mono : Monotone p.zip := fun _ _ h => inf_eq_left.mp (by rw [←zip_inf,inf_eq_left.mpr h])

theorem equal_weight {w : ∀ {B}, M.C.Zone B → r.high.G.R} (hw : IsWeight (@w)) (U : M.C.Zone A) :
    w (U.image p.out) = w U := by
  have h : (U.image p.out).image p.back = U := by
    ext; simp [←Zone.image_comp,hx_mem,p.clean]
  apply le_antisymm (hw.image_le ..)
  simpa only [h] using hw.image_le (U.image p.out) p.back

theorem dim_zip (U : M.C.Zone A) :
    U.dim.val =ₐ[z.G.v] (p.zip U).dim.val := by
  rw [←p.equal_weight dim_isWeight U]
  exact c.dim_drop _

theorem ht_zip (U : M.C.Zone A) :
    (M.ht U).val =ₐ[z.G.v] (m.ht (p.zip U)).val := by
  rw [←p.equal_weight M.ht_isWeight U]
  exact c.ht_drop _

def prod : Cable c (Knobs.prod A B) (Knobs.prod a b) where
  out := p.out.prod q.out
  back := p.back.prod q.back
  clean x := by
    change M.C.act (p.back.prod q.back) (M.C.act (p.out.prod q.out) x) = x
    simp [act_prod,p.clean,q.clean]

@[simp] theorem zip_prod (U : M.C.Zone A) (V : M.C.Zone B) :
    (p.prod q).zip (U.prod V) = (p.zip U).prod (q.zip V) := by
  unfold zip; rw [← c.drop_prod,←Zone.image_prod]; rfl

/-- No change of wires needed. -/
def plain (c : Chute r m M) (a) : Cable c (r.up a) a where
  out := Knobs.id _
  back := Knobs.id _
  clean _ := by simp

@[simp] theorem zip_plain (U : M.C.Zone (r.up a)) :
    (plain c a).zip U = c.drop U := by simp [zip,plain]

/-- Powered cable; `fold`/`spread` bridge powered wire representations. -/
def pow (I : NSA.Obj.{0}) [z.G.Small I] :
    Cable c (Knobs.pi (fun _ : I => A)) (Knobs.pi (fun _ : I => a)) where
  out := Knobs.Arr.comp (r.fold (fun _ => a)) (Knobs.block (fun _ => p.out))
  back := (Knobs.block (fun _ => p.back)).comp (r.spread (fun _ => a))
  clean x := by
    simp only [act_comp]
    rw [←M.C.act_comp (g := r.spread (fun _ : I => a)),r.spread_fold,act_id]
    have : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    exact Pin.pi_ext fun i => by simp (disch := licit) [p.clean]

@[simp] theorem zip_pow {U : I → M.C.Zone A} (hU : Legal U := by legal) :
    letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    (p.pow I).zip (Zone.pi U) = Zone.pi (fun i => p.zip (U i)) := by
  have : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
  have ha : Legal (r.up a) := r.legal_up.app (by legal)
  simp only [zip,pow, Zone.image_comp]
  rw [Zone.image_block _ _, c.drop_pi (by legal) (by legal)]

end Cable
end OAI.NumberTheory.EllipticRank.FQ
