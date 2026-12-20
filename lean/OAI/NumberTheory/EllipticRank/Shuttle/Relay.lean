module
public import OAI.NumberTheory.EllipticRank.Shuttle.Fold
public import OAI.NumberTheory.EllipticRank.Shuttle.Run

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] Zoom.high Knobs.prod Knobs.pi Input.pair Input.pairShape Input.reg
variable {z : Input} {r : Zoom z} {m : Mill z} {M : Mill r.high}

/-- An amplified shuttle with a change of boundaries upstairs. -/
structure Relay (c : Chute r m M) (N : NSA.Obj.{0}) [z.G.Small N] (X : M.C.Obj) (x : m.C.Obj) where
  D : M.C.Obj
  lucid : X.Lucid
  clean : D.Lucid
  e : Fold (X.pow N) D
  h : Shuttle c D x

namespace Relay
variable {c : Chute r m M}
variable {X Y Z T : M.C.Obj} {x y v t : m.C.Obj}
variable {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]
variable {N : NSA.Obj.{0}} [z.G.Small N]
variable (p : Relay c N X x) (q : Relay c N Y y) (k : Relay c N Z v)

/-- Transfer cuts (in a power upstairs). -/
def send (U : (X.pow N).Sub) := p.h.send (p.e.iso.image U)

@[legal] theorem legal_send : Legal p.send := by unfold send; legal

theorem ht_send (U : (X.pow N).Sub) :
    letI : r.high.G.Light r.high.marks := r.high.marks_light
    (M.ht U.zone).val =ₐ[z.G.v] (m.ht (p.send U).zone).val := by
  have : r.high.G.Light r.high.marks := r.high.marks_light
  have := p.lucid
  have := Obj.Lucid.pow X N
  have := p.clean
  rw [←p.e.weight M.ht_isWeight U]
  exact p.h.ht_send _

theorem dim_send (U : (X.pow N).Sub) :
    U.dim.val =ₐ[z.G.v] (p.send U).dim.val := by
  rw [←p.e.iso.dim_image U]
  exact p.h.dim_send _

@[simp] theorem send_bot : p.send ⊥ = ⊥ := by simp [send]
@[simp] theorem send_top : p.send ⊤ = ⊤ := by
  change p.h.send (p.e.iso.orderIso ⊤) = ⊤
  rw [map_top,Shuttle.send_top]

@[simp] theorem send_inf (U V : (X.pow N).Sub) :
    p.send (U ⊓ V) = p.send U ⊓ p.send V := by
  simp [send,p.e.iso.image_inf]

@[simp] theorem send_sup (U V : (X.pow N).Sub) :
    p.send (U ⊔ V) = p.send U ⊔ p.send V := by
  simp [send,Hom.image_sup]

theorem send_mono : Monotone p.send :=
  fun _ _ g => p.h.send_mono (Hom.image_mono _ g)

/-- Power the map and rearrange via the chosen upstairs isomorphisms. -/
def patch (f : X ⟶ₕ Y) :=
  q.e.iso.hom.comp ((f.pow N).comp p.e.iso.symm.hom)

/-- Relay a map from upstairs to downstairs. Sending cuts respects images and preimages via
the upstairs power and the run map respectively. -/
def run (f : X ⟶ₕ Y) := p.h.run q.h (p.patch q f)

theorem send_image (f : X ⟶ₕ Y) (U : (X.pow N).Sub) :
    q.send ((f.pow N).image U) = (p.run q f).image (p.send U) := by
  unfold send run patch
  rw [←p.h.send_image,Hom.image_comp,Hom.image_comp,p.e.iso.symm_image_image]

theorem send_preimage (f : X ⟶ₕ Y) (V : (Y.pow N).Sub) :
    p.send ((f.pow N).preimage V) = (p.run q f).preimage (q.send V) := by
  unfold send run patch
  rw [←p.h.send_preimage,Hom.preimage_comp,Hom.preimage_comp,q.e.iso.preimage_image]
  simp [Obj.Iso.preimage_eq]

@[simp] theorem run_id : p.run p (Hom.id X) = Hom.id x := by
  rw [run,show p.patch p (Hom.id X) = Hom.id p.D from Hom.ext fun _ => by simp [patch]]
  exact p.h.run_id

theorem run_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    p.run k (g.comp f) = (q.run k g).comp (p.run q f) := by
  unfold run patch
  rw [←Shuttle.run_comp]
  congr 1
  exact Hom.ext fun _ => by simp [← Hom.pow_comp]

@[simp] theorem run_add (f g : X ⟶ₕ Y) :
    p.run q (f+g) = p.run q f + p.run q g := by
  unfold run patch; rw [←Shuttle.run_add]
  congr 1
  exact Hom.ext fun _ => by simp [Hom.pow_add]

@[simp] theorem run_zero : p.run q 0 = 0 := by
  simpa using (p.run_add q 0 0).symm

@[simp] theorem run_neg (f : X ⟶ₕ Y) : p.run q (-f) = -p.run q f := by
  apply neg_eq_of_add_eq_zero_left _ |>.symm
  simp only [←run_add]
  simp

@[simp] theorem run_sub (f g : X ⟶ₕ Y) :
    p.run q (f-g) = p.run q f - p.run q g := by simp [sub_eq_add_neg]

/-- Trivial rearrangement. -/
def lift [X.Lucid] (a : Shuttle c (X.pow N) x) : Relay c N X x where
  D := X.pow N
  lucid := inferInstance
  clean := Obj.Lucid.pow X N
  e := Fold.refl _
  h := a

theorem lift_run [X.Lucid] [Y.Lucid] (a : Shuttle c (X.pow N) x) (b : Shuttle c (Y.pow N) y)
    (f : X ⟶ₕ Y) :
    (lift a).run (lift b) f = a.run b (f.pow N) := by
  simp [run,lift,patch,Fold.refl]
  congr 1; exact Hom.ext fun _ => by simp

@[implicit_reducible] def prod : Relay c N (X ×ₕ Y) (x ×ₕ y) where
  D := p.D ×ₕ q.D
  lucid := by have := p.lucid; have := q.lucid; infer_instance
  clean := by have := p.clean; have := q.clean; infer_instance
  e := (Fold.prodPow X Y N).trans (p.e.prod q.e)
  h := p.h.prod q.h

/-- Powered relay; the change of boundaries lets us absorb a power swap here. -/
@[implicit_reducible] def pow (I : NSA.Obj.{0}) [z.G.Small I] :
    Relay c N (X.pow I) (x.pow I) where
  D := p.D.pow I
  lucid := by have := p.lucid; exact Obj.Lucid.pow X I
  clean := by have := p.clean; exact Obj.Lucid.pow p.D I
  e := (Fold.powSwap X I N).trans (p.e.pow I)
  h := p.h.pow I

theorem patch_eq (f : X ⟶ₕ Y) (g : p.D ⟶ₕ q.D)
    (h : ∀ a : (X.pow N).El ⊤, q.e.iso (f.pow N a) = g (p.e.iso a)) : p.patch q f = g :=
  Hom.ext fun a => by simp [patch,h]

@[simp] theorem run_fst :
    (p.prod q).run p (Hom.fst X Y) = Hom.fst x y := by
  rw [run,patch_eq (p.prod q) p _ (Hom.fst p.D q.D)]
  · exact p.h.run_fst q.h
  intro a; simp [prod,Fold.prodPow,Obj.prodPow]

@[simp] theorem run_snd :
    (p.prod q).run q (Hom.snd X Y) = Hom.snd x y := by
  rw [run,patch_eq (p.prod q) q _ (Hom.snd p.D q.D)]
  · exact p.h.run_snd q.h
  intro a; simp [prod,Fold.prodPow,Obj.prodPow]

@[simp] theorem run_eval (i : I) :
    (p.pow I).run p (Hom.eval (fun _ => X) i) = Hom.eval (fun _ => x) i := by
  rw [run,patch_eq (p.pow I) p _ (Hom.eval (fun _ => p.D) i)]
  · exact p.h.run_eval i
  intro a; simp [pow,Fold.powSwap]
  have : r.high.G.Small N := inferInstance
  exact Obj.El.pi_ext fun _ => by simp

@[simp] theorem run_pair (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) :
    p.run (q.prod k) (f.pair g) = (p.run q f).pair (p.run k g) := by
  have h0 := p.run_comp (q.prod k) q (Hom.fst ..) (f.pair g)
  rw [show (Hom.fst ..).comp (f.pair g) = f from Hom.ext fun _ => by simp, run_fst] at h0
  have h1 := p.run_comp (q.prod k) k (Hom.snd ..) (f.pair g)
  rw [show (Hom.snd ..).comp (f.pair g) = g from Hom.ext fun _ => by simp, run_snd] at h1
  rw [h0,h1]
  exact Hom.ext fun _ => by simp

theorem send_pow (U : (X.pow N).Sub) :
    (p.pow I).send ((X.powSwap I N).preimage (U.pow I)) = (p.send U).pow I := by
  simp only [send,pow,Fold.trans_iso,Fold.powSwap,Obj.Iso.image_trans,Obj.Iso.image_preimage]
  change (p.h.pow I).send ((p.e.iso.hom.pow I).image (U.pow I)) = _
  rw [Hom.pow_image,Shuttle.send_pow]

/-- Pullback along a powered tube with swapped target axes. API for flux charges. -/
theorem send_probe (f : X ⟶ₕ Y.pow I) (V : (Y.pow N).Sub) :
    p.send ((((Y.powSwap I N).hom.comp (f.pow N))).preimage (V.pow I)) =
      (p.run (q.pow I) f).preimage ((q.send V).pow I) := by
  rw [Hom.preimage_comp,p.send_preimage (q.pow I),send_pow]

@[simp] theorem run_single (i : I) :
    p.run (p.pow I) (Hom.single (fun _ => X) i) = Hom.single (fun _ => x) i := by
  apply Hom.ext; intro u
  apply Obj.El.pi_ext; intro j
  suffices (Hom.eval (fun _ => x) j).comp (p.run (p.pow I) (Hom.single (fun _ => X) i)) =
      (Hom.eval (fun _ => x) j).comp (Hom.single _ i) by
    rw [←Hom.eval_apply,←Hom.comp_apply,this]; simp
  classical
  nth_rw 1 [←run_eval p j]
  rw [←run_comp]
  have hh : (Hom.eval (fun _ => X) j).comp (Hom.single _ i) = if j = i then Hom.id X else 0 := by
    split
    · subst j; exact Hom.ext fun _ => by simp (disch := licit)
    · next h => exact Hom.ext fun _ => by simp; rw [Hom.eval_single_of_ne h]
  rw [hh]; split
  · subst j; exact Hom.ext fun _ => by simp (disch := licit)
  · next h => exact Hom.ext fun _ => by simp; rw [Hom.eval_single_of_ne h]

/-- Predicate for checking maps agree across systems; see constructors below. -/
def Runs (f : X ⟶ₕ Y) (g : x ⟶ₕ y) : Prop := p.run q f = g

namespace Runs

theorem id : p.Runs p (Hom.id X) (Hom.id x) := p.run_id

theorem eval (i : I) : (p.pow I).Runs p (Hom.eval (fun _ => X) i) (Hom.eval (fun _ => x) i) :=
  p.run_eval i

variable {p q k} {f : X ⟶ₕ Y} {g : x ⟶ₕ y}

theorem comp {f' : Y ⟶ₕ Z} {g' : y ⟶ₕ v} (h' : q.Runs k f' g') (h : p.Runs q f g) :
    p.Runs k (f'.comp f) (g'.comp g) := by
  unfold Runs at *; rw [p.run_comp q, h', h]

theorem neg (h : p.Runs q f g) : p.Runs q (-f) (-g) := by
  unfold Runs at *; rw [run_neg,h]

theorem prod {l : Relay c N T t} {f' : Z ⟶ₕ T} {g' : v ⟶ₕ t}
    (h : p.Runs q f g) (h' : k.Runs l f' g') :
    (p.prod k).Runs (q.prod l) (f.prod f') (g.prod g') := by
  unfold Runs at *; unfold Hom.prod
  rw [run_pair, (p.prod k).run_comp p,(p.prod k).run_comp k, run_fst,run_snd,h,h']

theorem copair {f' : Z ⟶ₕ Y} {g' : v ⟶ₕ y}
    (h : p.Runs q f g) (h' : k.Runs q f' g') :
    (p.prod k).Runs q (f.copair f') (g.copair g') := by
  unfold Runs at *; unfold Hom.copair
  rw [run_add, (p.prod k).run_comp p,(p.prod k).run_comp k, run_fst,run_snd,h,h']

theorem copi {a : I → X ⟶ₕ Y} {b : I → x ⟶ₕ y}
    (h : ∀ i, p.Runs q (a i) (b i)) (ha : Legal a := by legal) (hb : Legal b := by legal) :
    (p.pow I).Runs q (Hom.copi a) (Hom.copi b) := by
  unfold Runs
  refine Hom.pi_left_ext (fun i => ?_)
  rw [Hom.copi_comp_single, ←p.run_single, ←run_comp, Hom.copi_comp_single]
  exact h i

theorem inverse {f' : Y ⟶ₕ X} {g' : y ⟶ₕ x}
    (h : p.Runs q f g) (f_inv : f.comp f' = Hom.id Y) (g_inv : g'.comp g = Hom.id x) :
    q.Runs p f' g' := by
  unfold Runs at *
  have eq : g.comp (q.run p f') = Hom.id y := by rw [←h, ←run_comp, f_inv,run_id]
  calc
    _ = (g'.comp g).comp (q.run p f') := by rw [g_inv]; exact Hom.ext fun _ => by simp
    _ = g'.comp (g.comp (q.run p f')) := Hom.ext fun _ => by simp
    _ = _ := by rw [eq]; exact Hom.ext fun _ => by simp

end Runs
end Relay
end OAI.NumberTheory.EllipticRank.FQ
