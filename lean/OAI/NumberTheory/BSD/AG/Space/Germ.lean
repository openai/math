module
public import OAI.NumberTheory.BSD.AG.Space.Open
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Stalks at test points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG
open Filter Topology

variable {A : Type} [CommRing A] {X Y Z : Space}

def germIdeal (p : Point X) : Ideal (regAtRing p) where
  carrier := {s | ∀ᶠ q in 𝓝 p, s.val q.x = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' {s t} hs ht := (Eventually.and hs ht).mono fun q h => by
    change s.val q.x + t.val q.x = 0
    rw [h.1,h.2,add_zero]
  smul_mem' c s hs := Eventually.mono hs fun q h => by
    change c.val q.x * s.val q.x = 0
    rw [h,mul_zero]

def Germ (p : Point X) := (regAtRing p) ⧸ germIdeal p

instance (p : Point X) : CommRing (Germ p) :=
  inferInstanceAs (CommRing ((regAtRing p) ⧸ germIdeal p))

namespace Germ

def mk (p : Point X) : regAtRing p →+* Germ p :=
  Ideal.Quotient.mk (germIdeal p)

open Classical in
/-- Total function; behaves as intended for regular functions. -/
def mouth (p : Point X) (s : Val X) : Germ p :=
  if h : RegAt p s then mk p ⟨s,h⟩ else 0

variable {p : Point X} {s t : Val X}

theorem mouth_eq_mk (hs : RegAt p s) : mouth p s = mk p ⟨s,hs⟩ := dite_eq_left hs


theorem mouth_eq (hs : RegAt p s) (ht : RegAt p t) :
    mouth p s = mouth p t ↔ ∀ᶠ q in 𝓝 p, s q.x = t q.x := by
  rw [mouth_eq_mk hs,mouth_eq_mk ht]
  refine Ideal.Quotient.eq.trans ?_
  change (∀ᶠ q in 𝓝 p, s q.x - t q.x = 0) ↔ _
  simp only [sub_eq_zero]

theorem mouth_surj (g : Germ p) : ∃ s, RegAt p s ∧ mouth p s = g := by
  obtain ⟨s,rfl⟩ := (show Function.Surjective (mk p) from Ideal.Quotient.mk_surjective) g
  exact ⟨s.val,s.2,mouth_eq_mk s.2⟩

theorem mouth_congr (h : ∀ᶠ q in 𝓝 p, s q.x = t q.x) : mouth p s = mouth p t := by
  by_cases hs : RegAt p s
  · exact (mouth_eq hs (hs.congr h)).mpr h
  have ht : ¬ RegAt p t := fun k => hs (k.congr (h.mono fun _ => Eq.symm))
  rw [mouth,dite_eq_right hs,mouth,dite_eq_right ht]

@[simp] theorem mouth_zero : mouth p 0 = 0 :=
  (mouth_eq_mk RegAt.zero).trans (map_zero (mk p))

@[simp] theorem mouth_one : mouth p 1 = 1 :=
  (mouth_eq_mk RegAt.one).trans (map_one (mk p))

theorem mouth_add (hs : RegAt p s) (ht : RegAt p t) :
    mouth p (s+t) = mouth p s + mouth p t := by
  rw [mouth_eq_mk (hs.add ht),mouth_eq_mk hs,mouth_eq_mk ht,← map_add]
  rfl


theorem mouth_mul (hs : RegAt p s) (ht : RegAt p t) :
    mouth p (s*t) = mouth p s * mouth p t := by
  rw [mouth_eq_mk (hs.mul ht),mouth_eq_mk hs,mouth_eq_mk ht,← map_mul]
  rfl

theorem mouth_neg (hs : RegAt p s) : mouth p (-s) = -mouth p s := by
  rw [mouth_eq_mk hs.neg,mouth_eq_mk hs,← map_neg]
  rfl

def ofGlobal (p : Point X) : O X →+* Germ p where
  toFun s := mouth p s.val
  map_zero' := mouth_zero
  map_one' := mouth_one
  map_add' s t := mouth_add (s.reg.regAt _) (t.reg.regAt _)
  map_mul' s t := mouth_mul (s.reg.regAt _) (t.reg.regAt _)

instance : Algebra (O X) (Germ p) := (ofGlobal p).toAlgebra
instance [Over A X] : Algebra A (Germ p) :=
  ((ofGlobal p).comp Over.scalar).toAlgebra

theorem algebraMap_apply (p : Point X) (s : O X) :
    algebraMap _ (Germ p) s = mouth p s.val := rfl

def eval (p : Point X) : Germ p →+* p.R :=
  Ideal.Quotient.lift _ ((Val.eval p.x).comp (regAtRing p).subtype)
    (fun s h => (show ∀ᶠ q in 𝓝 p, s.val q.x = 0 from h).self_of_nhds)

theorem eval_mouth (hs : RegAt p s) :
    eval p (mouth p s) = s p.x := by rw [mouth_eq_mk hs]; rfl


theorem isUnit_mouth (hs : RegAt p s) (hu : IsUnit (s p.x)) :
    IsUnit (mouth p s) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨mouth p s.inv, ?_⟩
  rw [← mouth_mul hs (hs.inv hu), ← mouth_one (p := p)]
  exact mouth_congr ((hs.eventually_unit hu).mono fun _ h => Ring.mul_inverse_cancel _ h)

theorem isUnit_iff (g : Germ p) : IsUnit g ↔ IsUnit (eval p g) := by
  refine ⟨fun h => h.map (eval p), ?_⟩
  obtain ⟨s,hs,rfl⟩ := mouth_surj g
  rw [eval_mouth hs]
  exact isUnit_mouth hs

instance : IsLocalRing (Germ p) := by
  let : Nontrivial (Germ p) := (eval p).domain_nontrivial
  constructor
  intro a b h
  rw [isUnit_iff a,isUnit_iff b]
  exact IsLocalRing.isUnit_or_isUnit_of_add_one (by rw [← map_add,h,map_one])

end Germ




def Hom.intoGerm (f : Hom X Y) (p : Point X) : regAtRing (f.point p) →+* Germ p where
  toFun s := Germ.mouth p (f.val s.val)
  map_zero' := Germ.mouth_zero
  map_one' := Germ.mouth_one
  map_add' s t := Germ.mouth_add (RegAt.pull s.2) (RegAt.pull t.2)
  map_mul' s t := Germ.mouth_mul (RegAt.pull s.2) (RegAt.pull t.2)

def Hom.germ (f : Hom X Y) (p : Point X) : Germ (f.point p) →+* Germ p :=
  Ideal.Quotient.lift _ (f.intoGerm p) (by
    intro s hs
    change Germ.mouth p (f.val s.val) = 0
    rw [← Germ.mouth_zero (p := p)]
    exact Germ.mouth_congr ((f.continuous_point.tendsto p).eventually
      (show ∀ᶠ q in 𝓝 (f.point p), s.val q.x = 0 from hs)))

theorem Hom.germ_mouth (f : Hom X Y) (p : Point X) {s : Val Y}
    (hs : RegAt (f.point p) s) :
    f.germ p (Germ.mouth (f.point p) s) = Germ.mouth p (f.val s) := by
  rw [Germ.mouth_eq_mk hs]
  rfl


theorem Hom.germ_comp (g : Hom Y Z) (f : Hom X Y) (p : Point X) :
    (g.comp f).germ p = (f.germ p).comp (g.germ (f.point p)) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨s,h,rfl⟩ := Germ.mouth_surj x
  have hz : RegAt (g.point (f.point p)) s := h
  rw [Hom.germ_mouth _ _ h]
  change _ = f.germ p (g.germ (f.point p) (Germ.mouth (g.point (f.point p)) s))
  rw [Hom.germ_mouth _ _ hz, Hom.germ_mouth _ _ hz.pull]
  rfl

theorem Hom.germ_id (p : Point X) : (Hom.id X).germ p = RingHom.id (Germ p) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨s,h,rfl⟩ := Germ.mouth_surj x
  rw [Hom.germ_mouth _ _ h]
  rfl

end OAI.NumberTheory.BSD.AG
