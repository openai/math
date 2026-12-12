module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryPair
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Coordinate


@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Tangent

variable {E : IntermediateField ℚ ℂ}

abbrev Plane (E : IntermediateField ℚ ℂ) := Plain E (Option Unit)

namespace Plane
variable (P : Plane E)

abbrev s := P.X (some ())
abbrev w := P.X none
abbrev k := algebraMap E P.A

variable {R S : Type} [CommRing R] [CommRing S]

def xy (s w : R) : Option Unit → R := splice (fun _ => s) w
def atP (g : E →+* R) (s w : R) := MvPolynomial.eval₂Hom g (xy s w)

lemma map_atP (f : R →+* S) (g : E →+* R) (s w : R) (p) :
    f (atP g s w p) = atP (f.comp g) (f s) (f w) p := by
  unfold atP
  rw [MvPolynomial.map_eval₂Hom]
  rw [show (fun i => f (xy s w i)) = xy (f s) (f w) from funext fun | none => rfl | some _ => rfl]

def value (g : E →+* R) (s w : R) := atP g s w P.poly

lemma map_value (f : R →+* S) (g : E →+* R) (s w) :
    f (P.value g s w) = P.value (f.comp g) (f s) (f w) := map_atP ..

lemma alg_eq_atP (p) : P.alg p = atP P.k P.s P.w p := by
  unfold atP
  rw [P.alg_apply,show xy P.s P.w = P.X from funext fun | none => rfl | some _ => rfl]
  rfl

lemma value_self : IsUnit (P.value P.k P.s P.w) := by
  rw [value, ← alg_eq_atP]; exact P.unit

lemma value_map (f : P.A →+* R) :
    IsUnit (P.value (f.comp P.k) (f P.s) (f P.w)) := by
  rw [← map_value]; exact P.value_self.map f

def pt (g : E →+* R) (s w) (h : IsUnit (P.value g s w)) : P.A →+* R :=
  P.lift g (xy s w) h

lemma pt_k (g : E →+* R) (s w h a) : P.pt g s w h (P.k a) = g a :=
  P.lift_base ..
lemma pt_s (g : E →+* R) (s w h) : P.pt g s w h P.s = s :=
  P.lift_X ..
lemma pt_w (g : E →+* R) (s w h) : P.pt g s w h P.w = w :=
  P.lift_X ..

lemma ext {f g : P.A →+* R} (k : ∀ a, f (P.k a) = g (P.k a))
    (s : f P.s = g P.s) (w : f P.w = g P.w) : f = g :=
  P.ext_ring k fun | none => w | some _ => s

end Plane

open Plane

def bit (b : Bool) {R : Type*} [Zero R] [One R] : R := if b then 1 else 0

structure Port (P : Plane E) where
  A : Plane E
  endpt : Bool
  cusp : Bool
  cusp_eq : cusp → endpt = false
  factor : P.poly = A.poly * (if cusp then MvPolynomial.X none else 1)
  ne : A.value (.id E) 0 (bit endpt) ≠ 0

variable {P : Plane E} {R S : Type} [CommRing R] [CommRing S]

namespace Port
variable (p : Port P)

def c : R := bit p.endpt
def t := if p.endpt then p.A.w - 1 else p.A.w

lemma map_c (g : R →+* S) : g p.c = p.c := by
  unfold c bit; split <;> simp
lemma w_eq : p.A.w = p.c + p.t := by
  unfold t c bit; split <;> ring
lemma c_zero (h : p.cusp) : (p.c : R) = 0 := by simp [c,bit,p.cusp_eq h]

lemma factor_value (g : E →+* R) (s w) :
    P.value g s w = p.A.value g s w * (if p.cusp then w else 1) := by
  unfold value atP
  rw [p.factor, map_mul]
  split <;> simp [xy, splice]

def i : p.A.A →+* P.A :=
  p.A.pt P.k P.s P.w (by
    have := P.value_self; rw [p.factor_value] at this
    exact isUnit_of_mul_isUnit_left this)

lemma i_k (a) : p.i (p.A.k a) = P.k a := pt_k ..
lemma i_s : p.i p.A.s = P.s := pt_s ..
lemma i_w : p.i p.A.w = P.w := pt_w ..

lemma away (h : p.cusp) :
    letI := p.i.toAlgebra
    IsLocalization.Away p.t P.A := by
  let := p.i.toAlgebra
  have : IsScalarTower (MvPolynomial (Option Unit) E) p.A.A P.A :=
    .of_algebraMap_eq fun a => by
      change P.alg a = p.i (p.A.alg a)
      rw [alg_eq_atP,alg_eq_atP,map_atP,i_s,i_w, show p.i.comp p.A.k = P.k from RingHom.ext p.i_k]
  have : IsLocalization.Away (p.A.poly * MvPolynomial.X none) P.A := by
    rw [show p.A.poly * MvPolynomial.X none = P.poly by rw [p.factor,ite_eq_left h]]
    infer_instance
  rw [t,p.cusp_eq h]
  exact BoundaryPair.away_aux p.A.A P.A p.A.poly (MvPolynomial.X none)

variable (d : ℕ+)

def B := Root p.t d
instance : CommRing (p.B d) := inferInstanceAs (CommRing (Root ..))

def b : p.A.A →+* p.B d := Root.base p.t d
def u : p.B d := Root.u p.t d
def s : p.B d := p.b d p.A.s
def k : E →+* p.B d := (p.b d).comp p.A.k

lemma b_w : p.b d p.A.w = p.c + p.u d ^ (d:ℕ) := by
  rw [p.w_eq,map_add,p.map_c]
  exact congrArg _ (Root.pow p.t d).symm

lemma value_B :
    IsUnit (p.A.value (p.k d) (p.s d) (p.c + p.u d ^ (d:ℕ))) := by
  rw [← b_w]
  exact p.A.value_map _

lemma ext_B {f g : p.B d →+* R}
    (k : ∀ a, f (p.k d a) = g (p.k d a))
    (s : f (p.s d) = g (p.s d))
    (u : f (p.u d) = g (p.u d)) : f = g := by
  refine Root.ext (DFunLike.congr_fun (show f.comp (p.b d) = g.comp (p.b d) from
    p.A.ext k s ?_)) u
  simp [b_w,p.map_c,u]

def pt (g : E →+* R) (s u : R) (h : IsUnit (p.A.value g s (p.c + u ^ (d:ℕ)))) :
    p.B d →+* R :=
  Root.lift _ _ (p.A.pt _ _ _ h) u (by
    have := p.A.pt_w _ _ _ h
    rw [p.w_eq,map_add,p.map_c] at this
    exact add_left_cancel this.symm)

lemma pt_k (g : E →+* R) (s u h a) : p.pt d g s u h (p.k d a) = g a :=
  (Root.lift_base ..).trans (p.A.pt_k ..)

lemma pt_s (g : E →+* R) (s u h) : p.pt d g s u h (p.s d) = s :=
  (Root.lift_base ..).trans (p.A.pt_s ..)

lemma pt_u (g : E →+* R) (s u h) : p.pt d g s u h (p.u d) = u :=
  Root.lift_u ..

lemma center (g : E →+* R) : IsUnit (p.A.value g 0 (p.c + 0 ^ (d:ℕ))) := by
  have := p.ne.isUnit.map g
  simpa [map_value,c,show g (bit p.endpt) = _ from p.map_c g,d.pos.ne'] using this

def key := if p.cusp then p.u d else 1

lemma moveUnit (f : p.B d →+* R) (h : IsUnit (f (p.key d))) :
    IsUnit (P.value (f.comp (p.k d)) (f (p.s d)) (f (p.c + p.u d ^ (d:ℕ)))) := by
  rw [← map_value,p.factor_value,map_mul]
  apply ((p.value_B d).map f).mul
  split
  · rename_i hc
    rw [p.c_zero hc,zero_add,map_pow]
    rw [key,ite_eq_left hc] at h
    exact h.pow _
  · simp

def O := Localization.Away (p.key d)

instance : CommRing (p.O d) :=
  inferInstanceAs (CommRing (Localization.Away _))
instance : Algebra (p.B d) (p.O d) :=
  inferInstanceAs (Algebra _ (Localization.Away _))
instance : IsLocalization.Away (p.key d) (p.O d) :=
  inferInstanceAs (IsLocalization.Away (p.key d) (Localization.Away (p.key d)))

abbrev o := algebraMap (p.B d) (p.O d)

def α : P.A →+* p.O d :=
  P.pt _ _ _ (p.moveUnit d _ (IsLocalization.Away.algebraMap_isUnit _))

instance : Algebra P.A (p.O d) := (p.α d).toAlgebra

lemma α_k (a) : p.α d (P.k a) = p.o d (p.k d a) := P.pt_k ..
lemma α_s : p.α d P.s = p.o d (p.s d) := P.pt_s ..
lemma α_w : p.α d P.w = p.o d (p.c + p.u d ^ (d:ℕ)) := P.pt_w ..

lemma α_i (a) : p.α d (p.i a) = p.o d (p.b d a) := by
  refine DFunLike.congr_fun (show (p.α d).comp p.i = (p.o d).comp (p.b d) from
    p.A.ext (fun a => ?_) ?_ ?_) a
  · rw [RingHom.comp_apply,i_k,α_k]; rfl
  · rw [RingHom.comp_apply,i_s,α_s]; rfl
  · simp [i_w,α_w,b_w]

end Port
end OAI.AlgebraicGeometry.ZilberPink.Transport
