module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Tactic.Abel

/-!
# The angular linearized Cartan system

We encode Poincaré-valued 0-,1-,2-forms `Z`, `A`, `W` using the directions
(D,N,P,Q) and covariant slots (d,n,p,q and bivector slots). These are just
arrays, coefficient space arbitrary to accommodate both angular fields
and scalar-projected components.

The equation for an `a : A E` says `IsWeyl (o.curl a)`; pure gauge means
`a = o.gauge z`. (`curl` here denotes exterior Killing derivative from
one-forms to two-forms, not followed by a Hodge star.)

Conventions:
* (d,n) null EF frame: d=∂v + F∂r, n=∂r, x=1/r, F=1/2−x.
  p,q complex angular frame, null conjugates. η_dn=η_pq=1.
* Scaled directions D,N,P,Q multiply frame by r.
* Vector slots store covariant components divided by r; Lorentz slots
  store both indices lowered, skew, in order dn dp dq np nq pq.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient

set_option autoImplicit false

@[expose] public section
noncomputable section
section

set_option backward.isDefEq.respectTransparency.types false in
inductive Dir | d | n | p | q deriving DecidableEq, Fintype
set_option backward.isDefEq.respectTransparency.types false in
inductive Bi | dn | dp | dq | np | nq | pq deriving DecidableEq, Fintype
inductive Slot | vec (i : Dir) | rot (b : Bi) deriving DecidableEq, Fintype

open Dir Bi Slot

instance : Coe Dir Slot := ⟨vec⟩
instance : Coe Bi Slot := ⟨rot⟩

def Bi.left : Bi → Dir
  | dn | dp | dq => d
  | np | nq => n
  | pq => p

def Bi.right : Bi → Dir
  | dn => n
  | dp | np => p
  | dq | nq | pq => q

def Dir.spin : Dir → ℤ
  | p => 1
  | q => -1
  | _ => 0

def Bi.spin (b : Bi) := b.left.spin + b.right.spin

def Slot.spin : Slot → ℤ
  | vec i => i.spin
  | rot b => b.spin

abbrev Z (E : Type) := Slot → E
abbrev A (E : Type) := Dir → Z E
abbrev W (E : Type) := Bi → Z E

/-- Poincaré-valued curvature with zero torsion and remaining components
a Weyl tensor. We list scalar identities in the null frame. -/
structure IsWeyl {E : Type} [AddCommGroup E] (w : W E) : Prop where
  tor (b : Bi) (i : Dir) : w b i = 0
  sym (b c : Bi) : w b c = w c b
  dd : w dp dq = 0
  nn : w np nq = 0
  pp : w dp np = 0
  qq : w dq nq = 0
  tr : w dp nq + w dq np = w dn dn
  diag : w pq pq = w dn dn
  alt : w dp nq - w dq np = w dn pq
  dP : w dp dn = w pq dp
  nP : w np dn = -w pq np
  dQ : w dq dn = -w pq dq
  nQ : w nq dn = w pq nq

/-- Four directional derivatives (in projection, angular eth operations
depending on input spin), and multiplication by x. -/
structure Ops (E : Type) [AddCommGroup E] [Module ℝ E] where
  diff : Dir → ℤ → E →ₗ[ℝ] E
  x : E →ₗ[ℝ] E

namespace Ops

variable {E : Type} [AddCommGroup E] [Module ℝ E] (o : Ops E)

def F (u : E) := (1/2 : ℝ) • u - o.x u

/-- zeroth order coefficients of Killing derivative. Vector part:
connection on scaled covectors plus bivector action.
Bivector part: connection on lower-lower plus curvature action. -/
def conn (i : Dir) (z : Z E) (k : Slot) : E :=
  match i with
  | d => match k with
    | vec .d => o.F (z d) - o.x (z d)
    | vec .n => o.F (z n) + o.x (z n) + z dn
    | vec .p => o.F (z p) + z dp
    | vec .q => o.F (z q) + z dq
    | rot .dn => o.x (z d) + o.x (z d)
    | rot .dp => -o.x (z dp)
    | rot .dq => -o.x (z dq)
    | rot .np => o.x (z np) + o.x (z p)
    | rot .nq => o.x (z nq) + o.x (z q)
    | rot .pq => 0
  | n => match k with
    | vec .d => z d - z dn
    | vec .n => z n
    | vec .p => z p + z np
    | vec .q => z q + z nq
    | rot .dn => -(o.x (z n) + o.x (z n))
    | rot .dp => o.x (z p)
    | rot .dq => o.x (z q)
    | rot .np | rot .nq | rot .pq => 0
  | p => match k with
    | vec .d => -o.F (z p) - z dp
    | vec .n => -z p - z np
    | vec .p => 0
    | vec .q => o.F (z n) + z d + z pq
    | rot .dn => o.F (z np) - z dp
    | rot .dp => 0
    | rot .dq => o.F (z dn) - o.F (z pq) - o.x (z d)
    | rot .np => 0
    | rot .nq => -o.x (z n) - z dn - z pq
    | rot .pq => -o.F (z np) - z dp + o.x (z p) + o.x (z p)
  | q => match k with
    | vec .d => -o.F (z q) - z dq
    | vec .n => -z q - z nq
    | vec .p => o.F (z n) + z d - z pq
    | vec .q => 0
    | rot .dn => o.F (z nq) - z dq
    | rot .dp => o.F (z dn) + o.F (z pq) - o.x (z d)
    | rot .dq => 0
    | rot .np => -o.x (z n) - z dn + z pq
    | rot .nq => 0
    | rot .pq => o.F (z nq) + z dq - o.x (z q) - o.x (z q)

def gauge (z : Z E) : A E := fun i k =>
  o.diff i k.spin (z k) + o.conn i z k

def mixed (a : A E) (i j : Dir) (k : Slot) : E :=
  o.diff i (j.spin + k.spin) (a j k) + o.conn i (a j) k

/-- minus bracket (angular bracket vertical, contributes zero). -/
def bracket (a : A E) : W E
  | dn => fun k => a d k + o.x (a n k) - o.F (a n k)
  | _ => fun _ => 0

def curl (a : A E) : W E := fun b k =>
  o.mixed a b.left b.right k - o.mixed a b.right b.left k + o.bracket a b k

end Ops

/-! Parity convention: reflect p ↔ q. A real field expanded in our
complex null frame equals its reflection followed by complex conjugation. -/

def Dir.mirror : Dir → Dir
  | p => q
  | q => p
  | i => i

def Bi.mirror : Bi → Bi
  | dp => dq
  | dq => dp
  | np => nq
  | nq => np
  | b => b

def Slot.mirror : Slot → Slot
  | vec i => vec i.mirror
  | rot b => rot b.mirror

variable {E : Type}

def Bi.sign [Neg E] : Bi → E → E
  | pq => Neg.neg
  | _ => id

def Slot.sign [Neg E] : Slot → E → E
  | rot b => b.sign
  | _ => id

def Z.mirror [Neg E] (z : Z E) : Z E := fun k => k.sign (z k.mirror)
def A.mirror [Neg E] (a : A E) : A E := fun i => Z.mirror (a i.mirror)
def W.mirror [Neg E] (w : W E) : W E :=
  fun b k => b.sign (Z.mirror (w b.mirror) k)

/-! Harmonic support. -/

def Z.Moded [Zero E] (ℓ : ℕ) (z : Z E) :=
  ∀ k : Slot, ℓ < k.spin.natAbs → z k = 0

def A.Moded [Zero E] (ℓ : ℕ) (a : A E) :=
  ∀ (i : Dir) (k : Slot), ℓ < (i.spin + k.spin).natAbs → a i k = 0

def W.Moded [Zero E] (ℓ : ℕ) (w : W E) :=
  ∀ (b : Bi) (k : Slot), ℓ < (b.spin + k.spin).natAbs → w b k = 0

/-- Half spherical eigenvalue. -/
def eig (ℓ : ℕ) : ℝ := (ℓ : ℝ) * (ℓ + 1) / 2

/-- Raising (P) coefficient on a spin s component; lowering (Q)
uses the same function at −s. Only used in |s|≤ℓ. -/
def raiseCoeff (ℓ : ℕ) (s : ℤ) : ℝ :=
  if s < 0 then
    /- s(s+1)/2 − λ; arrange definitional simplifications for low spins -/
    if s = -1 then -eig ℓ
    else if s = -2 then 1 - eig ℓ
    else (s : ℝ) * (s + 1) / 2 - eig ℓ
  else if s.natAbs = ℓ then 0 else 1

end

/-!
Basic API for the angular linearized Cartan system:
linearity and transport through spin-respecting linear maps.
-/

open Dir Bi Slot

variable {E G : Type}

def Z.spinMap (f : ℤ → E → G) (z : Z E) : Z G :=
  fun k => f k.spin (z k)

def A.spinMap (f : ℤ → E → G) (a : A E) : A G :=
  fun i k => f (i.spin + k.spin) (a i k)

def W.spinMap (f : ℤ → E → G) (w : W E) : W G :=
  fun b k => f (b.spin + k.spin) (w b k)

variable [AddCommGroup E] [AddCommGroup G]

namespace IsWeyl

theorem sub {w w' : W E} (h : IsWeyl w) (h' : IsWeyl w') :
    IsWeyl (w - w') where
  tor b i := by simp [h.tor, h'.tor]
  sym b c := by
    simp only [Pi.sub_apply]
    rw [h.sym b c, h'.sym b c]
  dd := by simp [h.dd, h'.dd]
  nn := by simp [h.nn, h'.nn]
  pp := by simp [h.pp, h'.pp]
  qq := by simp [h.qq, h'.qq]
  tr := by simp only [Pi.sub_apply]; rw [← h.tr, ← h'.tr]; abel
  diag := by simp only [Pi.sub_apply, h.diag, h'.diag]
  alt := by simp only [Pi.sub_apply]; rw [← h.alt, ← h'.alt]; abel
  dP := by simp only [Pi.sub_apply, h.dP, h'.dP]
  nP := by simp only [Pi.sub_apply, h.nP, h'.nP]; abel
  dQ := by simp only [Pi.sub_apply, h.dQ, h'.dQ]; abel
  nQ := by simp only [Pi.sub_apply, h.nQ, h'.nQ]

theorem zero : IsWeyl (0 : W E) := by constructor <;> simp

theorem neg {w : W E} (h : IsWeyl w) : IsWeyl (-w) := by
  simpa using zero.sub h

theorem add {w w' : W E} (h : IsWeyl w) (h' : IsWeyl w') :
    IsWeyl (w + w') := by
  simpa using h.sub h'.neg

theorem spinMap [Module ℝ E] [Module ℝ G] {w : W E} (h : IsWeyl w)
    (f : ℤ → E →ₗ[ℝ] G) : IsWeyl (W.spinMap (fun s => f s) w) where
  tor b i := by simp [W.spinMap, h.tor]
  sym b c := by
    simp only [W.spinMap]
    change f (b.spin + c.spin) _ = f (c.spin + b.spin) _
    rw [h.sym b c, add_comm b.spin]
  dd := by simp [W.spinMap, h.dd]
  nn := by simp [W.spinMap, h.nn]
  pp := by simp [W.spinMap, h.pp]
  qq := by simp [W.spinMap, h.qq]
  tr := by
    simp only [W.spinMap]
    rw [← h.tr, map_add]; rfl
  diag := by simp only [W.spinMap]; rw [h.diag]; rfl
  alt := by simp only [W.spinMap]; rw [← h.alt, map_sub]; rfl
  dP := by simp only [W.spinMap]; rw [h.dP]; rfl
  dQ := by simp only [W.spinMap]; rw [h.dQ, map_neg]; rfl
  nP := by simp only [W.spinMap]; rw [h.nP, map_neg]; rfl
  nQ := by simp only [W.spinMap]; rw [h.nQ]; rfl

end IsWeyl

variable [Module ℝ E] [Module ℝ G]
namespace Ops

variable (o : Ops E)

variable (o' : Ops G)

theorem conn_map (f : E →ₗ[ℝ] G) (i : Dir) (z : Z E) (w : Z G) (k : Slot)
    (h : ∀ k' : Slot, k'.spin = i.spin + k.spin → f (z k') = w k')
    (hx : ∀ k' : Slot, k'.spin = i.spin + k.spin → f (o.x (z k')) = o'.x (w k')) :
    f (o.conn i z k) = o'.conn i w k := by
  cases i <;> cases k with
  | vec b | rot b =>
    cases b <;> simp (disch := decide) only [conn, F, map_add, map_sub, map_neg,
      map_zero, map_smul, h, hx]

theorem conn_sub (i : Dir) (z z' : Z E) (k : Slot) :
    o.conn i (z - z') k = o.conn i z k - o.conn i z' k := by
  let oo : Ops (E × E) := ⟨fun _ _ => 0, LinearMap.prodMap o.x o.x⟩
  let p := LinearMap.fst ℝ E E
  let q := LinearMap.snd ℝ E E
  let w : Z (E × E) := fun l => (z l, z' l)
  rw [← oo.conn_map o p i w z k (fun _ _ => rfl) (fun _ _ => rfl),
    ← oo.conn_map o q i w z' k (fun _ _ => rfl) (fun _ _ => rfl)]
  exact (oo.conn_map o (p - q) i w (z - z') k
    (fun _ _ => rfl) (fun _ _ => (map_sub o.x _ _).symm)).symm

theorem gauge_sub (z z' : Z E) :
    o.gauge (z - z') = o.gauge z - o.gauge z' := by
  funext i k
  simp only [gauge, Pi.sub_apply, map_sub, conn_sub]
  abel

theorem curl_sub (a a' : A E) :
    o.curl (a - a') = o.curl a - o.curl a' := by
  funext b k
  have aux : o.bracket (a - a') b k = o.bracket a b k - o.bracket a' b k := by
    cases b <;> simp only [bracket, F, Pi.sub_apply, map_sub, smul_sub] <;> abel
  simp only [curl, mixed, Pi.sub_apply, map_sub, conn_sub, aux]
  abel

theorem gauge_add (z z' : Z E) : o.gauge (z + z') = o.gauge z + o.gauge z' := by
  rw [← sub_eq_iff_eq_add, ← gauge_sub, add_sub_cancel_right]

theorem curl_add (a a' : A E) : o.curl (a + a') = o.curl a + o.curl a' := by
  rw [← sub_eq_iff_eq_add, ← curl_sub, add_sub_cancel_right]

theorem gauge_zero : o.gauge 0 = 0 := by simpa using o.gauge_sub 0 0

theorem curl_zero : o.curl 0 = 0 := by simpa using o.curl_sub 0 0

theorem gauge_spinMap (f : ℤ → E →ₗ[ℝ] G) (z : Z E)
    (hx : ∀ k, f k.spin (o.x (z k)) = o'.x (f k.spin (z k)))
    (hd : ∀ i k, f (i.spin + k.spin) (o.diff i k.spin (z k)) =
                 o'.diff i k.spin (f k.spin (z k))) :
    o'.gauge (Z.spinMap (fun s => f s) z) =
      A.spinMap (fun s => f s) (o.gauge z) := by
  symm
  funext i k
  simp only [gauge, A.spinMap, map_add, hd, Z.spinMap]
  congr 1
  refine conn_map _ _ _ _ _ _ _ (fun k' hk => ?_) (fun k' hk => ?_)
  · rw [← hk]; rfl
  · rw [← hk, hx]; rfl

theorem curl_spinMap (f : ℤ → E →ₗ[ℝ] G) (a : A E)
    (hx : ∀ i k, f (i.spin + k.spin) (o.x (a i k)) = o'.x (f (i.spin + k.spin) (a i k)))
    (hd : ∀ i j k, f (i.spin + (j.spin + k.spin))
              (o.diff i (j.spin + k.spin) (a j k)) =
          o'.diff i (j.spin + k.spin) (f (j.spin + k.spin) (a j k))) :
    o'.curl (A.spinMap (fun s => f s) a) =
      W.spinMap (fun s => f s) (o.curl a) := by
  let a' := A.spinMap (fun s => f s) a
  have mixed' (i j : Dir) (k : Slot) :
      f (i.spin + j.spin + k.spin) (o.mixed a i j k) = o'.mixed a' i j k := by
    rw [add_assoc, mixed, mixed, map_add, hd]
    congr 1
    rw [add_left_comm]
    refine conn_map _ _ _ _ _ _ _ (fun k' hk => ?_) (fun k' hk => ?_)
    · rw [← hk]
      rfl
    · rw [← hk, hx]
      rfl
  have bracket' (b : Bi) (k : Slot) :
      f (b.spin + k.spin) (o.bracket a b k) = o'.bracket a' b k := by
    cases b
    · simp only [bracket, F, map_add, map_sub, map_smul]
      rw [show dn.spin = n.spin from rfl, hx]
      rfl
    all_goals simp [bracket]
  symm
  funext b k
  rw [W.spinMap, curl, curl, map_add, map_sub, bracket', Bi.spin, mixed',
      add_comm b.left.spin b.right.spin, mixed']

open Submodule.Quotient in
theorem conn_mem (P : Submodule ℝ E) (i : Dir) (z : Z E) (k : Slot)
    (h : ∀ k' : Slot, k'.spin = i.spin + k.spin → z k' ∈ P)
    (hx : ∀ k' : Slot, k'.spin = i.spin + k.spin → o.x (z k') ∈ P) :
    o.conn i z k ∈ P := by
  let q : Ops (E ⧸ P) := ⟨fun _ _ => 0, 0⟩
  apply (mk_eq_zero P).mp
  have h0 : q.conn i 0 k = 0 := by simpa using q.conn_sub i 0 0 k
  rw [← h0]
  exact conn_map o q P.mkQ i z 0 k
    (fun _ a => (mk_eq_zero P).mpr (h _ a))
    (fun _ a => (mk_eq_zero P).mpr (hx _ a))

theorem gauge_mem (P : ℤ → Submodule ℝ E) (z : Z E)
    (h : ∀ k, z k ∈ P k.spin)
    (hx : ∀ k, o.x (z k) ∈ P k.spin)
    (hd : ∀ i k, o.diff i k.spin (z k) ∈ P (i.spin + k.spin)) (i : Dir) (k : Slot) :
    o.gauge z i k ∈ P (i.spin + k.spin) :=
  Submodule.add_mem _ (hd i k) <|
    conn_mem _ _ _ _ _ (fun l e => e ▸ (h l)) (fun l e => e ▸ (hx l))

theorem curl_mem (P : ℤ → Submodule ℝ E) (a : A E)
    (h : ∀ i k, a i k ∈ P (i.spin + k.spin))
    (hx : ∀ i k, o.x (a i k) ∈ P (i.spin + k.spin))
    (hd : ∀ i j k, o.diff i (j.spin + k.spin) (a j k) ∈ P (i.spin + (j.spin + k.spin)))
    (b : Bi) (k : Slot) :
    o.curl a b k ∈ P (b.spin + k.spin) := by
  have hm (i j : Dir) : o.mixed a i j k ∈ P (i.spin + j.spin + k.spin) := by
    rw [add_assoc]
    apply Submodule.add_mem _ (hd i j k)
    rw [add_left_comm]
    exact conn_mem _ _ _ _ _ (fun l e => e ▸ (h j l)) (fun l e => e ▸ (hx j l))
  refine Submodule.add_mem _ (Submodule.sub_mem _ (hm _ _) ?_) ?_
  · rw [Bi.spin, add_comm b.left.spin]; exact hm _ _
  cases b
  · exact Submodule.sub_mem _ (Submodule.add_mem _ (h d k) (hx n k))
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ (h n k)) (hx n k))
  all_goals exact Submodule.zero_mem _

theorem conn_mirror (z : Z E) (i : Dir) (k : Slot) :
    o.conn i z.mirror k = k.sign (o.conn i.mirror z k.mirror) := by
  cases i <;> cases k with
  | vec b | rot b =>
    cases b <;> try rfl
    all_goals simp only [Dir.mirror, Slot.mirror, Bi.mirror, Slot.sign, Bi.sign,
      conn, Z.mirror, id_eq, F, smul_neg, map_neg]; abel

theorem gauge_mirror
    (hd : ∀ i s, o.diff i s = o.diff i.mirror (-s)) (z : Z E) :
    o.gauge z.mirror = (o.gauge z).mirror := by
  funext i k
  have hk : -k.spin = k.mirror.spin := by
    cases k with
    | vec b | rot b => cases b <;> rfl
  simp only [gauge, A.mirror, Z.mirror, conn_mirror]
  rw [hd i, hk]
  cases k with
  | vec b => rfl
  | rot b =>
    cases b <;> simp [Slot.sign, Bi.sign, add_comm]

end Ops

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient
