module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Glass
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Brief.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

/-!
# Constructing the 13-parameter

The descent in `Prism.capture` recovers z, and hence the parameter
t = 1/z − z − 3, from two line slopes. The intersection points are
torsion because their orbits under doubling are finite. After transport
to the generic curve the slopes are defined over the ground field,
since all torsion points are rational there. The slopes are u(1+z)
and u(1−z) for the same nonzero u, so z is their difference divided
by their sum.

[`Glass.amber_lit`](Palette.lean) uses this parameter in the beam
identity from `OAI.NumberTheory.RankCircuits.XL.EC.Lamp`. For the
earlier construction of the parameter, see the module `Rudder`
in the same directory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial

namespace BSD.Modular.Switch

open Brief

namespace Glass

variable {K : Type} [Field K] [CharZero K] (G : Glass K)

variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]

open BSD.Common in
lemma captured (i : K →+* L) {n : ℕ} (hn : 0 < n) {P : (G.D.map i).Pt}
    (hp : n • P = 0) :
    P.X ∈ i.fieldRange ∧ P.Y ∈ i.fieldRange := by
  let A := G.D.link i
  let B := Pt.map i (show G.D.map i = _ from rfl)
  obtain ⟨e,he⟩ := G.full n hn
  have : NeZero n := ⟨hn.ne'⟩
  have c : Nat.card (ntors (G.D.ec.pt i) n) = n^2 := by
    rw [GS.card_ntors,G.D.ec.dim_eq_one,mul_one]
  have fin : Finite (ntors (G.D.ec.pt i) n) :=
    Nat.finite_of_card_ne_zero (by rw [c]; positivity)
  let f (x : Fin 2 → ZMod n) : ntors (G.D.ec.pt i) n := ⟨A (B (e x)), by
    rw [ntors.mem_iff, ← map_nsmul, ← map_nsmul, ← map_nsmul,
      show n • x = 0 by ext; simp [nsmul_eq_mul]]
    simp⟩
  have inj : Function.Injective f := fun _ _ h =>
    he (Pt.map_injective i rfl (A.injective (congrArg Subtype.val h)))
  let := Fintype.ofFinite (ntors (G.D.ec.pt i) n)
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      c,Nat.card_fun,Nat.card_zmod,Nat.card_fin]
  obtain ⟨x,h⟩ := bij.2 ⟨A P, by rw [ntors.mem_iff,← map_nsmul,hp,map_zero]⟩
  rw [← show B (e x) = P from A.injective (congrArg Subtype.val h)]
  simp only [B,Pt.map,Iso.hom_X,Iso.hom_Y,Pt.mapIso,one_pow,one_mul]
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

end Glass

namespace Prism

lemma finite_orbit {A : Type} [AddCommGroup A] {s : Set A} (fin : s.Finite)
    (stable : ∀ x ∈ s, x+x ∈ s) (x : A) (hx : x ∈ s) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  let f (m : ℕ) : s := ⟨(2^m:ℕ) • x, by
    induction m with
    | zero => simpa
    | succ m ih => rw [pow_succ',mul_smul,two_nsmul]; exact stable _ ih⟩
  have := fin.to_subtype
  obtain ⟨a,b,n,e⟩ : ∃ a b, a < b ∧ f a = f b := by
    obtain ⟨a,b,n,e⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact (lt_or_gt_of_ne n).elim (fun h => ⟨_,_,h,e⟩) (fun h => ⟨_,_,h,e.symm⟩)
  have lt : (2^a:ℕ) < 2^b := pow_lt_pow_right₀ (by decide) n
  have eq : (2^a:ℕ) • x = (2^b:ℕ) • x := congrArg Subtype.val e
  exact ⟨2^b-2^a, by omega, by rw [sub_nsmul _ lt.le,eq,add_neg_cancel]⟩

variable {L : Type} [Field L] [CharZero L]

def line (E : Brief L) (m b : L) : Set E.Pt :=
  insert 0 {P | P ≠ 0 ∧ P.Y = m*P.X+b}

def poly (E : Brief L) (m b : L) : L[X] :=
  X^3 + C E.a * X + C E.b - (C m * X + C b)^2

variable {E : Brief L} {m b : L}

omit [CharZero L] in
lemma poly_degree : (poly E m b).degree = 3 := by
  unfold poly
  compute_degree!

omit [CharZero L] in
lemma root (x : L) : (poly E m b).IsRoot x ↔ E.Eqn x (m*x+b) := by
  simp [IsRoot,poly,Eqn,sub_eq_zero]
  exact eq_comm

lemma fin : (line E m b).Finite := by
  have n : poly E m b ≠ 0 := by
    intro e
    have := poly_degree (E := E) (m := m) (b := b)
    rw [e,degree_zero] at this
    contradiction
  apply Set.Finite.insert
  refine Set.Finite.of_injOn (f := Pt.X) ?_ ?_ (_root_.Polynomial.finite_setOfPred_isRoot n)
  · rintro P ⟨p,e⟩
    exact (root _).mpr (by rw [← e]; exact Pt.eqn p)
  · rintro P ⟨p,e⟩ Q ⟨q,f⟩ a
    exact Pt.ext p q a (by rw [e,f,a])

variable [IsAlgClosed L]

omit [CharZero L] in
lemma quadratic (a b : L) : ∃ x, x^2+a*x+b = 0 := by
  have d : (X^2+C a*X+C b).degree = 2 := by compute_degree!
  obtain ⟨x,h⟩ := IsAlgClosed.exists_root _ (d.trans_ne (by decide))
  exact ⟨x,by simpa [IsRoot] using h⟩

lemma pair :
    ∃ x X, E.Eqn x (m*x+b) ∧ E.Eqn X (m*X+b) ∧
      (X = x → m*x+b ≠ 0 ∧ 3*x^2+E.a = m*(2*(m*x+b))) := by
  obtain ⟨x,h⟩ := IsAlgClosed.exists_root (poly E m b) (by rw [poly_degree]; decide)
  rw [root] at h
  obtain ⟨X,d⟩ := quadratic (x-m^2) (x^2-m^2*x+E.a-2*m*b)
  refine ⟨x,X,h,?_,?_⟩
  · splash [E.b,E.a,X,x,m,b] using [h,d]
  · rintro rfl
    constructor <;> splash [E.b,E.a,b,X,m] using [E.hΔ,h,d]

variable {K : Type} [Field K] [CharZero K]

lemma slope (G : Glass K) (i : K →+* L) (u : L) (nu : u ≠ 0)
    (a : (G.D.map i).a = u^4 * E.a)
    (c : (G.D.map i).b = u^6 * E.b)
    (tors : ∀ P ∈ line E m b, ∃ n : ℕ, 0 < n ∧ n • P = 0) :
    u*m ∈ i.fieldRange := by
  let j : Iso E (G.D.map i) := ⟨.id _,u,nu,a,c⟩
  have got (x : L) (h : E.Eqn x (m*x+b)) :
      u^2*x ∈ i.fieldRange ∧ u^3*(m*x+b) ∈ i.fieldRange := by
    obtain ⟨n,p,t⟩ := tors h.pt (.inr ⟨h.pt_ne,rfl⟩)
    have e : n • j.hom h.pt = 0 := by rw [← map_nsmul,t,map_zero]
    have := G.captured i p e
    rw [Iso.hom_X,Iso.hom_Y,Eqn.pt_X,Eqn.pt_Y] at this
    exact this
  obtain ⟨x,X,h,k,t⟩ := pair (E := E) (m := m) (b := b)
  have ⟨s,v⟩ := got x h
  let R := i.fieldRange
  by_cases e : X = x
  · have y := t e
    have n : 2*(u^3*(m*x+b)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ nu) y.1)
    have z : u*m = (3*(u^2*x)^2+u^4*E.a)/(2*(u^3*(m*x+b))) := by
      splash [E.a,u,x,m,b] using [n,y.2]
    rw [z,← a]
    exact R.div_mem
      (R.add_mem (R.mul_mem (ofNat_mem ..) (R.pow_mem s _)) ⟨_,rfl⟩)
      (R.mul_mem (ofNat_mem ..) v)
  · have ⟨r,w⟩ := got X k
    have z : u*m = (u^3*(m*X+b)-u^3*(m*x+b))/(u^2*X-u^2*x) := by
      splash [u,X,x,m,b] using [nu,e]
    rw [z]
    exact R.div_mem (R.sub_mem w v) (R.sub_mem r s)

def Tracks (E : Brief L) (z b c : L) :=
  (∀ P ∈ line E (1+z) b, P+P ∈ line E (1-z) c) ∧
  (∀ P ∈ line E (1-z) c, -(P+P) ∈ line E (1+z) b)

variable {z c : L}

omit [IsAlgClosed L] in
lemma track_tors (h : Tracks E z b c) (P : E.Pt)
    (p : P ∈ line E (1+z) b ∨ P ∈ line E (1-z) c) :
    ∃ n : ℕ, 0 < n ∧ n • P = 0 := by
  let s := line E (1+z) b ∪ line E (1-z) c
  have f : s.Finite := fin.union fin
  refine finite_orbit (f.union (f.image Neg.neg)) ?_ P (.inl p)
  rintro Q ((q|q)|⟨R,r|r,rfl⟩)
  · exact .inl (.inr (h.1 Q q))
  · exact .inr ⟨_,.inl (h.2 Q q),neg_neg _⟩
  · exact .inr ⟨_,.inr (h.1 R r),neg_add ..⟩
  · rw [← neg_add]
    exact .inl (.inl (h.2 R r))

lemma capture (G : Glass K) (i : K →+* L)
    (h : Tracks E z b c) (e : E.j = i G.D.j) :
    z ∈ i.fieldRange := by
  have j0 : E.j ≠ 0 := by rw [e]; exact (_root_.map_ne_zero _).mpr G.j_ne
  have j1 : E.j ≠ 1728 := by rw [e,← map_ofNat i]; exact i.injective.ne G.j_ne'
  rw [← Brief.map_j] at e
  obtain ⟨r,n,a,d⟩ := Brief.twist e j0 j1
  obtain ⟨u,f⟩ := quadratic 0 (-r)
  have eq : r = u^2 := by splash [r,u] using [f]
  have nu : u ≠ 0 := by splash [r,u] using [n,eq]
  rw [eq,← pow_mul] at a d
  have m : u*(1+z) ∈ i.fieldRange :=
    slope G i u nu a d (b := b) (fun P p => track_tors h P (.inl p))
  have w : u*(1-z) ∈ i.fieldRange :=
    slope G i u nu a d (b := c) (fun P p => track_tors h P (.inr p))
  have t : z = (u*(1+z)-u*(1-z))/(u*(1+z)+u*(1-z)) := by
    splash [z,u] using [nu]
  rw [t]
  exact i.fieldRange.div_mem (i.fieldRange.sub_mem m w) (i.fieldRange.add_mem m w)

end Prism

namespace Prism

section
variable {R : Type*} [CommRing R]

def H (t : R) := t^2+5*t+13
def M (t : R) := t^4+7*t^3+20*t^2+19*t+1
def U (t : R) := t^2+6*t+13
def N (t : R) := t^6+10*t^5+46*t^4+108*t^3+122*t^2+38*t-1

lemma js (t : R) : H t * M t^3 - 1728*t = U t * N t^2 := by
  unfold H M U N
  ring

end

variable {L : Type} [Field L] [CharZero L]

def T (z : L) := 1/z-z-3

lemma lift [IsAlgClosed L] (j : L) :
    ∃ z : L, z ≠ 0 ∧ j*T z = H (T z) * M (T z)^3 := by
  have d : (H X*M X^3-C j*X).degree = 14 := by
    unfold H M
    compute_degree!
  obtain ⟨t,e⟩ := IsAlgClosed.exists_root _ (d.trans_ne (by decide))
  have e' : H t * M t^3 = j*t := by
    simpa [IsRoot,H,M,sub_eq_zero] using e
  obtain ⟨z,f⟩ := quadratic (t+3) (-1)
  have n : z ≠ 0 := by splash [t,z] using [f]
  have a : T z = t := by splash [t,z] using [f]
  exact ⟨z,n,by rw [a,e']⟩

def h (z : L) := z^4+z^3+5*z^2-z+1
def a (z : L) := -(z^4*M (T z))/(3*h z)
def b (z : L) := 2*(z^2+1)*z^6*N (T z)/(27*h z^2)

def c (z : L) := -(z^7+4*z^6+7*z^5+10*z^4-2*z^3+z^2-2*z+1)/(3*h z)
def d (z : L) := (z^7+2*z^6+z^5+2*z^4+10*z^3-7*z^2+4*z-1)/(3*h z)

lemma tracks {E : Brief L} {z : L} (n : z ≠ 0) (p : h z ≠ 0)
    (ae : E.a = a z) (be : E.b = b z) :
    Tracks E z (c z) (d z) := by
  constructor
  · rintro P (rfl|⟨q,f⟩)
    · exact .inl (add_zero _)
    by_cases y : P.Y = 0
    · exact .inl (Pt.Y_zero_iff.mp y)
    obtain ⟨m,x,w⟩ := Pt.double y
    refine .inr ⟨m, ?_⟩
    have e := Pt.eqn q
    rw [Eqn,ae,be,f] at e
    rw [f] at y
    rw [w,x,Pt.tan,ae,f]
    splash [P.X,z] using [n,p,e,y]
  · rintro P (rfl|⟨q,f⟩)
    · left; simp
    by_cases y : P.Y = 0
    · left; rw [Pt.Y_zero_iff.mp y,neg_zero]
    obtain ⟨m,x,w⟩ := Pt.double y
    refine .inr ⟨neg_ne_zero.mpr m, ?_⟩
    have e := Pt.eqn q
    rw [Eqn,ae,be,f] at e
    rw [f] at y
    rw [Pt.X_neg,Pt.Y_neg,w,x,Pt.tan,ae,f]
    splash [P.X,z] using [n,p,e,y]

lemma t_ne {j t : L} (e : j*t = H t * M t^3) : t ≠ 0 := by
  splash [j,t] using [e]

lemma curve {j z : L} (k : j ≠ 0) (n : z ≠ 0)
    (e : j*T z = H (T z) * M (T z)^3) :
    ∃ E, Tracks E z (c z) (d z) ∧ E.j = j := by
  have nt := t_ne e
  have p : h z ≠ 0 := by
    splash [j,z] using [n,e,k,nt]
  have Δ : 4*a z^3 + 27*b z^2 ≠ 0 := by
    splash [z] using [n,nt,p]
  refine ⟨⟨a z,b z,Δ⟩,tracks n p rfl rfl,?_⟩
  splash [j,z] using [n,nt,p,e,Δ]

lemma down [IsAlgClosed L] {K : Type} [Field K] [CharZero K] (G : Glass K)
    (i : K →+* L) : ∃ z : K, z ≠ 0 ∧ G.D.j*T z = H (T z) * M (T z)^3 := by
  obtain ⟨z,n,e⟩ := lift (i G.D.j)
  obtain ⟨E,g,j⟩ := curve ((_root_.map_ne_zero i).mpr G.j_ne) n e
  obtain ⟨w,rfl⟩ := capture G i g j
  refine ⟨w,(_root_.map_ne_zero i).mp n,i.injective ?_⟩
  simpa [H,M,T,map_ofNat] using e

variable {K : Type} [Field K] [CharZero K]

/-- All parameter data available in the ground field. -/
lemma packet (G : Glass K) :
    ∃ t s x : K, Transcendental G.k t ∧ s^2 = U t ∧
      U t*x^3 - 3*H t*M t*x + 2*H t*N t = 0 := by
  obtain ⟨z,n,e⟩ := down G (algebraMap K (AlgebraicClosure K))
  set t := T z
  have v : (G.D.j-1728)*t = U t*N t^2 := by rw [sub_mul,e,js]
  obtain ⟨x,c⟩ := G.cubic (t_ne e) e v
  refine ⟨t,z+1/z,x,G.trans _ (fun a => ?_),?_,c⟩
  · splash [] marking (G.k,G.D.j,G.j_trans) [t := a] using [e,t_ne e]
  · splash [z] using [n]

end Prism

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
