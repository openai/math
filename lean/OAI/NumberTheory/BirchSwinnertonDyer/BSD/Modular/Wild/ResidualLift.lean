module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed.Octahedron
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs

/-!
# Odd finite lifts at 2 and 3

At 3 use the octahedral section. At 2 use a monomial lift;
to arrange oddness we can sign it by square roots of radicands
transforming by permutation.

Here is the latter construction at 2 in detail. We want a lift reducing
correctly on traces and determinants. Write GL₂(𝔽₂) in its S₃ presentation;
then the residual rep is encoded by a permutation on two letters
and a signed-ℤ/3 cocycle. The usual monomial rep attached to such data
uses the permutation times a diagonal with a cubic root and its inverse.
Thus the trace is 2 for the residual identity, 0 for transpositions and
−1 for three-cycles; this exactly lifts the residual trace. But this rep
can be even!

Fix this by adding a second factor to each diagonal entry, a sign
(thus mod 2 no traces change). There is always a nonzero algebraic number
x transformed by the permutation-sign. Attach x, −x as radicands at the
two letters; they are then permuted by Galois as those letters. Use the
signs relating transported square roots to chosen square roots. This
yields a modified monomial representation, still with determinant ±1.
At conjugation we always have trace 0: if the permutation is trivial then
the cubic parts are trivial, while the two signs are opposite (one square
root real and one imaginary).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild
open Common Filter Matrix

section matrix
variable {p : Nat.Primes} {q : Nat.Primes} {σ : ℂ →+* Cp p}
  {r : GRep Gℚ (ZMod p)}

variable (M : Gℚ →* Mat ℂ)

lemma liftMatrix (lc : IsLocallyConstant M) (tr : (M qbarConj).trace = 0)
    (square : ∀ g, (M g).det ^ 2 = 1)
    (two : q.val = 2 → ∀ᶠ p : Nat.Primes in cofinite, (p.val : ZMod 3) = 1 →
      (M (Frob p)).det = 1)
    (htr : ∀ g, Match σ (r.tr g) (M g).trace)
    (hd : ∀ g, Match σ (r g).det (M g).det) :
    ∃ A, Lift q σ r A := by
  let A : ArtinRep ℚ :=
    { carrier := Fin 2 → ℂ
      ρ := Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp M
      openKer := lc {m | m.toLin' = 1} }
  have t g : A.character g = (M g).trace := by
    change LinearMap.trace ℂ (Fin 2 → ℂ) ((M g).toLin') = _
    simp
  have d g : LinearMap.det (A.ρ g) = (M g).det := LinearMap.det_toLin' _
  refine ⟨A,by change Module.finrank ℂ (Fin 2 → ℂ) = _; simp, ?_,?_,?_,?_,?_⟩
  all_goals simp only [t,d]; assumption

end matrix


section three

lemma match_padic {p : Nat.Primes} (σ : ℂ ≃+* Cp p) (x : ℤ_[p]) :
    Match σ.toRingHom (algebraMap ℤ_[p] (ZMod p) x)
      (σ.symm (algebraMap ℤ_[p] (Cp p) x)) := by
  intro m hm
  refine ⟨(Agree.int _ m).left,?_⟩
  have d : (p.val : ℤ_[p]) ∣ m - x := by
    rw [← PadicInt.norm_lt_one_iff_dvd, ← red_eq_zero,map_sub,map_intCast,hm,sub_self]
  obtain ⟨a,h⟩ := d
  rw [map_intCast,show ∀ y, σ.toRingHom (σ.symm y) = y from σ.apply_symm_apply,
    ← map_intCast (algebraMap ℤ_[p] (Cp p)),← map_sub,h,map_mul,map_natCast,norm_mul,norm_zcp]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

def padicEmb {p : Nat.Primes} (σ : ℂ ≃+* Cp p) := σ.symm.toRingHom.comp (algebraMap ℤ_[p] (Cp p))

open Seed
local notation "p" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

public lemma exists_lift_three (q : Nat.Primes) (σ : ℂ ≃+* Cp p) (r : GRep Gℚ (ZMod 3))
    (cy : r.Cyclo p) (s : r qbarConj = signMat _) :
    ∃ A, Lift q σ.toRingHom r A := by
  let i : R₃ →+* ℂ := @padicEmb p σ
  let u := r.toMonoidHom.toHomUnits
  let L := (Units.coeHom (Mat R₃)).comp octahedral
  let M := i.mapMatrix.toMonoidHom.comp (L.comp u)
  have d g : (M g).det = i (ω₃ (r g).det) := by
    rw [show (M g).det = i (L (u g)).det from (i.map_det _).symm]
    exact congrArg _ (det_octahedral _)
  have t g : (M g).trace = i (L (u g)).trace := by
    rw [trace_fin_two,trace_fin_two,map_add]
    rfl
  apply liftMatrix M
  · have c : IsLocallyConstant u := fun S => by
      apply Continuous.isOpen_preimage _ _ (isOpen_discrete _)
      exact Units.continuous_iff.mpr ⟨r.continuous,r.continuous.comp continuous_inv⟩
    exact (c.comp L).comp i.mapMatrix
  · have e : L (u qbarConj) = !![1,0;0,-1] := octahedral_diag s
    rw [t,e]
    simp
  · intro g
    rw [d,← map_pow,ω₃_sq _,map_one]
    exact GeneralLinearGroup.det_ne_zero (u g)
  · intro _
    filter_upwards [eventually_cofinite_ne p] with ℓ h hp
    rw [d,cy,cyc_Frob h,map_natCast,hp,map_one,map_one]
  · intro g
    have e : (L (u g)).map mod₃ = r g := congrArg Units.val (mod₃_octahedral _)
    have et : r.tr g = mod₃ (L (u g)).trace := by
      rw [GRep.tr,← e,trace_fin_two,trace_fin_two,map_add]; rfl
    rw [et,t]
    exact match_padic σ (L (u g)).trace
  · intro g
    rw [d]
    nth_rw 1 [← mod₃_ω₃ (r g).det]
    exact match_padic σ (ω₃ (r g).det)

end three

namespace Two
abbrev Q := AlgebraicClosure ℚ
abbrev G := Gℚ
abbrev k := ZMod 2
abbrev F := ZMod 3


def block : k → F → Mat k
  | 0, 0 => !![1,0;0,1]
  | 0, 1 => !![0,1;1,1]
  | 0, _ => !![1,1;1,0]
  | _, 0 => !![0,1;1,0]
  | _, 1 => !![1,0;1,1]
  | _, _ => !![1,1;0,1]

lemma block_one : block 0 0 = 1 := by decide
lemma block_inj : ∀ a b c d, block a b = block c d → a=c ∧ b=d := by decide

lemma block_surj (M : Mat k) (h : M.det ≠ 0) : ∃ a b, block a b = M := by
  have aux : ∀ i j x y : k, i*y-j*x ≠ 0 → ∃ a b, block a b = !![i,j;x,y] := by decide
  rw [det_fin_two] at h
  obtain ⟨a,b,e⟩ := aux _ _ _ _ h
  exact ⟨a,b,e.trans (by ext i j; fin_cases i <;> fin_cases j <;> rfl)⟩

def flip (i : k) (b : F) := if i = 0 then b else -b

lemma block_mul : ∀ a b c d, block a b * block c d = block (a+c) (b+flip a d) := by decide


variable (r : GRep Gℚ k)
structure Codes where
  a : G → k
  b : G → F
  spec (g) : r g = block (a g) (b g)

lemma exists_codes : Nonempty (Codes r) := by
  choose a b e using fun g => block_surj (r g)
    (GeneralLinearGroup.det_ne_zero (r.toMonoidHom.toHomUnits g))
  exact ⟨a,b, fun g => (e g).symm⟩

variable {r}

namespace Codes
variable (c : Codes r)

lemma one : c.a 1 = 0 ∧ c.b 1 = 0 :=
  block_inj _ _ _ _ (by rw [← c.spec,map_one,block_one])

lemma mul (g h) : c.a (g*h) = c.a g + c.a h ∧
    c.b (g*h) = c.b g + flip (c.a g) (c.b h) :=
  block_inj _ _ _ _ (by rw [← c.spec,map_mul,c.spec g,c.spec h,block_mul])

lemma lc : IsLocallyConstant (fun g => (c.a g,c.b g)) := by
  intro S
  let T := (fun p => block p.1 p.2) '' S
  convert r.continuous.isOpen_preimage _ (isOpen_discrete T) using 1
  ext g
  constructor
  · exact fun h => ⟨_,h,(c.spec g).symm⟩
  · rintro ⟨⟨a,b⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ := block_inj a b _ _ (e.trans (c.spec g))
    exact h


lemma radicand :
    ∃ x : Q, x ≠ 0 ∧ ∀ g : G, g x = if c.a g = 0 then x else -x := by
  let e : G →* Multiplicative k :=
    ⟨⟨fun g => .ofAdd (c.a g), congrArg Multiplicative.ofAdd c.one.1⟩,fun g h => congrArg Multiplicative.ofAdd (c.mul g h).1⟩
  by_cases h : ∀ g, c.a g = 0
  · exact ⟨1,one_ne_zero, fun g => by simp [h]⟩
  obtain ⟨s,hs⟩ := not_forall.mp h
  let H : ClosedSubgroup G :=
    ⟨e.ker, ⟨c.lc {p | p.1 ≠ 0}⟩⟩
  have hx : s ∉ (IntermediateField.fixedField H.toSubgroup).fixingSubgroup :=
    by rw [InfiniteGalois.fixingSubgroup_fixedField]; exact hs
  rw [IntermediateField.mem_fixingSubgroup_iff] at hx
  push Not at hx
  obtain ⟨x,hx,hne⟩ := hx
  have f (g : G) : g x = if c.a g = 0 then x else s x := by
    rw [IntermediateField.mem_fixedField_iff] at hx
    split
    · exact hx g ‹_›
    · have eq : e s = e g := (congrArg Multiplicative.ofAdd
        ((show ∀ a b : k, a ≠ 0 → b ≠ 0 → a=b by decide) _ _ hs ‹_›))
      have : e (s⁻¹*g) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
      calc
        _ = s ((s⁻¹*g) x) := by rw [← AlgEquiv.mul_apply,mul_inv_cancel_left]
        _ = _ := congrArg _ (hx _ this)
  refine ⟨s x - x,sub_ne_zero.mpr hne, fun g => ?_⟩
  rw [map_sub,← AlgEquiv.mul_apply,f (g*s),f g,(c.mul g s).1]
  by_cases hz : c.a g = 0
  · simp [hz,hs]
  · simp [hz,(show ∀ a b : k, a ≠ 0 → b ≠ 0 → a+b=0 by decide) _ _ hz hs]


structure Roots where
  y : k → Q
  nz (i) : y i ≠ 0
  opp : (y 1)^2 = -((y 0)^2)
  shift (g : G) (i) : (g (y (i+c.a g)))^2 = (y i)^2

lemma cases_k : ∀ i : k, i=0 ∨ i=1 := by decide

lemma roots : Nonempty (Roots c) := by
  obtain ⟨x,hx,he⟩ := c.radicand
  choose y hy using fun i : k => IsAlgClosed.exists_pow_nat_eq
    (if i=0 then x else -x) (by decide : 0 < 2)
  refine ⟨y,fun i hi => ?_,by simp [hy],fun g i => ?_⟩
  · have e := hy i
    rw [hi] at e
    split at e <;> simp [eq_comm, hx] at e
  · rw [← map_pow,hy,hy]
    rcases cases_k i with rfl|rfl <;>
      rcases cases_k (c.a g) with h|h <;> simp [he,h,show (1:k)+1=0 by decide]

namespace Roots
variable {c} (z : Roots c)

def sign (g : G) (i : k) : Q := g (z.y (i+c.a g)) / z.y i

lemma square (g i) : z.sign g i ^ 2 = 1 := by
  rw [sign, div_pow, z.shift, div_self (pow_ne_zero _ (z.nz _))]


lemma sign_one (i) : z.sign 1 i = 1 := by simp [sign,c.one.1,z.nz]

lemma sign_mul (g h i) :
    z.sign (g*h) i = z.sign g i * z.sign h (i+c.a g) := by
  have e : g (z.sign h (i+c.a g)) = z.sign h (i+c.a g) := by
    rcases sq_eq_one_iff.mp (z.square h (i+c.a g)) with h|h <;> simp [h]
  rw [← e]
  unfold sign
  rw [(c.mul g h).1, ← add_assoc, AlgEquiv.mul_apply,map_div₀]
  have ng : g (z.y (i+c.a g)) ≠ 0 := (map_ne_zero g).mpr (z.nz _)
  field_simp

lemma sign_opp (h : c.a qbarConj = 0) :
    z.sign qbarConj 1 = -z.sign qbarConj 0 := by
  have I : qbarConj iQbar = -iQbar := qbarComplex.injective (by simp)
  have ni : iQbar ≠ 0 := fun e => by simpa [e] using iQbar_sq
  have e : z.y 1 ^ 2 = (iQbar * z.y 0)^2 := by rw [z.opp,mul_pow,iQbar_sq,neg_one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with t|t <;>
    simp [sign,h,t,I] <;> field_simp


lemma sign_lc (i) : IsLocallyConstant (fun g => z.sign g i) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  have t := c.lc.prodMk (gal_isLocallyConstant (z.y (i+c.a g)))
  obtain ⟨U,hU,hg,h⟩ := (IsLocallyConstant.iff_exists_open _).mp t g
  refine ⟨U,hU,hg,fun x hx => ?_⟩
  obtain ⟨hab,e⟩ := Prod.mk.inj (h x hx)
  rw [sign,sign,(Prod.mk.inj hab).1,e]

abbrev ω : AddChar F ℂ := ZMod.stdAddChar

def D (g : G) (i : k) : ℂ := ω (flip i (c.b g)) * qbarComplex (z.sign g i)

lemma D_one (i) : z.D 1 i = 1 := by simp [D,c.one.2,sign_one,flip]

lemma D_mul (g h i) : z.D (g*h) i = z.D g i * z.D h (i+c.a g) := by
  have aux : ∀ i b a d, flip i (b+flip a d) = flip i b + flip (i+a) d := by decide
  rw [D,D,D,(c.mul g h).2,z.sign_mul,map_mul,aux,ω.map_add_eq_mul]
  ring

lemma D_lc (i) : IsLocallyConstant (fun g => z.D g i) :=
  (c.lc.prodMk (z.sign_lc i)).comp fun p => ω (flip i p.1.2) * qbarComplex p.2

def mat (a : k) (x y : ℂ) : Mat ℂ :=
  if a=0 then !![x,0;0,y] else !![0,x;y,0]


def M : G →* Mat ℂ where
  toFun g := mat (c.a g) (z.D g 0) (z.D g 1)
  map_one' := by simp [c.one.1,mat,D_one,one_fin_two]
  map_mul' g h := by
    rw [D_mul,D_mul,(c.mul g h).1]
    rcases cases_k (c.a g) with e|e <;>
      rcases cases_k (c.a h) with f|f <;>
      simp [e,f,mat, show (1:k)+1=0 by decide]

lemma M_lc : IsLocallyConstant z.M :=
  (c.lc.prodMk ((z.D_lc 0).prodMk (z.D_lc 1))).comp fun p => mat p.1.1 p.2.1 p.2.2

lemma trace (g : G) :
    (z.M g).trace = if c.a g = 0 then z.D g 0 + z.D g 1 else 0 := by
  simp [M,mat]; split <;> simp

lemma odd : (z.M qbarConj).trace = 0 := by
  rw [trace]
  split
  · next h =>
    have e := (c.mul qbarConj qbarConj).2
    rw [qbarConj_mul_qbarConj,c.one.2,h,flip,_root_.ite_eq_left rfl] at e
    have b := (show ∀ x : F, 0=x+x→x=0 by decide) _ e
    simp [D,b,flip,z.sign_opp h]
  · rfl

lemma M_square (g) : (z.M g).det^2 = 1 := by
  have e : (z.M g).det^2 = (z.D g 0 * z.D g 1)^2 := by
    simp [M,mat]; split <;> simp
  rw [e,D,D,mul_mul_mul_comm,← ω.map_add_eq_mul]
  simp [flip,mul_pow,← map_pow,z.square]


variable (σ : ℂ →+* Cp ⟨2,Nat.prime_two⟩)

lemma square_match {x : ℂ} (h : x^2 = 1) : Match σ 1 x := by
  rcases sq_eq_one_iff.mp h with rfl|rfl
  · exact Match.one
  convert (Match.one (σ:=σ)).neg using 1
  decide

lemma ω_cube (b) : ω b ^ 3 = 1 := by
  rw [pow_succ, sq, ← ω.map_add_eq_mul,← ω.map_add_eq_mul,
    (show ∀ x : F, x+x+x=0 by decide) b]
  simp

lemma D_agree (g i) : Agree σ (ω (flip i (c.b g))) (z.D g i) := by
  have h : Match σ 1 (qbarComplex (z.sign g i)) :=
    square_match _ (by rw [← map_pow,z.square,map_one])
  have t : Agree σ 1 (qbarComplex (z.sign g i)) := by simpa using h 1 (by simp)
  have e b : Agree σ (ω b) (ω b) := by
    refine ⟨?_,by simp⟩
    by_contra! hn
    have : (1:ℝ) < ‖σ (ω b)‖ ^ 3 := one_lt_pow₀ hn (by decide)
    rw [← norm_pow,← map_pow,ω_cube,map_one,norm_one] at this
    exact lt_irrefl _ this
  simpa [D] using (e (flip i (c.b g))).mul t


lemma tr_unsigned (b) :
    Match σ (block 0 b).trace (ω (flip 0 b) + ω (flip 1 b)) := by
  by_cases h : b = 0
  · subst b
    convert (Match.one (σ:=σ)).add Match.one using 1
    · decide
    · simp [flip]
  have ne : ω b ≠ 1 := fun e => h (ZMod.injective_stdAddChar (e.trans (by simp)))
  convert (Match.one (σ:=σ)).neg using 1
  · exact (show ∀ b, b ≠ 0 → (block 0 b).trace = -1 by decide) b h
  · rw [flip,flip, _root_.ite_eq_left rfl,_root_.ite_eq_right (by decide),
      (show ∀ x : F, -x=x+x by decide) b,ω.map_add_eq_mul]
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination ω_cube b

lemma M_match (g) : Match σ (r.tr g) (z.M g).trace := by
  rw [z.trace,GRep.tr,c.spec g]
  split
  · next h =>
    rw [h]
    exact fun m e => (tr_unsigned σ _ m e).trans ((z.D_agree ..).add (z.D_agree ..))
  · next h =>
    rw [(show ∀ a b, a ≠ 0 → (block a b).trace = 0 by decide) _ _ h]
    exact Match.zero

lemma M_det (g) : Match σ (r g).det (z.M g).det := by
  rw [c.spec g,(show ∀ a b, (block a b).det = 1 by decide)]
  exact square_match _ (z.M_square g)


end Roots
end Codes
end Two

public lemma exists_lift_two (q : Nat.Primes) (hq : q.val ≠ 2)
    (σ : ℂ →+* Cp ⟨2,Nat.prime_two⟩) (r : GRep Gℚ (ZMod 2)) :
    ∃ A, Lift q σ r A := by
  obtain ⟨c⟩ := Two.exists_codes r
  obtain ⟨z⟩ := c.roots
  exact liftMatrix z.M z.M_lc z.odd z.M_square (fun h => absurd h hq)
    (z.M_match σ) (z.M_det σ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild
