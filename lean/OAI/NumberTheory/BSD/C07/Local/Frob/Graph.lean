module
public import OAI.NumberTheory.BSD.C07.Local.Frob.Restrict
public import OAI.NumberTheory.BSD.C07.Local.Frob.Matrix
public import OAI.NumberTheory.BSD.AG.End.Frob

/-!
# Frobenius graph pencil test

Given `Probe`, we have a 2x2 family of sections of split degree (4,4),
each decomposed into unary products. At level D, pull along (φ[D],[D])
on the special fiber. Multiplication at suitable widths is the reduction
of integral soft action matrices computed from those same unary factors.
This yields an inequality on the volume of any object mediating that
matrix of actions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07.Frob
open AG Curve
open RankCircuits.EC (Geo)
open IsLocalRing

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
def count (E : Geo) (p : Nat.Primes) : ℕ :=
  Nat.card (Curve E (.of (ZMod p)))

def signDeg (E : Geo) (p : Nat.Primes) (b : Bool) : ℤ :=
  if b then 2*((p.val:ℤ)+1) - count E p else count E p

section Special
variable {E : Geo} {k : Type} [Field k]
variable (p : Nat.Primes) [CharP k p.val]

abbrev φ : Hom (FamilyE E k) (Curve E) := frob E k p.val
abbrev base : Hom (FamilyE E k) (Spec k) := Hom.fst ..
abbrev pt : Hom (FamilyE E k) (Curve E) := Hom.snd ..

def signLine (b : Bool) (D : ℕ) : Line (FamilyE E k) :=
  (2:ℕ) • (θ E).pull (testSum b (D • φ p) (D • pt))

lemma degree_nmap [RRAPI] [Smooth E k] (w : Hom (FamilyE E k) (Curve E)) (D : ℕ) :
    degree ((θ E).pull (D • w)) = degree ((θ E).pull w) * D^2 := by
  have h := RRAPI.degree_pull ((θ E).pull ((D:ℤ) • pt (k:=k))) w
  rw [RRAPI.degree_theta_mul, natCast_zsmul, ← Line.pull_comp] at h
  convert h using 3
  ext1
  simp [pt]

lemma degree_signLine [FrobLineAPI] [RRAPI] [Smooth E k] [IsAlgClosed k]
    (b : Bool) (D : ℕ) :
    degree (signLine (E:=E) (k:=k) p b D) = 2 * signDeg E p b * D^2 := by
  have eq : degree (((2:ℕ) • θ E).pull
      (testSum b (φ (E:=E) (k:=k) p) pt)) = 2 * signDeg E p b := by
    cases b
    · rw [testSum, ite_eq_right (by decide), degree_iso (frob_sub_iso ..).some]
      simp [signDeg, count, mul_comm]
    · rw [testSum, ite_eq_left rfl, degree_iso (frob_add_iso ..).some]
      simp [signDeg, count, mul_comm]
  have he : testSum b (D • φ (E:=E) (k:=k) p) (D • pt) =
      D • testSum b (φ p) pt := by cases b <;> simp [testSum, smul_add, smul_sub]
  rw [← eq, signLine, he, Line.nsmul_pull, degree_nsmul, degree_nsmul,
    degree_nmap, mul_assoc]

lemma degree_theta_nonneg [RRAPI] [CoordAPI] [ThetaAPI] [Smooth E k]
    (w : Hom (FamilyE E k) (Curve E)) :
    0 ≤ degree ((θ E).pull w) := by
  let x : FamilyE E k (.of k) := (RingHom.id k, 0)
  obtain h|h := (coord (w x)).raw.cover
  · exact RRAPI.nonneg (section_pull_Z w) fun he =>
      h.ne_zero (congrArg (Val.eval x) he)
  · have he := RRAPI.nonneg (section_pull_X w) fun he =>
      h.ne_zero (congrArg (Val.eval x) he)
    rw [degree_nsmul] at he
    omega

lemma degree_sign_le [RRAPI] [CoordAPI] [ThetaAPI] [Smooth E k]
    [FrobLineAPI] [IsAlgClosed k]
    (b : Bool) (D : ℕ) :
    degree (signLine (E:=E) (k:=k) p b D) ≤ 4*((p.val:ℤ)+1)*D^2 := by
  have h : 0 ≤ degree (signLine (E:=E) (k:=k) p (!b) 1) := by
    rw [signLine,degree_nsmul]
    exact mul_nonneg (by norm_num) (degree_theta_nonneg _)
  rw [degree_signLine,Nat.cast_one,one_pow,mul_one] at h
  rw [degree_signLine]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  cases b <;> simp [signDeg] at h ⊢ <;> omega

abbrev relFrob : Raw E k →+* Raw E k :=
  (base.pair (φ p)).val

lemma On.relFrob [FrobLineAPI] {s : Raw E k} {n} (h : On s n) :
    On (relFrob p s) (n * p.val) := by
  have hs : (n • (θ E).pull (φ p)).Section (Frob.relFrob p s) := by
    have h' := h.pull (base.pair (φ p))
    rw [Line.nsmul_pull] at h'
    exact h'
  obtain ⟨e,he⟩ := frob_iso E k p.val
  have hm := (e.isSection.pow n).mul hs
  rw [smul_sub,sub_add_cancel,he,one_pow,one_mul,← mul_smul] at hm
  exact hm

lemma Rep.relFrob [CoordAPI] {s : Raw E k} {z : Patch E k} (h : Rep s z) :
    Rep (relFrob p s) (Air.phi p z) := by
  intro R i x a b c
  let y : FamilyE E k R := (i.comp (algebraMap k _), x)
  change s (y.1, φ p y) = _
  have eq : y.1 = (i.comp (Air.phi p)).comp (algebraMap k _) := by
    ext
    simp [y, Air.phi_algebraMap]
  rw [eq]
  apply h
  · rw [φ,Z_frob,a,one_pow]
  · rw [φ,X_frob,b,RingHom.comp_apply,Air.phi_x,map_pow]
  · rw [φ,Y_frob,c,RingHom.comp_apply,Air.phi_y,map_pow]

namespace Probe

variable {A : Type} [CommRing A] {b : Bool} (P : Probe E A b)
variable (r : A →+* k) (D : ℕ)

/-- The probe's (i,j) section acting on the graph. -/
def product (i j : Bool) : Raw E k :=
  ∑ a, relFrob p (extend r (dilate 4 D (P.part i j a))) *
    extend r (dilate 4 D (P.tail a))

lemma product_on [ThetaAPI] [FrobLineAPI] [CubeAPI] (i j) :
    On (P.product p r D i j) (4*(p.val+1)*D^2) := by
  rw [show 4*(p.val+1)*D^2 = (4*D^2)*p.val + 4*D^2 by ring, On, ← Line.mem_sections]
  apply Submodule.sum_mem
  intro a _
  exact On.mul ((((P.on_part i j a).dilate D).extend r).relFrob p)
    (((P.on_tail a).dilate D).extend r)

lemma factorization :
    ∃ f g : Bool → Raw E k, PairGood f ∧ PairGood g ∧
      (∀ j, (signLine p b D).Section (f j)) ∧
      ∀ i j, P.product p r D i j = g i * f j := by
  let u := (Spec.map r).comp (base (E:=E))
  let x : Hom (FamilyE E k) _ := D • φ p
  let y : Hom (FamilyE E k) _ := D • pt
  let G := grid u x y
  let h := (φ (E:=E) (k:=k) p).val (scaleUnit E D).val ^ 4 *
    pt.val (scaleUnit E D).val ^ 4
  have hh : IsUnit h :=
    (((scaleUnit E D).isUnit.map _).pow _).mul (((scaleUnit E D).isUnit.map _).pow _)
  refine ⟨fun j => G.val (P.f j), fun i => h * G.val (P.g i),
    P.pair_f.pull G, (P.pair_g.pull G).unit_mul hh, P.grid_first u x y, ?_⟩
  intro i j
  rw [mul_assoc, P.grid_split, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [show h = _ * _ from rfl, mul_mul_mul_comm]
  rfl

open RankCircuits.EC (Weight)

variable [MonomialAPI] [ThetaAPI] [CoordAPI] [RRAPI] [CubeAPI] [FrobLineAPI]

theorem bound [IsAlgClosed k] [Smooth E k]
    {n m : ℕ} (hn : 4*(p.val+1)*D^2 < n) (hm : 4*(p.val+1)*D^2 + n = m)
    {z : Bool → Bool → Patch E k}
    (hz : ∀ i j, Rep (P.product p r D i j) (z i j))
    (T : Matrix (Bool × Weight m) (Bool × Weight n) k)
    (ht : ∀ i a j c, T (i,a) (j,c) = Air.wtCoeff a (z i j * Air.mon c)) :
    (n:ℤ) + 2 * signDeg E p b * D^2 ≤ T.rank := by
  obtain ⟨f,g,hf,hg,hline,hprod⟩ := P.factorization p r D
  rw [← degree_signLine (k:=k)]
  refine rank_test _ (by omega) hm ?_ hline hf hg ?_ ?_ T ht
  · exact (degree_sign_le ..).trans_lt (by exact_mod_cast hn)
  · simpa only [← hprod] using P.product_on p r D
  · simpa only [← hprod] using hz

end Probe
end Special

section Integral
open Air Lit ShaFiniteness Stage Obj

variable {E : Geo} {A : ValuationSubring Kalg} {p : Nat.Primes} {C : Stage}
variable {l : Lift E p}

lemma soft_sum {ι : Type*} {w : ℚ} (hw : 0 ≤ w) (J : Finset ι)
    {s : ι → SeqA E A} (hs : ∀ i, Soft l (s i) w) :
    Soft l (∑ i ∈ J, s i) w :=
  Finset.sum_induction s (Soft l · w) (fun _ _ => Soft.add)
    ((fit_zero hw).soft l) fun _ _ => hs _

lemma Realizer.mu_sum (R : Realizer A C) {ι : Type*} {w : ℚ} (hw : 0 ≤ w)
    (u v : ℚ) (J : Finset ι) {s : ι → SeqA E A} (hs : ∀ i, Soft l (s i) w) :
    R.mu u v (∑ i ∈ J, s i) = ∑ i ∈ J, R.mu u v (s i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have hz : Soft l (0:SeqA E A) w := (fit_zero hw).soft l
    simpa using R.mu_add hz hz u v
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, R.mu_add (hs _) (soft_sum hw J hs), ih]

/-- Polynomial multipliers dilated from width `m/d²`. -/
def zoom (d m : ℕ) (t : Raw E A) : SeqA E A :=
  fun D => poly (dilate m (D.val/d) t)


namespace Probe
variable {b : Bool} (P : Probe E A b)

/-- Product multipliers (via the integral split decomposition). -/
def zig (l : Lift E p) (i j : Bool) : SeqA E A :=
  ∑ a, raise l (zoom 1 4 (P.part i j a)) * zoom 1 4 (P.tail a)

variable [CharP (ResidueField A) p.val] [Smooth E A]
variable [MonomialAPI] [ThetaAPI] [CoordAPI] [CubeAPI]

lemma product_rep (l : Lift E p) (D : ℕ+) (i j) :
    Rep (P.product p (residue A) D i j)
        (Air.map (residue A) (P.zig l i j D)) := by
  rw [product,zig,Finset.sum_apply,map_sum]
  apply Rep.sum
  intro a _
  rw [Pi.mul_apply,raise,zoom,zoom,Nat.div_one,map_mul,l.map_act,l.act_red]
  exact ((((P.on_part i j a).dilate _).rep.extend _).relFrob p).mul
    (((P.on_tail a).dilate _).rep.extend _)


end Probe

/-- Total ordinary unary width at bidegree (x,y). -/
def total (p : Nat.Primes) (x y : ℚ) : ℚ := (p.val:ℚ)*x+y

namespace Probe
variable {b : Bool} (P : Probe E A b)

variable [CharP (ResidueField A) p.val] [Smooth E A] [IsAlgClosed (ResidueField A)]
variable [MonomialAPI] [ThetaAPI] [CoordAPI] [CubeAPI] [FrobLineAPI] [RRAPI]

lemma red_bound (l : Lift E p) (D : ℕ+) :
    (16*((p.val:ℝ)+1) + 2 * signDeg E p b) * K D ≤
      redRank (block (fun i j => cutMatrix (total p 16 16) (total p 20 20)
        (multiplier (P.zig l i j))) D) := by
  have e : powerNat (total p 16 16) D = 16*(p.val+1)*D.val^2 := by
    rw [← show (((16*(p.val+1):ℕ):ℝ)) = (total p 16 16:ℝ) by
      rw [total]; push_cast; ring, powerNat_natCast]; rfl
  have hn : 4*(p.val+1)*D.val^2 < powerNat (total p 16 16) D := by rw [e]; gcongr; norm_num
  have hm : 4*(p.val+1)*D.val^2 + powerNat (total p 16 16) D =
      powerNat (total p 20 20) D := by
    rw [e, ← show (((20*(p.val+1):ℕ):ℝ)) = (total p 20 20:ℝ) by
      rw [total]; push_cast; ring, powerNat_natCast, K]
    ring
  have := Smooth.map E (residue A)
  rw [show (16*((p.val:ℝ)+1) + 2 * signDeg E p b) * K D =
    (((powerNat (total p 16 16) D:ℤ) + 2 * signDeg E p b * D.val^2 : ℤ):ℝ)
    by rw [K,e]; push_cast; ring]
  conv_rhs => rw [← Int.cast_natCast]
  rw [Int.cast_le, redRank]
  refine P.bound p (residue A) D hn hm (P.product_rep l D) _ ?_
  intro i a j c
  rw [← Air.map_mon (residue A), ← map_mul, wtCoeff_map]
  rfl

theorem vol_bound [C.Strict] (R : Realizer A C) (l : Lift E p)
    (hfit : ∀ s : Raw E A, On s 4 → Fit (zoom 1 4 s) 4)
    {V : C.Obj} (u : Bool → R.line (total p 16 16) ⟶ₒ V)
    (v : Bool → V ⟶ₒ R.line (total p 20 20))
    (h : ∀ i j, v i ∘ₒ u j =
      ∑ a, R.mu (total p 16 20) _ (raise l (zoom 1 4 (P.part i j a))) ∘ₒ
        R.mu _ _ (zoom 1 4 (P.tail a))) :
    16*((p.val:ℝ)+1) + 2 * signDeg E p b ≤ V.vol := by
  have hj i j a := (hfit _ (P.on_part i j a)).raise l
  have ht a := (hfit _ (P.on_tail a)).soft l
  have hz i j a := (hj i j a).mul (ht a)
  have hw : 0 ≤ (p.val:ℚ) * 4 + 4 := by positivity
  rw [← Hom.rk_id]
  refine R.rank_lower _ ?_ u v ?_ (.of_forall (P.red_bound l))
  · exact fun i j => (soft_sum hw _ (hz i j)).op.ok ..
  · intro i j
    rw [Obj.Hom.id_comp, h]
    change _ = R.mu _ _ (P.zig l i j)
    rw [zig,R.mu_sum hw _ _ _ (hz i j)]
    exact Finset.sum_congr rfl fun a _ =>
      R.mu_comp (hj i j a) (ht a) (by unfold total; positivity)
        (by unfold total; ring)

end Probe
end Integral
end OAI.NumberTheory.BSD.C07.Frob
