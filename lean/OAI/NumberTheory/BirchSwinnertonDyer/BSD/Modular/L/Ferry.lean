module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Course
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Mazur
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Ihara

/-!
# The level jumps

To raise from spherical level to a new sign, use T eigenvalue
and Ihara. To lower from Iwahori level use a Mazur principle
and a torsion multiplicity test.

In both cases we start from synthetic symbols at a point of intersection
of unramified and Steinberg. `Course` reduces us to a transportation
problem for the symbols (`Fleet`).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L

open Auto Bridge B
open Nat (Primes)

variable {p : Primes} {X : Start p} {S : Finset Primes} {A : Harbor X S}
  {l h : Frame p} {y : Point p} {q : Primes} {σ : ℤ}
  {n : ℕ} {ρ : GRep Gℚ (Mini p n)}

namespace Leap

variable (j : Leap S l h y q σ)
include j

lemma tr (hρ : alongside S y n ρ) :
    ρ.tr (Frob q) = (σ : Mini p n) * (q.val+1) := by
  rw [Frob,near_tr (hρ q j.mem),j.trace,map_mul,map_intCast,map_add,map_natCast,map_one]

lemma frozen (hρ : alongside S y n ρ) (i) (hi : i ∈ Iq q) :
    ρ (loc q i) = 1 := by
  obtain ⟨u,e⟩ := hρ q j.mem
  rw [← u.mul_left_inj,e,GRep.extend_apply,j.unram i hi,Matrix.map_one,mul_one,one_mul]
  · exact map_zero _
  · exact map_one _

/-! ## Raise -/

lemma newborn {x : X.H} (hx : FixedAt q ⊤ x) (he : Mini.Eigen X.t ρ x)
    (hρ : alongside S y n ρ) :
    let v := x - σ • (weyl q • x)
    NewAt q v ∧ weyl q • v = -σ • v := by
  intro v
  have w : weyl q • v = -σ • v := by
    unfold v
    rw [smul_sub,smul_comm _ σ,x.central.weyl_weyl,neg_smul,smul_sub,← mul_smul,
      ← pow_two,j.sign,one_smul,neg_sub]
  have t : trK q v = 0 := by
    have t := he (Frob q) ((σ : ℤ_[p]) * (↑(q.val+1)))
      (by rw [j.tr hρ]; simp)
    unfold v
    rw [map_sub,map_zsmul,hx.trK_eq,hx.trK_weyl_eq,← X.t_frob j.ne hx,← t,
      mul_smul,Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul,← mul_smul σ,
      ← pow_two,j.sign,one_smul,sub_self]
  exact ⟨⟨hx.iwahori.sub (hx.iwahori.weyl.smul _),t, by rw [w,map_zsmul,t,smul_zero]⟩,w⟩

lemma raise : Ferry A l (crest h q σ) y := by
  intro a ha
  obtain ⟨n,hn,hnz⟩ := p_precision ha
  refine ⟨n,hn,?_⟩
  intro m d ρ x c P e
  have hx : FixedAt q ⊤ x := j.lo ▸ c.has.fixed q j.mem j.ne
  have born := j.newborn hx c.eigen c.matchAt
  refine ⟨x - σ • (weyl q • x),?_,⟨?_,?_⟩,?_⟩
  · exact (A.safe m d).sub_mem c.safe ((A.safe m d).zsmul_mem
      (A.translate c.safe _ (weyl_ne j.ne.symm) (fun r hr => weyl_ne
        (Ne.symm (ne_of_mem_of_not_mem j.mem hr)))) _)
  · intro r hr hne
    change FixedAt _ (h.b.K r) _
    by_cases hq : r = q
    · subst r; rw [j.hi]; exact born.1.fixed
    rw [← j.agree r hq]
    have f := c.has.fixed r hr hne
    exact f.sub ((f.away (weyl_ne hq)).smul _)
  · intro r τ e
    cases e
    exact born
  · rw [map_sub,map_zsmul,X.op_translate,e,sub_eq_add_neg,← neg_smul,
      smul_comm (-σ) (weyl q)]
    intro hb
    have f := hx.smul a
    exact c.ne hnz (H.ihara_pair f (f.smul _) hb).1

end Leap

/-! ## Lower -/

lemma trace_fast_sq {R : Type} [CommRing R] (F : Mat R) (s q : R)
    (ht : F.trace = s*(q+1)) (hd : F.det = q) (hs : s^2 = 1) :
    ((F^4 - q^4 • (1:Mat R))^2).trace = (q^4-1)^2 := by
  have ht4 : (F^4).trace = q^4+1 := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Mat.trace_sq,Mat.trace_sq,Matrix.det_pow,
      ht,mul_pow,hs,hd]
    ring
  rw [Mat.trace_sq,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Mat.trace_one,
    Mat.det_sub_scalar,ht4, Matrix.det_pow,hd]
  ring

def rapid (q : Primes) : Expr p Gℚ :=
  Expr.X (Frob q ^ 4) - Expr.C ((q.val ^ 4 : ℕ) : ℤ_[p])

lemma rapid_op :
    (rapid (p:=p) q).op X.action = fast q := by
  refine DFunLike.ext _ _ fun x => ?_
  rw [rapid,Expr.op_sub,Expr.op_X,fast_apply]
  change Frob q ^ 4 • x - ((q.val^4 : ℕ) : ℤ_[p]) • x = _
  rw [Nat.cast_smul_eq_nsmul]

namespace Leap

variable (j : Leap S l h y q σ)
include j

lemma measured (hρ : alongside S y n ρ) (hl : X.MiniLift ρ) :
    (((rapid (p:=p) q).eval ρ)^2).trace = ((q.val : Mini p n)^4-1)^2 := by
  rw [rapid,Expr.eval_sub,Expr.eval_X,Expr.eval_C,map_pow,map_natCast]
  have hs : (σ : Mini p n)^2 = 1 := by rw [← Int.cast_pow,j.sign,Int.cast_one]
  rw [← trace_fast_sq _ _ _ (j.tr hρ) (hl.cyclo.Frob j.ne) hs,
    ← Nat.cast_pow q.val 4,Nat.cast_smul_eq_nsmul,nsmul_one]

/-- A witness surviving both the selector and the fast operator. -/
lemma keep {x : X.H} (hρ : alongside S y n ρ) (hl : X.MiniLift ρ)
    (he : Mini.Eigen X.t ρ x) (ho : addOrderOf x = p.val^n) (P : Expr p Gℚ)
    (a : ℤ_[p]) (ha : algebraMap ℤ_[p] (Mini p n) (a * (q.val^4-1)^2) ≠ 0)
    (hx : P.op X.t x = a • x) :
    ∃ g : Gℚ, P.op X.t (fast q (fast q (g • x))) ≠ 0 := by
  by_contra! hn
  have comm (x : X.H) : P.op X.t (fast q x) = fast q (P.op X.t x) := by
    rw [fast_apply,fast_apply,map_sub,map_nsmul,X.op_gal]
  have zero : (Expr.C a * (rapid q * rapid q)).eval ρ = 0 := by
    rw [he.test hl ho]
    intro g
    rw [Expr.op_mul,Expr.op_mul,rapid_op,end_mul_apply,Expr.op_C_apply,end_mul_apply,
      ← X.hmap_smul,← X.hmap_smul,smul_comm a g,← hx, ← X.op_gal,← comm,← comm,hn]
  rw [Expr.eval_mul,Expr.eval_C,Expr.eval_mul,← pow_two,← Algebra.smul_def] at zero
  have t := congrArg Matrix.trace zero
  rw [Matrix.trace_smul,Algebra.smul_def,j.measured hρ hl,Matrix.trace_zero] at t
  exact ha (by rw [map_mul,map_pow,map_sub,map_pow,map_natCast,map_one,t])

lemma decode {u v : X.H} (hu : FixedAt q ⊤ u) (hv : FixedAt q ⊤ v)
    (hb : h.b.Has p S (u + weyl q • v)) :
    l.b.Has p S u ∧ l.b.Has p S v := by
  have hh (r) (hr : r ∈ S) (hne : r ≠ p) (g) (hg : g ∈ (l.b.K r).sub) :
      hereK r g • u = u ∧ hereK r g • v = v := by
    by_cases e : r = q
    · subst r
      rw [j.lo] at hg
      exact ⟨hu _ hg,hv _ hg⟩
    rw [j.agree r e] at hg
    have h1 := hereK_ne g (Ne.symm e)
    have commute : hereK r g • (weyl q • v) = weyl q • (hereK r g • v) :=
      (LocalComm.of_shift _ h1).map_weyl v
    have a := hb.fixed r hr hne g hg
    rw [smul_add,commute] at a
    rw [← sub_eq_zero,← sub_eq_zero (b := v)]
    apply H.ihara_pair ((hu.away h1).sub hu) ((hv.away h1).sub hv)
    rw [smul_sub,sub_add_sub_comm,a,sub_self]
  exact ⟨⟨fun _ hr hp g hg => (hh _ hr hp g hg).1,by simp [j.clearLo]⟩,
    ⟨fun _ hr hp g hg => (hh _ hr hp g hg).2,by simp [j.clearLo]⟩⟩

omit j in
lemma fast_mem (q : Primes) (T : AddSubgroup X.H)
    (ts : ∀ x ∈ T, ∀ g : Gℚ, g • x ∈ T) {x} (hx : x ∈ T) :
    fast q x ∈ T := by
  rw [fast_apply]
  exact T.sub_mem (ts _ hx _) (T.nsmul_mem hx _)

lemma lower : Ferry A h l y := by
  intro a ha
  have one : 1 < q.val ^ 4 := one_lt_pow₀ q.prop.one_lt (by decide)
  have ne : (q.val : ℤ_[p])^4-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast one.ne')
  obtain ⟨n,hn,e⟩ := p_precision (mul_ne_zero ha (pow_ne_zero 2 ne))
  refine ⟨n,hn,?_⟩
  intro m d ρ x c P hx
  obtain ⟨g,keep⟩ := j.keep c.matchAt c.lift c.eigen c.order P a e hx
  have f : FixedAt q (iw q) x := j.hi ▸ c.has.fixed q j.mem j.ne
  have ice := (c.eigen.ker c.lift c.order _).mp (j.frozen c.matchAt _ (gen X q).mem) g
  obtain ⟨u,v,hu,hv,eq⟩ := X.mazur j.ne (gen X q) (f.smul g) ice
  let T : AddSubgroup X.H := A.safe m d ⊓ h.b.vectors p S
  have s : ∀ x ∈ T, ∀ g : Gℚ, g • x ∈ T :=
    fun _ h g => ⟨A.smul h.1 g,Box.Has.smul h.2 g⟩
  have mem : u + weyl q • v ∈ T := by
    rw [eq]
    exact fast_mem q T s (fast_mem q T s (s _ ⟨c.safe,c.has⟩ g))
  obtain ⟨su,sv⟩ := A.old j.mem j.ne hu hv mem.1
  obtain ⟨bu,bv⟩ := j.decode hu hv mem.2
  by_contra! bad
  exact keep (by rw [← eq,map_add,X.op_translate,bad u su bu,bad v sv bv,smul_zero,add_zero])

end Leap

public theorem fleet (A : Harbor X S) : Fleet A := fun j => ⟨j.lower,j.raise⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
