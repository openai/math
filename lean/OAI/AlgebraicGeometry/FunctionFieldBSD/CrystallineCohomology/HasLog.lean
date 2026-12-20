module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Interpolate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.FirstD
/-!
# Weak logarithm: existence

Small points in smooth groups over p-regular weakly complete rings have
a natural logarithm in p times the tangent module.

Here are our tests. A point is small if it reduces to 0 modulo p.
`HasLog x v` says the multiple d·x, reduced mod d², equals the
square-zero Taylor point d·v, for each d=p,p²,...

Existence: connect zero to p·x along a dagger arc, with parameter
from 0 to p, then integrate the invariant differential and divide by p.
We verify the tests by applying FTC to the Taylor approximation to the
d/p multiple of the arc. This gets overconvergence (even at p=2)
with no radius estimates.

-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.NumberTheory.Transcendence.AGp

open OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {p : ℕ} {K R S : Type} [CommRing K] [CommRing R] [CommRing S]
  {G : AGp (Sp K)} {ι : Type} (b : G.TanBasis ι) {s : K →+* R}

namespace TanBasis

structure HasLog (p : ℕ) (x : G.atPt s) (v : ι → R) : Prop where
  dvd (i : ι) : (p : R) ∣ v i
  first (n : ℕ) : b.First (p ^ (n+1)) (p ^ (n+1) • x) v

private lemma endpoint_step (a : Arc p R S)
    (r z : S) (m : ℕ) (hr : IsRegular (m : R))
    (d : ℕ) (e : d = m * p)
    (h : (d : S) ^ 2 ∣ m * z - d * a.δ r)
    (hl : (d : R) ∣ a.left r) :
    (d : R) ∣ a.right r - a.L z := by
  obtain ⟨u,hu⟩ := h
  rw [← Nat.cast_pow] at hu
  simp only [← nsmul_eq_mul] at hu
  have eq := congrArg a.L hu
  rw [map_sub,map_nsmul,map_nsmul,map_nsmul] at eq
  rw [sq,e,mul_assoc m p (m*p),mul_smul m p,mul_smul m (p * _),
    nsmul_eq_mul p,a.ftc, ← smul_sub] at eq
  simp only [nsmul_eq_mul] at eq
  have eq' := hr.1 eq
  rw [← e,Nat.cast_mul,mul_comm (p:R) (d:R), mul_assoc] at eq'
  rw [show a.right r - a.L z = a.left r - (a.L z - (a.right r - a.left r)) by abel, eq']
  exact dvd_sub hl (dvd_mul_right _ _)

private lemma arc_result (reg : IsRegular (p : R)) (a : Arc p R S)
    {x : G.atPt s} {y : G.atPt (a.i.comp s)}
    (hy : Faint (p : S) y) (hl : G.mapPt _ (left_base a s) y = 0)
    (hr : G.mapPt _ (right_base a s) y = p • x) :
    b.HasLog p x (a.L ∘ b.cLog _ _ (fixed_base a s) y) := by
  constructor
  · intro i
    obtain ⟨z,hz⟩ := b.cLog_dvd_of_faint a.δ (fixed_base a s) hy i
    rw [Function.comp_apply,hz,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
    exact dvd_mul_right _ _
  intro n
  have hm (m : ℕ) : IsRegular (↑(p^m : ℕ) : R) := by
    rw [Nat.cast_pow]; exact reg.pow _
  have fy : Faint (↑(p^(n+1) : ℕ) : S) (p^n • y) := by
    rw [Nat.cast_pow]
    exact b.faint_pow_nsmul hy n
  obtain ⟨w,hw⟩ := b.exists_first fy
  have wl := hw.map a.left (left_base a s)
  have wr := hw.map a.right (right_base a s)
  rw [map_nsmul,hl,smul_zero] at wl
  rw [map_nsmul,hr,← mul_smul,← pow_succ] at wr
  refine wr.change (fun i => endpoint_step a (w i)
    (b.cLog _ _ (fixed_base a s) y i) _ (hm n) _ (pow_succ ..) ?_ ?_)
  · have := b.cLog_first _ (fixed_base a s) hw i
    rw [map_nsmul,Pi.smul_apply,nsmul_eq_mul] at this
    exact this
  · simpa only [Pi.zero_apply,sub_zero,Function.comp_apply] using
      wl.unique_mod (hm _) (b.first_zero _) i

lemma HasLog.zero : b.HasLog p (0 : G.atPt s) 0 :=
  ⟨fun _ => dvd_zero _, fun _ => by rw [smul_zero]; apply first_zero⟩

lemma exists_log (hp : p.Prime) (sm : ArcLiftable p G)
    (t : WTest p R) {x : G.atPt s} (hx : Faint (p : R) x) :
    ∃ v, b.HasLog p x v := by
  rcases t.regular with eq|reg
  · rw [hx.eq_zero eq]
    exact ⟨_,.zero _⟩
  · obtain ⟨S,_,⟨a⟩⟩ := Arc.exists_arc hp (R := R) ⟨t.wc,reg⟩
    obtain ⟨_,hy,hl,hr⟩ := b.interpolate a sm hx
    exact ⟨_,b.arc_result reg a hy hl hr⟩

namespace HasLog

variable {b} {x y : G.atPt s} {v w : ι → R}

lemma unique (hx : b.HasLog p x v) (hy : b.HasLog p x w) (t : WTest p R) :
    v = w := by
  funext i
  rcases t.regular with eq|reg
  · have := dvd_sub (hx.dvd i) (hy.dvd i)
    rwa [eq,zero_dvd_iff,sub_eq_zero] at this
  have := t.wc.hausdorff
  apply ModPower.ext p
  intro n
  rw [← sub_eq_zero, ← map_sub, ModPower.mk_eq_zero]
  exact (dvd_trans (by rw [Nat.cast_pow,pow_succ]; exact dvd_mul_right ..)
    ((hx.first n).unique_mod (by rw [Nat.cast_pow]; exact reg.pow _) (hy.first n) i))

lemma add (hx : b.HasLog p x v) (hy : b.HasLog p y w) :
    b.HasLog p (x+y) (v+w) :=
  ⟨fun i => dvd_add (hx.dvd i) (hy.dvd i),fun n => by
    rw [smul_add]
    exact (hx.first n).add (hy.first n)⟩

lemma map (hx : b.HasLog p x v) {s' : K →+* S} (φ : R →+* S) (e : φ.comp s = s') :
    b.HasLog p (G.mapPt φ e x) (φ ∘ v) :=
  ⟨fun i => by rw [← map_natCast φ]; exact map_dvd φ (hx.dvd i),
    fun n => by rw [← map_nsmul]; exact (hx.first n).map φ e⟩

end HasLog
end TanBasis
end OAI.NumberTheory.Transcendence.AGp
