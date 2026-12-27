module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Matrix
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Making the action finite-level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}

open Common S Matrix IsUltrametricDist
open scoped Fast Matrix.Norms.Elementwise

variable {V : CRep ℚ_[p] (Gp p)} {c : Coord V}

lemma mul_bnd {R : Type*} [NormedRing R] {x y : R} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x*y‖ ≤ a*b :=
  (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

lemma squeeze_fp {R : Type*} [NormedRing R] [IsUltrametricDist R] [CompleteSpace R]
    (b : R) (s f g : R →+ R) (hb : ‖b‖ ≤ 1/64)
    (hs : ∀ x, ‖s x‖ ≤ ‖x‖) (hf : ∀ x, ‖f x‖ ≤ 2 * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ 2 * ‖x‖) :
    ∃! x, ‖x‖ ≤ 1/64 ∧ b - b*s (f x) + f x * g x = x := by
  let Z := {x : R // ‖x‖ ≤ 1/64}
  have : CompleteSpace Z := (isClosed_le continuous_norm continuous_const).completeSpace_coe
  have : Nonempty Z := ⟨⟨0,by norm_num⟩⟩
  let r (x) := b - b*s (f x) + f x * g x
  have lip (x y : Z) : ‖r x - r y‖ ≤ 1/2 * ‖x.val-y.val‖ := by
    have ex : r x - r y = -(b*s (f (x.val-y.val))) +
        (f (x.val-y.val) * g x + f y * g (x.val-y.val)) := by
      simp only [r,map_sub,mul_sub,sub_mul]; abel
    rw [ex]
    have nx : ‖g x‖ ≤ 2*(1/64) := (hg x).trans (by gcongr; exact x.property)
    have ny : ‖f y‖ ≤ 2*(1/64) := (hf y).trans (by gcongr; exact y.property)
    have p0 := norm_nonneg (x.val-y.val)
    exact (norm_add_le_max ..).trans (max_le
      (by rw [norm_neg]; exact (mul_bnd hb ((hs _).trans (hf _))).trans (by linarith))
      ((norm_add_le_max ..).trans (max_le ((mul_bnd (hf _) nx).trans (by linarith))
        ((mul_bnd ny (hg _)).trans (by linarith)))))
  let F (x : Z) : Z := ⟨r x, by
    have z := lip x ⟨0,by norm_num⟩
    have : r 0=b := by simp [r]
    rw [this,sub_zero] at z
    rw [← sub_add_cancel (r x) b]
    exact (norm_add_le_max ..).trans (max_le (z.trans (by linarith [x.property])) hb)⟩
  have h : ContractingWith ⟨1/2,by norm_num⟩ F :=
    ⟨(show (1/2:ℝ)<1 by norm_num), LipschitzWith.of_dist_le_mul (fun x y => by
      rw [Subtype.dist_eq,dist_eq_norm,Subtype.dist_eq,dist_eq_norm]; exact lip x y)⟩
  let x := h.fixedPoint F
  exact ⟨x,⟨x.property,congrArg Subtype.val h.fixedPoint_isFixedPt⟩,
    fun y hy => congrArg Subtype.val
      (h.fixedPoint_unique (x := ⟨y,hy.1⟩) (Subtype.ext hy.2))⟩

namespace Fine

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Step p} {a : ℕ} (w : Fine s J a 2)

abbrev Mat (p : Nat.Primes) (J : Band) (ι : Type) := Matrix ι ι (S p J)

def ρ (h : Gp p) : Mat p J ι →ₐ[ℚ_[p]] Mat p J ι :=
  (gal h).mapMatrix

lemma nρ (h : Gp p) (x : Mat p J ι) : ‖ρ h x‖ ≤ ‖x‖ :=
  norm_map_le _ _ (fun _ => (norm_gal ..).le)

lemma comm (h j : Gp p) (x : Mat p J ι) : ρ h (ρ j x)=ρ j (ρ h x) :=
  Matrix.ext (fun _ _ => gal_comm ..)

def f : Mat p J ι →+ Mat p J ι :=
  (w.F 1).toLinearMap.toAddMonoidHom.mapMatrix

def g : Mat p J ι →+ Mat p J ι :=
  (w.G 0).toLinearMap.toAddMonoidHom.mapMatrix

def cut : Mat p J ι →+ Mat p J ι :=
  w.P.toLinearMap.toAddMonoidHom.mapMatrix

lemma nf (x : Mat p J ι) : ‖w.f x‖ ≤ 2*‖x‖ :=
  norm_map_bound _ (w.F 1) (by norm_num) w.F_le

lemma ng (x : Mat p J ι) : ‖w.g x‖ ≤ 2*‖x‖ :=
  norm_map_bound _ (w.G 0) (by norm_num) w.G_le

lemma fρ (h : Gp p) (x : Mat p J ι) : w.f (ρ h x)=ρ h (w.f x) :=
  Matrix.ext (fun _ _ => w.F_gal ..)

lemma gρ (h : Gp p) (x : Mat p J ι) : w.g (ρ h x)=ρ h (w.g x) :=
  Matrix.ext (fun i j => w.G_gal 0 h (x i j))

lemma cutρ (h : Gp p) (x : Mat p J ι) : w.cut (ρ h x)=ρ h (w.cut x) :=
  Matrix.ext (fun _ _ => w.P_gal ..)

lemma parts (x : Mat p J ι) : ρ s.σ (w.f x) - w.f x + w.g x=x := by
  ext i j : 1
  change s.D (w.F (0+1) (x i j)) + (x i j - w.F 0 (x i j))=_
  rw [Wave.D_F,add_sub_cancel]
local instance : CompleteSpace (Mat p J ι) := by
  change CompleteSpace (ι → ι → S p J)
  infer_instance


include w in
lemma solve (B : Mat p J ι) (hb : ‖B - 1‖ ≤ 1/64)
    (fix : ∀ h ∈ H' p, ρ h B = B) :
    ∃ (H : (Mat p J ι)ˣ) (L : Mat p J ι), ‖1-H.val‖ < 1 ∧
      (∀ i j, Fixed (H.val i j)) ∧ B*ρ s.σ H.val = H.val*(1+L) ∧
      ‖L‖ ≤ 1/32 ∧ ∀ i j, L i j ∈ s.L J (a+1) := by
  obtain ⟨x,⟨hx,eq⟩,un⟩ := squeeze_fp (B-1) (ρ s.σ).toAddMonoidHom
    w.f w.g hb (nρ _) w.nf w.ng
  change B-1-(B-1)*ρ s.σ (w.f x)+w.f x*w.g x = x at eq
  have one : ‖w.f x‖ < 1 := (w.nf x).trans_lt (by linarith)
  refine ⟨Units.oneSub (w.f x) one, w.g x, ?_,?_,?_,(w.ng x).trans (by linarith),fun i j => w.low (x i j)⟩
  · change ‖1-(1-w.f x)‖ < 1
    rwa [sub_sub_cancel]
  · intro i j h hg
    have fx : ρ h x=x := by
      refine un _ ⟨(nρ ..).trans hx, ?_⟩
      change B-1-(B-1)*ρ s.σ (w.f (ρ h x))+w.f (ρ h x)*w.g (ρ h x) = ρ h x
      rw [fρ,gρ,comm]
      have := congrArg (ρ h) eq
      rwa [map_add,map_sub,map_sub,fix h hg,map_one,map_mul,map_sub,fix h hg,map_one,map_mul] at this
    have : ρ h (1-w.f x)=1-w.f x := by rw [map_sub,map_one,←fρ,fx]
    exact congrArg (fun z => z i j) this
  · change B*ρ s.σ (1-w.f x)=(1-w.f x)*(1+w.g x)
    rw [map_sub,map_one,mul_sub,mul_one,sub_mul,one_mul,mul_add,mul_one]
    rw [sub_mul,one_mul] at eq
    linear_combination (norm:=abel) eq - w.parts x

omit [DecidableEq ι] in
lemma cut_left {L : Mat p J ι} (hl : ∀ i j, L i j ∈ s.L J (a+1)) (x) :
    w.cut (L*x)=L*w.cut x := by
  ext i j : 1
  change w.P (∑ k, L i k*x k j) = ∑ k, L i k*w.P (x k j)
  simp [Wave.P_mul _ (hl _ _)]

omit [DecidableEq ι] in
lemma cut_right {L : Mat p J ι} (hl : ∀ i j, L i j ∈ s.L J (a+1)) (x) :
    w.cut (x*L)=w.cut x*L := by
  ext i j : 1
  change w.P (∑ k, x i k*L k j) = ∑ k, w.P (x i k)*L k j
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, w.P_mul (hl _ _), mul_comm]

lemma recover (x : Mat p J ι) : w.f (ρ s.σ (w.cut x) - w.cut x)=w.cut x := by
  ext i j : 1
  change w.F (0+1) (s.D (w.P (x i j))) = w.P (x i j)
  rw [Wave.F_D,Wave.F_P]

include w in
lemma caught (L M : Mat p J ι)
    (hl : ∀ i j, L i j ∈ s.L J (a+1)) (hm : ∀ i j, M i j ∈ s.L J (a+1))
    (nl : ‖L‖ ≤ 1/32) (nm : ‖M‖ ≤ 1/32)
    (x : Mat p J ι) (eq : (1+L)*ρ s.σ x = x*(1+M)) :
    ∀ i j, x i j ∈ s.L J (a+1) := by
  rw [add_mul,one_mul,mul_add,mul_one, add_comm x, ← sub_eq_sub_iff_add_eq_add] at eq
  have e := congrArg w.cut eq
  rw [_root_.map_sub,_root_.map_sub, w.cut_right hm,w.cut_left hl,w.cutρ] at e
  have z : w.cut x=0 := by
    have t := w.nf (ρ s.σ (w.cut x) - w.cut x)
    rw [recover,e] at t
    have t' : ‖w.cut x*M - L*ρ s.σ (w.cut x)‖ ≤ ‖w.cut x‖*(1/32) :=
      (norm_diff_le ..).trans (max_le (mul_bnd le_rfl nm)
        ((mul_bnd nl (nρ ..)).trans_eq (mul_comm ..)))
    exact norm_le_zero_iff.mp (by linarith)
  intro i j
  have t : w.P (x i j)=0 := congrArg (fun z => z i j) z
  simpa only [t,sub_zero] using w.low (x i j)

end Fine

open Filter

/-- Finite-level gauge with controlled costs and small action of σ. -/
structure Stable (u : Gauge c J) (s : Step p) (a : ℕ) (η : ℝ) : Prop
    extends Fine s J a η where
  integral : c.Integral
  one_le : 1 ≤ η
  fourth : η^4 ≤ 2
  gauge : u.Small η
  near : ‖u.A s.σ - 1‖ ≤ 1/32
  level (g i j) : u.A g i j ∈ s.L J (a+1)

lemma stable_eventually [IsModuleTopology ℚ_[p] V] (hc : c.Integral)
    (J : Band) (η : ℝ) (hη : 1 < η) (h4 : η^4 ≤ 2) :
    ∃ (u : Gauge c J) (s : Step p), ∀ᶠ a in atTop, Stable u s a η := by
  obtain ⟨u,hu⟩ := Gauge.small_exists (J:=J) hc η hη
  obtain ⟨s,hs⟩ := u.deep
  obtain ⟨a,w⟩ := (fine_eventually s J 2 (by norm_num)).exists
  obtain ⟨H,L,nH,hH,e,nL,hL⟩ := w.solve _ hs
    (fun _ h => Matrix.ext (fun i j => u.A_fix _ i j _ h))
  let v := u.rotate H hH
  have eq : v.A s.σ = 1 + L := (Units.mul_right_inj H).mp
    ((u.rotate_A H hH s.σ).symm.trans e)
  refine ⟨v,s,?_⟩
  filter_upwards [fine_eventually s J η hη, eventually_ge_atTop a] with b hb ba
  refine ⟨hb,hc,hη.le,h4,u.small_rotate (by positivity) hu H hH nH, by simpa [eq] using nL,?_⟩
  intro g i j
  apply level_mono w.ready (s.km.monotone (Nat.succ_le_succ ba))
  apply w.caught L (Fine.ρ g L) hL
    (fun i j => gal_mem w.ready g (hL i j)) nL ((Fine.nρ ..).trans nL)
  rw [show 1 + Fine.ρ g L=Fine.ρ g (1+L) by simp, ←eq]
  exact v.pair ..


namespace Stable

variable {u : Gauge c J} {s : Step p} {a : ℕ} {η : ℝ} (w : Stable u s a η)

include w

lemma pos : 0 < η := one_pos.trans_le w.one_le

lemma pow_le {k : ℕ} (hk : k ≤ 4) : η^k ≤ 2 :=
  (pow_le_pow_right₀ w.one_le hk).trans w.fourth

lemma res (e : I ≤ J) : Stable (u.res e) s a η := by
  refine ⟨⟨⟨w.h.sub e⟩, ?_⟩, w.integral,w.one_le,w.fourth,u.small_res w.gauge e,?_,?_⟩
  · have h (k) : (B.radX p I.hi k)⁻¹ ≤ (B.radX p J.hi k)⁻¹ :=
      inv_anti₀ (Ready.rad_pos ..) ((rad_anti ..).antitone e.2)
    exact (mul_le_mul (h _) (h _) (inv_pos.mpr (Ready.rad_pos ..)).le
      (inv_pos.mpr (Ready.rad_pos ..)).le).trans w.small
  · rw [← u.res_A, show (1 : Matrix c.ι c.ι (S p I)) =
        (S.res e).mapMatrix 1 from (map_one _).symm]
    change ‖(S.res e).mapMatrix _ - (S.res e).mapMatrix 1‖ ≤ _
    rw [← _root_.map_sub]
    exact (norm_map_le _ (S.res e) (norm_res e)).trans w.near
  intro g i j
  rw [← u.res_A]
  exact res_mem w.ready e (w.level g i j)

end Stable

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
