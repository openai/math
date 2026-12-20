module
public import OAI.NumberTheory.EllipticRank.SAM.Augment
public import OAI.NumberTheory.EllipticRank.SAM.Axle

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Flag
open scoped Clock
variable {I : NSA.Obj.{0}} [G.Small I]
variable {c : Clock G} {X Z : C.Obj} {u : Beat c X} {v : Beat c Z}

/-- Stable unit test flag. -/
structure Beat.Oak (u : Beat c X) (F : X.Flag) : Prop where
  within : F.Within 0 1
  via (a) : F.Via (u.w a) F

theorem Beat.Oak.stable {F : X.Flag} (h : u.Oak F) (t) : u.Stable (F.cut t) :=
  fun a => h.via a t

namespace Convolution

variable {d : I → ℕˢ} {f : I → (X ⟶ₕ Z)}

theorem Good.lift_low (g : Good c d f u v) {F} (h : F.Within 0 1) :
    G.res c.T * fill (∑ₕ i, f i) F ≤ fill (conv c d f) (Flag.pi fun _ => F) := by
  rw [fill_lift,fill_lift]
  layer t
  simp only [cut_pi,cut_zero]
  split
  · rw [h.low ‹_›,Sub.pi_top]; simp
  · simpa using g.augment (F.cut t)

theorem Good.lift_high (g : Good c d f u v) {F} (h : u.Oak F) :
    fill (conv c d f) (Flag.pi fun _ => F) ≤ Scale.sum fun z => fill (tuned c v d f z) F := by
  have ld := g.ld
  have lf := g.lf
  simp only [fill_lift]
  layer t
  simp only [cut_pi,cut_zero]
  split
  · rw [h.within.low ‹_›,Sub.pi_top]; simp
  · simpa using g.bound_dim _ (h.stable t)

variable {n : ℕˢ} [G.Small (HFin n)] {k : ℝˢ} (mk' : G.Mod k) {p m : X.Flag}

private theorem paceMod (mk : G.Mod k) (t : HFin n) : G.Mod (k * hval t) := by
  have l : (hval t : ℝˢ) < n := by standardize; exact_mod_cast t.isLt
  have e := G.small_mod (HFin n)
  rw [hcard_hFin] at e; rtrop

/-- Shift weights linearly in time. -/
private def wave (n : ℕˢ) [G.Small (HFin n)] (mk : G.Mod k) (p : X.Flag) :
    (Stage X n).Flag :=
  Flag.pi fun t => p.shift _ (paceMod mk t)

private theorem wave_axis (a : Axis p m) : Axis (wave n mk' p) (wave n mk'.neg m) := by
  apply Axis.pi; intro
  simp only [Axis,neg_mul,cancel_shift,a.add]

private theorem wave_return (F : X.Flag) :
    ringBack (wave n mk' p) (wave n mk'.neg m) (Flag.pi fun _ => F) =
      Flag.pi fun _ => ringBack p m F := by
  rw [ringBack,wave,wave,plus_pi,plus_pi]
  simp only [neg_mul, ←ringBack.eq_1, cancel_ring]

/-- Cut transport criterion for wave axes. -/
def Sees (d : I → ℕˢ) (f : I → (X ⟶ₕ Z))
    (p : X.Flag) (q : Z.Flag) (k e : ℝˢ) :=
  ∀ i t, (f i).image (p.cut t) ≤ q.cut (t - k * d i - e)

variable {e : ℝˢ} {q s : Z.Flag}

private theorem Good.wave_fee (g : Good c d f u v)
    (see : Sees d f p q k e) (en : 0 ≤ e) (em : G.Mod e) :
    (wave c.T mk' p).leak (conv c d f) (wave c.N mk' q) ≤
      G.res e * (G.res c.T * X.dim) := by
  have ld := g.ld
  have lf := g.lf
  have dim : (Stage X c.T).dim = G.res c.T * X.dim := by
    rw [Obj.dim_pi _,Scale.sum_const,hcard_hFin]
  rw [←dim]
  apply leak_fee (m:=em) _ en
  rw [wave,shift_pi]
  refine via_copi ?_; intro t
  refine via_sum ?_; intro i
  refine Via.comp ?_ (via_single _)
  intro b
  rw [cut_shift,cut_shift,cut_shift]
  apply (see i _).trans
  rw [c.val_encode (c.lane_bound _ (g.bound i)),hnatCast_add]
  exact le_of_eq (congrArg q.cut (by ring))

/-- Twist inequality. Pay static fill at the axial return flag using
mean fill of phase twists. Short convolution interpolates through
Fourier and augmentation; wave axes respect delays, allowing return
through controlled leakage. -/
theorem Good.twist (g : Good c d f u v) (ap : Axis p m) (aq : Axis q s)
    (mk : G.Mod k) (en : 0 ≤ e) (tiny : e ≺ₐ[(c.q:ℝˢ)] 1)
    (plus : Sees d f p q k e) (minus : Sees d f m s (-k) e)
    (vol : X.dim ≼ₐ[c.d] 1) {F} (oak : u.Oak F) :
    fill (∑ₕ i, f i) (ringBack p m F) ≤ₐ[c.d]
      ravg fun z => fill (tuned c v d f z) F := by
  have em : G.Mod e := by rtrop only [tiny]
  have w := ap.within oak.within
  have lo := g.lift_low w
  have hi := g.lift_high oak
  have ld := g.ld
  have lf := g.lf
  rw [fill_leak _ (within_pi fun _ => w),←wave_return mk,
    ←(wave_axis mk aq).return_zero] at lo
  rw [fill_leak _ (within_pi fun _ => oak.within),
    sum_eq_mul_ravg _,hcard_hFin] at hi
  have main := lo.trans <| (leak_add_add ..).trans <|
    add_le_add ((leak_add_add ..).trans (add_le_add hi (g.wave_fee mk plus en em)))
      (g.wave_fee mk.neg minus en em)
  let debt := fill (∑ₕ i, f i) (ringBack p m F)
  let fee := 2 * (G.res e * X.dim)
  have fee' : fee ≺ₐ[c.d] 1 := by unfold fee; rtrop only [vol,tiny]

  have debt' : debt ≼ₐ[c.d] 1 := by
    have l : 0 ≤ debt := fill_nonneg _ w
    have r : debt ≤ X.dim := fill_le _ w
    trop only [l,r,vol]
  have toss : debt ≤ₐ[c.d] debt - fee := by trop only [fee']
  apply toss.trans
  apply Clock.lost _ (by trop only [fee',debt'])
  unfold debt fee
  linarith only [main]

end Convolution
end OAI.NumberTheory.EllipticRank.SAM
