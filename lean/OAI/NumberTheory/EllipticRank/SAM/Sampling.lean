module
public import OAI.NumberTheory.EllipticRank.SAM.Spec
public import OAI.NumberTheory.EllipticRank.SAM.March
public import OAI.NumberTheory.EllipticRank.SAM.Start

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Keys Flag
variable {c : Clock G} {I D A : NSA.Obj.{0}} {X Z : C.Obj}
variable {m k : ℕˢ} [G.Small (HFin m)] [G.Small (HFin k)]

variable {P : ℝˢ} {ε : G.R}

/-- Uniform cue attainable at this row count. -/
def Can (c : Clock G) (I D : NSA.Obj.{0}) (V : C.Obj) (P : ℝˢ) (ε : G.R) (n : ℕˢ) :=
  ∀ [G.Small (HFin n)], ∃ T : Draw c (Choir I D n), Ticketed V P ε T

namespace Can
variable [c.Fast]

theorem step (supply : Supply c V) (vol : V.dim ≼ₐ[c.d] 1)
    (win : Can c I D V P ε m) :
    Can c I D V P ε (c.q*m) := by
  intro _
  have : G.Small (HFin c.q) := Scale.small_hFin (by trop)
  obtain ⟨T,w⟩ := win
  obtain ⟨s,g,bal⟩ := supply T.slim
  obtain ⟨μ⟩ := s.march (icomp T.read g)
  refine ⟨⟨_,s.trip_slim,μ.out⟩, ?_⟩
  intro k _ len X Z embed r p h L
  rw [hnatCast_mul,Scale.res_mul (mod_fin G c.q) (mod_fin G m),mul_assoc]
  exact μ.cue r p L.nonneg L.le_one len vol embed _ ((w k len embed r L).base bal)

omit [c.Fast] in
theorem powers (a : ℕ) :
    (1 : ℝˢ) ≤ (c.q^a:ℕˢ) ∧ ((c.q^a:ℕˢ) : ℝˢ) ≼ₐ[(c.q:ℝˢ)] 1 := by
  rw [hnatCast_pow]
  exact ⟨one_le_pow₀ (by trop), pow_mod _ _⟩

theorem run (ok : OK c P) (i : Short c I) (d : Short c D)
    (supply : Supply c V) (vol : V.dim ≼ₐ[c.d] 1)
    (pos : 0 < ε) (low : 1 ≼ₐ[c.d] ε) (a : ℕ) :
    Can c I D V P ε (c.q^a) := by
  induction a with
  | zero =>
    rw [pow_zero]; intro _
    exact first_row ok i d supply pos low
  | succ a ih =>
    rw [pow_succ']
    have : G.Small (HFin (c.q^a)) :=
      Scale.small_hFin (by trop only [(powers (c:=c) a).2])
    intro _
    exact ih.step supply vol

end Can

/-- Mean nullity by final interval test. -/
theorem Cue.cash [Testable A] [Nonempty A]
    (r : Rig I D c X Z) {p : ℝˢ} (l : 0 ≤ p) (u : p ≤ 1)
    (len : (k:ℝˢ) ≤ p*m)
    {T : A ⟶ᵢ Choir I D m} {b h : G.R}
    (nn : 0 ≤ b) (sq : G.res m ≤ b^2) (pay : Cue r k T p h) :
    ravg (fun a => (r.run k (T a)).ker.dim) ≤ₐ[c.d] h + b * X.dim := by
  let S := cool p m (finalStop k)
  have e : (Stage X k).dim - b * X.dim ≤
      rexpect S (fun j => (band X j (finalStop k) ⊓ ⊤).dim) := by
    have e : rexpect S (index G) ≤ b := cool_end l u m (mod_fin G m) len nn sq
    apply (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right e X.dim_nonneg)).trans
    focus_sum; intro; rw [inf_top_eq,band_last]
  have g : ravg (fun a => ((r.run k (T a)).image ⊤).dim) =
      (Stage X k).dim - ravg (fun a => (r.run k (T a)).ker.dim) := by
    focus_sum; intro a; rw [Hom.image_top,eq_sub_iff_add_eq']
    exact Hom.dim_ker_add_range _
  have t := pay ⊤ (Beat.stable_top _) (finalStop k)
  rw [g] at t
  unfold S at e
  trop only [e,t]

theorem sampling (c : Clock G) (V : C.Obj) : Sampling c V := by
  intro _ port vol I D _ _ ii dd ni nd P p2 pm ε pos low a _
  have n := Can.powers (c:=c) a
  let j := G.res (c.q^a : ℕˢ)
  have jp : 0 < j := by unfold j; rtrop only [n]
  have jm : j ≼ₐ[c.d] 1 := by unfold j; rtrop only [n]
  let δ := ε / 2 / j
  obtain ⟨T,w⟩ := Can.run (c:=c) (ε:=δ) ⟨p2,pm⟩ ⟨ii,ni⟩ ⟨dd,nd⟩ (port.supply vol) vol
    (by unfold δ; positivity) (by unfold δ; trop only [low,jp,jm]) a
  refine ⟨⟨T.U, T.read⟩,?_⟩
  intro k _ X Z r p h L len f hf b nn sq
  change ∃ s, (r.run k (T.read s)).ker.dim ≤ j*h+b*X.dim+ε
  have cap : k < c.M := by xrtrop +cash only [len,n,L.nonneg,L.le_one]
  have t := Cue.cash r L.nonneg L.le_one len nn sq
    (w k cap ⟨f, Hom.ker_eq_bot_iff.mp hf⟩ r L)
  rw [mul_add, show j*δ = ε/2 by exact mul_div_cancel₀ _ jp.ne'] at t
  by_contra! bad
  have g : j*h+b*X.dim+ε ≤ ravg fun s => (r.run k (T.read s)).ker.dim := by
    focus_sum; intro; exact (bad _).le
  unfold j at g
  trop only [pos,low,g,t]

end OAI.NumberTheory.EllipticRank.SAM
