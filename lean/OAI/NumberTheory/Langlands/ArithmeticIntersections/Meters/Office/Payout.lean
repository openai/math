module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.SplitMotion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Surplus

/-!
# Paying the press from local office returns
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

variable [VerticalSystem] [HaveSun] {S : Story.Schedule}
variable {E : Finset Nat.Primes} {s : (d.raw E).stack} {x : (d.raw E).Path s}

namespace Office

/-- Visa and echoes in one drawer. -/
structure InSync (x : (d.raw E).Path s) (n : ℕ) (V : Visa (s n).flat)
    (u h M t : ℝ) : Prop where
  lower (p : E) (i : d.c.Sky p) :
    x p n i M t = d.mark n i (s n) (V.showAt (r i) (d.listener i).e u h)
  upper (p : E) (i : d.c.Sky p) :
    (d.raw E).base s p n i M =
      d.mark n i (s n) (V.showAt (r i) (d.listener i).e u 0)
  tame (p : E) (i : d.c.Sky p) :
    (r i).Tame Epoch.norming (V.showAt (r i) (d.listener i).e u h) ∧
    (r i).Tame Epoch.norming (V.showAt (r i) (d.listener i).e u 0)

def Displays {s : ChainShelf} (n : ℕ) (V : Visa (s n).flat) (g : Grant s) (m L : ℝ) : Prop :=
  ∀ (l : Listener) (u h : ℝ), V.showAt l.r l.e u h = g n l (u*m) (h*L)

lemma sync (rd : d.Ready) {g : Grant s} {v u h L : ℝ}
    (e : d.Echoes x g) (hs : g.Sailed E d.U.f v)
    (hu : 0 < u) (ht : 0 ≤ h*L) :
    ∀ᶠ m in atTop, ∀ᶠ n in d.U.f, ∀ V, Displays n V g m L →
      InSync x n V u h (u*m) (h*L) := by
  obtain ⟨k,hk,_,-,ev⟩ := hs
  obtain ⟨b,eb⟩ := e _ ht
  have lim : Tendsto (fun m => u*m) atTop atTop :=
    tendsto_id.const_mul_atTop hu
  filter_upwards [lim.eventually (eventually_ge_atTop b),
    lim.eventually (eventually_ge_atTop (h*L*k))] with m bm tm
  have hm := (mul_nonneg ht hk).trans tm
  filter_upwards [ev,eb] with n run echo V hV
  constructor
  · intro p i
    erw [echo p i _ bm, hV (d.listener i)]
    rfl
  · intro p i
    erw [hV (d.listener i), zero_mul, (run (d.listener i) p.property).zero]
    exact rd.base p _ _ _ hm
  · intro p i
    erw [hV (d.listener i), hV (d.listener i), zero_mul]
    have t := run (d.listener i) p.property
    exact ⟨t.tame ht tm, t.tame le_rfl (by simpa using hm)⟩

/-- A one-drawer bound with a visa as input. -/

lemma payout (T : Theorem S) (ret : Returns d) (g : Show)
    {s : (d.raw g.E).stack} (x : (d.raw g.E).Path s) {A : Row B.R.Bs}
    (f y : Generic B A) (e : (d.raw g.E).RowAut A s)
    (sf : (Generic B).Split f) (rf : rk f = 0)
    (sy : (Generic B).Split y) (ry : rk y = 0)
    {L : ℝ} (hL : 0 < L)
    {n : ℕ} {V : Visa (s n).flat} {M : ℝ}
    (val : V.story.Valid S g.E haze.f g.e)
    (l : InSync x n V g.z g.z (g.z*M) (g.z*L))
    (r : InSync x n V 1 g.κ M (g.κ*L)) :
    let q := d.menu S g.E
    ∀ p : g.E, ∀ᶠ i in (d.c.mean p).ae,
      g.R / (2 * g.z^2 * L) * q.score x e
          (dilate (g.z/g.R) (coneAdd (q.hn A) (dilate (g.R*L) f)))
          (dilate (g.z/g.R) (coneAdd (q.hn A) (dilate g.R y)))
          (dilate (g.z * L) f) (g.z*M) (g.z*L) p n i -
        1 / (2 * (g.κ*L)) * ∑ j : g.E, d.c.mean j
          (q.score x e (dilate (g.κ*L) f) y (dilate (g.κ*L) f) M (g.κ*L) j n)
        ≤ g.K * V.story.bill S / L := by
  intro q
  let o : Office d := ⟨g,n,s n,V,A,dilate L f,y,e n⟩
  have auth : o.Authorized :=
    ⟨dil_split sf hL.le, sy,
      (dil_rank f hL.le).trans (by rw [rf,mul_zero]), ry,
      fun p hp i => l.tame ⟨p,hp⟩ i,
      fun p hp i => r.tame ⟨p,hp⟩ i⟩
  have sur := (ret o auth).surplus T val
  have hR : 0 ≤ g.R := by unfold Show.R; positivity
  have hk : 0 ≤ g.κ := sq_nonneg _
  rw [← dilate_dilate f hR hL.le, ← dilate_dilate f g.zpos.le hL.le,
    ← dilate_dilate f hk hL.le]
  have eq (j : g.E) : q.score x e (dilate g.κ (dilate L f)) y
      (dilate g.κ (dilate L f)) M (g.κ*L) j n = o.rhs.score := by
    funext i
    unfold Node.Raw.Menu.score
    rw [r.lower j, r.upper j]
    rfl
  intro p
  refine Eventually.mono (sur p) fun i hi => ?_
  simp_rw [eq]
  unfold Node.Raw.Menu.score
  rw [l.lower p, l.upper p,
    show 1 / (2*(g.κ*L)) = 1/(2*g.κ)/L by ring,
    ← div_div, div_mul_eq_mul_div _ L, div_mul_eq_mul_div _ L, ← sub_div]
  exact div_le_div_of_nonneg_right hi hL.le

theorem Returns.comparison (T : Theorem S) (rd : d.Ready) (ret : Returns d)
    (two : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ E) :
    (d.menu S E).Comparison := by
  unfold Node.Raw.Menu.Comparison
  rw [Fintype.card_coe]
  dsimp only
  rintro s x c ⟨w,e,pay,_,hs⟩ A f y sf rf sy ry aut p t ε ht hep
  have coef : ∀ᶠ j in 𝓝[>] (0:ℝ), (1+j)/(1-j) * c < c+ε := by
    have l : Tendsto (fun j : ℝ => (1+j)/(1-j)*c) (𝓝 0) (𝓝 c) := by
      simpa using ((((show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).const_add 1).div
        (tendsto_const_nhds (x := (1:ℝ)) |>.sub tendsto_id)
        (by norm_num)).mul_const c)
    exact (l.eventually (gt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨j,payj,cj,jpos,jlt⟩ := (pay.and (coef.and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1/8 by norm_num)))).exists
  let L := t / j^2
  have hL : 0 < L := div_pos ht (pow_pos jpos _)
  refine ⟨L,hL,fun z hz => ?_⟩
  let g : Show := ⟨j,1,z,E,jpos,jlt,zero_lt_one,hz,two⟩
  have te : g.κ * L = t :=
    mul_div_cancel₀ t (pow_pos jpos _).ne'

  rw [← te]
  filter_upwards [payj L hL, sync rd e hs g.zpos (mul_pos g.zpos hL).le,
    sync rd e hs zero_lt_one (show 0 ≤ g.κ*L from te.symm ▸ ht.le)] with M m l r
  obtain ⟨b,tb,ev⟩ := m
  have cheap := (tb.const_mul g.K).div_const L |>.eventually
    (gt_mem_nhds (show g.K * (c*L)/L < c+ε by
      rw [← mul_assoc, mul_div_cancel_right₀ _ hL.ne']
      exact cj))
  filter_upwards [ev,l,r,cheap] with n vn ln rn cn
  obtain ⟨V,en,val,dp⟩ := vn
  have rn' := rn _ dp
  rw [one_mul] at rn'
  have out := payout T ret g x f y aut sf rf sy ry hL val (ln _ dp) rn' p
  rw [en] at out
  exact out.mono fun _ hi => hi.trans (le_of_lt cn)

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
