module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Cloud
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Presentation
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Criterion for the rotor estimates

Here we also prove compatibility of cloud cost with test-frame
extensions.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Wing.Tune
open Sheet Term

variable {s : Kit} {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
  {P : Pins I} {Q : Pins J} {Y Y' : s.N.Ob} {p : Params D}

/-- Rank estimates to check on a rotor, relative to the cloud. -/
structure Hits (a : Tune s p) (n : ℕ) (d : ℝ)
    {f : Frame D} (r : Rotor s f p.z) (N : HMat f.I) : Prop where
  mono {Y : s.N.Ob} : Monotone (r.turn (Y := Y))
  le {Y : s.N.Ob} (U : Term s f.P Y) : r.lift U ≤ r.turn U
  start {Y : s.N.Ob} (U : Term s f.P Y) :
    |(r.turn U).rk (r.cov N 0) / r.W.rk - U.rk (f.X + N)| ≤
      8 * a.η * Y.rk
  finish {Y : s.N.Ob} (U : Term s f.P Y) :
    |(r.turn U).rk (r.cov N (p.δ - p.z)) / r.W.rk -
      (U.rk (f.X + N) - a.cloud n d f.B (f.X + N) U)| ≤ 8 * a.η * Y.rk

variable [s.Law] {a : Tune s p} {n : ℕ} {d : ℝ}


theorem loss_place {K : Type} [Fintype K] {X : HMat J} (hx : Q.Legal X)
    {e : PinEmb P Q} (he : e.Free) (U : Term s P Y) (B : Solo I K) (l) :
    loss X (U.lift e) ((B.place e.anc).view s Q l) =
      loss (X.select e.anc) U (B.view s P l) := by
  rw [B.view_place s e, show U.lift e = (U.lift e).cast rfl from rfl, loss_cast]
  change (U.lift e).rk _ - ((U.zip (B.view s P l)).lift e).rk _ = _
  rw [rk_lift hx he, rk_lift hx he]
  rfl

private theorem cloud_lift {X : HMat J} {B : QMat J D}
    (hx : (Q.enlarge (Leaves D n)).Legal (a.sky n d B X))
    {e : PinEmb P Q} (he : e.Free) (U : Term s P Y) :
    a.cloud n d B X (U.lift e) =
      a.cloud n d (QMat.select e.anc * B) (X.select e.anc) U := by
  let K := Leaves D n
  have es : (a.sky n d B X).select (e.pad K).anc =
      a.sky n d (QMat.select e.anc * B) (X.select e.anc) := by
    rw [HMat.select, PinEmb.select_pad]
    unfold sky link
    hmat
  have h := loss_place hx (he.pad K) (U.lift (P.mapEmb .inl))
    (probes s d .inr) (a.long n)
  rw [place_probes, es] at h
  exact h

private theorem cloud_fat {X : HMat I} {B : QMat I D}
    (hx : (P.enlarge (Leaves D n)).Legal (a.sky n d B X))
    (U : Term s P Y) (u : Fat Y Y') :
    a.cloud n d B X (U.fat u) = u.W.rk * a.cloud n d B X U := by
  rw [fat, cloud, lift_map, loss_map_of_mono hx _ _ u.f_on u.f_iso.1,
    lift_amp, loss_amp hx, mul_comm]
  rfl

variable {f g : Frame D} {r : Rotor s f p.z} {N : HMat f.I}

omit [Fintype D] in
private theorem ext_sel {z} (e : Ext f g z) (N : HMat f.I) (t : ℝ) :
    (g.atZ (e.pad N) t).select e.pe.anc = f.atZ N (z + t) := by
  have eN : (e.pad N).select e.pe.anc = N := by
    rw [Ext.pad, HMat.select, ← HMat.pull_adj, ← HMat.pull_mul,
      QMat.select_mul_adj e.pe.anc.injective, HMat.pull_one]
  unfold Frame.atZ
  rw [HMat.add_select, HMat.add_select, e.X_eq, eN]
  rw [← e.B_eq]
  hmat

private theorem cloud_ext (e : Ext f g 0)
    (hs : (g.P.enlarge (Leaves D n)).Legal (a.sky n d g.B (g.X + e.pad N)))
    (U : Term s f.P Y) (u : Fat Y Y') :
    a.cloud n d g.B (g.X + e.pad N) (e.lift u U) =
      u.W.rk * a.cloud n d f.B (f.X + N) U := by
  have es := ext_sel e N 0
  simp only [Frame.atZ, add_zero, zero_smul] at es
  rw [Ext.lift, cloud_fat hs, cloud_lift hs e.free, e.B_eq, es]

omit [s.Law] in
private theorem cov_legal (r : Rotor s f p.z) (h : 0 ≤ N) {t} (ht : 0 ≤ t) :
    r.plane.P.Legal (r.cov N t) :=
  r.plane.legal.mono ((le_add_of_nonneg_right (smul_nonneg ht (QMat.cov_nonneg _))).trans
    (le_add_of_nonneg_right (HMat.pull_nonneg h _)))

private theorem cov_rk (r : Rotor s f p.z) (h : 0 ≤ N) {t} (ht : 0 ≤ t)
    (U : Term s f.P Y) :
    (r.lift U).rk (r.cov N t) / r.W.rk = U.rk (f.atZ N (p.z + t)) := by
  have hx := cov_legal r h ht
  rw [Rotor.lift, rk_amp hx, rk_lift hx r.ext.free, mul_div_cancel_right₀ _ r.pos.ne',
    Rotor.cov, ext_sel]

private theorem dist_formula {X : HMat I} (hx : P.Legal X) (U V : Term s P Y) :
    rdist X U V = ((U ⊔ V).rk X - U.rk X) + ((U ⊔ V).rk X - V.rk X) := by
  rw [rdist]
  linarith only [rk_val hx U V]

theorem Hits.good (hit : a.Hits n d r N)
    (hn : 0 < n) (tall : a.Tall n d)
    {T} (high : a.High n T)
    (e : Ext f g 0)
    (hf : (f.P.enlarge (Leaves D n)).Legal (a.sky n d f.B f.X))
    (hg : (g.P.enlarge (Leaves D n)).Legal (a.sky n d g.B g.X))
    (h : 0 ≤ N) (U : Term s f.P Y) :
    Good p T e r h U := by
  have eps (c : ℝ) (hc : c ≤ 32) : c * a.η * Y.rk ≤ p.ε * Y.rk :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hc a.η_pos.le).trans a.budget) Y.rk_nonneg
  have hxf := f.legal.mono (le_add_of_nonneg_right h)
  constructor
  · refine (cloud_bounds hn tall high f hxf
      (sky_legal_mono hf (le_add_of_nonneg_right h)) U).1.trans ?_
    have hp : (0 : ℝ) ≤ p.δ - p.z := sub_nonneg.mpr
      (div_le_self p.δ_pos.le (by linarith only [p.le_R]))
    have le := div_le_div_of_nonneg_right (rk_mono (cov_legal r h hp) (hit.le U)) r.pos.le
    rw [cov_rk r h hp, add_sub_cancel] at le
    linarith only [le,(abs_le.mp (hit.finish U)).2,eps 8 (by norm_num)]
  · intro V
    have hx := cov_legal r h (le_refl 0)
    have le := div_le_div_of_nonneg_right
      (rk_mono hx (sup_le (hit.mono (le_sup_left (a := U)))
        ((hit.le V).trans (hit.mono le_sup_right)))) r.pos.le
    rw [dist_formula hx, dist_formula hxf, add_div, sub_div, sub_div,
      cov_rk r h le_rfl, add_zero]
    linarith only [le,(abs_le.mp (hit.start (U ⊔ V))).2,(abs_le.mp (hit.start U)).1,
      eps 24 (by norm_num)]
  · intro Y' u V
    have pad : g.X ≤ g.X + e.pad N := le_add_of_nonneg_right (HMat.pull_nonneg h _)
    have hsg := sky_legal_mono hg pad
    refine le_trans (b := a.cloud n d g.B (g.X + e.pad N) (e.lift u U)) ?_ ?_
    · rw [cloud_ext e hsg]
      apply mul_le_mul_of_nonneg_left _ u.W.rk_nonneg
      linarith only [(abs_le.mp (hit.finish U)).1,eps 8 (by norm_num)]
    · exact (sub_le_iff_le_add'.mp (cloud_lip hn tall hsg _ V)).trans
        (add_le_add (cloud_bounds hn tall high g (g.legal.mono pad) hsg V).2 le_rfl)

end OAI.NumberTheory.BSD.RADCOM.C10.Wing.Tune
