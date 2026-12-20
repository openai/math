module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Spec
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Closed
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Perturb
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push

/-!
Lift the finite scores of the section block to flag degrees,
and the scalar slope filtration to a bounded optimizer flag,
including with finitely many additional nonnegative cut charges.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Set hiding pair_comm

namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid

open Sheet Energy

variable {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
  {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] {V : C.Ob}
  {g : Grid V I Λ} {A : Atlas I Λ}

section
variable (g A)

def deltaLat (x : I → ℤ) : Deg V.Lat ℝ :=
  (g.delta A x).comap Subtype.val

/-- Section surface results with scores fixed. -/
structure SurfaceData where
  surface : g.Surface A
  s : (I → ℤ) → ℕ → C.Cut → ℝ
  scores : g.SurfaceScores A s
  bound : g.SurfaceBound A s

end

omit [C.Complete] in
lemma Surface.data (h : g.Surface A) : Nonempty (g.SurfaceData A) :=
  let ⟨s,h₁,h₂⟩ := h.scores
  ⟨⟨h,s,h₁,h₂⟩⟩

namespace SurfaceData

variable (h : g.SurfaceData A) (x : I → ℤ) (n : ℕ)

/-- Finite-score degree (at fixed probe). -/
def U : Deg V.Lat ℝ := .ofFun (fun Y ↦ h.s x n Y)

omit [C.Complete] in
lemma U_bot : (h.U x n).deg ⊥ = 0 :=
  h.scores.bot x n

omit [C.Complete] in
lemma U_top : (h.U x n).deg ⊤ = (g.deltaLat A x).deg ⊤ :=
  h.scores.endpoint x n

omit [C.Complete] in
lemma le_U (Y) (hY : (g.deltaLat A x).Reg Y) :
    (g.deltaLat A x).deg Y ≤ (h.U x n).deg Y :=
  (h.scores.hypograph x Y.property _).mp ⟨hY, le_rfl⟩ n

lemma U_presentation :
    ∃ (z : ℕ) (c : V.Col) (_ : Nonempty c.I) (X : c.total.Lat),
      g.EvalShape A x z c X ∧
      ∀ P, (h.U x n).Adm P ∧ (h.U x n).fd P = evalScore z c X P := by
  obtain ⟨z,c,hc,X,hs,he⟩ := h.scores.presentation x n
  refine ⟨z,c,hc,X,hs, fun P ↦ ?_⟩
  let e : V.Lat := ⊤
  have pc := c.embed_rep.toPush
  have key : (h.U x n).slab P = fun t ↦
      (Deg.pairDeg (indic X)).slab (pushF c.rep P) t - z * (Deg.pairDeg (indic e)).slab P t := by
    funext t
    simp only [Deg.slab, U, Deg.ofFun, he, c.rep_top, Deg.deg_pairDeg,
      pc.cut_pushF, pair_indic, e, top_inf_eq, inf_top_eq]
    rw [inf_comm X]
    split <;> ring
  have hx := (Deg.adm_pairDeg (indic X) (pushF c.rep P)).integrable
  have hy := (Deg.adm_pairDeg (indic e) P).integrable.const_mul (z : ℝ)
  refine ⟨⟨.of_forall (fun _ ↦ trivial), key.symm ▸ hx.sub hy⟩, ?_⟩
  rw [Deg.fd, key, integral_sub hx hy, integral_const_mul,
    ← Deg.fd, ← Deg.fd, Deg.fd_pairDeg, Deg.fd_pairDeg, evalScore,
    pair_comm, pair_comm (indic e)]

lemma U_adm (P) : (h.U x n).Adm P :=
  let ⟨_,_,_,_,_,hp⟩ := h.U_presentation x n
  (hp P).1

lemma fd_le_U {P} (hP : (g.deltaLat A x).Adm P) :
    (g.deltaLat A x).fd P ≤ (h.U x n).fd P :=
  hP.fd_mono (h.U_adm x n P) (h.le_U x n) (h.U_top x n).symm

private lemma lip_pair {L : Type*} [RankLat L] (x : F L) :
    LipschitzWith ⟨size x, size_nonneg _⟩ (fun y ↦ pair y x) :=
  LipschitzWith.of_dist_le_mul fun y z ↦ by
    rw [Real.dist_eq, mul_comm]
    exact abs_pair_sub_left ..

lemma U_lipschitz : ∃ K, LipschitzWith K (h.U x n).fd := by
  obtain ⟨z,c,_,X,_,he⟩ := h.U_presentation x n
  have eq := funext (fun P ↦ (he P).2)
  rw [eq]
  exact ⟨_, ((lip_pair (indic X)).comp c.embed_rep.toPush.lipschitz_pushF).sub
    ((ContinuousLinearMap.lsmul ℝ ℝ (z : ℝ)).lipschitzWith.comp (lip_pair (indic ⊤)))⟩

include h

omit [C.Complete] in
lemma deltaLat_full : (g.deltaLat A x).Full := by
  have p := h.surface.full x
  exact {
    sup := fun h₁ h₂ ↦ p.sup h₁ h₂
    inf := fun h₁ h₂ ↦ p.inf h₁ h₂
    supermod := fun h₁ h₂ ↦ p.supermod h₁ h₂
    bot := p.bot
    top := p.top
    deg_bot := p.deg_bot
    bdd := p.bdd.imp (fun _ q _ hy ↦ q hy)
    closed := p.closed.preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  }

lemma deltaLat_good : (g.deltaLat A x).EGood := by
  have p := h.deltaLat_full x
  obtain ⟨K,hK⟩ := h.U_lipschitz x 0
  refine p.eGood (Deg.small_of_growth (c := K) fun P hP ↦
    (h.fd_le_U x 0 (p.eBase.adm hP)).trans ?_)
  have hb := hK.dist_le_mul P 0
  rw [Deg.fd_zero_of_bot (h.U_bot ..), Real.dist_eq, sub_zero] at hb
  exact le_of_abs_le hb

end SurfaceData

variable {J : Type} [Fintype J]

/-- Cut-charged scalar degree on lattice. -/
def charLat (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)
    (Y : J → V.Lat) (a : J → ℝ) : Deg V.Lat ℝ :=
  (g.deltaLat A x).charges (fun j ↦ indic (Y j)) a

omit [DecidableEq I] [Fintype Λ] in
lemma charLat_deg (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)
    (Y : J → V.Lat) (a : J → ℝ) (Z) :
    (g.charLat A x Y a).deg Z = (g.deltaLat A x).deg Z +
      ∑ j, a j * len (Z ⊓ Y j) := by
  unfold charLat
  rw [Deg.deg_charges]
  congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ by rw [pair_indic, smul_eq_mul, inf_comm, mul_comm])

namespace SurfaceData

variable (h : g.SurfaceData A) (x : I → ℤ) (Y : J → V.Lat)
  {a : J → ℝ} (ha : ∀ j, 0 ≤ a j)

include h ha in
lemma char_good : (g.charLat A x Y a).EGood :=
  (h.deltaLat_good x).charges _ ha

/-- A score bound at the two endpoints gives cut bounds for the optimizer flag. -/
private lemma support_opt {L : Type*} [RankLat L] {d : Deg L ℝ} (hd : d.EGood)
    (K : ℝ) (hb : ∀ U, d.Reg U → ∀ Z, Z = ⊥ ∨ Z = ⊤ →
      d.deg U - d.deg Z ≤ K * dist U Z) :
    ∃ B₀, 0 < B₀ ∧
      (∀ t ≤ -B₀, cut d.opt t = ⊤) ∧ (∀ t ≥ B₀, cut d.opt t = ⊥) := by
  obtain ⟨B,hB,hK⟩ := exists_gt (max 0 K) |>.imp fun _ hlt ↦ max_lt_iff.mp hlt
  have key (t : ℝ) (Z : L) (hz : d.Reg Z) (hz' : Z = ⊥ ∨ Z = ⊤) :
      t * (len (cut d.opt t) - len Z) ≤ K * dist (cut d.opt t) Z := by
    have ho := hd.opt_cut t
    have hp := (hd.full.score_le_H t hz).trans_eq ho.2.symm
    refine le_trans ?_ (hb _ ho.1 _ hz')
    unfold Deg.score at hp
    linarith only [hp]
  refine ⟨B,hB, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · by_contra ne
    have hlt := mul_lt_mul_of_pos_right (show K < -t by linarith)
      (dist_pos.mpr ne)
    refine (key t ⊤ hd.top (.inr rfl)).not_gt ?_
    apply hlt.trans_eq
    rw [dist_top, len_top, neg_mul, ← mul_neg, neg_sub]
    rfl
  · by_contra ne
    have hlt := mul_lt_mul_of_pos_right (hK.trans_le ht) (dist_pos.mpr ne)
    refine (key t ⊥ hd.bot (.inl rfl)).not_gt ?_
    rwa [len_bot, sub_zero, ← dist_bot]

include h ha in
lemma support :
    let P := (g.charLat A x Y a).opt
    ∃ B₀, 0 < B₀ ∧
      (∀ t ≤ -B₀, cut P t = ⊤) ∧ (∀ t ≥ B₀, cut P t = ⊥) := by
  obtain ⟨K,hK⟩ := h.scores.lipschitz x 0
  have hlip : LipschitzWith K (h.U x 0).deg := hK.to_restrict
  refine support_opt (h.char_good x Y ha) (K + ∑ j, a j) ?_
  intro W hW Z hZ
  rw [charLat_deg, charLat_deg, add_sub_add_comm, add_mul]
  apply add_le_add
  · have he : (h.U x 0).deg Z = (g.deltaLat A x).deg Z := by
      rcases hZ with rfl|rfl
      · rw [h.U_bot, (h.deltaLat_good x).deg_bot]
      · exact h.U_top ..
    rw [← he]
    have hp := hlip.dist_le_mul W Z
    rw [Real.dist_eq] at hp
    exact (sub_le_sub (h.le_U x 0 _ hW) le_rfl).trans (le_of_abs_le hp)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_sub, ← dist_bot, ← dist_bot]
  exact mul_le_mul_of_nonneg_left
    ((le_of_abs_le (abs_dist_sub_le ..)).trans (dist_inf_right_le ..)) (ha j)

end SurfaceData


section

omit [C.Linear KB]

/-- Degree copied from ambient to lattice. -/
structure LatCopy (d : Deg C.Cut ℝ) (D : Deg V.Lat ℝ) : Prop where
  le {Y} : d.Reg Y → Y ≤ V.full
  reg (Y) : d.Reg (Y : V.Lat) ↔ D.Reg Y
  eq (Y) : d.deg (Y : V.Lat) = D.deg Y

namespace LatCopy

variable {d : Deg C.Cut ℝ} {D : Deg V.Lat ℝ} (h : LatCopy d D)
include h

omit [C.Complete] in
lemma score (t Y) : d.score t (Y : V.Lat) = D.score t Y := by
  unfold Deg.score
  rw [h.eq]
  rfl

omit [C.Complete] in
lemma H : d.H = D.H := by
  funext t
  unfold Deg.H
  congr 1
  ext b
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,h.le hy⟩,(h.reg _).mp hy, (h.score ..).symm⟩
  · rintro ⟨Y,hY,rfl⟩
    exact ⟨Y.val,(h.reg _).mpr hY,h.score ..⟩

omit [C.Complete] in
lemma Opt (t Y) : d.Opt t (Y : V.Lat) ↔ D.Opt t Y := by
  unfold Deg.Opt
  rw [h.reg, h.H, h.score]

lemma hi (hD : D.Good) (t) : d.hi t = (D.hi t).val := by
  have greatest (Y) (hY : d.Opt t Y) : Y ≤ (D.hi t).val :=
    hD.le_hi ((h.Opt t ⟨Y,h.le hY.1⟩).mp hY)
  have ho := (h.Opt ..).mpr (hD.hi_opt t)
  have hm : d.Opt t (d.hi t) ∧ ∀ y, d.Opt t y → len y ≤ len (d.hi t) :=
    Classical.epsilon_spec (p := fun x ↦ d.Opt t x ∧ ∀ y, d.Opt t y → len y ≤ len x)
      ⟨_,ho,fun y hy ↦ len_mono (greatest y hy)⟩
  have le := greatest _ hm.1
  exact eq_of_len_eq le ((len_mono le).antisymm (hm.2 _ ho))

end LatCopy
end

omit [DecidableEq I] [Fintype Λ] in
lemma charLat_copy (g : Grid V I Λ) (A : Atlas I Λ)
    (x : I → ℤ) (Y : J → V.Lat) (a : J → ℝ) :
    LatCopy ((g.delta A x).addCuts (fun j ↦ (Y j).val) a)
      (g.charLat A x Y a) where
  le h := h.1
  reg _ := .rfl
  eq Z := by rw [Deg.addCuts_deg, charLat_deg]; rfl

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
