module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Mixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Chart.SharpAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.LowFreq.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CutHelpers

/-!
# Terminal attenuation, splitting and assembly

Weights at entry and exit are the sharp change-of-scale factors.
They allow us to choose the target on the rays first, independently of
patch width cost (except for the explicit overlap factor paid there).
We spend lower-order errors on weakly null input. The low/high bank
split can then use fixed, ordinary cutoffs by underspill. Then restore the pair of levels and
obtain both providers (`macroAPI`, `statAPI`). See V.C2, V.D11, Zb4 and Ma2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Micro LowFreq Filter Set Matrix Chart
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut SystemCache

attribute [local irreducible] GBound
local notation "ℬ" => Budget.base

variable {c : Mode} {p k m : ℕ} {K : Set Data} {d : Hy Data} {j : Hy Tensor}
  {δ : Hy ℝ} {a s t : ℝ} {M : Machine} {Δ : Hy Changes} {f : Hy Force}

variable {W : Theatre}

/-- Achieving an endpoint target with standard configuration; each
relevant patch is scanned against some fixed smooth profile where the
ray transfer estimate holds. -/
structure Mark (k m : ℕ) (W : Theatre) (v : ℝ) (cfg : Config) : Prop where
  pos : 0 < v
  valid : cfg.Valid
  scan {d : Hy Data} {j : Hy Tensor} (hf : W.plays d j) (i : Hy ℤ) :
    ∃ P : Page, Scan ((W.castMap d j).focus i) P cfg ∧
      Page.Tracks uf (m+2) (fun _ => P) P ∧
      ∀ s ∈ Icc 0 (k : ℝ), Transfer P cfg s (v / (cfg.w + 1))

/-- Sufficient hypotheses for running the high part. -/
structure Show (c : Mode) (k m : ℕ) (W : Theatre) : Prop where
  casting : Casting c k W
  hα : IsCut c.α
  hk : 100 + densityLevel ≤ k
  hm : 1001 ≤ m
  aim {v : ℝ} (hv : 0 < v) (st : Stencil 4) :
    ∃ cfg, Mark k m W v cfg ∧ cfg.stencil = st

open Damping in
lemma put_on [SpaceHAPI] [DilationAPI] [MoserAPI] [TransferAPI] [Gas.StabilityAPI]
    [QuantAPI] [SignCompareAPI] [SignSymbolAPI] [EgAPI] [HamAPI]
    [ParaAPI] [TorBoxAPI] [Gas.SmoothingAPI] [Gravity.API]
    (h : Setup c p k K) (hm : 1001 ≤ m) (hn : ∀ u ∈ K, (dataC c (m+3)).mem u) :
    Show c k m (house c p k K) where
  casting := casting h
  hα := h.hα
  hk := h.hk
  hm := hm
  aim hv st := by
    obtain ⟨cfg,ha,he⟩ := aim h hv st
    refine ⟨cfg, ⟨ha.pos, ha.valid, ?_⟩, he⟩
    intro d j hf i
    obtain ⟨P,hP,hscan⟩ := Field.scan hf h ha.valid i
    exact ⟨P,hscan,(reference h hn hP).fixed,ha.target _ hP⟩

private lemma entry_mul (w : ℕ) (s : ℝ) (y : V 4) :
    wt (-s) (θ w) y * wsrc w s y = src w y := by
  rw [wt, wsrc, src]
  by_cases hy : σ w y = 0
  · simp [hy]
  have hz : 0 < rad y := lt_of_le_of_ne' (rad_nonneg _) (rad_eq_zero.not.mpr
    (supp_σ w (subset_tsupport _ hy)).1)
  have h : θ w y = 1 := (θ_on_σ w (subset_tsupport _ hy)).eq_of_nhds
  rw [h, one_mul, ← mul_assoc, ← Real.rpow_add hz]
  simp

section
variable [QuantAPI] [DilationAPI] [SharpAPI]

private theorem source {B : ℝ} (hB : 0 < B) {P : Pipe}
    (hp : Cap.Pipe c.α P) (s : ℝ) :
    ∃ C > 0, ∀ (cfg : Config) (i : Hy ℤ) (f : Hy Force), Ev (forceH c s f B) →
      f ≺₀g[forceH c (s-1)] 1 →
      ∃ u : Hy Wave, WeakSeq ℬ s u ∧ Ev (Ball (vsob s) u C) ∧
        Ev (entry cfg s u = feed cfg.w (poured P f) i) := by
  obtain ⟨C,hC,h⟩ := look_bound s
  obtain ⟨K,hK,hk⟩ := (pour_op hp s).bound
  refine ⟨20 * (C * (K*B) + 1), by positivity, fun cfg i f hf hx => ?_⟩
  obtain ⟨D,hD,hd⟩ := h cfg.w
  let op : Tensor →ₗ[ℝ] Tiles :=
    LinearMap.pi fun l => encode ∘ₗ look l (wsrc cfg.w s)
  have hb (t : ℝ) : BoundOp (hLoc t) (tilesH t) op := by
    obtain ⟨k,hk,hb⟩ := look_loc_bound (E := EAlg.Ten ℝ) (mask_wsrc cfg.w s) t
    refine .linear hLoc_valid tilesH_valid _ ⟨20*k, by positivity, fun x r hx => ?_⟩
    rw [mul_assoc]; exact tilesH_ball.mpr fun l => tb_encode (hb hx l)
  have hm := (pour_op hp _).gbound (ev_fH.bound_one.mpr ⟨_,hB,hf⟩)
  have hl := (pour_op hp _).gbound hx
  refine ⟨op (poured P f) i, QuantTestAPI.weakSeq_of_lower
    (g_tiles.mp ((hb _).gbound hm) i) (g_tiles.mp ((hb _).gbound hl) i), ?_⟩
  rw [← ev_and]
  filter_upwards [hf, hLoc_valid.evValid.little_one.mp hl D⁻¹ (by positivity)] with _ hf hl
  have H := hd (hk hf) hl i
  rw [mul_inv_cancel₀ hD.ne'] at H
  exact ⟨tb_encode H, via_feed (mask_wt _ (mask_θ _)) H.continuous (entry_mul _ _)⟩

variable [EgAPI]

private lemma endpoint {B : ℝ} (hB : 0 < B) {P : Pipe}
    (hp : Cap.Pipe c.α P) (hm : 1001 ≤ m)
    (hs : s ∈ Icc 0 (k:ℝ)) (W : Theatre) :
    ∃ C > 0, ∀ (M : Machine), M.pipe = P →
      ∀ v, Mark k m W v M.cfg →
      ∀ (d : Hy Data) (j : Hy Tensor) (Δ : Hy Changes) (f : Hy Force),
      Run c k W M d j Δ m s → Ev (forceH c s f B) →
      f ≺₀g[forceH c (s-1)] 1 → Ev ((forceH c 20).mem f) →
      Ev (hLoc s (lay (ret M.cfg.w) (M.terminal (W.castMap d j) Δ f)) (C*v)) := by
  obtain ⟨A,hA,ha⟩ := source hB hp s
  obtain ⟨C,hC,h⟩ := ret_bound s
  refine ⟨C * (3*A) + 1, by positivity, ?_⟩
  rintro M rfl v hv d j Δ f hr hf hx hf'
  obtain ⟨D,hD,hd⟩ := h M.cfg.w
  have hv' := hv.pos
  let r := v / (M.cfg.w + 1)
  have hr' : 0 < r := by unfold r; positivity
  let z : Hy Tiles := M.terminal (W.castMap d j) Δ f
  let χ := wout M.cfg.w s
  suffices Ev (∀ i,
    TorBall (sob s) (look 0 χ (realize (z i))) (3*A*r) ∧
    TorBall (sob (s-1)) (look 0 χ (realize (z i))) (v/D)) by
    have eqn : (C*(3*A)+1)*v = C * (M.cfg.w+1) * (3*A*r) + D*(v/D) := by
      unfold r; field_simp
    rw [eqn]
    exact this.mono fun h => hd (fun i => (h i).1) (fun i => (h i).2)
  refine ev_forall.mpr fun i => ?_
  obtain ⟨u,hw,hb,he⟩ := ha M.cfg i f hf hx
  obtain ⟨P,hscan,htrack,htarget⟩ := hv.scan hr.plays i
  have ht := Page.Tracks.transport htrack hm hv.valid (htarget s hs)
  have hwin := hscan.endpoint hr'.le ht (hr.primed.tested i) hw (A*r) (by positivity)
  have hz : WeakSeq ℬ s (z i) := weakSeq_of_lower
    (g_tiles.mp (hr.bounds (ev_fH.bound_one.mpr ⟨_,hB,hf⟩)).2 i)
    (g_tiles.mp (hr.below hx).2 i)
  have he' := exit_ord M.cfg s
  have hez := he'.weakSeq (t := s) hz
  obtain ⟨_,_,map⟩ := he' 3
  rw [add_zero] at map
  have ht := (wg_evValid _).little_one.mp (hez.tiny (r := s-1) (by linarith))
    (v/D) (by positivity)
  have hl := (hr.mem hf').2
  filter_upwards [hwin, hb, he, hez.bound.fits, map, ht, hl]
    with _ hwin hb he hm map ht hl
  have h3 : Fits (vsob 3) (z i) := legible (by norm_num) hl i
  rw [look_realize (mask_wout _ _) h3]
  refine ⟨tb_realize (hm.ball_iff.mpr ?_) (map.maps.ap h3), tb_realize ht (map.maps.ap h3)⟩
  rw [he, ← leftover_apply] at hwin
  exact hwin.trans (by nlinarith only [hb.wnorm_le, hr'])

end

variable {S : Finset ℝ} {B ε : ℝ}

/-- If the weight is small, require input infinitesimal in comparison,
in a much lower order. -/
def LowSpend (c : Mode) (δ : Hy ℝ) (f : Hy Force) : Prop :=
  1 ≲ δ ∨ f ≺₀g[forceH c 20] δ

/-- Sharp high-frequency error estimate. -/
def Attenuates (c : Mode) (k m : ℕ) (W : Theatre) (S : Finset ℝ)
    (B ε : ℝ) (M : Machine) : Prop :=
  ∀ ⦃s⦄, s ∈ S →
    ∀ ⦃d : Hy Data⦄ ⦃j : Hy Tensor⦄ ⦃Δ : Hy Changes⦄,
      Run c k W M d j Δ m s →
      ∀ ⦃δ : Hy ℝ⦄ ⦃a t⦄, s ≤ t → Tier c k W d j δ a t →
      ∀ ⦃f : Hy Force⦄, Ev ((forceH c 20).mem f) → Ev (forceH c s f B) →
      f ≺₀g[forceH c (s-1)] 1 → LowSpend c δ f →
      Ev (forceH c s (M.flaw (W.castMap d j) Δ f) ε)

lemma both_half {E : Type} [AddCommGroup E] [Module ℝ E]
    {x y : E} {p : Gauge E} (hp : p.Valid)
    (h : p (x-y) (ε/2)) (hy : p y (ε/2)) : p x ε := by
  simpa using hp.add h hy

section
open Damping
variable [QuantAPI] [DilationAPI] [ParaAPI]

lemma Run.error (h : Run c k W M d j Δ m s)
    (ht : s ∈ Icc (1/2:ℝ) t) (hc : Tier c k W d j δ a t)
    (hm : Ev ((forceH c 20).mem f)) (hb : f ≲g[forceH c s] 1)
    (hw : f ≺₀g[forceH c (s-1)] 1) (hl : LowSpend c δ f) :
    M.flaw (W.castMap d j) Δ f - (lay (ret M.cfg.w) (M.terminal (W.castMap d j) Δ f), 0)
      ≺₀g[forceH c s] 1 := by
  have he : Ev (δ * δ⁻¹ = 1) := hc.nz.mono mul_inv_cancel₀
  have hz := (h.below hw).1
  refine (hc.lower (r := δ) ht h.hp (h.sew hm) hm (h.mem hm).1 ?_
    (hw.trans_base (.of_ev_eq (he.mono Eq.symm))) ?_ ?_).trans_base (.of_ev_eq he)
  · rcases hl with h1|hx
    · exact (forceH_drop (min_le_left ..)).gbound (hw.trans_base h1)
    · exact (forceH_drop (le_trans (min_le_right ..) (by norm_num))).gbound hx
  · rcases hl with h1|hx
    · exact (tiles_drop (min_le_left ..)).gbound (hz.trans_base h1)
    · exact (tiles_drop (le_trans (min_le_right ..) (by norm_num))).gbound
        (h.base.bounds hx).1
  · refine (g_tiles.mpr fun i => (weakSeq_of_lower
      (g_tiles.mp (h.bounds hb).1 i) (g_tiles.mp hz i)).tiny (by linarith)).trans_base
      (.of_ev_eq (he.mono Eq.symm))

omit [QuantAPI] [DilationAPI] [ParaAPI] in
lemma choose_tiny {ι : Type} [Finite ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ v > 0, ∀ i, v ≤ r i := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨1, one_pos, isEmptyElim⟩
  | inr _ =>
    obtain ⟨i,hi⟩ := Finite.exists_min r
    exact ⟨_, hr i, hi⟩

variable [EgAPI] [SharpAPI]

theorem attenuates (h : Show c k m W) {P : Pipe} (hp : Cap.Pipe c.α P)
    (st : Stencil 4)
    (hS : ∀ s ∈ S, s ∈ Icc (1/2:ℝ) k) (hB : 0 < B) (he : 0 < ε) :
    ∃ M : Machine, M.cfg.stencil = st ∧ M.pipe = P ∧ Desk c k W M ∧
      Attenuates c k m W S B ε M := by
  have hs (s : S) : (s : ℝ) ∈ Icc 0 (k:ℝ) := by
    obtain ⟨hl,hr⟩ := hS _ s.property
    exact ⟨by linarith, hr⟩
  choose C hC hc using fun s : S => endpoint hB hp h.hm (hs s) W
  obtain ⟨v,hv,hvc⟩ := choose_tiny (fun i => ε/2 / C i) fun i => by
    have := hC i
    positivity
  obtain ⟨cfg,ha,heq⟩ := h.aim hv st
  let M : Machine := ⟨cfg, P⟩
  refine ⟨M,heq,rfl,⟨h.casting,ha.valid,hp⟩, ?_⟩
  intro s hs d j Δ hr δ a t ht hfai f hm hf hw hl
  have ht := hr.error ⟨(hS _ hs).1,ht⟩ hfai hm (ev_fH.bound_one.mpr ⟨B,hB,hf⟩) hw hl
  let i : S := ⟨s, hs⟩
  have H := hc i M rfl v ha d j Δ f hr hf hw hm
  filter_upwards [ev_fH.little_one.mp ht (ε/2) (by positivity), H] with _ h1 h2
  have h' : C i * v ≤ ε/2 := (le_div_iff₀' (hC i)).mp (hvc i)
  exact both_half forceH_valid h1
    ⟨hLoc_valid.mono h2 h', (capG_valid hLoc_valid).mono
      (capG_valid hLoc_valid).zero (by positivity)⟩

end

/-! ## High pass -/

def PassHere (cfg : Config) (m : ℕ) (s τ : ℝ) (Y : SceneCard)
    (Δ : Changes) : Prop :=
  ∀ i, Check (Y.focus i) cfg m 20 τ (Δ i) ∧ Check (Y.focus i) cfg m s τ (Δ i)

def Allowed (cfg : Config) (m : ℕ) (s : ℝ) (Y : Hy SceneCard)
    (Δ : Hy Changes) : Prop :=
  ∃ τ : Hy ℝ, τ ≺ 1 ∧ Ev (0 < τ) ∧ Ev (Δ = 0 ∨ PassHere cfg m s τ Y Δ)

lemma allowed {Y : Hy SceneCard} (cfg : Config) : Allowed cfg m s Y 0 := by
  obtain ⟨τ,h,hp⟩ := Budget.base.exists_eps
  exact ⟨τ,Budget.strict_base.mp h,hp, hp.mono fun _ => .inl rfl⟩

lemma Allowed.run (ha : Allowed M.cfg m s (W.castMap d j) Δ)
    (h : Desk c k W M) (hf : W.plays d j) :
    Run c k W M d j Δ m s := by
  obtain ⟨τ,hτ,hp,he⟩ := ha
  have H := (h.run hf m s).primed.nominal
  suffices ∀ t, t = 20 ∨ t = s → Primed M.cfg (W.castMap d j) Δ m t from
    ⟨h,hf,this _ (.inl rfl),this _ (.inr rfl)⟩
  refine fun t ht => ⟨H,fun i => ?_⟩
  rcases ev_or.mp he with he|he
  · obtain ⟨σ,hs,hp,hc⟩ := (H i).tested (k := m) (s := t)
    refine ⟨σ,hs,hp,?_⟩
    filter_upwards [he,hc] with _ he hc
    rw [he]
    exact hc
  · exact ⟨τ,hτ,hp,he.mono fun h => by rcases ht with rfl|rfl; exact (h i).1; exact (h i).2⟩

def Threshold (c : Mode) (m : ℕ) (W : Theatre) (M : Machine)
    (s B ε σ : ℝ) : Prop :=
  ∀ ⦃d : Hy Data⦄ ⦃j : Hy Tensor⦄ ⦃Δ : Hy Changes⦄,
    W.near d → j ≺₀g[metricH (max baseLevel s)] 1 →
    Allowed M.cfg m s (W.castMap d j) Δ →
    ∀ ⦃f : Hy Force⦄, Ev ((forceH c 20).mem f) →
      Ev (forceH c s f B) → Ev (forceH c (s-1) f σ) →
      Ev (forceH c s (M.flaw (W.castMap d j) Δ f) ε)

-- As in Render.Solvers (standard_delta).

lemma standard_threshold (P : Hy (ℝ → Prop))
    (h : ∀ δ : Hy ℝ, δ ≺ 1 → Ev (P δ)) :
    ∃ δ : ℝ, 0 < δ ∧ Ev (P δ) := by
  by_contra hn
  obtain ⟨n, hn', hp⟩ := overspill (fun n => ¬ P (1 / (n + 1 : ℝ)))
    (fun n => ev_not.mpr (fun hh => hn ⟨_, by positivity, hh⟩))
  apply ev_not.mp hp
  refine h _ ?_
  rw [← little_one_iff, little_iff_isLittleO, Asymptotics.isLittleO_one_iff]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hn'.tendsto

theorem Attenuates.underspill (ha : Attenuates c k m W S B ε M)
    (h : Desk c k W M) (hs : s ∈ S) (hl : s ≤ 1000 + baseLevel) :
    ∃ σ > 0, Threshold c m W M s B ε σ := by
  obtain ⟨t,ht⟩ := h.casting.shell
  let Test : Hy (ℝ → Prop) := fun σ => ∀ d j τ Δ f, t σ d →
    metricH (max baseLevel s) j σ → 0 < τ → τ ≤ σ →
    (Δ = 0 ∨ PassHere M.cfg m s τ (W.castMap d j) Δ) →
    (forceH c 20).mem f → forceH c s f B → forceH c (s-1) f σ →
    forceH c s (M.flaw (W.castMap d j) Δ f) ε
  obtain ⟨r,hr,hg⟩ := standard_threshold Test (by
    intro σ hσ'
    have hσ := Budget.strict_base.mpr hσ'
    simp only [Test, ev_forall, ev_imp]
    intro d j τ Δ f hd hj hp hτ hΔ hm hb hw
    have aj := (GBound.of_ball hj).trans_rel hσ.little
    have hf : W.plays d j := ht.inner hσ' hd
      ((hLoc_drop (add_le_add_left (le_max_left ..) 1)).gbound aj)
    have ap : Allowed M.cfg m s (W.castMap d j) Δ :=
      ⟨τ,(Bound.of_le (hp.mono le_of_lt) hτ).trans_strict hσ',hp,hΔ⟩
    exact ha hs (ap.run h hf) (le_max_right ..) (h.casting.tier hf hl aj.bound)
      hm hb ((GBound.of_ball hw).trans_rel hσ.little) (.inl (.refl _)))
  refine ⟨r,hr,?_⟩
  intro d j Δ hd hj hp f hm hb hw
  obtain ⟨τ,hτ,hp,hΔ⟩ := hp
  have hle : Ev (τ ≤ r) := by
    filter_upwards [hτ.lt_mul hr] with _ hh
    simpa using (le_abs_self τ).trans hh.le
  exact filter_all _ => (¡hg) d j τ Δ f ¡(ht.outer hd r hr)
    ¡(hLoc_valid.evValid.little_one.mp hj r hr) ¡hp ¡hle ¡hΔ ¡hm ¡hb ¡hw

def post (b : Bank) : Force →ₗ[ℝ] Force := LinearMap.id - b.filter

/-- Sharp estimates after high pass: in the low-level assertion the bank
provides the needed smallness; in the higher assertion it need not. -/
structure SplitDesk (c : Mode) (k m : ℕ) (W : Theatre) (S : Finset ℝ)
    (ε : ℝ) (M : Machine) (b : Bank) : Prop extends Desk c k W M where
  good : b.Good c
  levels : ∀ s ∈ S, s ∈ Icc (1/2:ℝ) k
  low ⦃s : ℝ⦄ (hs : s ∈ S) (hl : s ≤ 1000 + baseLevel)
    ⦃d : Hy Data⦄ ⦃j : Hy Tensor⦄ ⦃Δ : Hy Changes⦄
    (hd : W.near d) (hj : j ≺₀g[metricH (max baseLevel s)] 1)
    (hp : Allowed M.cfg m s (W.castMap d j) Δ)
    ⦃f : Hy Force⦄ (hm : Ev ((forceH c 20).mem f))
    (hf : Ev (forceH c s f 1)) :
    Ev (forceH c s (M.flaw (W.castMap d j) Δ (post b f)) ε)
  high ⦃s : ℝ⦄ (hs : s ∈ S)
    ⦃d : Hy Data⦄ ⦃j : Hy Tensor⦄ ⦃Δ : Hy Changes⦄
    ⦃δ : Hy ℝ⦄ ⦃a : ℝ⦄ (hfai : Tier c k W d j δ a s)
    (hp : Allowed M.cfg m s (W.castMap d j) Δ)
    ⦃f : Hy Force⦄ (hf : Ev (forceH c s f 1))
    (hw : f ≺₀g[forceH c (s-1)] 1)
    (hl : LowSpend c δ f) :
    Ev (forceH c s (M.flaw (W.castMap d j) Δ (post b f)) ε)

variable {b : Bank}

lemma filter_op_C [LowAPI] (hb : b.Good c) (s : ℝ) (l : ℕ) :
    BoundOp (forceH c s) (forceC c l) b.filter :=
  .linear forceH_valid forceC_solid.valid _ (hb.filter_bound s l)

lemma filter_op [LowAPI] [SpaceHAPI] (hb : b.Good c) (s t : ℝ) :
    BoundOp (forceH c s) (forceH c t) b.filter := by
  have hd := (drop_forceC_H (c := c) (le_max_left 5 t) (Nat.le_ceil _)).trans
    (forceH_drop (le_max_right 5 t))
  exact (filter_op_C hb s _).post hd

lemma post_op [LowAPI] [SpaceHAPI] (hb : b.Good c) (s : ℝ) :
    BoundOp (forceH c s) (forceH c s) (post b) := by
  obtain ⟨C,hC,h⟩ := (filter_op hb s s).bound
  refine .linear forceH_valid forceH_valid _ ⟨1+C, by positivity, fun f r hf => ?_⟩
  rw [add_mul,one_mul]
  exact forceH_valid.sub hf (h hf)

lemma post_scroll (hb : b.Good c) (i : ℤ) (f : Force) :
    scroll i (post b f) = post b (scroll i f) := by
  change scroll i (f - b.filter f) = scroll i f - _
  rw [← hb.scroll_filter]
  rfl

section
open Damping
variable [QuantAPI] [DilationAPI] [ParaAPI] [SpaceHAPI] [EgAPI] [SharpAPI] [LowAPI]

theorem split_desk (h : Show c k m W) {P : Pipe} (hp : Cap.Pipe c.α P)
    (st : Stencil 4)
    (hS : ∀ s ∈ S, s ∈ Icc (1/2:ℝ) k) (he : 0 < ε) :
    ∃ (M : Machine) (b : Bank), M.cfg.stencil = st ∧ M.pipe = P ∧
      SplitDesk c k m W S ε M b := by
  obtain ⟨C,hC,hb⟩ := bank h.hα S
  obtain ⟨M,heq,hp',hd,ha⟩ := attenuates h hp st hS (add_pos one_pos hC) he
  choose σ hσ ht using fun (i : {i : S // (i : ℝ) ≤ 1000 + baseLevel}) =>
    ha.underspill hd i.val.property i.property
  obtain ⟨v,hv,hvs⟩ := choose_tiny σ hσ
  obtain ⟨b,hg,hb⟩ := hb v hv
  have ball {s} (hs : s ∈ S) {f} (hf : forceH c s f 1) :
      forceH c s (post b f) (1+C) :=
    forceH_valid.sub hf (by simpa using (hb s hs).1.2 hf)
  refine ⟨M,b,heq,hp',hd,hg,hS,?_,?_⟩
  · intro s hs hl d j Δ hd hj hp f hm hf
    exact ht ⟨⟨s,hs⟩,hl⟩ hd hj hp
      (hm.mono (post_op hg 20).mem) (hf.mono (ball hs)) (hf.mono fun hf =>
        forceH_valid.mono ((hb s hs).2.2 hf) (by rw [mul_one]; exact hvs _))
  · intro s hs d j Δ δ a hc hp f hf hw hl
    exact ha hs (hp.run hd hc.plays) le_rfl hc
      (hf.mono fun hf => (post_op hg 20).mem
        ⟨_,forceH_mono hc.at_least hf⟩)
      (hf.mono (ball hs)) ((post_op hg _).gbound hw)
      (Or.imp id (post_op hg _).gbound hl)

theorem high_pass [Cap.HighAPI] (h : Show c k m W)
    (hn : W.near d) {Y : SceneCard} (he : Ev (W.castMap d 0 = Y))
    (hy : Aligned Y Y (p : ℤ)) : PassFor c p Y.op := by
  obtain ⟨st,_⟩ := Stencil.exists_narrow 4 one_pos
  obtain ⟨P,hp⟩ := Cap.HighAPI.pipe_cut h.hα
  have hk := h.hk
  rw [densityLevel_eq'] at hk
  have h20 : (20 : ℝ) ≤ middle := by exact_mod_cast show 20 ≤ middle by unfold middle; omega
  have hlo : (middle : ℝ) ≤ 1000 + baseLevel := by unfold middle; push_cast; linarith
  have hS : ∀ s ∈ ({(middle : ℝ)} : Finset ℝ), s ∈ Icc (1/2:ℝ) k := by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨by linarith, hlo.trans (by exact_mod_cast show 1000 + baseLevel ≤ k by omega)⟩
  obtain ⟨M,b,-,-,ha⟩ := split_desk h hp st hS (show 0 < 1/8 by norm_num)
  let Q := M.raw Y 0 ∘ₗ post b
  have hz (s : ℝ) : 0 ≺₀g[metricH s] 1 := hLoc_valid.evValid.zero
  refine ⟨b,Q,ha.good,fun f => ?_,?_,fun f hf => ?_⟩
  · change M.raw Y 0 (post b _) = scroll p (M.raw Y 0 (post b f))
    rw [← Machine.raw_scroll ha.hp hy, post_scroll ha.good]
  · let l := 150 + baseLevel
    have hdrop := drop_ctrlH_C (c := c) (l := l) (k := l) (s := middle)
      (by unfold l middle; push_cast; linarith) (fun _ => le_rfl)
    suffices ⇑Q ≲g[(forceH c middle).op (ctrlC c l)] 1 from ev_const.mp this.mem
    rw [ev_fH.op_iff hdrop.tgt.evValid]
    intro f r hf
    simp only [one_mul]
    have hf' := (post_op ha.good _).gbound hf
    refine hdrop.gbound (((ha.run (ha.casting.enter hn (hz _)) m middle).raw_bound
      ((forceH_drop h20).gbound hf').mem hf' l).congr ?_)
    filter_upwards [he] with _ he
    rw [he]
    rfl
  · exact ev_const.mp (by
      filter_upwards [he, ha.low (Finset.mem_singleton_self _) hlo hn (hz _) (allowed _)
        (ev_const.mpr ⟨_, forceH_mono h20 hf⟩) (ev_const.mpr hf)] with _ he h
      rw [he, Machine.flaw_zero] at h
      exact h)

end

/-! ## Restoration

First tune a prescription to a *fixed* small error at all reachable
low levels, using its smoother error target. Then for the high weighted
slot that does not follow directly, absorb the low operator outright
using a slightly enlarged weight on coefficients.
-/

structure Loom extends Machine where
  b : Bank

abbrev Pre := Data → Force →ₗ[ℝ] Ctrl

namespace Loom
variable (L : Loom) (Y : SceneCard) (low : Force →ₗ[ℝ] Ctrl) (Δ : Changes)

def solve : Force →ₗ[ℝ] Ctrl :=
  low + (L.raw Y Δ ∘ₗ post L.b)

def charge (f : Force) : Force :=
  L.b.filter f - Y.op (low f)

def err (f : Force) : Force :=
  L.charge Y low f + L.flaw Y Δ (post L.b f)

lemma solve_apply (f : Force) :
    L.solve Y low Δ f = low f + L.raw Y Δ (post L.b f) := rfl

end Loom

local notation "base" => (1/2 : ℝ)
local notation "top₀" => (baseLevel + 30 : ℝ)

structure Ready (c : Mode) (k m : ℕ) (W : Theatre) (S : Finset ℝ) (ε : ℝ)
    (L : Loom) (U : Hy Pre) : Prop extends SplitDesk c k m W S (ε/2) L.toMachine L.b where
  pos : 0 < ε
  pre {d : Hy Data} {f : Hy Force} {r : Hy ℝ}
      (hf : f ≲g[forceH c base] r) (l : ℕ) : U d f ≲g[ctrlC c l] r
  accurate ⦃d : Hy Data⦄ (hd : W.near d) ⦃f : Hy Force⦄
      (hf : Ev (forceH c base f 1)) : Ev (forceH c top₀ (L.charge (W.castMap d 0) (U d) f) (ε/4))

open Damping

lemma ctrl_restore [SpaceHAPI] (c : Mode) (l : ℕ) (s : ℝ) :
    ∃ n, Drop (ctrlC c n) (ctrlH c l s) := by
  refine ⟨max l ⌈max 4 s + 1⌉₊, (drop_ctrlC_H (le_max_left 4 s)
    ((Nat.le_ceil _).trans ?_) (fun _ => le_max_left ..)).trans
      (ctrlH_drop (le_max_right ..))⟩
  exact_mod_cast le_max_right ..

variable {L : Loom} {r : Hy ℝ}

section
variable {U : Hy Pre}

namespace Ready
variable (h : Ready c k m W S ε L U)
include h

lemma pre_mem (hs : base ≤ s) (hf : Ev ((forceH c s).mem f)) (l : ℕ) :
    Ev ((ctrlC c l).mem (U d f)) := by
  exact (h.pre ((forceH_drop hs).gbound (ev_fH.iff.mpr ⟨hf,.refl _⟩)) l).mem

variable [SpaceHAPI]

lemma preH (hf : f ≲g[forceH c base] r) (l : ℕ) (t : ℝ) :
    U d f ≲g[ctrlH c l t] r :=
  let ⟨_,hd⟩ := ctrl_restore c l t
  hd.gbound (h.pre hf _)

variable [LowAPI] [DilationAPI]

lemma solve_bound (hr : Run c k W L.toMachine d j Δ m s)
    (hs : base ≤ s) (hm : Ev ((forceH c 20).mem f)) (hf : f ≲g[forceH c s] r)
    (l : ℕ) :
    L.solve (W.castMap d j) (U d) Δ f ≲g[ctrlH c l s] r := by
  simp only [Loom.solve_apply]
  exact ev_cH.add (h.preH ((forceH_drop hs).gbound hf) l s)
    (hr.raw_bound (hm.mono (post_op h.good 20).mem) ((post_op h.good s).gbound hf) l)

lemma err_eq (hr : Run c k W L.toMachine d j Δ m s)
    (hm : Ev ((forceH c 20).mem f)) :
    Ev (L.err (W.castMap d j) (U d) Δ f = f - (W.castMap d j).op (L.solve (W.castMap d j) (U d) Δ f) -
      L.surcharge (W.castMap d j) Δ (post L.b f)) := by
  filter_upwards [hr.layer.linear, h.pre_mem (d := d) (by norm_num) hm 8,
    hr.raw_C (hm.mono (post_op h.good 20).mem)] with _ ht h1 h2
  rw [Loom.solve_apply, ht.add h1 h2,
    Loom.err, Loom.charge, Machine.flaw_apply]
  have he : post L.b f = f - L.b.filter f := rfl
  rw [he]; abel

lemma err_smul (hr : Run c k W L.toMachine d j Δ m s)
    (hm : Ev ((forceH c 20).mem f)) (v : Hy ℝ) :
    Ev (L.err (W.castMap d j) (U d) Δ (v • f) = v • L.err (W.castMap d j) (U d) Δ f) := by
  filter_upwards [hr.layer.linear, h.pre_mem (d := d) (by norm_num) hm 8,
    hr.flaw_smul (hm.mono (post_op h.good 20).mem) v] with _ ht h1 h2
  simp only [Loom.err, map_smul, h2, Loom.charge,
    ht.smul _ h1, smul_add, smul_sub]

end Ready

lemma modest (hs : s ≤ top₀) : s ≤ 1000 + baseLevel := by linarith

lemma Casting.plays (h : Casting c k W) (hd : W.near d) (hj : j ≺₀g[metricH (max baseLevel s)] 1) :
    W.plays d j :=
  h.enter hd ((hLoc_drop (add_le_add_left (le_max_left ..) 1)).gbound hj)

namespace Ready
variable (h : Ready c k m W S ε L U)
include h
variable [SpaceHAPI]

lemma pre_mix (hf : f ≲g[forceH c base] 1) (hδ : δ ≲ 1)
    (a s : ℝ) (l : ℕ) :
    U d f ≲g[ctrlMix c l δ a s] 1 := by
  refine ctrl_iff.mpr ⟨h.preH hf _ _,?_⟩
  simpa using ev_cH.smul (Budget.bound_base.mpr hδ) (h.preH (d := d) hf l s)

lemma low_unit
    (hs : s ∈ S) (hl : s ≤ top₀)
    (hd : W.near d) (hj : j ≺₀g[metricH (max baseLevel s)] 1)
    (hp : Allowed L.cfg m s (W.castMap d j) Δ)
    (hm : Ev ((forceH c 20).mem f)) (hf : Ev (forceH c s f 1)) :
    Ev (forceH c s (L.err (W.castMap d j) (U d) Δ f) ε) := by
  have hl' := modest hl
  have hc := h.casting.tier (h.casting.plays hd hj) hl' hj.bound
  have h0 := hf.mono (forceH_mono (h.levels s hs).1)
  have hj' : 0 - j ≺₀g[hMix 1 20 (max 20 s)] 1 := by
    have hb := twenty_base.trans (le_max_left (baseLevel : ℝ) s)
    simp only [zero_sub,hMix_iff,one_smul]
    constructor <;> refine (hLoc_drop ?_).gbound (hLoc_valid.evValid.neg hj)
    · linarith
    · exact (max_le hb (le_max_right ..)).trans (by linarith)
  have h1 := (force_iff.mp (hc.op_diff hj'
    (h.pre_mix (d := d) (GBound.of_ball h0) hc.small _ _ _))).2
  simp only [one_smul] at h1
  have he := h.pos
  filter_upwards [h.accurate hd h0, h.low hs hl' hd hj hp hm hf,
    ev_fH.little_one.mp h1 (ε/4) (by positivity)] with _ ha hb ht
  have hc : forceH c s (L.charge (W.castMap d j) (U d) f) (ε/4+ε/4) := by
    simpa only [Loom.charge, sub_add_sub_cancel] using forceH_valid.add
      (forceH_mono hl ha) (forceH_mono (le_max_right ..) ht)
  exact forceH_valid.mono (forceH_valid.add hc hb) (by linarith)

end Ready

private lemma tiny_loc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy (V 4 → E)}
    (hl : x ≺₀g[hLoc a] 1) (hu : x ≲g[hLoc s] 1) : x ≺₀g[hLoc (s-1)] 1 := by
  by_cases h : s - 1 ≤ a
  · exact (hLoc_drop h).gbound hl
  let θ := (s - 1 - a)/(s - a)
  have hp : 0 < s - a := by linarith
  have hθ : θ ∈ Ioo 0 1 := ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by linarith)⟩
  have he : (1-θ)*a + θ*s = s-1 := by unfold θ; field_simp; ring
  simpa only [he, abs_one, Real.one_rpow, mul_one] using hl.loc_interp hu hθ

lemma tiny_force (hl : f ≺₀g[forceH c a] 1) (hu : f ≲g[forceH c s] 1) :
    f ≺₀g[forceH c (s-1)] 1 := by
  rw [forceH_iff] at hl hu ⊢
  exact ⟨tiny_loc hl.1 hu.1,hl.2.1,tiny_loc hl.2.2 hu.2.2⟩

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Hy (Gauge E)} {x : Hy E}
  {σ : Hy ℝ}

private lemma scale_small (hp : EvValid p) (hx : σ • x ≲g[p] 1)
    (hδ : δ ≺ σ) (hn : Ev (σ ≠ 0)) :
    δ • x ≺₀g[p] 1 := by
  have hy : x ≲g[p] σ⁻¹ := by
    have hw := hp.smul (Budget.Bound.refl σ⁻¹) hx
    simp only [mul_one] at hw
    exact hw.congr (hn.mono fun h => inv_smul_smul₀ h x)
  exact (hp.smul_left (Budget.strict_base.mpr hδ).little hy).trans
    (.of_ev_eq (hn.mono mul_inv_cancel₀))

end

lemma force_sep : (forceH c s).Separated :=
  fun _ hx => Prod.ext (loc_separated _ hx.1) (loc_separated _ hx.2.2)

lemma forceMix_mem {δ : ℝ} (hδ : 0 < δ) (hs : 20 ≤ s)
    {f : Force} {r : ℝ} (hf : forceMix c δ a s f r) :
    (forceH c 20).mem f :=
  inv_smul_smul₀ hδ.ne' f ▸
    forceH_valid.smul_mem δ⁻¹ ⟨_, forceH_mono hs hf.2⟩

namespace Ready
variable (h : Ready c k m W S ε L U)
include h
variable [SpaceHAPI] [DilationAPI] [LowAPI] {σ : Hy ℝ}

lemma high_unit (hs : s ∈ S)
    (hc : Tier c k W d j σ t s) (hδ : δ ≺ σ)
    (hp : Allowed L.cfg m s (W.castMap d j) Δ)
    (hm : Ev ((forceH c 20).mem f)) (hf : f ≲g[forceH c base] 1)
    (hg : Ev (forceH c s (δ • f) 1))
    (hl : LowSpend c σ (δ • f)) :
    Ev (forceH c s (δ • L.err (W.castMap d j) (U d) Δ f) ε) := by
  have h1 := (filter_op h.good _ s).gbound hf
  have h2 := (force_iff.mp (hc.op_bound (h.pre_mix (d := d) hf hc.small _ _ _))).2
  have hδ1 := (Budget.strict_base.mpr (hδ.trans_bound hc.small)).little
  have hw : δ • f ≺₀g[forceH c base] 1 := by simpa using ev_fH.smul_left hδ1 hf
  have he : δ • L.charge (W.castMap d j) (U d) f ≺₀g[forceH c s] 1 := by
    simp only [Loom.charge, smul_sub]
    exact ev_fH.sub (by simpa using ev_fH.smul_left hδ1 h1) (scale_small ev_fH h2 hδ hc.nz)
  have hr := hp.run h.toDesk hc.plays
  filter_upwards [h.high hs hc hp hg (tiny_force hw (GBound.of_ball hg)) hl,
    ev_fH.little_one.mp he _ (half_pos h.pos),
    hr.flaw_smul (hm.mono (post_op h.good 20).mem) δ] with _ ha hb he
  rw [map_smul, he] at ha
  rw [Loom.err, smul_add]
  simpa using forceH_valid.add hb ha

private lemma scale_up {q : Hy (Gauge Force)}
    (hr : Run c k W L.toMachine d j Δ m s) (hq : EvValid q)
    (hsep : Ev q.Separated)
    (hm : Ev ((forceH c 20).mem f)) (hf : Ev (q f r))
    (hb : ∀ g : Hy Force, Ev ((forceH c 20).mem g) → Ev (q g 1) →
      Ev (q (L.err (W.castMap d j) (U d) Δ g) ε)) :
    Ev (q (L.err (W.castMap d j) (U d) Δ f) (ε * r)) := by
  have hm' : Ev ((forceH c 20).mem (r⁻¹ • f)) := hm.mono (forceH_valid.smul_mem _)
  have hb' := hb _ hm' (filter_all _ => (normal_form ¡hq.ev ¡hsep ¡hf).1)
  filter_upwards [hq.ev,hsep,hf,hb',h.err_smul hr hm' r] with _ hv hs hf hb he
  rw [(normal_form hv hs hf).2] at he
  rw [he,mul_comm ε]
  simpa only [abs_of_nonneg (hv.nonneg hf)] using hv.smul r hb

lemma contract_low
    (hs : s ∈ S) (hl : s ≤ top₀)
    (hd : W.near d) (hj : j ≺₀g[metricH (max baseLevel s)] 1)
    (hp : Allowed L.cfg m s (W.castMap d j) Δ)
    (hm : Ev ((forceH c 20).mem f)) (hf : Ev (forceH c s f r)) :
    Ev (forceH c s (L.err (W.castMap d j) (U d) Δ f) (ε*r)) :=
  h.scale_up (hp.run h.toDesk (h.casting.plays hd hj)) ev_fH (ev_const.mpr force_sep) hm hf
    fun _ => h.low_unit hs hl hd hj hp

lemma contract
    (ha : a ∈ S) (hl : a ≤ top₀)
    (hs : s ∈ S)
    (hd : W.near d) (hj : j ≺₀g[metricH (max baseLevel a)] 1)
    (hc : Tier c k W d j σ t s)
    (hpay : 1 ≲ σ ∨ 20 ≤ a)
    (hδ : δ ≺ σ) (hδ' : Ev (0 < δ))
    (hp : Allowed L.cfg m a (W.castMap d j) Δ) (hq : Allowed L.cfg m s (W.castMap d j) Δ)
    (hf : Ev (forceMix c δ a s f r)) :
    Ev (forceMix c δ a s (L.err (W.castMap d j) (U d) Δ f) (ε*r)) := by
  have hs20 := hc.at_least
  have hm := filter_all _ => forceMix_mem ¡hδ' hs20 ¡hf
  refine h.scale_up (hq.run h.toDesk hc.plays) ev_force ?_ hm hf ?_
  · exact hf.mono fun _ _ hx => force_sep hx.1
  intro g hm hg
  have hl' := h.low_unit ha hl hd hj hp hm (hg.mono And.left)
  have hg' := GBound.of_ball (b := ℬ) (hg.mono And.left)
  have hh : LowSpend c σ (δ • g) := by
    rcases hpay with h1|h20
    · exact .inl h1
    · exact .inr (by simpa using ev_fH.smul_left (Budget.strict_base.mpr hδ).little
                        ((forceH_drop h20).gbound hg'))
  have hu := h.high_unit hs hc hδ hq hm
    ((forceH_drop (h.levels a ha).1).gbound hg') (hg.mono And.right) hh
  exact ev_and.mpr ⟨hl',hu⟩

lemma lip_Q [ParaAPI] {j' : Hy Tensor} {η : Hy ℝ}
    (hd : W.near d)
    (hj : j ≺₀g[metricH baseLevel] 1) (hj' : j' ≺₀g[metricH baseLevel] 1)
    (he : j - j' ≲g[metricH baseLevel] η)
    (hs : 20 ≤ s) (hf : f ≲g[forceH c (s+1)] r) (l : ℕ) :
    L.solve (W.castMap d j) (U d) 0 f - L.solve (W.castMap d j') (U d) 0 f ≲g[ctrlH c l s] η * r := by
  simp only [Loom.solve_apply,add_sub_add_left_eq_sub]
  have hr := h.run (h.casting.enter hd hj) m s
  have hr' := h.run (h.casting.enter hd hj') m s
  have hf' := (post_op h.good _).gbound hf
  have hl := (hr.lip hr' (b := |η|) (by
      simp only [sub_self]; exact dataC_solid.valid.evValid.zero)
    (he.trans_base (.of_abs_le (filter_all _ => by simp)))
    (filter_all _ => fun _ => by simp only [sub_self]; exact Small.zero (abs_nonneg _))
    ((forceH_drop (by linarith)).gbound hf').mem hf').2.2.2 l
  exact hl.trans_base (.of_abs_le (filter_all _ => by simp only [abs_mul, abs_abs, le_refl]))

end Ready

end

/-! ## Unperturbed patches -/

structure HouseReady (c : Mode) (p k m : ℕ) (K : Set Data) (S : Finset ℝ) (ε : ℝ)
    (L : Loom) (U : Pre) : Prop extends Ready c k m (house c p k K) S ε L U where
  setup : Setup c p k K
  pres : ∃ v, Prescription c p k K L.b base v U

lemma ordinary_zero (d : Data) : (ordinary d 0).op = linOp d := by
  change modOp d 0 = _
  funext x
  rw [modOp_zero_metric]

theorem ready [QuantAPI] [DilationAPI] [ParaAPI] [MoserAPI] [TorBoxAPI] [SpaceHAPI]
    [TransferAPI] [Gas.StabilityAPI] [Gas.SmoothingAPI] [Gravity.API]
    [SignSymbolAPI] [SignCompareAPI] [EgAPI] [SharpAPI] [HamAPI] [Cap.HighAPI] [LowAPI]
    (h : Setup c p k K) (hm : 1001 ≤ m)
    (hn : ∀ u ∈ K, (dataC c (m+3)).mem u) (st : Stencil 4)
    (hS : ∀ s ∈ S, s ∈ Icc (1/2:ℝ) k) (he : 0 < ε) :
    ∃ (L : Loom) (U : Pre), L.cfg.stencil = st ∧ HouseReady c p k m K S ε L U := by
  have sh := put_on h hm hn
  have passes (d : Data) (hd : d ∈ K) : HighPass c p d := by
    have r := high_pass (Y := ordinary d 0) sh (h.near (d := d) (ev_const.mpr hd)) (.of_forall rfl)
      (aligned_loops (h.loops hd) .zero)
    rw [ordinary_zero] at r
    exact r
  obtain ⟨P,hp⟩ := Cap.HighAPI.pipe_cut h.hα
  obtain ⟨M,b,hst,-,hs⟩ := split_desk sh hp st hS (half_pos he)
  have hd : Drop (forceC c (50 + baseLevel)) (forceH c top₀) :=
    drop_forceC_H (by linarith) (by push_cast; linarith)
  obtain ⟨C,hC,hb⟩ := hd.bound
  obtain ⟨R,hR⟩ := low h passes hs.good base
    (show 0 < ε/4/C by positivity)
  refine ⟨⟨M,b⟩,R,hst,⟨hs,he,?_,?_⟩,h,⟨_,hR⟩⟩
  · intro d f r hf l
    obtain ⟨D,_,hp⟩ := hR.bound l
    have h1 : ⇑(R d) ≲g[(forceH c base).op (ctrlC c l)] 1 :=
      (GBound.of_ball (filter_all _ => hp d)).trans_base (.const D)
    simpa only [one_mul] using h1.apply hf
  intro d hd f hf
  filter_upwards [hR.error hd, hf] with _ h hf
  simp only [Loom.charge, ordinary_zero]
  rw [← mul_div_cancel₀ (ε / 4) hC.ne']
  exact hb _ _ (h f hf)

section
variable {U : Pre}

abbrev Loom.Q (L : Loom) (U : Pre) : Parametrix := fun d j => L.solve (ordinary d j) (U d) 0

namespace HouseReady

variable (h : HouseReady c p k m K S ε L U)
include h

section
variable [SpaceHAPI]

private lemma pre_smooth (hs : base ≤ s) (n l : ℕ) (t : ℝ)
    {x} (hx : (rawInput c k s).mem x) :
    (rawInput c k s).SmoothNear (ctrlH c l t) n (fun x => U x.1.1 x.2) x := by
  obtain ⟨u,hd⟩ := ctrl_restore c l t
  let P := (LinearMap.fst ℝ Data Tensor).prodMap (LinearMap.id (M := Force))
  have hop : BoundOp (rawInput c k s) ((dataC c 0).prod (forceH c base)) P :=
    ((BoundOp.fst dataC_solid.valid hLoc_valid).post (dataC_drop (Nat.zero_le _))).prod
      (BoundOp.of_drop (forceH_drop hs))
  change (rawInput c k s).SmoothNear _ n ((fun y => U y.1 y.2) ∘ P) x
  refine Gauge.SmoothNear.pre (f := fun y => U y.1 y.2)
    P (.change_tgt ?_ hd.tgt hd.op) hop.src hx hop.op
  obtain ⟨_,hp⟩ := h.pres
  refine ⟨hop.tgt,hd.src,hop.mem hx,fun M => ?_⟩
  obtain ⟨C,_,hb⟩ := hp.boxes u n M
  refine ⟨1,one_pos,C*M,fun b hn y _ hy => ?_⟩
  rw [Gauge.box_prod_iff] at hy
  exact hb hn hy.1 hy.2

lemma smooth [QuantAPI] [SignCompareAPI] [SignSymbolAPI] [EgAPI]
    [DilationAPI] [LowAPI]
    (hd : NearData c p k K d) (hj : j ≺₀g[metricH baseLevel] 1)
    (hs : 20 ≤ s) (n l : ℕ)
    (hf : Ev ((forceH c (s+n)).mem f)) :
    Ev ((rawInput c k (s+n)).SmoothNear (ctrlH c l s) n
      (fun x => L.Q U x.1.1 x.1.2 x.2) ((d,j),f)) := by
  let P := (LinearMap.id (M := Data × Tensor)).prodMap (post L.b)
  have hb := post_op h.good (s+n)
  have hop : BoundOp (rawInput c k (s+n)) (rawInput c k (s+n)) P :=
    (BoundOp.of_drop (.refl (dataC_solid.valid.prod hLoc_valid))).prod hb
  filter_upwards [h.toDesk.smooth h.setup hd hj hs n hf l,
    h.toDesk.smooth h.setup hd hj hs n (hf.mono hb.mem) l] with _ h1 h2
  exact (h.pre_smooth (by linarith) n l s h1.mem).add
    (Gauge.SmoothNear.pre P h2 hop.src h1.mem hop.op)

end

lemma pre_shift (i : ℤ) (d : Data) (f : Force) :
    U (scroll (i*p) d) (scroll (i*p) f) = scroll (i*p) (U d f) := by
  obtain ⟨_,hp⟩ := h.pres
  induction i using Int.induction_on with
  | zero => simp only [zero_mul, scroll_zero]
  | succ i ih =>
    rw [add_comm _ 1, add_mul, one_mul, scroll_add, scroll_add, scroll_add,
      hp.shift, ih]
  | pred i ih =>
    suffices ∀ x y : Ctrl, scroll p x = scroll p y → x = y by
      apply this
      rw [← hp.shift, ← scroll_add, ← scroll_add, ← scroll_add,
        ← one_add_mul, add_comm 1, sub_add_cancel, ih]
    intro x y h
    simpa only [← scroll_add, neg_add_cancel, scroll_zero]
      using congrArg (scroll (-(p:ℤ))) h

lemma shift (i : ℤ) (d : Data) (j : Tensor) (f : Force) :
    L.Q U (scroll (i*p) d) (scroll (i*p) j) (scroll (i*p) f) =
      scroll (i*p) (L.Q U d j f) := by
  rw [Loom.Q,Loom.Q,Loom.solve_apply,Loom.solve_apply,h.pre_shift,map_add,
    ← post_scroll h.good,Machine.raw_scroll h.hp (aligned_ordinary _ _ _)]

variable [SpaceHAPI] [DilationAPI] [LowAPI]

lemma Q_err (hf : Field c p k K d j) (hm : Ev ((forceH c 20).mem f)) :
    Ev ((L.Q U).err d j f = L.err (ordinary d j) (U d) 0 f) := by
  filter_upwards [h.err_eq (h.run hf m 20) hm] with _ he
  rw [he,Machine.surcharge_zero,sub_zero]
  rfl

variable [MoserAPI] [ParaAPI] [TorBoxAPI] [Gas.SmoothingAPI]
  [TransferAPI] [Gas.StabilityAPI] [QuantAPI] [SignCompareAPI] [SignSymbolAPI] [EgAPI]
  [Gravity.API]

lemma macro_law (T : Finset ℝ) (hS : ∀ s ∈ T, s ∈ Icc base k → s ∈ S) :
    ParametrixLaw c p k K T ε (L.Q U) where
  shift := h.shift
  bound_low hd hj l _ hs _ hm _ hf :=
    h.solve_bound (h.run ⟨ambient_of hd,hj⟩ m _) hs hm hf l
  lip hd hj hj' he l _ hs _ _ hf := h.lip_Q hd hj hj' he hs hf l
  smooth hd hj l D _ hs := ev_forall.mpr fun _ => ev_imp.mpr (h.smooth hd hj hs D l)
  contract_low hd _ hs hl := by
    have hk := h.setup.hk
    rw [densityLevel_eq'] at hk
    have hlow : top₀ ≤ k := by exact_mod_cast show baseLevel + 30 ≤ k by omega
    have hs' := hS _ hs ⟨hl.1,hl.2.trans hlow⟩
    have hz (v : ℝ) : 0 ≺₀g[metricH v] 1 := hLoc_valid.evValid.zero
    refine ev_forall.mpr fun f => ev_imp.mpr fun hm => ev_forall.mpr fun _ => ev_imp.mpr fun hf => ?_
    filter_upwards [h.contract_low hs' hl.2 hd (hz _) (allowed _) hm hf,
      h.Q_err ⟨ambient_of hd,hz _⟩ hm] with _ hf he
    rwa [he]
  contract {d δ a s} hw ha hs {j} hj := by
    have h20 := twenty_base.trans hw.low.1
    have ha0 : base ≤ a := by linarith
    have ha' := hS a ha ⟨ha0,hw.high.1.trans hw.high.2⟩
    have hs' := hS s hs ⟨ha0.trans hw.high.1,hw.high.2⟩
    obtain ⟨σ,hδ,hc⟩ := hw.enlarge h.setup hj
    have hj' : j ≺₀g[metricH (max baseLevel a)] 1 := by
      rw [max_eq_right hw.low.1]
      exact (hMix_iff.mp hj).1
    refine ev_forall.mpr fun f => ev_forall.mpr fun _ => ev_imp.mpr fun hf => ?_
    have hb := h.contract ha' hw.low.2 hs' hw.near hj' hc.tier (.inr h20) hδ hw.pos
      (allowed _) (allowed _) hf
    have hm := filter_all _ => forceMix_mem ¡hw.pos (h20.trans hw.high.1) ¡hf
    filter_upwards [hb,h.Q_err hc.toField hm] with _ hb he
    rwa [he]

end HouseReady

theorem macroAPI [QuantAPI] [DilationAPI] [ParaAPI] [MoserAPI] [TorBoxAPI] [SpaceHAPI]
    [TransferAPI] [Gas.StabilityAPI] [Gas.SmoothingAPI] [Gravity.API]
    [SignStaticAPI] [EgAPI] [SharpAPI] [HamAPI] [Cap.HighAPI] [LowAPI] :
    MacroAPI where
  mod_bound h _ _ _ _ hw _ hj _ _ hx := (hw.fair h hj).mod_bound hx
  mod_lip h _ _ _ _ hw _ _ _ hj hj' he _ _ hx :=
    (hw.fair h hj).mod_lip (hw.fair h hj')
      (hMix_iff.mpr ⟨(hLoc_drop (by linarith)).gbound (hMix_iff.mp he).1,
        (hLoc_drop (by linarith)).gbound (hMix_iff.mp he).2⟩) hx
  parametrix {c p k K} h T _ he := by
    classical
    obtain ⟨st,_⟩ := Stencil.exists_narrow 4 one_pos
    let S := T.filter fun s => s ∈ Icc base k
    have hS : ∀ s ∈ S, s ∈ Icc base k := fun _ hs => (Finset.mem_filter.mp hs).2
    obtain ⟨L,U,-,hr⟩ := ready h le_rfl (fun _ hu =>
      (dataC_drop (by have := h.le_baseReg; omega)).mem (h.mem hu)) st hS he
    exact ⟨_, hr.macro_law T fun _ hs hl => Finset.mem_filter.mpr ⟨hs,hl⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.High.macroAPI

/-! ## Parametrix kit for stationary points

Now both backgrounds range over a compact stationary family in the
high regularity norm. Take a positive infinitesimal as threshold for
testing changes and an unlimited positive cost allowance. Forcing
estimates and contractions are simultaneous over finitely many levels.
By transfer we get the full kit with standard parameters.
-/

namespace Loom
variable (L : Loom)

/-- To present in kit form with pipe acting on original input,
subtract this from the low part. It's independent of parameters
and smooths arbitrarily. -/
def rebate : Force →ₗ[ℝ] Ctrl :=
  inject ∘ₗ LinearMap.prod 0 (L.pipe ∘ₗ LinearMap.snd ..) ∘ₗ L.b.filter

lemma rebate_apply (f : Force) :
    L.rebate f = inject (0,L.pipe (L.b.filter f).2) := rfl

variable (U : Pre) (line : Data → SceneCard)

def kit (τ C : ℝ) : Kit where
  cfg := L.cfg
  pipe := L.pipe
  low d := U d - L.rebate
  z d Δ := L.tile (line d) Δ ∘ₗ post L.b
  τ := τ
  C := C

lemma kit_low (τ C : ℝ) (d : Data) (f : Force) :
    (L.kit U line τ C).low d f = U d f - L.rebate f := rfl

lemma kit_full (τ C : ℝ) (d : Data) (Δ : Changes) (f : Force) :
    (L.kit U line τ C).full d Δ f = L.solve (line d) (U d) Δ f := by
  rw [Kit.full_apply, kit_low, solve_apply, Machine.raw_apply, contribution_apply]
  rw [sub_add_eq_add_sub, add_sub_assoc, rebate_apply, ← map_sub]
  congr 2
  apply Prod.ext
  · rw [Prod.fst_sub, sub_zero]
    rfl
  · exact (map_sub L.pipe _ _).symm

lemma kit_lz (τ C : ℝ) (d : Data) (Δ : Changes) (f : Force) :
    (L.kit U (fun d => ordinary d 0) τ C).lz d Δ f = L.warped (ordinary d 0) Δ (post L.b f) := by
  funext i
  rw [Machine.warped_apply]; rfl

end Loom

namespace HouseReady

variable (h : HouseReady c p k m K S ε L U)
include h

lemma loops_low (τ C : ℝ) {n : ℕ} (hn : p ∣ n)
    {d : Data} {f : Force} (hd : Loops n d) (hf : Loops n f) :
    Loops n ((L.kit U (fun d => ordinary d 0) τ C).low d f) := by
  rw [Loom.kit_low]
  apply Loops.sub
  · obtain ⟨i,rfl⟩ := hn
    have he := h.pre_shift i d f
    rw [mul_comm, ← Nat.cast_mul, hd.eq, hf.eq] at he
    exact he.symm
  · rw [Loom.rebate_apply]
    have hl : Loops n (L.b.filter f) := by rw [Loops, h.good.scroll_filter, hf.eq]
    refine .prod (.prod .zero .zero) (.prod ?_ .zero)
    rw [Loops, ← h.hp.scroll_eq, hl.snd.eq]

lemma loops_z (τ C : ℝ) {n : ℕ}
    {d : Data} (hd : Loops n d) {Δ : Changes} (hΔ : Function.Periodic Δ (n : ℤ))
    {f : Force} (hf : Loops n f) :
    Function.Periodic ((L.kit U (fun d => ordinary d 0) τ C).z d Δ f) (n : ℤ) :=
  have hx : Loops n (post L.b f) := by rw [Loops, post_scroll h.good, hf.eq]
  Machine.tile_loops h.hp (aligned_loops hd .zero) hΔ hx

variable {d' : Hy Data} {u : Hy ℝ}

lemma pre_lip (hs : base ≤ s) (hf : f ≲g[forceH c s] r)
    (hd : d - d' ≲g[dataC c (3000+k)] u) (l : ℕ) :
    U d f - U d' f ≲g[ctrlC c l] (u*r) := by
  obtain ⟨_,hp⟩ := h.pres
  obtain ⟨C,_,hl⟩ := hp.lip l
  obtain ⟨D,_,hx⟩ := dataC_solid.valid.evValid.bound_iff.mp
    ((dataC_drop (Nat.zero_le _)).gbound hd)
  have h1 : ⇑(U d - U d') ≲g[(forceH c base).op (ctrlC c l)] u :=
    (GBound.of_ball (filter_all _ => hl ¡hx)).trans_base
      (.const_mul _ (.const_mul _ (.of_abs_le (filter_all _ => by simp))))
  exact h1.apply ((forceH_drop hs).gbound hf)

end HouseReady

end

/-- Extra readiness required of a kit; testing takes place at
infinitesimal threshold with infinite cost allowance. The operator
can differ from the raw system; we allow an additive discrepancy
of order one on the patches, fixed independently of the parameters.
Changes must pass the criterion also for the adjusted page (at a
possibly higher infinitesimal threshold). -/
structure Trial (op : Data → Ctrl → Force) (c : Mode) (p k m : ℕ)
    (K : Set Data) (W : Theatre) (S : Finset ℝ) (ε : ℝ)
    (L : Loom) (U : Hy Pre) (τ C : Hy ℝ) : Prop extends Ready c k m W S ε L U where
  many : 1000000 ≤ k
  includes : (20:ℝ) ∈ S
  small : τ ≺ 1
  threshold : Ev (0 < τ)
  huge (x : ℝ) : Ev (x < C)
  near {d : Hy Data} : Ev (d ∈ K) → W.near d
  fair {s : ℝ} (hs : s ∈ S) {d : Hy Data} (hd : Ev (d ∈ K)) :
    Tier c k W d 0 1 20 (max 20 s)
  pre_lip {s : ℝ} {d d' : Hy Data} {u r : Hy ℝ} {f : Hy Force}
    (hs : base ≤ s) (hf : f ≲g[forceH c s] r)
    (hd : d - d' ≲g[dataC c (3000+k)] u) (l : ℕ) :
    U d f - U d' f ≲g[ctrlC c l] (u*r)
  allowed {s : ℝ} (hs : s ∈ S) {d : Hy Data} (hd : Ev (d ∈ K)) {Δ : Hy Changes}
    (hp : Ev ((L.kit U (fun d => W.castMap d 0) τ C).Pass d Δ m S)) :
    Allowed L.cfg m s (W.castMap d 0) Δ
  eq {d : Hy Data} (hd : Ev (d ∈ K)) : Ev ((W.castMap d 0).op = op d)
  gap {s : ℝ} : s ∈ S →
    ∃ D : Hy (Tiles →ₗ[ℝ] Tiles),
      Ev (∀ d ∈ K, ∀ Δ f,
        (L.kit U (fun d => W.castMap d 0) τ C).lz d Δ f =
          L.warped (W.castMap d 0) Δ (post L.b f) + D (L.tile (W.castMap d 0) Δ (post L.b f))) ∧
      ∀ ⦃z : Hy Tiles⦄ ⦃r : Hy ℝ⦄, z ≲g[tilesH (s+1)] r → D z ≲g[tilesH s] r
  loops_low : Ev (∀ n, p ∣ n → ∀ d, Loops n d → ∀ f, Loops n f →
    Loops n ((L.kit U (fun d => W.castMap d 0) τ C).low d f))
  loops_z : Ev (∀ n, p ∣ n → ∀ d, Loops n d → ∀ Δ, Function.Periodic Δ (n : ℤ) →
    ∀ f, Loops n f →
    Function.Periodic ((L.kit U (fun d => W.castMap d 0) τ C).z d Δ f) (n : ℤ))

private lemma ev_levels {P : Hy (ℝ → Prop)} (h : ∀ s ∈ S, Ev (P s)) :
    Ev (∀ s ∈ S, P s) :=
  (eventually_all_finite S.finite_toSet).mpr h

namespace Trial

variable {U : Hy Pre} {op : Data → Ctrl → Force}
variable {τ C : Hy ℝ} (h : Trial op c p k m K W S ε L U τ C)
include h
local notation "Q" => L.kit U (fun d => W.castMap d 0) τ C

private lemma pay {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} {x : Hy E} (hp : p.Valid)
    (hr : Ev (0 ≤ r)) (hx : x ≲g[p] r) : Ev (p x (C*r)) := by
  obtain ⟨D,_,hx⟩ := hp.evValid.bound_iff.mp hx
  filter_upwards [hx,hr,h.huge D] with _ hx hr hD
  rw [abs_of_nonneg hr] at hx
  exact hp.mono hx (by gcongr)

lemma rebate_bound [SpaceHAPI] [LowAPI] (hf : f ≲g[forceH c s] r) (l : ℕ) :
    L.rebate f ≲g[ctrlC c l] r := by
  let t : ℝ := l + 5
  have hd : Drop (ctrlH c l t) (ctrlC c l) :=
    drop_ctrlH_C (by unfold t; linarith) (fun _ => le_rfl)
  simp only [Loom.rebate_apply]
  refine hd.gbound (inject_op.gbound ?_)
  rw [hLoc_valid.evValid.prod_iff (capG_valid hLoc_valid).evValid]
  exact ⟨hLoc_valid.evValid.zero,(rhs_op h.hp t).gbound ((filter_op h.good s t).gbound hf)⟩

lemma lip_low (l : ℕ) :
    Ev (∀ s ∈ S, ∀ d d' u, dataC c (3000+k) (d - d') u →
      ∀ f r, forceH c s f r →
        ctrlC c l ((Q).low d f - (Q).low d' f) (C*u*r)) := by
  refine ev_levels fun s hs => ?_
  simp only [ev_forall, ev_imp, mul_assoc, Loom.kit_low, sub_sub_sub_cancel_right]
  intro d d' u hd f r hf
  exact h.pay ctrlC_solid.valid
    (filter_all _ => mul_nonneg (dataC_solid.valid.nonneg ¡hd) (forceH_valid.nonneg ¡hf))
    (h.pre_lip (h.levels s hs).1 (GBound.of_ball hf) (GBound.of_ball hd) l)

variable [LowAPI] [SpaceHAPI]

lemma bound_low (l : ℕ) :
    Ev (∀ s ∈ S, ∀ d f r, forceH c s f r → ctrlC c l ((Q).low d f) (C*r)) := by
  refine ev_levels fun s hs => ?_
  simp only [ev_forall, ev_imp, Loom.kit_low]
  intro d f r hf
  have hx := GBound.of_ball (b := ℬ) hf
  exact h.pay ctrlC_solid.valid (hf.mono fun hf => forceH_valid.nonneg hf)
    (ctrlC_solid.valid.evValid.sub
      (h.pre ((forceH_drop (h.levels s hs).1).gbound hx) l)
      (h.rebate_bound hx l))

variable [DilationAPI]

omit [LowAPI] [SpaceHAPI] [DilationAPI] in
lemma stat_run (hs : s ∈ S) (hd : Ev (d ∈ K)) (hp : Ev ((Q).Pass d Δ m S)) :
    Run c k W L.toMachine d 0 Δ m s :=
  (h.allowed hs hd hp).run h.toDesk (h.fair hs hd).plays

lemma crop :
    Ev (∀ d ∈ K, ∀ Δ, (Q).Pass d Δ m S → ∀ f, (forceH c 20).mem f →
      ∀ i, Cropped L.cfg.w ((Q).z d Δ f i)) := by
  refine ev_forall.mpr fun d => ev_imp.mpr fun hd =>
    ev_forall.mpr fun Δ => ev_imp.mpr fun hp =>
    ev_forall.mpr fun f => ev_imp.mpr fun hm => ?_
  exact (h.stat_run h.includes hd hp).cropped (hm.mono (post_op h.good 20).mem)

lemma bound [ParaAPI] (l : ℕ) :
    Ev (∀ s ∈ S, ∀ d ∈ K, ∀ Δ, (Q).Pass d Δ m S →
      ∀ f, (forceH c 20).mem f → ∀ r, forceH c s f r →
        tilesH (s+1) ((Q).z d Δ f) (C*r) ∧
        tilesH s ((Q).lz d Δ f) (C*r) ∧
        ctrlH c l s ((Q).full d Δ f) (C*r)) := by
  refine ev_levels fun s hs => ?_
  simp only [ev_forall, ev_imp, ev_and, Loom.kit_full]
  intro d hd Δ hp f hm r hf
  have hr := h.stat_run hs hd hp
  have hn : Ev (0 ≤ r) := hf.mono fun hf => forceH_valid.nonneg hf
  have hx := GBound.of_ball (b := ℬ) hf
  have hx' := (post_op h.good s).gbound hx
  have hz := (hr.bounds hx').1
  refine ⟨h.pay tilesH_valid hn hz, h.pay tilesH_valid hn ?_,
    h.pay ctrlH_valid hn (h.solve_bound hr (h.levels s hs).1 hm hx l)⟩
  obtain ⟨_,eg,bg⟩ := h.gap hs
  exact (ev_tH.add (hr.warped_bound hx') (bg hz)).congr
    (filter_all _ => ((¡eg) d ¡hd Δ f).symm)

lemma lip [ParaAPI] (l : ℕ) :
    Ev (∀ s ∈ S, ∀ d ∈ K, ∀ d' ∈ K, ∀ Δ Δ',
      (Q).Pass d Δ m S → (Q).Pass d' Δ' m S →
      ∀ u, dataC c (3000+k) (d - d') u →
      (∀ i, Small s u (Δ i - Δ' i)) →
      ∀ f, (forceH c 20).mem f → ∀ r, forceH c (s+1) f r →
        tilesH (s+1) ((Q).z d Δ f - (Q).z d' Δ' f) (C*u*r) ∧
        tilesH s ((Q).lz d Δ f - (Q).lz d' Δ' f) (C*u*r) ∧
        ctrlH c l s ((Q).full d Δ f - (Q).full d' Δ' f) (C*u*r)) := by
  refine ev_levels fun s hs => ?_
  simp only [ev_forall, ev_imp, ev_and, mul_assoc, Loom.kit_full, Loom.solve_apply]
  intro d hd d' hd' Δ Δ' hp hp' u he hΔ f hm r hf
  have hu : Ev (0 ≤ u*r) :=
    filter_all _ => mul_nonneg (dataC_solid.valid.nonneg ¡he) (forceH_valid.nonneg ¡hf)
  have hx := GBound.of_ball (b := ℬ) hf
  have he' := GBound.of_ball (b := ℬ) he
  have hc := (h.stat_run hs hd hp).lip (h.stat_run hs hd' hp')
    ((dataC_drop (by have := h.many; omega)).gbound he')
    (by simp only [sub_self]; exact hLoc_valid.evValid.zero) (ev_forall.mpr hΔ)
    (hm.mono (post_op h.good 20).mem) ((post_op h.good (s+1)).gbound hx)
  refine ⟨h.pay tilesH_valid hu hc.1, h.pay tilesH_valid hu ?_, h.pay ctrlH_valid hu ?_⟩
  · obtain ⟨_,eg,bg⟩ := h.gap hs
    refine (ev_tH.add hc.2.1 (bg hc.1)).congr ?_
    filter_upwards [eg,hd,hd'] with _ eg hd hd'
    rw [eg d hd, eg d' hd', map_sub, add_sub_add_comm]
  · obtain ⟨n,hn⟩ := ctrl_restore c l s
    simp only [add_sub_add_comm]
    exact ev_cH.add (hn.gbound (h.pre_lip (by linarith [(h.levels s hs).1]) hx he' n)) (hc.2.2.2 l)

lemma kit_err (hs : s ∈ S) (hd : Ev (d ∈ K)) (hp : Ev ((Q).Pass d Δ m S))
    (hm : Ev ((forceH c 20).mem f)) :
    Ev ((Q).errWith op d Δ f = L.err (W.castMap d 0) (U d) Δ f) := by
  filter_upwards [h.err_eq (h.stat_run hs hd hp) hm, h.eq hd] with _ he eq
  rw [he,eq,Kit.errWith,Loom.kit_full]
  rfl

lemma contraction :
    Ev (∀ a ∈ S, ∀ s ∈ S, a ≤ baseLevel → (baseLevel : ℝ) ≤ s →
      ∀ d ∈ K, ∀ Δ, (Q).Pass d Δ m S →
      ∀ δ ∈ Ioc 0 τ, ∀ f r, forceMix c δ a s f r →
        forceMix c δ a s ((Q).errWith op d Δ f) (ε*r)) := by
  refine ev_levels fun a ha => ev_levels fun s hs =>
    ev_imp.mpr fun h1 => ev_imp.mpr fun h2 => ?_
  have ha0 : a ≤ top₀ := (ev_const.mp h1).trans (by linarith)
  have hs0 := twenty_base.trans (ev_const.mp h2)
  simp only [ev_forall, ev_imp]
  intro d hd Δ hp δ hδ f r hf
  have hδ' := hδ.mono fun h => h.1
  have hd' := h.fair hs hd
  rw [max_eq_right hs0] at hd'
  have hb := h.toReady.contract ha ha0 hs (h.near hd)
    hLoc_valid.evValid.zero hd' (.inl (.refl _))
    ((Bound.of_le (hδ'.mono le_of_lt) (hδ.mono fun h => h.2)).trans_strict h.small)
    hδ' (h.allowed ha hd hp) (h.allowed hs hd hp) hf
  have hm := filter_all _ => forceMix_mem ¡hδ' hs0 ¡hf
  filter_upwards [hb,h.kit_err hs hd hp hm] with _ hb he
  rwa [he]

variable [ParaAPI]

lemma lip_err :
    Ev (∀ s ∈ S, ∀ d ∈ K, ∀ Δ Δ',
      (Q).Pass d Δ m S → (Q).Pass d Δ' m S →
      ∀ u, (∀ i, Small s u (Δ i - Δ' i)) →
      ∀ f, (forceH c 20).mem f → ∀ r, forceH c (s+1) f r →
        forceH c s ((Q).errWith op d Δ f - (Q).errWith op d Δ' f) (C*u*r)) := by
  refine ev_levels fun s hs => ?_
  simp only [ev_forall, ev_imp, mul_assoc]
  intro d hd Δ Δ' hp hp' u hΔ f hm r hf
  have hun : Ev (0 ≤ u) := (hΔ 0).mono fun h => (h.first 0 (by norm_num)).nonneg
  refine h.pay forceH_valid (filter_all _ => mul_nonneg ¡hun (forceH_valid.nonneg ¡hf)) ?_
  have hc := (h.stat_run hs hd hp).lip_flaw (h.stat_run hs hd hp') (h.fair hs hd)
    (h.levels s hs).1 (ev_forall.mpr hΔ)
    (hm.mono (post_op h.good 20).mem) ((post_op h.good (s+1)).gbound (GBound.of_ball hf))
  apply hc.congr
  filter_upwards [h.kit_err hs hd hp hm,h.kit_err hs hd hp' hm] with _ he he'
  rw [he,he',Loom.err,Loom.err,add_sub_add_left_eq_sub]

lemma law (l : ℕ) : Ev (KitLawWith op c p k K S l m ε (Q)) := by
  filter_upwards [h.threshold,h.huge 0,h.crop,h.bound_low l,h.bound l,h.contraction,
    h.lip_low l,h.lip l,h.lip_err,h.loops_low,h.loops_z]
    with _ ht hC hs hl hb hc hl1 hl2 hl3 hL hZ
  exact {
    valid := h.valid
    pos := ht
    budget := hC
    pipe := h.hp
    loops_low := fun hn _ hd _ => hL _ hn _ hd _
    loops_z := fun hn _ hd _ hΔ _ => hZ _ hn _ hd _ hΔ _
    real := fun _ _ _ _ => L.tile_real ..
    support := fun hd _ hp _ hf i _ => hs _ hd _ hp _ hf i _
    bound_low := fun _ _ hv _ _ => hl _ hv _ _ _
    bound := fun hd _ hp _ hv _ hm _ => hb _ hv _ hd _ hp _ hm _
    contract := fun hd _ hp _ _ _ ha hv a v hδ _ _ => hc _ ha _ hv a v _ hd _ hp _ hδ _ _
    lip_low := fun _ _ _ hv _ he _ _ => hl1 _ hv _ _ _ he _ _
    lip := fun hd hd' _ _ hp hp' _ hv _ he hΔ _ hm _ =>
      hl2 _ hv _ hd _ hd' _ _ hp hp' _ he hΔ _ hm _
    lip_err := fun hd _ _ hp hp' _ hv _ hΔ _ hm _ =>
      hl3 _ hv _ hd _ _ hp hp' _ hΔ _ hm _
  }

end Trial

lemma trial_parameters :
    ∃ τ C : Hy ℝ, τ ≺ 1 ∧ Ev (0 < τ) ∧ ∀ x : ℝ, Ev (x < C) := by
  obtain ⟨τ,hτ,hp⟩ := Budget.base.exists_eps
  refine ⟨τ, fun [_] => (UIdx.index : ℝ), Budget.strict_base.mp hτ, hp, fun x => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact (ev_index n).mono fun h => hn.trans_le (Nat.cast_le.mpr h)

private lemma houseTrial [SpaceHAPI] [DilationAPI] [MoserAPI] [TorBoxAPI] [Gas.SmoothingAPI]
    [TransferAPI] [Gas.StabilityAPI] [ParaAPI] [Gravity.API]
    {U : Pre} (h : HouseReady c p k m K S ε L U) (hc : (dataC c (3000+k)).Compact K)
    (hmany : 1000000 ≤ k) (hi : (20:ℝ) ∈ S) :
    ∃ τ C, Trial linOp c p k m K (house c p k K) S ε L U τ C := by
  obtain ⟨τ,C,hτ,hp,hC⟩ := trial_parameters
  refine ⟨τ, C, h.toReady, hmany, hi, hτ, hp, hC, fun hd => h.setup.near hd, ?_,
    h.pre_lip, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs d hd
    have f : Field c p k K d 0 :=
      ⟨ambient_of (h.setup.near hd),hLoc_valid.evValid.zero⟩
    apply Fair.tier
    have hk := (h.levels s hs).2
    obtain ⟨D,hb⟩ := hc.bound dataC_solid.valid
    have hx : d ≲g[dataC c (3000+k)] 1 :=
      (GBound.of_ball (hd.mono (hb _))).trans_base (.const D)
    have h1 : ⌈max 20 s⌉₊ ≤ k :=
      Nat.ceil_le.mpr (max_le (by exact_mod_cast show 20 ≤ k by omega) hk)
    exact f.flat_fair h.setup hk
      ((dataC_drop (by omega)).gbound hx) hLoc_valid.evValid.zero
  · intro s hs d hd Δ hap
    exact ⟨τ,hτ,hp,hap.mono fun hh => .inr fun i => ⟨hh i 20 hi,hh i s hs⟩⟩
  · exact fun _ => .of_forall (ordinary_zero _)
  · intro s _
    refine ⟨0,.of_forall ?_,fun _ _ _ => ev_tH.zero⟩
    intro _ d hd Δ f
    change _ = _ + 0
    rw [add_zero]
    exact L.kit_lz ..
  · exact .of_forall fun _ hn _ hd _ => h.loops_low _ _ hn hd
  · exact .of_forall fun _ _ _ hd _ hΔ _ => h.loops_z _ _ hd hΔ

theorem statAPI [QuantAPI] [DilationAPI] [ParaAPI] [MoserAPI] [TorBoxAPI] [SpaceHAPI]
    [TransferAPI] [Gas.StabilityAPI] [Gas.SmoothingAPI] [Gravity.API]
    [SignStaticAPI] [EgAPI] [SharpAPI] [HamAPI] [Cap.HighAPI] [LowAPI] :
    StatAPI where
  parametrix {c p k K} h hc st S hS h20 l m hm hk ε he := by
    obtain ⟨L,U,hst,hr⟩ := ready h (show 1001 ≤ m by omega)
      (fun _ hu => (dataC_drop (by omega)).mem (hc.mem hu)) st hS he
    obtain ⟨_,_,ht⟩ := houseTrial hr hc (hm.trans hk) h20
    obtain ⟨_,hl⟩ := (ht.law l).exists
    exact ⟨_,hst,hl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.High.statAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High
