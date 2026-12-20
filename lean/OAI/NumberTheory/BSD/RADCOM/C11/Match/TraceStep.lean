module
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.Request
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.Choose
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Install
import OAI.NumberTheory.BSD.RADCOM.C11.Match.TraceBounds
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.LaneAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.StageA

open OAI.NumberTheory.HeckeWeil.AR Sheet Variation C10
open scoped RealInnerProductSpace

variable {r n : ℕ} {D δ η K γ : ℝ} {β : Beta}

section Scale

variable {ε q : ℝ}

/-- Choose positive decoy accuracy, before choosing the arena or its slot count. -/
theorem exists_accuracy (hε : 0 < ε) (hq : 0 < q) (hD : 0 ≤ D) (hK : 0 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ D * Real.sqrt η * (2*K+1) ≤ ε*q := by
  let a := ε*q / (D * (2*K+1) + 1)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a^2, pow_pos ha _, ?_⟩
  rw [Real.sqrt_sq ha.le, mul_comm D, mul_assoc]
  calc
    _ ≤ a * (D * (2*K+1) + 1) := by
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha.le
    _ = _ := div_mul_cancel₀ _ (by positivity)

variable [Nonempty (Fin r)]

theorem estimate_trace {L : Type*} [RankLat L]
    {T : Twin r →ₗ[ℝ] QCol (Slots r)}
    {d : Deg L (HMat (Slots r))} {F : OAI.NumberTheory.ShaFiniteness.F L}
    (upper : ∀ F', d.FinReg F' →
      (d.fd F').tr ≤ 2 * (Real.sqrt δ * Real.sqrt r * size F'))
    (lower : -(2 * (D * Real.sqrt r) * Real.sqrt η * (2*K+1) * Real.sqrt n)
      ≤ (d.fd F).tr)
    (cert : traceTest T = (2 * q * Real.sqrt r)⁻¹ • 1)
    (hq : 0 < q) (hδ : Real.sqrt δ / q ≤ ε)
    (hη : D * Real.sqrt η * (2*K+1) ≤ ε*q) :
    (∀ F', d.FinReg F' → ⟪traceTest T, d.fd F'⟫ ≤ ε * size F') ∧
      -(ε * Real.sqrt n) ≤ ⟪traceTest T, d.fd F⟫ := by
  have hr : 0 < r := Fin.pos'
  have hp : 0 < 2 * q * Real.sqrt r := by positivity
  have cost (X : HMat (Slots r)) :
      2 * q * Real.sqrt r * ⟪traceTest T, X⟫ = X.tr := by
    rw [cert, real_inner_comm, real_inner_smul_right, mul_inv_cancel_left₀ hp.ne',
      HMat.inner_one]
  constructor
  · intro G h
    apply le_of_mul_le_mul_left _ hp
    rw [cost]
    calc
      _ ≤ _ := upper G h
      _ ≤ 2 * ((ε*q) * Real.sqrt r * size G) := by
        have := size_nonneg G
        gcongr
        exact (div_le_iff₀ hq).mp hδ
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ hp
    rw [cost]
    calc
      _ = -((ε*q) * (2 * Real.sqrt r * Real.sqrt n)) := by ring
      _ ≤ -((D * Real.sqrt η * (2*K+1)) * (2 * Real.sqrt r * Real.sqrt n)) := by gcongr
      _ ≤ _ := by exact le_trans (le_of_eq (by ring)) lower

end Scale

variable [WordGrid.InstallService]

section Arena

variable {C N : Sheet} {Φ : N.Map C} {J Λ : Type}
  [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.Linear KB]
  [N.Tensor] [Φ.PP] [Φ.Sym] [Fintype J] [Fintype Λ] [Nonempty (Fin r)]
  {P : PairData β.val} {B : Backdrop C} {A : Arena Φ J (Fin r) Λ}
  {w : Raw A.lane.total (Slots r)} {F : A.lane.total.Flag}
  [C.Ab] [C.Biexact] [C.ProductLength] [C.Compatible KB] [N.Linear KB] [Φ.Linear KB]

omit [Φ.PP] in
/-- Transfer install lemma along an arbitrary object equality. -/
theorem install_of_eq {W : C.Ob} {α U : Type}
    (l : Φ.Link) (g₀ : WordGrid l.src α Unit) (valid : g₀.Valid)
    (s : C.Stack Λ) (e : W = s.total * l.tgt)
    (d : Words W U) (law : d.Law) (spec : d.Spectates s.total l)
    (lane : ∀ (i : Λ) (x : U), (d.letter x).Integral W.oneCol W.oneCol
      ((s.inc i ⊚ s.pr i) * l.tgt.id)) :
    ∃ g : WordGrid W α Λ, g.Valid ∧ g.Integral d ∧
      (∀ i, (g.letter.lane {i}).arr = (s.inc i ⊚ s.pr i) * l.tgt.id) ∧
      (∀ f, ∃ a : l.tgt.End, (g.letter.zone f).arr = s.total.id * a.arr) ∧
      (∀ v, ∃ a : l.tgt.End, (g.letter.σ v).arr = s.total.id * a.arr) := by
  subst W
  exact WordGrid.InstallService.install l g₀ valid s d law spec lane

theorem Response.install (hr : Response P D δ B A w)
    (hs : Choose.Spectator B A F) :
    ∃ g : WordGrid A.lane.total (Slots r ⊕ Unit) Λ,
      g.Valid ∧ g.Integral w.words ∧
      (∀ l, (g.letter.lane {l}).arr = A.lane.inc l ⊚ A.lane.pr l) ∧
      (∀ f t, (g.letter.zone f).arr.map (F.atCut t) ≤ F.atCut t) ∧
      (∀ a t, (g.letter.σ a).arr.map (F.atCut t) ≤ F.atCut t) := by
  obtain ⟨y₀, z, s₀, g₀, m, ey, vs, host, es, em, ew, valid, lane, stable⟩ := hs
  have spec : w.words.Spectates m.total z := em ▸ hr.spectator y₀ z s₀ ey vs host es
  obtain ⟨g, vg, ig, el, ez, eσ⟩ :=
    install_of_eq z g₀ valid m ew w.words hr.valid.law spec fun i x => by
      rw [← lane]
      exact hr.integral x i
  refine ⟨g, vg, ig, fun l => (el l).trans (lane l).symm, ?_, ?_⟩
  · intro f t
    obtain ⟨a, e⟩ := ez f
    rw [e]
    exact stable a t
  · intro v t
    obtain ⟨a, e⟩ := eσ v
    rw [e]
    exact stable a t

theorem Response.stage [DecidableEq Λ] {ε : ℝ} {G : Guard C}
    (hr : Response P D δ B A w) (hg : G.Holds w)
    (hq : Choose.Quality B A K γ η n F) (hs : Choose.Spectator B A F)
    (hn : 0 < n) (hK : 0 ≤ K) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hoff : 0 < P.off)
    (hη : 0 < η) (acc : D * Real.sqrt η * (2*K+1) ≤ ε * P.off)
    (hup : Real.sqrt δ / P.off ≤ ε) (herr : 2 ^ 18 * P.err / P.off ^ 2 ≤ ε) :
    ∃ S : StageA C, S.n = n ∧ S.Valid β K γ ε ∧ G.Holds S.raw := by
  obtain ⟨grid, valid, integral, grid_lane, zone, shift⟩ := hr.install hs
  obtain ⟨d, T, -, cert, -⟩ := hr.display
  obtain ⟨reg, upper, lower⟩ := hr.bounds hq hD hδ hK hη
  obtain ⟨upper, lower⟩ := estimate_trace (T := T) upper lower cert.trace hoff hup acc
  have lane : A.laneMatch.laneData.Valid :=
    { pos := Fin.pos'
      nonneg := fun l => (A.lane.part l).rk_nonneg
      sum := A.lane.rk_total.symm.trans hq.valid.rk }
  have deg (l z) : (w.letter.row.deg (A.lane.inc l).im).quad (T z) =
      A.laneMatch.laneData.w l * A.laneMatch.laneData.c z l := by
    rw [hr.lane_degree, HMat.smul_quad, cert.lane]
    rfl
  let S : StageA C := ⟨r, n, Λ, ⟨A.lane, A.τ, F⟩, w, T, grid⟩
  refine ⟨S, rfl, ?_, hg⟩
  exact {
    lane := lane
    n := hn
    raw := hr.valid
    width := hq.width
    reg := reg
    lane_reg l := hr.local_reg (hq.lane l)
    lane_deg := deg
    euler z u := (cert.error z u).trans <|
      mul_le_mul_of_nonneg_right herr (lane.errorScale_nonneg z u)
    upper := upper
    lower := lower
    grid := valid
    integral := integral
    grid_lane := grid_lane
    zone := zone
    shift := shift
  }

end Arena

public theorem goodStep [Choose.Selection] : GoodStep where
  exists_stage C N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hg := by
    classical
    obtain ⟨K, γ, hK, hγ, h⟩ := Choose.Selection.choose C N hp hg
    refine ⟨K, γ, hK, hγ, ?_⟩
    intro β ε G hε req n₀
    obtain ⟨Φ, tot, pp, sym, rect, len, lin, B, P, D, δ,
      hB, hoff, herr, hD, hδ, hup, response⟩ := req
    have hK0 := zero_le_one.trans hK
    obtain ⟨η, hη, acc⟩ := exists_accuracy hε hoff hD hK0
    obtain ⟨n, hn, J, Λ, fJ, nJ, fΛ, nΛ, r, nr, A, F, hq, hs⟩ :=
      h Φ B hB η hη (n₀ + 1)
    obtain ⟨w, hr, guard⟩ := response hq.valid
    obtain ⟨S, e, v, g⟩ := hr.stage guard hq hs (by omega) hK0 hD hδ hoff hη acc hup herr
    exact ⟨S, e.symm ▸ Nat.le_of_lt hn, v, g⟩

end OAI.NumberTheory.BSD.RADCOM.C11.StageA
