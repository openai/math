module

public import OAI.ArithmeticGeometry.Langlands.Pack.Bell
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Finding a station by a clock drop

Starting at a window where the proposed cap is violated frequently,
look a little into the future to the station maximizing
`level - time/speed` among buckets of significant violation mass.
-/

public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Pack
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands NumberTheory.Langlands

open Finset

theorem escarp (N : ℕ) (hn : 2 ≤ N) (T w M η : ℝ)
    (S : Mask) (ℓ : Nat.Primes → ℕ) (E : Ports)
    (ht : 100 ≤ T) (wp : 0 < w) (ws : 100*N*w ≤ 1)
    (mp : 0 ≤ M) (speed : M * (20*N*w) ≤ T/4)
    (hm : ∀ p ∈ band T (2*T), (ℓ p : ℝ) ≤ M) (ηp : 0 < η)
    (hot : (T/w+1)*(M+1)*η < mass (violations (masked S (window (T+10))) ℓ E)) :
    ∃ (X : ℝ) (c : Bell) (e : ℕ),
      T ≤ X ∧ X ≤ 2*T ∧ c.Valid X ∧ c.w = w ∧ η ≤ mass c.station ∧
      mass c.bad ≤ (T/w+1)*(M+1)*η +
        mass (violations (masked S (window (T-10))) ℓ E) +
        mass (masked Sᶜ (window X)) ∧
      c.Strike N X (masked S (window X)) ℓ e := by
  classical
  obtain ⟨grid, gc, gx, cover⟩ := band_grid wp T (2*T)
  rw [show 2*T-T=T by ring, max_eq_right (by have : 0 < T := (by linarith); positivity)] at gc
  let B := violations (masked S (band T (2*T))) ℓ E
  let G := grid ×ˢ range (⌊M⌋₊+1)
  let bucket (j : ℝ × ℕ) := B.filter (fun p => p ∈ band j.1 (j.1+w) ∧ ℓ p = j.2)
  let thin := G.filter (fun j => mass (bucket j) < η)
  let discard := thin.biUnion bucket
  let thick := G.filter (fun j => η ≤ mass (bucket j))
  have discard_le : mass discard ≤ (T/w+1)*(M+1)*η := by
    refine (mass_biUnion ..).trans ((sum_le_card_nsmul _ _ η
        (fun j hj => (mem_filter.mp hj).2.le)).trans ?_)
    rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ ηp.le
    refine le_trans (Nat.cast_le.mpr (card_filter_le ..)) ?_
    simp only [G, card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    gcongr
    exact Nat.floor_le mp
  have find {p} (hp : p ∈ B) (pg : p ∉ discard) :
      ∃ x, (x, ℓ p) ∈ thick ∧ p ∈ band x (x+w) := by
    have pb := (mem_masked.mp (mem_violations.mp hp).1).1
    obtain ⟨x,hx,hb⟩ := cover p pb
    have gm : (x, ℓ p) ∈ G :=
      mem_product.mpr ⟨hx, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hm p pb)))⟩
    refine ⟨x, mem_filter.mpr ⟨gm, ?_⟩, hb⟩
    by_contra! hh
    exact pg (mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨gm,hh⟩, mem_filter.mpr ⟨hp,hb,rfl⟩⟩)

  obtain ⟨p₀,h₀,hg⟩ := not_subset.mp (mt mass_mono ((discard_le.trans_lt hot).not_ge))
  obtain ⟨pw,ps⟩ := mem_masked.mp (mem_violations.mp h₀).1
  obtain ⟨x₀,j₀,b₀⟩ := find
    (mem_violations.mpr ⟨mem_masked.mpr
      ⟨band_mono (by linarith) (by linarith) pw, ps⟩, (mem_violations.mp h₀).2⟩) hg
  let R := 20*N*w
  let score (j : ℝ × ℕ) := j.2 * R - j.1
  obtain ⟨⟨X,e⟩, jx, best⟩ := exists_max_image thick score ⟨_,j₀⟩
  obtain ⟨gj, high⟩ := mem_filter.mp jx
  have nm : (2:ℝ) ≤ N := by exact_mod_cast hn
  have rp : 0 < R := by unfold R; have : 0 < (N:ℝ) := (by linarith); positivity
  have c₀ := best _ j₀
  change ℓ p₀ * R - x₀ ≤ e * R - X at c₀
  have here := mass_pos.mp (ηp.trans_le high)
  obtain ⟨q,hq⟩ := id here
  obtain ⟨qb,_,eq⟩ := mem_filter.mp hq
  change ℓ q = e at eq
  have ql := hm q (mem_masked.mp (mem_violations.mp qb).1).1
  rw [eq] at ql
  have cost : e*R ≤ T/4 := (mul_le_mul_of_nonneg_right ql rp.le).trans speed
  obtain ⟨xl,xu⟩ := gx _ (mem_product.mp gj).1
  have room : X+1 ≤ 2*T := by
    linarith only [c₀, cost, (band_bounds pw).2, (band_bounds b₀).1, ht,
      show (0:ℝ) ≤ ℓ p₀ * R from by positivity]
  have small : w ≤ 1/100 := by nlinarith only [nm, wp, ws]
  have cap : E.sup ℓ < e := eq ▸ (mem_violations.mp qb).2
  let c : Bell := ⟨w, bucket (X,e),
    discard ∪ violations (masked S (window (T-10))) ℓ E ∪ masked Sᶜ (window X)⟩
  have time : c.station ⊆ band X (X+w) := fun _ h => (mem_filter.mp h).2.1
  refine ⟨X,c,e, xl,xu, ⟨wp, small, time, here⟩, rfl, high,
    (mass_union ..).trans (add_le_add ((mass_union ..).trans
      (add_le_add discard_le le_rfl)) le_rfl), cap.pos, ?_, ?_⟩
  · intro p hp
    obtain ⟨hb,hp,he⟩ := mem_filter.mp hp
    refine ⟨mem_masked.mpr ⟨?_, (mem_masked.mp (mem_violations.mp hb).1).2⟩, he⟩
    change p ∈ band X (X+w) at hp
    exact band_mono (by linarith only) (by linarith only [small]) hp
  intro p hp
  obtain ⟨pa,pg⟩ := mem_sdiff.mp hp
  dsimp only [c] at pg
  rw [mem_union, mem_union, not_or, not_or] at pg
  obtain ⟨pl,pu⟩ := band_bounds pa
  change X-10*N*w ≤ _ at pl
  change _ ≤ X+10*N*w at pu
  have pw : p ∈ window X :=
    mem_band.mpr ⟨by linarith only [pl,ws], by linarith only [pu,ws]⟩
  have ps : p ∈ S := by
    by_contra h
    exact pg.2 (mem_masked.mpr ⟨pw,h⟩)
  refine ⟨mem_masked.mpr ⟨pw,ps⟩, ?_⟩
  rcases lt_or_ge (ℓ p) e with h|h
  · exact ⟨h.le, fun _ => h⟩
  have hi := cap.trans_le h
  have after : T ≤ stamp p := by
    by_contra! lt
    exact pg.1.2 (mem_violations.mpr ⟨mem_masked.mpr ⟨mem_band.mpr
      ⟨by linarith only [pl,ws,xl], by linarith only [lt]⟩, ps⟩, hi⟩)
  have pb : p ∈ B := mem_violations.mpr ⟨mem_masked.mpr
    ⟨mem_band.mpr ⟨after, by linarith only [pu,ws,room]⟩, ps⟩, hi⟩
  obtain ⟨x,j,px⟩ := find pb pg.1.1
  have cmp := best _ j
  change ℓ p * R - x ≤ e * R - X at cmp
  have lo := (band_bounds px).1
  constructor
  · by_contra! lt
    have h' : (e:ℝ)+1 ≤ ℓ p := by exact_mod_cast lt
    have room' : 10*N*w < R := by unfold R at rp ⊢; linarith only [rp]
    linarith only [cmp, lo, pu, room', mul_le_mul_of_nonneg_right h' rp.le]
  · intro lt
    change stamp p ≤ X-2*w at lt
    have h' : (e:ℝ) ≤ ℓ p := by exact_mod_cast h
    linarith only [cmp, lo, lt, wp, mul_le_mul_of_nonneg_right h' rp.le]


open Filter Real

variable {Λ : Type} {S : Mask} {level : Λ → Nat.Primes → ℕ}

private theorem first_window (fail : ¬ Caps S level) {ε : ℝ} (εp : 0 < ε) (A : ℝ) :
    ∃ (T : ℝ) (x : Λ) (E : Ports), A ≤ T ∧
      exp (-ε*(T+10)) < mass (violations (masked S (window (T+10))) (level x) E) ∧
      mass (violations (masked S (window (T-10))) (level x) E) ≤ exp (-ε*(T-10)) := by
  let E := band 0 (A+20)
  let hot (r : ℝ) (x : Λ) :=
        exp (-ε*r) < mass (violations (masked S (window r)) (level x) E)
  let Y := {r | ∃ x, hot r x}
  have lo : A+10 ∈ lowerBounds Y := by
    rintro r ⟨x, hx⟩
    obtain ⟨p,hp⟩ := mass_pos.mp ((exp_pos _).trans hx)
    obtain ⟨pw,hi⟩ := mem_violations.mp hp
    by_contra! hr
    have pe : p ∈ E := mem_band.mpr
      ⟨(stamp_pos p).le, by linarith [(band_bounds (mem_masked.mp pw).1).2]⟩
    exact hi.not_ge (le_sup pe)
  have ne : Y.Nonempty := by
    by_contra h
    exact fail ⟨E, ε, εp, Eventually.of_forall fun r x =>
      le_of_not_gt fun hi => h ⟨r, x, hi⟩⟩
  obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt ne (show sInf Y < sInf Y+20 by linarith)
  have hl := lo hr
  obtain ⟨x,hx⟩ := hr
  refine ⟨r-10,x,E, by linarith, by rwa [sub_add_cancel], le_of_not_gt fun hi => ?_⟩
  have h := csInf_le (s := Y) ⟨_, lo⟩ (show r-10-10 ∈ Y from ⟨x, hi⟩)
  linarith

/-- Mask thin enough for slots whose width may need to be as small as
order `T/M(T)`. -/
@[expose] def Timely (S : Mask) (M : ℝ → ℝ) : Prop :=
  ∀ (I : Type) (U : UFrame I) (T : I → ℝ), Huge (U.cls T) →
    Infinitesimal (U.cls (fun i => mass (masked Sᶜ (window (T i))) *
      (1 + M (2*T i) / T i)))

theorem timely_univ (M : ℝ → ℝ) : Timely Set.univ M := by
  intro I U T _
  simp
  growth

/-- To prove fixed caps it suffices to rule out bells. -/
theorem caps_of_no_run (M : ℝ → ℝ) (mono : Monotone M)
    (mp : ∀ T, 0 ≤ M T) (poly : Poly M)
    (bound : ∀ x p, (level x p : ℝ) ≤ M (stamp p))
    (timely : Timely S M) (N : ℕ) (hn : 2 ≤ N)
    (no : ∀ (I : Type) (U : UFrame I) (T : I → ℝ) (c : I → Bell),
      Bell.Run U T c → Bell.Dense U T c →
      (∀ᶠ i in U.f, ∃ x e, (c i).Strike N (T i) (masked S (window (T i))) (level x) e) →
      False) :
    Caps S level := by
  by_contra fail
  let U := UFrame.omega
  let ε (n : ℕ) := ((n:ℝ)+1)⁻¹
  choose T x E hl hot cool using fun n : ℕ => first_window fail
    (ε := ε n) (by unfold ε; positivity) (((n:ℝ)+1)^2)
  let m n := M (2*T n)
  let w n := (1024*N*(1+m n/T n))⁻¹
  let u n := exp (-ε n*(T n+10))
  let v n := exp (-ε n*(T n-10))
  let η n := (u n)^2

  have hn₀ : Huge (U.cls (fun n => (n:ℝ))) := omega_huge
  have lo := Eventually.of_forall (f := U.f) hl
  have ht : Huge (U.cls T) := by growth [hn₀, lo]
  have recent : ∀ᶠ i in U.f, 100 ≤ T i := by growth [ht]
  have uu : Negligible (U.cls T) (U.cls u) := by growth [ht, lo]
  have vv : Negligible (U.cls T) (U.cls v) := by growth [ht, lo]
  have big : Subpower (U.cls T).exp (U.cls fun n => (η n)⁻¹) := by growth [ht, hn₀]

  have hm : Moderate (U.cls T) (U.cls m) := by
    have ht' : Huge (U.cls fun i => 2*T i) := by growth [ht]
    growth [poly.moderate mp ht', ht]
  have wi : Moderate (U.cls T) (U.cls fun i => (w i)⁻¹) := by growth [ht, hm]
  have low : ∀ᶠ n in U.f, (T n / w n + 1) * (m n+1) * η n < u n := by
    growth [ht, hm, uu]

  have esc : ∀ᶠ n in U.f, ∃ (X : ℝ) (c : Bell),
      (T n ≤ X ∧ X ≤ 2*T n ∧ c.w = w n ∧ η n ≤ mass c.station) ∧
      mass c.bad ≤ u n + v n + mass (masked Sᶜ (window X)) ∧
      c.Valid X ∧ ∃ y e, c.Strike N X (masked S (window X)) (level y) e := by
    filter_upwards [recent, low] with n h1 h2
    have tp : 0 < T n := by linarith only [h1]
    have m0 : 0 ≤ m n := mp _
    obtain ⟨X,c,e,lt',le',valid,cw,high,bad,strike⟩ :=
      escarp N hn (T n) (w n) (m n) (η n) S (level (x n)) (E n) h1
        (by growth [hn,tp,m0]) (by growth [hn,tp,m0]) m0 (by growth [hn,tp,m0])
        (fun p hp => (bound _ p).trans (mono (band_bounds hp).2))
        (sq_pos_of_pos (exp_pos _)) (h2.trans (hot n))
    refine ⟨X,c, ⟨lt',le',cw,high⟩, bad.trans ?_, valid, _, _, strike⟩
    exact add_le_add (add_le_add h2.le (cool n)) le_rfl
  obtain ⟨X,hX⟩ := witness esc
  obtain ⟨c,hc⟩ := witness hX
  obtain ⟨params,hc⟩ := eventually_and.mp hc
  obtain ⟨lb,params⟩ := eventually_and.mp params
  obtain ⟨ub,params⟩ := eventually_and.mp params
  obtain ⟨widths,high⟩ := eventually_and.mp params
  obtain ⟨bad,hc⟩ := eventually_and.mp hc
  obtain ⟨valid,strike⟩ := eventually_and.mp hc

  have hx : Huge (U.cls X) := by growth [ht, lb]
  have speed : Moderate (U.cls X) (U.cls (fun i => (c i).w⁻¹)) := by
    growth [wi, widths, lb, ht]
  have err : U.cls (fun i => mass (masked Sᶜ (window (X i)))) ≺ₙ
      U.cls (fun i => (c i).w) := by
    have comp := lb.mono fun i hi => mono (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
    have m0 := Eventually.of_forall (f := U.f) fun i => mp (2*T i)
    growth [timely _ U X hx, comp, m0, widths, ht, lb, ub, hn]
  refine no _ U X c ⟨hx, valid, speed, ?_⟩ ?_ strike
  · have nz := Eventually.of_forall (f := U.f) fun i => mass_nonneg (c i).bad
    growth [err, speed, uu, vv, bad, nz, ht, lb, ub]
  · unfold Bell.Dense
    growth [lb, ht, big, high]

end OAI.ArithmeticGeometry.Langlands.Pack
