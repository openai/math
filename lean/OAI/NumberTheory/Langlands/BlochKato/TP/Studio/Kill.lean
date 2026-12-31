module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Approx
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Lower

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

open scoped Slices
variable {I : ℕ → Type}

local notation "t" => P.hbar I b
local notation "t'" => P.bar b


namespace Raw

variable {U : Raw P b T}

/-- If the pin covers truncated cuts, it covers full cuts with guard cost adjusted by pad v.
Applies row-by-row before transfer: this way we need no QP bound on the seal threshold. -/
private lemma row_drop (h : U.OK) (n : ℕ) (d v : Paint K) (r : Pair)
    {p q} (pq : (t').Arms p q) {x y}
    (xp : stitch r p - v ≤ stitch r x) (yq : stitch r q - v ≤ stitch r y)
    (hd : (t').High d) (hz : (t').High (d + stitch r p + stitch r q - v))
    (j : ℕ) {a : Pole K} (ha : 0 ≤ a)
    (hs : (t').Seal (U.X n) (stitch r x) (stitch r y) (mark j a)) :
    U.X n (d + stitch r p + stitch r q - v) ≤
      U.X n (d + stitch r p + mark j a) ⊔ U.X n (d + stitch r q + mark j a) := by
  obtain ⟨w,k⟩ := hs
  have g : (t').Hit (U.X n) (stitch r p) (stitch r q) (mark j a + v) w := by
    intro e he hw
    refine (k _ le_rfl ((t').null_mark _ _) e he hw).trans
      (sup_le_sup (Bar.sat_mono ?_) (Bar.sat_mono ?_))
    all_goals
      conv_rhs => rw [← add_assoc, ← sub_sub_eq_add_sub]
      exact sub_le_sub le_rfl (by assumption)
  have s := h.source n
  have he := hd.mark (i := j) s.ok ha
  have l := g.lower s (stitch_nonneg.mpr pq.lp) (stitch_nonneg.mpr pq.lq)
    (s.toSeed.sat_stitch_meet r pq) hz _ he (by abel)
  rw [s.toSeed.sat_eq (he.stitch s.ok pq.lp pq.np),s.toSeed.sat_eq (he.stitch s.ok pq.lq pq.nq),
    add_right_comm d (mark j a), add_right_comm d (mark j a)] at l
  exact l

lemma OK.kill (h : U.OK) (air : U.Air I) (c : (t).Calm U.w)
    (r : Pair) {p q} (pq : (t).Arms p q) (d : HD I K) (hd : (t).High d)
    (hi : 1 ≤ (t).bed.w d r.i) (hj : 1 ≤ (t).bed.w d r.j)
    (j) (mem : j ∈ r.ends) :
    ∃ a : HP I K, a.IsPin ∧ U.w (d + stitch r p + stitch r q) ≤
      U.w (d + stitch r p + mark j a) ⊔ U.w (d + stitch r q + mark j a) := by
  have ok := (h.w_source (I := I)).ok
  have dz : d ≤ d + stitch r p + stitch r q :=
    (le_add_of_nonneg_right (stitch_nonneg.mpr pq.lp)).trans
      (le_add_of_nonneg_right (stitch_nonneg.mpr pq.lq))
  have hz : (t).High (d + stitch r p + stitch r q) :=
    (hd.stitch ok pq.lp pq.np).stitch ok pq.lq pq.nq
  obtain ⟨z,k⟩ := HB.eventually_tiny.mp (c _ hz r.ends)
  obtain ⟨u,half⟩ := z.recip_bisect
  obtain ⟨v,x,hv,xp,_,sx,lx⟩ := P.approx_stitch b u _ r (fun _ => id) p
  obtain ⟨w,y,hw,yq,_,sy,ly⟩ := P.approx_stitch b u _ r (fun _ => id) q
  obtain ⟨lx,ux⟩ := lx pq.lp
  obtain ⟨ly,uy⟩ := ly pq.lq
  have apart : x.Apart y := by
    have sep : p.Apart q := pq.sep
    ultra [sep,lx,ux,ly,uy] with n sep lx ux ly uy i z t₁ hn hm
    exact sep i (lt_of_lt_of_le (lt_of_le_of_ne (lx i z) (Ne.symm hn)) (ux i z)).ne'
      (lt_of_lt_of_le (lt_of_le_of_ne (ly i t₁) (Ne.symm hm)) (uy i t₁)).ne'
  obtain ⟨a,ha,s⟩ := air r x y lx ly sx sy apart j mem
  refine ⟨a,ha,?_⟩
  have pad := (hv.add hw).up half.le
  have top := pad.down hz (by
    intro i hi'
    refine z.recip_le.trans (le_trans ?_ (ok.bed.w_mono dz i))
    rcases (r.mem_ends i).mp hi' with rfl | rfl <;> assumption)
  have dp := (draw d).add ((draw p).stitch r)
  have dq := (draw q).stitch r
  have da := (draw a).mark j
  rw [← (k z le_rfl _ pad).2 top,U.w_eq ((dp.add dq).sub ((draw v).add (draw w))),
    U.w_eq (dp.add da),U.w_eq (((draw d).add dq).add da)]
  unfold take
  rw [← T.lane_sup]
  have l : stitch r p - (v + w) ≤ stitch r x :=
    le_trans (sub_le_sub_left (le_add_of_nonneg_right hw.nonneg) _) xp
  have m : stitch r q - (v + w) ≤ stitch r y :=
    le_trans (sub_le_sub_left (le_add_of_nonneg_left hv.nonneg) _) yq
  refine T.lane_mono ?_
  ultra [hbar_arms pq,l,m,hd,top,ha.nonneg,s] with n pq l m hd top ha s i
  exact row_drop h n _ _ r (pq i) (l i) (m i) (hd i) (top i) j (ha i) (s i)

end Raw
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
