module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Globe.Drum
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tile

/-! # From paid interpolation to translation units

At given t≥0 and prime p, choose tile size w tiny with some tile i
at position l close to t. Form the operation:

    bottom tile → tile i ---read at p---> bottom tile.

This is approximately shifting depth by t in both directions. Repeat
to get an approximate depth-shift unit on whole windows.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

namespace Globe

private theorem tile_near {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    ∃ (T : Tile) (i : ℕ), i < T.count ∧ T.w ≤ T.lo i ∧
      t ≤ T.lo i ∧ T.hi i ≤ t + ε := by
  obtain ⟨l,hl,hlt⟩ := exists_rat_btwn (show t < t + ε/2 by linarith)
  have hlp := ht.trans_lt hl
  obtain ⟨n,hn⟩ := exists_nat_gt ((l : ℝ) / (ε/2))
  have hn' := (div_pos hlp (half_pos he)).trans hn
  let w : ℚ := l / n
  have hw : 0 < w := div_pos (by exact_mod_cast hlp) (by exact_mod_cast hn')
  obtain ⟨x,_,hx⟩ := exists_aperture (show 0 < (n+1 : ℚ)*w by positivity) 0
  let T : Tile := ⟨x,n+1,w,Rat.cast_pos.mpr hw,by rw [hx]; push_cast; rfl⟩
  have eq : T.lo n = l := by
    change n * (w : ℝ) = _
    rw [show (w : ℝ) = _ from Rat.cast_div _ _,Rat.cast_natCast,
      mul_div_cancel₀ _ hn'.ne']
  refine ⟨T,n,Nat.lt_succ_self _,?_,hl.le.trans_eq eq.symm,?_⟩
  · exact le_mul_of_one_le_left T.pos.le (by
      exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hn'))
  · have hw : T.w < ε/2 := by
      change (w : ℝ) < _
      rw [show (w : ℝ) = _ from Rat.cast_div _ _,Rat.cast_natCast, div_lt_iff₀ hn',mul_comm]
      exact (div_lt_iff₀ (half_pos he)).mp hn
    rw [Tile.hi, eq]
    linarith only [hw,hlt]

variable (G : Globe) {p : ℕ} [Fact p.Prime] (U : Spot p)

private theorem near_clip (T : Tile) (i : ℕ) : G.near U (T.clip G.op i) 0 :=
  (G.near_op U ..).sub (G.near_op U ..)

private theorem near_send (T : Tile) (i : ℕ) : G.near U (T.send G.op i) 0 :=
  (G.near_op U ..).mul_left (G.near_op U ..)

private theorem near_recv (T : Tile) (i : ℕ) : G.near U (T.recv G.op i) 0 :=
  (G.near_op U ..).mul_left (G.near_clip U ..)

variable {G U}

private theorem near_repeat (T : Tile) {s : G.S} {t} (h : G.near U s t) :
    G.near U (T.repeatOp G.op s) t := by
  apply near_sum
  exact fun i _ => ((G.near_send U T i).mul_right h).mul_left (G.near_recv U ..)

private theorem slide_nonneg (h : G.Drum U) {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    ∃ u : G.Sˣ, G.near U ↑u (-t + ε) ∧ G.near U ↑(u⁻¹) (t + ε) := by
  obtain ⟨T,i,hi,hw,hl,hhi⟩ := tile_near ht he
  have ppos := (Fact.out : p.Prime).pos
  have atp (f : Face p) : f.abv (p : Intpt) = Real.exp (-1 * Real.log p) := by
    have h := (rat p).abv_p
    have e : (rat p).p.val = p := by erw [rat, FinPlace.p_ratEquiv_symm]
    rw [e,← f.abv_rat,map_natCast] at h
    rw [neg_one_mul,Real.exp_neg,Real.exp_log (by exact_mod_cast ppos)]
    simpa using h
  have hp : (U.lens 0).le p 1 := ⟨by exact_mod_cast ppos.ne',fun _ _ => (atp _).ge⟩
  have hp' : (U.lens 0).ge ((p:Intpt)-0) 1 := by
    rw [sub_zero]
    exact fun _ _ => (atp _).le
  obtain ⟨q,hq,hql,hqr⟩ := h.opens (T.fits hi) hp zero_le_one
  rw [mul_one] at hq
  let A := G.op T.x (.read p T.w)
  let r := A * T.clip G.op i
  change q * r = T.clip G.op i at hql
  change r * q = T.e G.op at hqr
  have rc : r * T.clip G.op i = r := by
    change (A * _) * _ = A * _
    rw [mul_assoc,T.clip_idem G.penRel]
  have er : T.e G.op * r = r := by
    rw [← hqr,mul_assoc,hql,rc]
  have hr : G.near U r (-t + ε) := by
    have hgain := h.gain T.x 0 p 1 hp' zero_le_one T.w (T.lo i) hw
    let c := G.op T.x (.read 0 (T.lo i))
    rw [mul_one] at hgain
    change G.near U (A * (1-c)) _ at hgain
    have ec : c * T.clip G.op i = 0 := by
      unfold c
      rw [Tile.clip,mul_sub,G.penRel.nest,G.penRel.nest,min_self,
        min_eq_left (T.lo_le_hi i), sub_self]
    have h1 := hgain.mul_left (G.near_clip U T i)
    rw [mul_assoc, sub_mul,one_mul,ec,sub_zero] at h1
    exact h1.mono (by rw [Tile.hi] at hhi; linarith only [hl,hhi])
  let u := r * T.send G.op i
  let v := T.recv G.op i * q
  have huv : u * T.e G.op * v = T.e G.op := by
    unfold u v
    rw [mul_assoc r, T.send_e G.penRel, ← mul_assoc, mul_assoc r, T.send_recv G.penRel hi,
      rc,hqr]
  have hvu : v * T.e G.op * u = T.e G.op := by
    unfold u v
    rw [mul_assoc _ (T.e G.op),← mul_assoc (T.e G.op), er,
      mul_assoc (T.recv ..), ← mul_assoc q,hql,T.clip_send G.penRel hi,T.recv_send G.penRel hi]
  refine ⟨⟨_,_,T.repeat_mul_eq_one G.penRel huv,T.repeat_mul_eq_one G.penRel hvu⟩,?_,?_⟩
  · exact near_repeat T (hr.mul_left (G.near_send U ..))
  · exact near_repeat T ((G.near_recv U ..).mul_right (hq.mono hhi))

theorem Drum.slide (h : G.Drum U) (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ u : G.Sˣ, G.near U ↑u (-t + ε) ∧ G.near U ↑(u⁻¹) (t + ε) := by
  rcases le_total 0 t with ht|ht
  · exact slide_nonneg h ht he
  obtain ⟨u,hu,hv⟩ := slide_nonneg h (neg_nonneg.mpr ht) he
  refine ⟨u⁻¹,hv,?_⟩
  rwa [inv_inv, ← neg_neg t]

theorem works_of_drum (h : ∀ {p : ℕ} [Fact p.Prime] (U : Spot p), G.Drum U) :
    G.Works where
  jv hp := (h _).jv hp
  slide U t _ he := (h U).slide t he

end Globe

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
