module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Color
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Capacity
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Mismatch

/-!
# Eliminate mismatched lags on fine colors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}

def token (I J : Gap p) (L : GField) (r t : L.G) : DuoLight p :=
  band I J * tag p L r t

lemma token_id (I J : Gap p) (L : GField) (r t : L.G) :
    token I J L r t * token I J L r t = token I J L r t := by
  unfold token band tag
  rw [mul_mul_mul_comm,pane_idem,pane_idem]

lemma token_tag (I J : Gap p) (L : GField) (r t : L.G) :
    tag p L r t * token I J L r t = token I J L r t := by
  unfold token tag
  rw [mul_left_comm,pane_idem]

private lemma token_sum (I J : Gap p) (L : GField) :
    ∑ r, ∑ t, token I J L r t = band I J := by
  simp only [token,tag,pane, ← Finset.mul_sum, ← map_sum, sum_badge, map_one, mul_one]

namespace Scene

variable {I J : Gap p} {L : GField} {z : DuoLight p} {e : Seam K}

private lemma mismatch_zero (he : s.zone e) {σ : L.G} (hue : e.MonoHue L σ)
    (r t : L.G) (miss : ∀ g, label p L r t g ≠ σ) (d : Paint K) {S : ℝ} (ht : 0 ≤ S) :
    s.run he d ht (z * token I J L r t) = 0 := by
  have zero : s.run he d ht (tag p L r t) = 0 := by
    unfold run tag pane Couple.act
    rw [map_mul,Couple.duetX,Couple.duetY]
    rw [sing, sing, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
    have guard : F.Guard (s.window e S) (s.u e) :=
      F.guard_mem (Set.mem_insert_of_mem _ rfl) ((seam_nonneg_iff s.ne).mpr he.nonneg)
    exact (congrArg _ (mismatch s.clock s.vibrato s.ne s.clear he hue r t miss guard
      (F.seen_insert s.tx ht) ((s.link he).over d ht))).trans (map_zero _)
  rw [token, map_mul, map_mul, zero, mul_zero, mul_zero]

def Miss (s : Scene p F) (I J : Gap p) (i : ℤ) : Prop :=
  ¬Could s.l s.h I J i

lemma separate (s : Scene p F) (I J : Gap p) :
    Separate I.zone J.zone s.l s.h (s.Miss I J) := by
  refine ⟨_,_,_,_,I.slow_pos,I.fast_pos,J.slow_pos,J.fast_pos,
    fun _ h => ⟨(I.speed_mem h).1.le,(I.speed_mem h).2⟩,
    fun _ h => ⟨(J.speed_mem h).1.le,(J.speed_mem h).2⟩,?_⟩
  intro i no
  rw [Real.exp_neg,mul_assoc,mul_comm J.fast,inv_mul_lt_iff₀ (Real.exp_pos _),
    mul_comm J.slow]
  rw [Miss,could_speed s.lh,not_and_or,not_le,not_le] at no
  exact no

/-- A periodic error scalar which vanishes formally at every finer
matching tag and compatible locked lag vanishes on the contact. -/
lemma gone_band (runs : s.Runs) {C : ℝ} (cap : s.Capacity C)
    {f : ℕ} (hq : 4 ≤ p^f) (cy : GField.cyclo (p^f - 1) ≤ L)
    (prep : Prepared (base p) L I.zone J.zone s.l s.h s.b s.fee (s.Miss I J) C f)
    (he : s.zone e) (per : z ^ p^f = z)
    (ok : ∀ (r t : L.G) (g : Gp p) {e' : Seam K} (_nn : 0 ≤ e')
      (_le : e' ≤ e) (_ne : e' ≠ 0) (_hue : e'.MonoHue L (label p L r t g))
      {n}, token I J L r t * n = n → ∀ {i}, Could s.l s.h I J i →
      Locked (.id _) n g i f → z * n = 0) :
    s.Gone (z * band I J) e := by
  have idem : IsIdempotentElem (band I J) := pane_idem ..
  have per' : (z * band I J) ^ p^f = z * band I J := by
    rw [mul_pow,per,← (show (p^f-1)+1=p^f by omega), idem.pow_succ_eq]
  refine refine_color runs per' (by omega) he L ?_
  rintro e' _ le ne σ hue he' d hd S ht
  rw [← token_sum _ _ L]
  simp only [Finset.mul_sum,map_sum]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
  by_cases h : ∀ g, label p L r t g ≠ σ
  · exact mismatch_zero he' hue _ _ h _ _
  push Not at h
  obtain ⟨g,rfl⟩ := h
  have tx := runs.trackX he' hd
  have race := s.couple.race (s.link he') tx (runs.trackY he' hd) (runs.stone he')
  suffices ∀ hs : 0 ≤ S-0, s.run he' (d - s.tx 0) hs (z * token I J L r t) = 0 by
    rw [map_zero,sub_zero,sub_zero] at this
    exact this ht
  intro hs
  refine race.vanished prep hq (token I J L r t) (token_id ..) ?_ g ?_ z ?_ ht
  · rw [token,band,← mul_assoc,pane_idem]
  · intro T ht' n hn sub i lock c lift j big
    have tg : tag p L r t * n = n := by conv_lhs => rw [← sub, ← mul_assoc,token_tag,sub]
    have hd' : s.wrap (d - s.tx 0) := by simpa using hd
    exact cap he' r t g hue hd' (sub_nonneg.mpr ht') hq cy hn tg lock lift
      (j:=j) (by simpa using big) le_rfl
  · intro n _ sub i h lock
    exact ok _ _ _ he'.nonneg le ne hue sub (not_not.mp h) lock

end Scene
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
