module

public import OAI.NumberTheory.BSD.C03.Slope.Diamond
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Calls on a diamond

Across an exact diamond `a, b`, choose any two intervals in the left and
right hands respectively (both above `a ⊓ b`). Their join is a third interval
on which calls are the sum, since

* taking joins realizes the sum of scores;
* grading a cut along the two sides can only increase its score.

Assumes regular lower endpoints only; no regularity of upper endpoints,
no closedness.
-/

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

noncomputable section

variable {L : Type*} [RankLat L]

/-- Two intervals in a diamond. -/
public structure DiamondPair (D : Degree L) (a b x X y Y : L) : Prop where
  diamond : D.Diamond a b
  rx : D.reg x
  lx : a ⊓ b ≤ x
  mx : x ≤ X
  ux : X ≤ a
  ry : D.reg y
  ly : a ⊓ b ≤ y
  my : y ≤ Y
  uy : Y ≤ b

variable {D : Degree L} {a b x X y Y u v z : L} {t : ℝ}

namespace DiamondPair

public theorem symm (p : D.DiamondPair a b x X y Y) :
    D.DiamondPair b a y Y x X :=
  ⟨p.diamond.symm, p.ry, (inf_comm b a).le.trans p.ly, p.my, p.uy,
    p.rx, (inf_comm b a).le.trans p.lx, p.mx, p.ux⟩

public theorem reg (p : D.DiamondPair a b x X y Y) : D.reg (x ⊔ y) :=
  D.reg_sup p.rx p.ry

public theorem le (p : D.DiamondPair a b x X y Y) : x ⊔ y ≤ X ⊔ Y :=
  sup_le_sup p.mx p.my

/-- Degree gain in a cell. -/
private def s (D : Degree L) (t : ℝ) (l z : L) : ℝ :=
  D.d z - D.d l - t * (len z - len l)

private theorem s_delta (D : Degree L) (t : ℝ) (o l z : L) :
    s D t l z = s D t o z - s D t o l := by unfold s; ring

private theorem s_join (h : D.Diamond a b)
    (hu : D.reg u) (lu : a ⊓ b ≤ u) (uu : u ≤ a)
    (hv : D.reg v) (lv : a ⊓ b ≤ v) (uv : v ≤ b) :
    s D t (a ⊓ b) (u ⊔ v) = s D t (a ⊓ b) u + s D t (a ⊓ b) v := by
  have e : len (u ⊔ v) = len u + len v - len (a ⊓ b) := by
    rw [← len_val, (inf_le_inf uu uv).antisymm (le_inf lu lv)]
    abel
  rw [s, s, s, e, h.d_join hu lu uu hv lv uv]
  ring

private theorem s_split (h : D.Diamond a b)
    (hz : D.reg z) (uz : z ≤ a ⊔ b) :
    s D t (a ⊓ b) z ≤ s D t (a ⊓ b) (z ⊓ a) +
      s D t (a ⊓ b) ((z ⊔ a) ⊓ b) := by
  have e : a ⊔ ((z ⊔ a) ⊓ b) = z ⊔ a := by
    rw [inf_comm, ← sup_inf_assoc_of_le _ le_sup_right,
      inf_eq_right.mpr (sup_le uz le_sup_left)]
  have j := s_join (t := t) h h.left inf_le_left le_rfl
    (D.reg_inf (D.reg_sup hz h.left) h.right)
    (inf_le_inf le_sup_right le_rfl) inf_le_right
  rw [e] at j
  have m := congrArg (fun r => t * r) (len_val z a)
  change t * _ = t * _ at m
  cash only [m, D.supermod hz h.left, j] unfold [s]

private theorem join_low (p : D.DiamondPair a b x X y Y) :
    s D t (a ⊓ b) (x ⊔ y) = s D t (a ⊓ b) x + s D t (a ⊓ b) y :=
  s_join p.diamond p.rx p.lx (p.mx.trans p.ux) p.ry p.ly (p.my.trans p.uy)

private theorem join (p : D.DiamondPair a b x X y Y)
    (hu : D.reg u) (lu : x ≤ u) (uu : u ≤ X)
    (hv : D.reg v) (lv : y ≤ v) (uv : v ≤ Y) :
    s D t (x ⊔ y) (u ⊔ v) = s D t x u + s D t y v := by
  rw [s_delta _ _ (a ⊓ b), s_delta _ _ (a ⊓ b) x, s_delta _ _ (a ⊓ b) y,
    s_join p.diamond hu (p.lx.trans lu) (uu.trans p.ux)
      hv (p.ly.trans lv) (uv.trans p.uy), p.join_low]
  abel

private theorem clip (lx : a ⊓ b ≤ x) (ux : x ≤ a) (uy : y ≤ b) :
    (x ⊔ y) ⊓ a = x := by
  rw [sup_inf_assoc_of_le _ ux, inf_comm, sup_eq_left.mpr ((inf_le_inf le_rfl uy).trans lx)]

private theorem split (p : D.DiamondPair a b x X y Y)
    (hz : D.reg z) (lz : x ⊔ y ≤ z) (uz : z ≤ X ⊔ Y) (t : ℝ) :
    let u := z ⊓ a
    let v := (z ⊔ a) ⊓ b
    (D.reg u ∧ x ≤ u ∧ u ≤ X) ∧ (D.reg v ∧ y ≤ v ∧ v ≤ Y) ∧
      s D t (x ⊔ y) z ≤ s D t x u + s D t y v := by
  dsimp only
  constructor
  · exact ⟨D.reg_inf hz p.diamond.left,
      le_inf (le_sup_left.trans lz) (p.mx.trans p.ux),
      (inf_le_inf uz le_rfl).trans (clip (p.lx.trans p.mx) p.ux p.uy).le⟩
  constructor
  · have h : z ⊔ a ≤ Y ⊔ a :=
      sup_le (uz.trans (sup_le (p.ux.trans le_sup_right) le_sup_left)) le_sup_right
    exact ⟨D.reg_inf (D.reg_sup hz p.diamond.left) p.diamond.right,
      le_inf (le_sup_right.trans (lz.trans le_sup_left)) (p.my.trans p.uy),
      (inf_le_inf h le_rfl).trans (clip (p.symm.lx.trans p.my) p.uy le_rfl).le⟩
  rw [s_delta _ _ (a ⊓ b), s_delta _ _ (a ⊓ b) x, s_delta _ _ (a ⊓ b) y,
    p.join_low, ← add_sub_add_comm]
  exact sub_le_sub_right (s_split p.diamond hz (uz.trans (sup_le_sup p.ux p.uy))) _

public theorem call (p : D.DiamondPair a b x X y Y) (t : ℝ) :
    D.callBetween (x ⊔ y) (X ⊔ Y) t =
      D.callBetween x X t + D.callBetween y Y t := by
  apply le_antisymm
  · refine D.callBetween_le p.reg p.le fun z hz lz uz => ?_
    obtain ⟨⟨hu,lu,uu⟩,⟨hv,lv,uv⟩,le⟩ := p.split hz lz uz t
    exact le.trans (add_le_add (D.le_callBetween hu lu uu t) (D.le_callBetween hv lv uv t))
  · refine (le_sub_iff_add_le).mp (D.callBetween_le p.rx p.mx fun u hu lu uu => ?_)
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    refine D.callBetween_le p.ry p.my fun v hv lv uv => ?_
    rw [le_sub_iff_add_le']
    change s D t x u + s D t y v ≤ _
    rw [← p.join hu lu uu hv lv uv]
    exact D.le_callBetween (D.reg_sup hu hv) (sup_le_sup lu lv) (sup_le_sup uu uv) t

public theorem join_opt (p : D.DiamondPair a b x X y Y)
    (hu : D.OptBetween x X t u) (hv : D.OptBetween y Y t v) :
    D.OptBetween (x ⊔ y) (X ⊔ Y) t (u ⊔ v) := by
  refine ⟨D.reg_sup hu.reg hv.reg, sup_le_sup hu.lo hv.lo, sup_le_sup hu.hi hv.hi, ?_⟩
  rw [p.call, ← hu.eqBetween, ← hv.eqBetween]
  exact p.join hu.reg hu.lo hu.hi hv.reg hv.lo hv.hi

public theorem split_opt (p : D.DiamondPair a b x X y Y)
    (h : D.OptBetween (x ⊔ y) (X ⊔ Y) t z) :
    D.OptBetween x X t (z ⊓ a) ∧ D.OptBetween y Y t ((z ⊔ a) ⊓ b) := by
  obtain ⟨⟨hu,lu,uu⟩,⟨hv,lv,uv⟩,le⟩ := p.split h.reg h.lo h.hi t
  unfold s at le
  rw [h.eqBetween, p.call] at le
  have h₁ := D.le_callBetween hu lu uu t
  have h₂ := D.le_callBetween hv lv uv t
  exact ⟨⟨hu, lu, uu, by cash only [h₁,h₂,le]⟩,
    ⟨hv, lv, uv, by cash only [h₁,h₂,le]⟩⟩

public theorem split_opt' (p : D.DiamondPair a b x X y Y)
    (h : D.OptBetween (x ⊔ y) (X ⊔ Y) t z) :
    D.OptBetween y Y t (z ⊓ b) ∧ D.OptBetween x X t ((z ⊔ b) ⊓ a) :=
  p.symm.split_opt (by rwa [sup_comm y, sup_comm Y])

public theorem strict_of_opt (p : D.DiamondPair a b x X y Y)
    (hu : D.OptBetween x X t (D.strictBetween x X t))
    (hv : D.OptBetween y Y t (D.strictBetween y Y t)) :
    D.strictBetween (x ⊔ y) (X ⊔ Y) t = D.strictBetween x X t ⊔ D.strictBetween y Y t := by
  apply le_antisymm
  · exact sInf_le (p.join_opt hu hv)
  · exact le_sInf fun _ hz => sup_le
      ((sInf_le (p.split_opt hz).1).trans inf_le_left)
      ((sInf_le (p.split_opt' hz).1).trans inf_le_left)

private theorem le_parallel (hz : z ≤ a ⊔ b) :
    z ≤ ((z ⊔ b) ⊓ a) ⊔ ((z ⊔ a) ⊓ b) := by
  rw [inf_sup_assoc_of_le _ (inf_le_right.trans le_sup_right)]
  refine le_inf le_sup_left ?_
  rw [inf_comm, ← sup_inf_assoc_of_le _ le_sup_right]
  exact le_inf hz le_sup_left

public theorem weak_of_opt (p : D.DiamondPair a b x X y Y)
    (hu : D.OptBetween x X t (D.weakBetween x X t))
    (hv : D.OptBetween y Y t (D.weakBetween y Y t)) :
    D.weakBetween (x ⊔ y) (X ⊔ Y) t = D.weakBetween x X t ⊔ D.weakBetween y Y t := by
  apply le_antisymm
  · refine sSup_le fun z hz => ?_
    have h : D.OptBetween (x ⊔ y) (X ⊔ Y) t z := hz
    exact (le_parallel (h.hi.trans (sup_le_sup p.ux p.uy))).trans
      (sup_le_sup (le_sSup (p.split_opt' h).2) (le_sSup (p.split_opt h).2))
  · exact le_sSup (p.join_opt hu hv)

end DiamondPair

namespace Diamond

public theorem transposition (h : D.Diamond a b) :
    D.DiamondPair a b (a ⊓ b) a b b :=
  ⟨h, h.inf, le_rfl, inf_le_left, le_rfl, h.right, inf_le_right, le_rfl, le_rfl⟩

public theorem call (h : D.Diamond a b) (t : ℝ) :
    D.callBetween (a ⊓ b) a t = D.callBetween b (a ⊔ b) t := by
  have e : D.callBetween b b t = 0 := by
    refine le_antisymm (D.callBetween_le h.right le_rfl ?_)
      (D.callBetween_nonneg h.right le_rfl t)
    intro x hx lx ux
    simp [ux.antisymm lx]
  simpa only [sup_eq_right.mpr (show a ⊓ b ≤ b from inf_le_right), e, add_zero] using
    (h.transposition.call t).symm

public theorem botPair (h : D.Diamond a b) (hd : Disjoint a b)
    (hx : x ≤ a) (hy : y ≤ b) :
    D.DiamondPair a b ⊥ x ⊥ y :=
  ⟨h, D.reg_bot, hd.eq_bot.le, bot_le, hx, D.reg_bot, hd.eq_bot.le, bot_le, hy⟩

public theorem callOn_sup (h : D.Diamond a b) (hd : Disjoint a b)
    (hx : x ≤ a) (hy : y ≤ b) (t : ℝ) :
    D.callOn (x ⊔ y) t = D.callOn x t + D.callOn y t := by
  simpa using (h.botPair hd hx hy).call t

public theorem reg_sup_iff_disjoint (h : D.Diamond a b) (hd : Disjoint a b)
    (hx : x ≤ a) (hy : y ≤ b) :
    D.reg (x ⊔ y) ↔ D.reg x ∧ D.reg y := by
  refine ⟨fun r => ⟨?_, ?_⟩, fun ⟨rx,ry⟩ => D.reg_sup rx ry⟩
  · exact DiamondPair.clip (hd.eq_bot.le.trans bot_le) hx hy ▸ D.reg_inf r h.left
  · rw [sup_comm] at r
    exact DiamondPair.clip (hd.symm.eq_bot.le.trans bot_le) hy hx ▸ D.reg_inf r h.right

public theorem d_sup_disjoint (h : D.Diamond a b) (hd : Disjoint a b)
    (hx : x ≤ a) (hy : y ≤ b) (rx : D.reg x) (ry : D.reg y) :
    D.d (x ⊔ y) = D.d x + D.d y := by
  simpa [hd.eq_bot] using
    h.d_join rx (hd.eq_bot.le.trans bot_le) hx ry (hd.eq_bot.le.trans bot_le) hy

public theorem extd_sup_disjoint (h : D.Diamond a b) (hd : Disjoint a b)
    (hx : x ≤ a) (hy : y ≤ b) :
    D.extd (x ⊔ y) = D.extd x + D.extd y := by
  by_cases rx : D.reg x
  · by_cases ry : D.reg y
    · rw [D.extd_eq (D.reg_sup rx ry), D.extd_eq rx, D.extd_eq ry, h.d_sup_disjoint hd hx hy rx ry]
      rfl
    · simp [D.extd_not ry, h.reg_sup_iff_disjoint hd hx hy, ry]
  · simp [D.extd_not rx, h.reg_sup_iff_disjoint hd hx hy, rx]

end Diamond
end
end OAI.NumberTheory.BSD.Degree
