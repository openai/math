module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.AddAPI
import OAI.ArithmeticGeometry.Langlands.Viaduct.Riser.Rail.Crossrail
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.WireSys.Triple

/-!
# From Sums to additive projection

One cut-price test per variable exposes the law.
If `a`, `b` are optimizers at `s`, `t`, then outside the stripe
`k = {a or b}` the product cannot beat `s+t`.
Otherwise, amplify and pack the two quotient intervals on wires,
their product packing the quotient over k; that contradicts Sums there.
Intersect over stripes: we get order, thus equality by equal means.
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Stripe

open NumberTheory.Langlands

open scoped Ac
open Riser WireSys

variable {W : Ac.{0}} [Tensor W] {B H : WireSys W}
  [B.Attained] [H.Complete] {X Y Z : W} {i : B.Emb H}

def Gain (i : B.Emb H) (F : Score (H.pred X)) (s : ℝ) (a : B.pred X) : Prop :=
  ∃ y, a ≤ y ∧ s * (rk y - rk a) < F.pair (.ind (i y)) - F.pair (.ind (i a))

theorem Gain.ne {F : Score (H.pred X)} {s a} (h : Gain i F s a) : a ≠ ⊤ := by
  rintro rfl
  obtain ⟨y, hy, h⟩ := h
  simp [top_unique hy] at h

theorem Gain.expand {F : Score (H.pred X)} {s a} (h : Gain i F s a)
    (b : RankHom (B.pred X) (B.pred Y)) (p : RankHom (H.pred X) (H.pred Y))
    (hp : 0 < p.scale) (e : b.scale = p.scale) (eq : ∀ x, i (b x) = p (i x)) :
    Gain i (p.mapScore F) s (b a) := by
  obtain ⟨y, hy, h⟩ := h
  use b y, b.monotone hy
  rw [eq, eq, ← p.mapScore_ind, ← p.mapScore_ind, p.pair_mapScore, p.pair_mapScore,
      b.rk_apply, b.rk_apply, e, ← mul_sub, mul_left_comm, ← mul_sub]
  exact mul_lt_mul_of_pos_left h hp

theorem safe {F : Score (H.pred X)} (hF : F.L1)
    {s t a} (h : ¬ Gain i F s a) (ht : s < t) :
    (proj i F).ge t ≤ a := by
  let x := (bearing (i.rankHom X) F).ge t
  have h₁ := Bearing.opt (i.rankHom X) hF t (x ⊓ a)
  have h₂ := Score.supermodular_pair_ind hF (i x) (i a)
  simp only [Emb.rankHom_apply, ← i.app_inf, ← i.app_sup] at h₁ h₂
  by_contra e
  have hx : a < x ⊔ a := lt_of_le_not_ge le_sup_right (fun H => e (le_sup_left.trans H))
  apply h
  use x ⊔ a, le_sup_right
  apply (mul_lt_mul_of_pos_right ht (sub_pos.mpr (rk_strictMono hx))).trans_le
  linear_combination h₁ + h₂ + t * rk_sup_add_rk_inf x a

theorem append (S : WireSys W) [S.Independent] (a : S.pred X) (b : S.pred Y) (Z : W) :
    S.rankCyl12 Z ((S.pair X Y).rect a b) =
      (S.pair _ _).rect a (S.ten.cyl Z b) := by
  rw [S.pair_rect, S.pair_rect, TensorPP.rect, TensorPP.rect, map_inf,
    rankCyl12_apply, rankCyl12_apply, S.ten.lcyl_cyl_eq, TensorPP.cyl12, S.ten.cyl_assoc]

variable [B.Independent] [H.Independent] {a : B.pred X} {b : B.pred Y}

def Bad (i : B.Emb H) (a : B.pred X) (b : B.pred Y) : Prop :=
  ∃ (F : Score (H.pred X)) (G : Score (H.pred Y)) (s t : ℝ),
    F.Bounded ∧ G.Bounded ∧
    Bearing.Best (i.rankHom X) F s a ∧ Bearing.Best (i.rankHom Y) G t b ∧
    Gain i ((H.pair X Y).tensor F G) (s + t)
      ((B.pair X Y).rect a ⊤ ⊔ (B.pair X Y).rect ⊤ b)

theorem Bad.lt (h : Bad i a b) : b < ⊤ := by
  obtain ⟨_, _, _, _, -, -, -, -, g⟩ := h
  refine lt_of_le_of_ne le_top fun e => g.ne ?_
  simp [e]

theorem Bad.swap (h : Bad i a b) : Bad i b a := by
  obtain ⟨F, G, s, t, hf, hg, ha, hb, g⟩ := h
  use G, F, t, s, hg, hf, hb, ha
  let e := tBraid X Y
  have h₁ := g.expand (B.rankIso e) (H.rankIso e) (by simp) rfl (i.app_map _)
  rw [map_sup, B.rankIso_apply, B.rankIso_apply, B.pair_rect, B.pair_rect,
      B.ten.braid_rect, B.ten.braid_rect, sup_comm,
      (H.pair X Y).mapScore_tensor F G (H.pair Y X).swap (.id _) (.id _),
      RankHom.id_mapScore, RankHom.id_mapScore, IndepPair.swap_tensor, add_comm] at h₁
  · exact h₁
  · simp [e, H.ten.braid_rect, IndepPair.swap_rect]

theorem Bad.expand (h : Bad i a b) (hZ : 0 < B.mass Z) : Bad i a (B.ten.cyl Z b) := by
  obtain ⟨F, G, s, t, hf, hg, ha, hb, g⟩ := h
  use F, (H.rankCyl Z).mapScore G, s, t, hf, hg.mapScore _, ha,
    Cylinder.best_cyl t i hg.l2.l1 hb
  have h₁ := g.expand (B.rankCyl12 Z) (H.rankCyl12 Z)
    (by simpa [← i.mass_eq]) (by simp [i.mass_eq]) (by simp [TensorPP.cyl12])
  rwa [map_sup, append, append, B.ten.cyl_top,
       (H.pair X Y).mapScore_tensor F G (H.pair X (Y ⊗ₒ Z)) (.id _) (H.rankCyl Z) _
        (fun x y => append H x y Z), RankHom.id_mapScore] at h₁

variable [B.HasTransverse]

theorem Bad.into (h : Bad i a b) :
    ∃ (Y V : W) (b : B.pred Y), Bad i a b ∧ Nonempty (Rail b ⊤ V) := by
  obtain ⟨Y, V, b, _, ⟨hb, rfl⟩, -, hv⟩ := amplify
    (fun x y => Bad i a x ∧ y = ⊤)
    (fun p Z hz => ⟨p.1.expand hz, by rw [p.2, B.ten.cyl_top]⟩) ⟨h, rfl⟩ h.lt
  exact ⟨Y, V, b, hb, hv⟩

theorem no_bad (hs : Sums i) (h : Bad i a b) : False := by
  obtain ⟨Y, V, b, h, ⟨q⟩⟩ := h.into
  obtain ⟨X, U, a, h, ⟨p⟩⟩ := h.swap.into
  obtain ⟨F, G, s, t, hf, hg, ha, hb, y, hy, gain⟩ := h.swap
  have bound := hs ((p.rebase i).bounded hf) ((q.rebase i).bounded hg)
    (p.thin hf.l2.l1 ha) (q.thin hg.l2.l1 hb) ((p.cross q).pack y)
  have hy' : y ≤ (B.pair X Y).rect ⊤ ⊤ := by simp
  rw [← Rail.drop_rebase_tensor, Rail.pack_emb,
    Rail.pair _ (hf.tensor _ hg).l2.l1 _ (i.app_le_app.mpr hy) (i.app_le_app.mpr hy'),
    Rail.rk_pack _ hy hy'] at bound
  exact gain.not_ge bound

theorem intersect {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (F G : Score L) {x : L} {z : ℝ} (h : ∀ s t, s + t < z → x ≤ F.ge s ⊔ G.ge t) :
    x ≤ (F + G).ge z := by
  have hf := F.realizes_fst G
  have hg := F.realizes_snd G
  have hk := hf.add hg
  let I := {p : ℚ × ℚ // (p.1 : ℝ) + p.2 < z}
  let D (p : I) := {w : ℝ × ℝ | (p.val.1 : ℝ) ≤ w.1} ∪ {w | (p.val.2 : ℝ) ≤ w.2}
  have hd (p : I) : UpperEvent (D p) := (hf.event_ge _).union (hg.event_ge _)
  rw [← hk.cut_ge]
  refine le_trans ?_ ((F.pairGrid G).cut_mono (.iInter hd) (hk.event_ge z) ?_)
  · rw [Grid.cut_iInter _ hd]
    refine le_iInf fun p => ?_
    unfold D
    rw [Grid.cut_union _ (hf.event_ge _) (hg.event_ge _), hf.cut_ge, hg.cut_ge]
    exact h _ _ p.property
  · intro w hw
    change z ≤ w.1 + w.2
    by_contra! e
    obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr e)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn
      (lt_sub_iff_add_lt'.mpr (lt_sub_iff_add_lt.mp hp'))
    exact (Set.mem_iInter.mp hw ⟨(p, q), lt_sub_iff_add_lt'.mp hq'⟩).elim hp.not_ge hq.not_ge

theorem expectation (S : WireSys W) [S.Complete] [S.Independent]
    {F : Score (S.pred X)} {G : Score (S.pred Y)} (hf : F.L1) (hg : G.L1) :
    ((S.pair X Y).tensor F G).mean = S.mass Y * F.mean + S.mass X * G.mean := by
  rw [IndepPair.tensor, Score.mean_add (hf.mapScore _) (hg.mapScore _),
      RankHom.mean_mapScore, RankHom.mean_mapScore]
  rfl

public theorem close (hs : Sums i) : Additive i := by
  intro X Y F G hf hg
  have hp : (proj i F).Bounded := Bearing.bounded _ rfl hf
  have hq : (proj i G).Bounded := Bearing.bounded _ rfl hg
  have hk := (hf.tensor (H.pair X Y) hg).l2.l1
  refine Score.eq_of_le_of_mean_ge (Bearing.l1 ..) (hp.tensor _ hq).l2.l1 ?_ ?_
  · intro z
    refine intersect _ _ fun s t h => ?_
    have hz := safe (i := i) hk
      (fun g => no_bad hs ⟨F, G, s, t, hf, hg,
        Bearing.opt _ hf.l2.l1 s, Bearing.opt _ hg.l2.l1 t, g⟩) h
    rw [IndepPair.rect_top, IndepPair.top_rect] at hz
    exact hz
  · rw [expectation _ hp.l2.l1 hq.l2.l1, proj, proj, proj, Bearing.mean _ hf.l2.l1,
      Bearing.mean _ hg.l2.l1, Bearing.mean _ hk, expectation _ hf.l2.l1 hg.l2.l1,
      i.mass_eq, i.mass_eq]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Stripe
