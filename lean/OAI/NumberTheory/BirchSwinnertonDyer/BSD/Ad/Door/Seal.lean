module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Make
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab.Supply

/-!
# Sealing a lock

Reduction of gate theorem to construction of a single jump letter.
Loop and arc words run at same lab settings; cost units give both
height and error targets.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Cal Sample H.Row Filter Common.TruncPath

variable {B : Latch} {t : Tip B.U} {a : Arc t.base B.one}
  {b : Batch B t a} {T : Tile} {W : Lab b T}
  {n : ℕ+} {q : b.J → Quill}
  {C Ca Cw : ℝ} {j : ℕ}

lemma loop {r : W.Ray} {A : EndOp b T j}
    (h : W.Sound j Ca r true (home b) (home b) ((n:ℕ) • 1) A)
    (ha : Ca ≤ C) (hn : ((n:ℕ):ℤ_[2]).valuation ≤ T.l*T.m) :
    LoopGate b T j W.rad (C * W.D) A :=
  (LoopGate.mk h.cert ⟨_, writes_range b T n hn, h.cold rfl⟩).mono
    le_rfl (mul_le_mul_of_nonneg_right ha W.big.le)

lemma arc {r : W.Ray} {X : EndOp b T j}
    (h : W.Sound j Cw r false (home b) (away b q) 0 X)
    (hw : Cw ≤ C) :
    ∃ V : EndChange b T j, V.mat = X ∧
      ArcGate b T j W.rad (C * W.D) (port b q T r.atLimit) V := by
  obtain ⟨hx,V,rfl,hy⟩ := h.hot rfl
  exact ⟨V,rfl,(ArcGate.mk h.cert (by rw [mul_assoc]; exact hx)
    (by rw [mul_assoc]; exact hy)).mono le_rfl (mul_le_mul_of_nonneg_right hw W.big.le)⟩

lemma combined (ha : Ca ≤ C) (hw : Cw ≤ C) (haw : Cw+Ca ≤ C)
    (a : W.Made j Ca true (home b) (home b) ((n:ℕ) • 1))
    (w : W.Made j Cw false (home b) (away b q) 0)
    (hn : ((n:ℕ):ℤ_[2]).valuation ≤ T.l*T.m)
    {target : ℝ} (ht : C * W.wear j - W.gain ≤ -target) :
    ∃ G : StripOp b T j, Affordable spine W.K G (C * W.ink j) ∧
      ∀ r : W.Ray, Spells b T j W.rad (C * W.D) target (port b q T r.atLimit)
        r.n r.g (eval G r.g.1 r.z) := by
  obtain ⟨A,hA,p⟩ := a
  obtain ⟨V,hV,l⟩ := w
  refine ⟨V ◆ A,(hV.mm hA).mono ?_, ?_⟩
  · rw [← add_mul]; exact mul_le_mul_of_nonneg_right haw (W.ink_pos j).le
  intro r
  obtain ⟨M,hM,p⟩ := p r
  obtain ⟨X,hX,l⟩ := l r
  obtain ⟨U,rfl,hU⟩ := arc hX hw
  refine ⟨M,U,r.tag (home b),loop hM ha hn,hU,?_⟩
  rw [← r.tag_away q, ← Mat.mm_assoc U.mat]
  exact (Match.error ((l.mm p).mono haw)).mono ht

public theorem CanJump.canForge (h : CanJump) : CanForge := by
  intro B t a b q
  obtain ⟨n,hn⟩ := Recipe.cold b
  obtain ⟨A,ha,p⟩ := h.compile hn
  obtain ⟨V,hv,w⟩ := h.compile (Recipe.hot b q)
  let C := V+A+1
  have ca : A ≤ C := by unfold C; linarith
  have cv : V ≤ C := by unfold C; linarith
  have cs : V+A ≤ C := by unfold C; linarith
  have c1 : 1 ≤ C := by unfold C; linarith
  obtain ⟨U,hs⟩ := Lab.supply c1 (p.and w)
  refine ⟨U, fun l h hl _ c β hc hb D₀ _ => ?_⟩
  obtain ⟨D,hD,hD1,hs⟩ := ((eventually_ge_atTop D₀).and
    ((eventually_ge_atTop 1).and (hs l h hl c β hc hb))).exists
  refine Forge.mono ?_ le_rfl hD
  refine ⟨C*D, one_le_mul_of_one_le_of_one_le c1 hD1, β/4,
    div_pos hb.1 (by norm_num), ?_⟩
  filter_upwards [hs,eventually_ge_atTop ((n:ℕ):ℤ_[2]).valuation] with m hm hm'
  obtain ⟨W,hs,p,w⟩ := hm
  choose G hh he using fun j =>
    combined ca cv cs (p j) (w j) (hm'.trans (Nat.le_mul_of_pos_left m hl)) (hs.error j)
  refine ⟨⟨W.K,W.S.rim W.L,G⟩,hs.finite,⟨W.S.rim_pos W.L,W.S.rim_small W.L W.high⟩,
    fun j => (hh j).mono (hs.height j), ?_⟩
  intro j g hg z hz
  obtain ⟨r,rfl,rfl,hr⟩ := W.ray_of_circle g (hs.window.symm ▸ hg) z hz
  rw [← hs.degree,neg_mul]
  exact ⟨_,_,⟨hr,mul_left_cancel₀ (by positivity) (r.high.trans hs.level)⟩,he j r⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
