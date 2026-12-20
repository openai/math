module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Two.Transform
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Bridge
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Matches
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total

/-!
# Shear and horizontals

The horizontal packet of depth r on axis i of plain width maps after shear
into the wall along the signed sum of axes. A section into a larger diagonal
width carries this wall into the paired rectangle kernel if that wall matches
its labels and covers the requested depths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SecondDiff
open HMat Sheet

section
open LitMult
variable [Coh.MarkerAPI] (W : Coh) [W.Coords] {s : Finset ℕ}

lemma map_act_im {E : Curve} {A B d : HMat ℕ} {x y : LitMult E}
    (ha : A.PD s) (hb : B.PD s) (ha' : (A-d).PD s) (hb' : (B-d).PD s)
    (hx : Adm (B-A) x) (hy : Adm d y) :
    (W.act E A B x).map (W.act E (A-d) A y).im ≤ (W.act E (B-d) B y).im := by
  have ha'' : Adm (A-(A-d)) y := by rwa [sub_sub_cancel]
  have hb'' : Adm (B-(B-d)) y := by rwa [sub_sub_cancel]
  have hx' : Adm ((B-d)-(A-d)) x := by rwa [sub_sub_sub_cancel_right]
  rw [← Arr.im_comp, W.act_comp ha' ha hb ha'' hx, mul_comm x y,
    ← W.act_comp ha' hb' hb hx' hb'', Arr.im_comp]
  exact Arr.map_le_im ..

variable [Arithmetic]

lemma map_hpull_wall {E : Curve} {h : Color} {A B : HMat ℕ} {v : QRow ℕ} {g}
    {r : ℚ} {S : QMat ℕ ℕ} (ha : A.PD s) (hb : B.PD s)
    (hv : v.Integral True (fun _ => h) color)
    (hg : IsOfFinAddOrder (g : (h.curve E).Point KB)) (hr : 0 ≤ r)
    (he : B-A = r • v.sq)
    (hs : S.Integral True color color)
    (ha' : (A.pull S).PD s) (hb' : (B.pull S).PD s) :
    (W.η.arr (W.hpull E B S)).map (W.act E A B (wall E h v g r)).im ≤
      (W.act E (A.pull S) (B.pull S) (wall E h (v*S) g r)).im := by
  have h1 : Adm (B-A) (wall E h v g r) := he.symm ▸ adm_wall _ hv hg hr
  have h2 : Adm (B.pull S - A.pull S) (wall E h (v*S) g r) := by
    have he' : B.pull S - A.pull S = r • (v*S).sq := by
      rw [← sub_pull, he, QMat.sq_mul, ← Rat.cast_smul_eq_qsmul ℝ, smul_pull,
        Rat.cast_smul_eq_qsmul]
    rw [he']
    exact adm_wall _ (hv.mul hs) hg hr
  rw [← Arr.im_comp, W.hpull_act ha hb h1 hs rfl ha' hb', he, Arr.im_comp,
    ← W.act_congr ha' hb' h2 (pull_wall E hv hg hr hs).symm]
  exact Arr.map_le_im ..

end

namespace Pair
variable {s : Finset ℕ} (p : Pair s) {h : Color} {b n r : ℚ}

def site {G : Type} [AddCommGroup G] (g : ℕ → G) : G :=
  g p.i + p.sign • g p.j

lemma matched {E : Curve} (hc : color p.i = h) (hr : 0 ≤ r)
    (g : ℕ → (h.curve E).dyadic) {d : ℕ → ℝ} (hi : 0 ≤ d p.i) (hj : 0 ≤ d p.j)
    (hd : d p.i + d p.j ≤ r) :
    MatchedWall E h s {p.i,p.j} p.row (p.site g).val r (fun k => g k) d := by
  have hc' := p.color_eq.symm.trans hc
  have hh : E.RowHit h {p.i,p.j} (fun k => g k) p.row (p.site g).val :=
    (E.hit p.i _ (by simp) hc).add ((E.hit p.j _ (by simp) hc').zsmul p.sign)
  have hax : ∀ i ∈ ({p.i,p.j} : Finset ℕ), color i = h := by simp [hc, hc']
  exact {
    sub := Finset.insert_subset p.hi (Finset.singleton_subset_iff.mpr p.hj)
    axes := hax
    ray := ⟨hh.integral, hh.cols, p.row_ne⟩
    site := (p.site g).property
    nonneg := hr
    sites := fun i _ => (g i).property
    matched := hh.matches hax
    depths := by simp [hi, hj]
    total := by simpa [p.ne] using hd
  }

lemma canPull {A : HMat ℕ} (ha : A.PD s) : Coh.CanPull A p.shear :=
  ⟨p.integral_shear, s, s, ha, p.pull_pd ha, rfl⟩

variable (W : Coh) [W.Coords]

def shearMap (E : Curve) (b n : ℚ) : W.G.Arr :=
  W.η.arr (W.hpull E (p.plain b n) p.shear)

lemma shearMap_on (E : Curve) (b n) :
    p.shearMap W E b n :ₒ W.η.ob (W.horiz E (p.plain b n)) ⟶ W.η.ob (W.horiz E (p.D b n)) := by
  constructor
  · rw [shearMap, W.η.src_arr, W.src_hpull]
  · rw [shearMap, W.η.tgt_arr, W.tgt_hpull, p.pull_plain]

variable [Coh.MarkerAPI]

lemma iso_shearMap (E : Curve) (hb : 0 < b) (hn : 0 < n) :
    (p.shearMap W E b n).Iso := by
  have ha := (p.dp hb hn).toPD
  have hd := (p.wall hb hn).toPD
  have h₁ := W.hpull_comp E (p.canPull ha) (p.rev.canPull (p.pull_pd ha))
  rw [p.pull_plain, p.shear_rev, W.hpull_diagId E ha] at h₁
  have h₂ := W.hpull_comp E (p.rev.canPull hd) (p.canPull (p.rev.pull_pd hd))
  rw [p.pull_D hb hn, p.rev_shear, W.hpull_diagId E hd] at h₂
  rw [shearMap]
  apply W.η.iso_arrT
  exact ⟨Arr.mono_of_left_inv (h₁.trans (by rw [W.src_hpull])),
    Arr.epi_of_right_inv (h₂.trans (by rw [W.tgt_hpull, p.pull_plain]))⟩

variable [LitMult.Arithmetic] [Coh.HJetAPI]

lemma map_shearMap {E : Curve} (hc : color p.i = h)
    (hb : 0 < b) (hr : 0 ≤ r) (hn : r < n) (g : (h.curve E).dyadic) :
    (p.shearMap W E b n).map (W.hjet E h (p.plain b n) p.i g r) ≤
      (W.act E (p.D b n - r • p.row.sq) (p.D b n) (LitMult.wall E h p.row g r)).im := by
  subst h
  have hg : IsOfFinAddOrder g.val := (Color.curve _ E).dyadic_le_tors g.property
  have h₁ := (p.dp hb (sub_pos.mpr hn)).toPD
  have h₂ := p.dp hb (hr.trans_lt hn)
  have hr' : (r : ℝ) < (p.plain b n).diagonal p.i := by rwa [p.plain_diagonal, Rat.cast_lt]
  have ea : p.plain b (n-r) = p.plain b n - r • diagId {p.i} := by
    rw [plain, plain, sub_smul, sub_add_eq_add_sub]
  have hm := map_hpull_wall W h₁ h₂.toPD (QMat.Graded.unitRow _) hg hr
    (by rw [ea, sub_sub_cancel, QMat.sq_unitRow])
    p.integral_shear (p.pull_pd h₁) (p.pull_pd h₂.toPD)
  rw [p.shear_row, p.pull_plain, p.pull_plain, p.D_sub, ea,
    W.act_axis_im E h₂ p.hi rfl hg hr hr'] at hm
  exact hm

variable [Tower.BaseMultAPI]

lemma map_mark_pair (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (hc : color p.i = h)
    (hb : 0 < b) (hr : 0 ≤ r) (hn : r < n)
    {A : HMat ℕ} (ha : A.DP s) (hle : p.D b n ≤ A)
    {x} (hx : x ∈ T.H (A - p.D b n))
    (g : ℕ → (h.curve T.E).dyadic) {d : ℕ → ℝ} (hi : 0 ≤ d p.i) (hj : 0 ≤ d p.j)
    (hd : d p.i + d p.j ≤ r) :
    (W.η.arr (W.mark T (p.D b n) A x)).map
        ((p.shearMap W T.E b n).map (W.hjet T.E h (p.plain b n) p.i (p.site g).val r)) ≤
      W.hjet T.E h A p.i (g p.i) (d p.i) ⊔ W.hjet T.E h A p.j (g p.j) (d p.j) := by
  refine le_trans (Arr.map_mono _ (p.map_shearMap W hc hb hr hn (p.site g))) ?_
  have he := (p.wall hb (hr.trans_lt hn)).toPD
  rw [W.eta_mark T he ha.toPD hx]
  have he' : (p.D b n - r • p.row.sq).PD s := by
    rw [← p.D_sub]
    exact (p.wall hb (sub_pos.mpr hn)).toPD
  have ha' : (A - r • p.row.sq).PD s := by
    simpa only [sub_add_eq_add_sub (p.D b n), add_sub_cancel] using
      he'.add_nonneg (ha.toWidth.sub he.toWidth) (sub_nonneg.mpr hle)
  have hg : IsOfFinAddOrder (p.site g).val := (h.curve T.E).dyadic_le_tors (p.site g).property
  have hm := p.matched hc hr g hi hj hd
  refine (map_act_im W he ha.toPD he' ha'
    (T.adm_baseMult (ha.allowed.sub he.allowed) hx)
    (LitMult.adm_wall T.E hm.ray.integral hg hr)).trans ?_
  simpa using W.act_wall_matched T.E ha ha' hm

end Pair
end OAI.NumberTheory.BSD.RADCOM.SecondDiff
