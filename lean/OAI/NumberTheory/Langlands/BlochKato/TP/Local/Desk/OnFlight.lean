module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.OnTouch

/-! # Degree estimates after pulse transfer -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk
variable {D : Desk}
variable {G : Coef} {v : D.Folio G} {u w s : ℝ} {c : D.U}

private def total (T : RShape D) := T.change fun p : ℝ × ℝ => p.1+p.2

private theorem total_ok {T : RShape D} (h : PlaysWell T) :
    PlaysWell (total T) := h.alter (Shape.rate_fst.plus Shape.rate_snd)

private theorem of_total {T : RShape D} (h : PlaysWell T)
    (hv : v ∈ test (total T) c (u,s)) : v ∈ test T c (u+s) :=
  h.at_level (h.as_test (Shape.rate_fst.plus Shape.rate_snd) hv)
    ((add_le_add (le_posPart u) (le_posPart s)).trans (le_posPart _))

variable [RadAPI]

private theorem descend {x y : Q} (hc : Damp c)
    (hx : D.roofline x c = u) (hy : D.roofline y c = w)
    (hv : v ∈ test (D.downhill x y) c s) : v ∈ D.down x y (u+w-s) := by
  rw [down,AddSubgroup.mem_iInf]
  intro t
  obtain ⟨_,hz,hh⟩ := (D.low_ok x).split (D.low_ok y) hc hv
    (u-t) (w-(u+w-s-t)) (by linarith)
  exact AddSubgroup.mem_sup.mpr
    ⟨_,PlaysWell.initial' hx hz,_,PlaysWell.initial' hy hh,add_sub_cancel ..⟩

variable [D.Cursor]

section Line
variable (i : ℕ) {x y : ℕ} (hne : x ≠ y) (a b : Intpt)

private theorem soar {t} (hx : v ∈ D.initial (i,x) u) (hy : v ∈ D.initial (i,y) w) :
    D.lineRead i hne a s G v ∈ D.down (i,x) (i,y) (u+w) ∧
    ∃ z ∈ D.down (i,x) (i,y) (u+w+(-s+t)),
      D.lineRead i hne b t G (v - D.lineRead i hne a s G v) =
        D.lineRead i hne b t G z := by
  rcases le_total u 0 with hu|hu
  · rw [initial_zero hx hu]
    refine ⟨by simp, 0, AddSubgroup.zero_mem _, by simp⟩
  have ha := D.div_ok (Latch.line i hne a).needle
  have hb := D.div_ok (Latch.line i hne b).needle
  have h : PlaysWell (D.downhill (i,x) (i,y)) := (D.low_ok _).tri (D.low_ok _)
  have m := hb.second.pair (total_ok h)
  have f := ha.entwine m (i,x)
  have he : (i,x) ≠ (i,y) := by simpa
  obtain ⟨c,fx,fy,hv⟩ := get_two he hx hy
  obtain ⟨k,hk⟩ := fork_beam h.reg m.reg f.scene fx.span hu
  let d := c + u • (D.top (i,y) + k • D.H i)
  have hd : Damp d := (fx.dry.add (.smul _ (.add (.top _) (.smul _ (.arch _))))).damp
  have ex : D.roofline (i,x) d = u := by simp [d,roofline_add,fx.roof,hne.symm]
  have ey : D.roofline (i,y) d = w+u := by simp [d,roofline_add,fy.roof]
  obtain ⟨hl,hr⟩ := m.keep (p := (Latch.line i hne a).needle) hd ex (f.beam hk hv) s
  constructor
  · have hl := (hb.second.split2 (total_ok h) hd hl 0 0 (by simp)).1
    rw [show u+w = u+(w+u)-(u+0) by ring]
    exact descend hd ex ey (of_total h hl)
  · obtain ⟨-,_,hz,hz'⟩ :=
      hb.second.split2 (total_ok h) hd hr t (s-t) (by linarith)
    rw [show u+w+(-s+t) = u+(w+u)-(u+(s-t)) by ring]
    exact ⟨_, descend hd ex ey (of_total h hz'), erase (div_final hd (hb.at_second hz)) _⟩

theorem soar_down (hx : v ∈ D.initial (i,x) u) (hy : v ∈ D.initial (i,y) w) :
    D.lineRead i hne a s G v ∈ D.down (i,x) (i,y) (u+w) :=
  (soar i hne a a (t:=s) hx hy).1

theorem soar_drop [D.Mobile] {t}
    (hx : v ∈ D.initial (i,x) u) (hy : v ∈ D.initial (i,y) w) :
    D.lineRead i hne b t G (v - D.lineRead i hne a s G v) ∈
      D.down (i,x) (i,y) (u+w+(-s+t)) := by
  obtain ⟨_,hz,e⟩ := (soar i hne a b (s:=s) (t:=t) hx hy).2
  rw [e]
  exact down_map (fun _ _ _ => soar_down i hne b) hz

end Line

omit [D.Cursor] [RadAPI] in
private theorem unary_late {x : Q} {d : D.U} (hd : 0 ≤ d)
    (h : D.lo x c - s * D.lo x d ≤ -w)
    (hv : v ∈ test (Shape.unary D.B d) c s) :
    v ∈ D.finalFreq x w := by
  have hp : 0 ≤ D.lo x d := (map_zero _).symm.trans_le (D.lo_mono _ hd)
  change v.val ∈ (Shape.unary D.B d).pulse G c s at hv
  rw [Shape.unary_pulse G D.closed hd] at hv
  refine final_iff.mpr ⟨_,hv,?_⟩
  rw [map_sub,map_smul,smul_eq_mul]
  exact (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (le_posPart _) hp)).trans h

omit [D.Cursor] in
private theorem ascend (g : Latch) (hc : Damp c)
    (hx : D.lo g.x c = 0) (hy : D.lo g.y c = -w)
    (hv : v ∈ test (D.uphill g) c u) : v ∈ D.up g.x g.y g.n (u+g.n*w) := by
  rw [up,AddSubgroup.mem_iInf]
  intro t
  have f := D.bot_nonneg g.x
  have h := smul_nonneg (inv_nonneg.mpr g.np.le) (D.bot_nonneg g.y)
  obtain ⟨_,hz,hh⟩ := (D.unary_ok f).split (D.unary_ok h) hc hv t (u-t) (by linarith)
  refine AddSubgroup.mem_sup.mpr
    ⟨_,unary_late f ?_ hz,_,unary_late h ?_ hh,add_sub_cancel ..⟩
  · simp [hx]
  · simp [hy]
    apply le_of_eq
    have := g.np.ne'
    field_simp
    ring

private theorem soar_up {g : Latch} (hg : g.c = 0) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hx : v ∈ D.finalFreq g.x u) (hy : v ∈ D.finalFreq g.y w) :
    g.see D s G v ∈ D.up g.x g.y g.n (u+g.n*w) := by
  obtain ⟨a,ha,hv⟩ := get_initial v g.x u
  obtain ⟨b,hb,hv⟩ := get_frame hv
  let c := b + (-w) • D.bot g.y
  have hc : D.roofline g.x c = a := by simp [c,roofline_add,hb.roof]
  have lx : D.lo g.x c = 0 := by simp [c,hb.dry _,g.apart'.symm]
  have hca : D.span g.x c = a := by simp [span_eq,hc,lx]
  have hv : v ∈ D.sheet c :=
    fold_late (final_iff.mp hy) hv (by simp [hb.dry _])
  have hv : v ∈ D.sheet (c-u • D.bot g.x) := by
    rw [sub_eq_add_neg,← neg_smul u (D.bot g.x)]
    exact fold_late (final_iff.mp hx) hv (by simp [lx])
  have h : PlaysWell (D.uphill g) :=
    (D.unary_ok (D.bot_nonneg _)).tri (D.unary_ok
      (smul_nonneg (inv_nonneg.mpr g.np.le) (D.bot_nonneg _)))
  have f := (D.div_ok g.needle).entwine h.first g.x
  obtain ⟨k,hk⟩ := crest_beam hg h.reg f.scene hca hu ha
  let d := a • ((g.n:ℝ)⁻¹ • D.top g.y + k • D.H g.i)
  have hd : Dry d := .smul _ (.add (.smul _ (.top _)) (.smul _ (.arch _)))
  have cb : c ≤ b := by
    unfold c
    rw [neg_smul w (D.bot g.y)]
    exact add_le_of_nonpos_right (neg_nonpos.mpr (smul_nonneg hw (D.bot_nonneg _)))
  have he : Damp (c+d) := ⟨_,add_le_add cb le_rfl,hb.dry.add hd⟩
  have ex : D.roofline g.x (c+d) = a := by simp [d,roofline_add,hc,g.apart'.symm]
  have hz := (h.first.keep (p := g.needle) he ex (f.beam hk hv) s).1
  exact ascend g he (by simp [hd _,lx]) (by simp [hd _,c,hb.dry _]) (h.at_first hz)

omit [RadAPI] [D.Cursor] in
private theorem positive {x} (h : v ∈ D.finalFreq x s) : v ∈ D.finalFreq x (max s 0) := by
  rcases le_total s 0 with hs|hs
  · exact final_zero (max_le hs le_rfl) v
  · rwa [max_eq_left hs]

theorem flight (D : Desk) [D.Cursor] [D.Mobile] : D.Flight where
  down := by intros; apply soar_down <;> assumption
  drop := by intros; apply soar_drop <;> assumption
  up := by
    intro g s _ _ _ _ hg hx hy
    apply D.up_anti _ _ g.np _ (soar_up hg (le_max_right ..) (le_max_right ..)
      (positive hx) (positive hy))
    exact add_le_add (le_max_left ..) (mul_le_mul_of_nonneg_left (le_max_left ..) g.np.le)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
