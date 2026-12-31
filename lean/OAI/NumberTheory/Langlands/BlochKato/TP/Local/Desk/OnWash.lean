module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Orders
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.OnAir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Wash

/-! # Taylor projection costs after pulse transfer -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk
variable {D : Desk}
section
variable [RadAPI]
variable {G : Coef} {v : D.Folio G} {p : Needle} {c : D.U} {w : ℝ}

abbrev veil (D : Desk) (p : Needle) := (D.low p.x).triangle (D.div p)

theorem veil_ok (D : Desk) (p) : PlaysWell (D.veil p) :=
  (D.low_ok p.x).tri (D.div_ok p)

private theorem lift_veil (hc : D.Frame p.x w c) (hv : v ∈ test (D.veil p) c w) (s : ℝ) :
    ∃ u ∈ D.initial p.x s, v-u ∈ D.finalGap p s ∧ u ∈ D.sheet c := by
  rcases le_total s w with hs|hs
  · obtain ⟨u,hu,hg⟩ := (D.low_ok p.x).split (D.div_ok p) hc.dry.damp hv (w-s) s (by linarith)
    exact ⟨u,low_initial hc.roof hs hu,div_final hc.dry.damp hg,(D.low_ok p.x).sheet hu⟩
  · have hv := (D.veil_ok p).sheet hv
    exact ⟨v,D.initial_mono _ hs (hc.initial hv),by simp,hv⟩

theorem boost (hc : D.Frame p.x w c) (hv : v ∈ D.sheet c) :
    v ∈ test (D.veil p) (c + w • D.waste p) w := by
  rcases le_total 0 w with hw|hw
  · apply (D.veil_ok p).beam (read_beam (D.veil_ok p).scene hc.span hw le_rfl) hv
  · rw [hc.gone hw hv]; exact AddSubgroup.zero_mem _

omit [RadAPI] in
theorem Frame.waste (hc : D.Frame p.x w c) :
    D.Frame p.x w (c + w • D.waste p) :=
  hc.add (.smul _ (.waste p)) (by simp)

theorem cursor (D : Desk) : D.Cursor where
  port p s G := {
    unique := initial_final
    write := fun v => by
      obtain ⟨c,hc,hv⟩ := get_sheet v
      have f : D.Frame p.x _ c := ⟨hc,rfl⟩
      obtain ⟨u,hu,hg,-⟩ := lift_veil f.waste (boost f hv) s
      exact ⟨u,hu,hg⟩ }

theorem seek_sheet [D.Cursor] (hc : D.Frame p.x w c)
    (hv : v ∈ test (D.veil p) c w) (s) :
    D.seek p s G v ∈ D.sheet c := by
  obtain ⟨u,hu,hg,hw⟩ := lift_veil hc hv s
  rwa [show D.seek p s G v = u from (D.edges ..).spec hu hg]

theorem wash (D : Desk) [D.Cursor] : D.Wash where
  seek hc hv := seek_sheet hc.waste (boost hc hv) _
  cut := by
    intro G x c s v hc hv
    have f : D.Frame (stamp x 0).x (D.roofline x c) c := ⟨hc,rfl⟩
    apply seek_sheet f
    rcases le_total 0 (D.roofline x c) with hw|hw
    · have h := D.veil_ok (stamp x 0)
      exact h.beam (cut_beam h.scene f.span hw) hv
    · rw [f.gone hw hv]
      exact AddSubgroup.zero_mem _

theorem mask_ok (D : Desk) (x S) : PlaysWell (D.mask x S) :=
  (Shape.meetAll_sound D.exc.radial
    (fun e : ↥S => D.jet_ok x e)).change (rate_mask _)

omit [RadAPI] in
private theorem mask_final (r : Orders) (hc : Damp c)
    (hv : v ∈ test (D.mask r.x r.S) c (r.S.card * r.l)) (b) (hb : b ∈ r.S) :
    v ∈ D.finalGap (stamp r.x b) r.l := by
  change v.val ∈ (D.mask r.x r.S).pulse G c (r.S.card * r.l) at hv
  have hp : (0:ℝ) < r.S.card := by exact_mod_cast Finset.card_pos.mpr ⟨b,hb⟩
  rw [mask,(D.allCenters_regular ..).change_pulse G (rate_mask _),
    posPart_eq_self.mpr (mul_nonneg hp.le r.hl), mul_div_cancel_left₀ _ hp.ne',
    allCenters, Shape.meetAll_pulse D.closed (fun e : r.S => D.jet_regular r.x e),
    AddSubgroup.mem_inf, AddSubgroup.mem_iInf] at hv
  exact div_final hc (hv.2 ⟨b,hb⟩)

theorem supply (D : Desk) [D.Cursor] [D.Wash] (hl : D.w.l = aperture) : D.Supply where
  width x := congrFun hl x.2
  read := D.tone_seek
  cut := D.tone_cut
  find := by
    intro r G c v hc hv
    let d := c + D.fare r.x.1 r.due
    have hd : D.Frame r.x r.total d := hc.fee ..
    have h := D.jet_ok r.x r.a
    have k := D.mask_ok r.x r.S
    have t : v ∈ test ((D.jet r.x r.a).triangle (D.mask r.x r.S)) d r.total := by
      unfold d Orders.due
      rw [map_smul]
      exact (h.tri k).beam (many_beam D.pairs (h.tri k).scene r.ne hc.span r.nonneg) hv
    obtain ⟨z,hz,hu⟩ := h.split k hd.dry.damp t r.t (r.S.card*r.l) le_rfl
    refine ⟨_,r.mem.mpr ⟨hd.initial (k.sheet hu),mask_final r hd.dry.damp hu⟩,?_,k.sheet hu⟩
    rw [sub_sub_cancel]
    exact div_final hd.dry.damp hz

end

namespace PlaysWell

variable {x : Q} {X : RShape D} {E : TwinShape D}

theorem first (h : PlaysWell X) : PlaysWell (X.change (Prod.fst : ℝ × ℝ → ℝ)) :=
  h.alter Shape.rate_fst

theorem second (h : PlaysWell X) : PlaysWell (X.change (Prod.snd : ℝ × ℝ → ℝ)) :=
  h.alter Shape.rate_snd

variable {G : Coef} {v : D.Folio G} {c : D.U} {w s t : ℝ}

theorem at_first (h : PlaysWell X)
    (hv : v ∈ test (X.change Prod.fst) c (s,t)) : v ∈ test X c s :=
  h.at_level (h.as_test Shape.rate_fst hv)
    ((le_posPart s).trans (le_posPart s⁺))

theorem at_second (h : PlaysWell X)
    (hv : v ∈ test (X.change Prod.snd) c (s,t)) : v ∈ test X c t :=
  h.at_level (h.as_test Shape.rate_snd hv)
    ((le_posPart t).trans (le_posPart t⁺))

theorem initial' (hw : D.roofline x c = w)
    (hv : v ∈ test (D.low x) c (w-s)) : v ∈ D.initial x s := by
  rcases le_total s w with hs|hs
  · exact low_initial hw hs hv
  · exact ⟨_,(D.low_ok x).sheet hv,hw.trans_le hs⟩

variable [RadAPI]

theorem entwine (h : PlaysWell X) (k : PlaysWell E) (x : Q) : PlaysWell (braid x X E) :=
  (D.low_ok x).second.pair (h.second.cap k)

/-- Reading respecting an auxiliary shape. -/
theorem keep [D.Cursor] {p : Needle} (k : PlaysWell E)
    (hc : Damp c) (hw : D.roofline p.x c = w)
    (hv : v ∈ test (braid p.x (D.div p) E) c (t,w)) (s) :
    D.seek p s G v ∈ test E c (t,0) ∧
      v - D.seek p s G v ∈ test E c (t,s) := by
  have h := D.low_ok p.x
  have f := D.div_ok p
  obtain ⟨hz,u,hu,hg⟩ := h.second.split2 (f.second.cap k) hc hv (w-s) s (by linarith)
  obtain ⟨hg,he⟩ := f.second.cap_test k hg
  have e : D.seek p s G v = u :=
    (D.edges ..).spec (initial' hw (h.at_second hu)) (div_final hc (f.at_second hg))
  rw [e]
  refine ⟨?_,he⟩
  exact sub_sub_cancel v u ▸ (test E c (t,0)).sub_mem (f.second.cap_test k hz).2
    (k.at_level he ⟨le_posPart _,posPart_nonneg _⟩)

end PlaysWell

theorem mobile [RadAPI] (D : Desk) [D.Cursor] [D.Wash] : D.Mobile where
  high := read_out
  low := by
    intro p q G s t v ho hg
    rcases le_total t 0 with ht|ht
    · exact final_zero ht _
    obtain ⟨w,hw,hw'⟩ := get_initial v p.x 0
    obtain ⟨c,hc,hv⟩ := get_frame hw'
    have h := D.div_ok q
    have r := ((D.div_ok p).entwine h.first p.x).scene
    obtain ⟨d,hd,he,hv'⟩ := screen_pulse r ho hc.dry hv hc.span hw ht hg
    rw [hd.span] at he
    exact div_final hd.damp (h.at_first (h.first.keep hd.damp he hv' s).1)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
