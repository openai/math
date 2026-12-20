module

public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Noon
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Jet
import OAI.NumberTheory.BSD.RADCOM.C14.Pad.Basic
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register

/-! # Stage supply from Beacon -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Stage
open Beacon Sheet Coh OAI.NumberTheory.ShaFiniteness Filter

variable {W : Coh} [W.Coords] {p : Param}

private lemma lodge_good [BackAPI] [Book.EncAPI]
    {G : Type} [AddCommGroup G] [Fintype G]
    {g : Gadget W p G} {τ : ℝ} (hg : g.Good τ)
    {Z : Sector W (p.Labels G)} (v : W.Place)
    (e : Z.Even) (here : Z.Here v) :
    (g.lodge Z).Good v where
  pkt := g.pkt.register
  sep := g.u.register.mul hg.aux
  regular := hg.regular
  even := e
  here := here
  on r := ⟨g.src_move .., g.tgt_move ..⟩
  iso r := g.iso_move ..
  zero := by
    dsimp only [Gadget.lodge]
    simp [Param.dotPkt, Param.dotX, Param.dotE]
  add r s := by
    dsimp only [Gadget.lodge]
    simp only [Param.dotPkt_add]
    rw [g.move_add g.pkt]

private lemma digit {N : ℕ} [NeZero N] (r : ZMod N) :
    |((r.val : ℤ) : ℝ)| ≤ N := by
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast r.val_lt.le

variable [BackAPI] [Book.EncAPI] [Affordable.API]
variable {E : Curve} {q : Param} {σ : Type} {J : ℝ}
  {P : Polar W (E.grid p.D) p.D σ} {g : Gadget W p (E.grid p.D)}
  {b : g.book.Enc (ZMod (B q))}

omit [BackAPI] in
private lemma detect (sp : g.Spark b) (fg : Flare q P g)
    {a w : ℝ} (fit : Fits q J 1 (B q) w p.D a (1e-21 / 2))
    (l : Lamp W (E.grid p.D)) (hl : W.Register l.host)
    (hot : P.Lights J w (lens (fun _ : Fin 1 => l))) :
    g.Detects b l.host (fun r => l.packet r a) := by
  have fit' : Fits q J (1:ℕ) (B q) w p.D a (1e-21 / 2) := by simpa using fit
  have aB : 1 ≤ (B q : ℝ) := by exact_mod_cast NeZero.pos (B q)
  have h := fg.bound (by decide) aB hot fit' b (fun r _ => r.val) (fun r _ => digit r)
  simp only [Lens.Bound, lens, show Finset.univ = {(0:Fin 1)} from rfl,
    Finset.ten_singleton, dot, Finset.sum_singleton] at h
  obtain ⟨Y,hY,rays⟩ := h
  have hcell r := rays (fun _ => r) (fun _ => a) (fun _ => fit.deep.left) le_rfl
  constructor
  · have bundle := ((b.register.bundle.mul sp.good.regular.bundle).mul hl.bundle)
    exact Affordable.finset_sup bundle _ fun r _ => (hcell r).1
  · refine le_trans (OAI.NumberTheory.HeckeWeil.AR.len_mono ?_) hY
    exact Finset.sup_le fun r _ => (hcell r).2

open Terrain

omit [Affordable.API] in
private lemma noon (sp : g.Spark b) (fg : Flare q P g)
    (wide : ∀ w ∈ Set.Icc ((p.A0:ℝ)/2) (2*p.A0),
      Fits q J p.d p.W w p.D (gate p) (p.P ^ (-0.1 : ℝ)))
    (hot : ∀ (t : Fin p.d → ℝ) {w}, 1 ≤ w →
      P.Lights J w (lens (fun i => jetLamp W E p.D (t i) w)))
    (Z : Sector W (Labels E p)) :
    Noon E p (g.lodge Z) where
  orbit := rfl
  good := lodge_good sp.good
  lit t w hw := by
    have fit := wide w
      ⟨(half_le_self (A_pos p).le).trans hw.1, hw.2⟩
    have aW : 1 ≤ (p.W : ℝ) := by exact_mod_cast NeZero.pos p.W
    obtain ⟨Y, hY, cell⟩ := fg.bound p.d_pos aW (hot t fit.width) fit g.pkt
      (fun r i => (r.1 i).val) (fun _ _ => digit _)
    refine ⟨Y, hY.trans ?_, cell⟩
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Terrain.err p)) (W.r_nonneg _)

public lemma torch [JetBeacon] [Beacon.Lit] [Flame]
    (E : Curve) (book : W.Bookable) :
    ∃ (m f : ℕ) (h : ℚ), 0 < m ∧ 0 < f ∧ h ∈ Set.Ioo 0 0.01 ∧
      ∀ᶠ p : Param in large, ∃ (g : Gadget W p (E.grid p.D))
        (b : g.book.Enc (ZMod m)), g.Spark b ∧ Rays E g b f h ∧
        ∀ Z, Noon E p (g.lodge Z) := by
  obtain ⟨J, hJ, lamps⟩ := JetBeacon.lamps W E
  have big : ∀ᶠ q : Param in large, J ≤ q.t :=
    (tendsto_natCast_atTop_atTop.comp Param.tendsto_t).eventually (eventually_ge_atTop J)
  obtain ⟨q,hq⟩ := big.exists
  refine ⟨B q, f q, h₀ q, NeZero.pos _, NeZero.pos _, ?_, ?_⟩
  · rw [Set.mem_Ioo, ← Rat.cast_lt (K := ℝ), ← Rat.cast_lt (K := ℝ) (p := h₀ q)]
    push_cast
    exact h₀_bounds q
  filter_upwards [outer q J ⟨hJ,hq⟩] with p ⟨reach, fit, wide⟩
  obtain ⟨σ, _, _, Z, c, orth, full, shine⟩ := lamps p.D (E.grid_stage_le p)
  obtain ⟨P, ready, hot⟩ := Lit.illuminates hJ Z orth full c
    (fun w hw => ⟨_, shine 0 w hw⟩)
  obtain ⟨g,b,sp,fg⟩ := Flame.kindle q p reach book hq P ready
  refine ⟨g,b,sp,fun t => ?_, noon sp fg wide
    (fun _ {_} hw => hot p.d_pos hw _ (fun _ => shine _ _ hw))⟩
  exact detect sp fg fit _ (shine t _ fit.width).reg
    (hot (by decide) fit.width _ (fun _ => shine _ _ fit.width))

end OAI.NumberTheory.BSD.RADCOM.C14.Stage
