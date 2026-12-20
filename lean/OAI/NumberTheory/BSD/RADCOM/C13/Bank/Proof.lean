module
public import OAI.NumberTheory.BSD.RADCOM.C13.BankTask
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Vertical
public import OAI.NumberTheory.BSD.RADCOM.C13.CenterDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Affine
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.RetroTheory
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Operations
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
import OAI.NumberTheory.BSD.RADCOM.C13.Bank.Base
import OAI.NumberTheory.BSD.RADCOM.C13.Bank.Retrofit
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD
import OAI.NumberTheory.BSD.RADCOM.C13.MixedProduct
import OAI.NumberTheory.BSD.RADCOM.C13.MixedRank
import OAI.NumberTheory.BSD.RADCOM.C13.StockAPI
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BoxSubmodel
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD

/-!
# Numbers on the mixed vertical pencil
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Opening
open Sheet Ob Arr Cut
open Translation Cube

section
variable {d : ℕ} {a : Fin d → ℚ} {w : ℚ}

theorem yDP (ha : ∀ i, 0 < a i) : (yWidth a).DP (Y d) :=
  ⟨⟨diagWidth_width .., (posDefOn_diagWidth y_injective).mpr ha⟩, diagWidth_isDiag ..⟩

theorem ancDP (hw : 0 < w) : (anchor d w).DP (Y d) := yDP (fun _ => hw)

theorem anc_mem (hw : 0 < w) : anchor d w ∈ mixedDom (Y d) {va} 0 :=
  (diagWidth_mem_zero y_injective).mpr (fun _ => hw)

theorem disj : Disjoint (Y d) {va} := by simp

theorem off_mem (hw : 0 < w) (t : Fin d → ℚ) :
    off w t ∈ mixedDom (Y d) {va} 0 :=
  (centerWidth_mem_zero y_injective disj (by simp) (by simp)).mpr (fun _ => hw)


theorem frame (hd : 0 < d) (hw : 0 < w) (t : Fin d → ℚ) :
    Match.Frame (Y d) {va} (off w t - anchor d w) where
  disjoint := disj
  color := by
    simp only [Y,Finset.mem_union,Finset.mem_image,Finset.mem_singleton]
    rintro _ (⟨_,_,rfl⟩|rfl) <;> simp
  width := (mem_mixedDom.mp (off_mem hw t)).1.sub (mem_mixedDom.mp (anc_mem hw)).1
  marker := by
    have e (t' : Fin d → ℚ) :
        (off w t').onSet (Y d) = anchor d w :=
      centerWidth_onSet _ _ _ _ _ y_mem (fun _ => va_notMem_Y _)
    have z : off w (0 : Fin d → ℚ) = anchor d w := centerWidth_zero ..
    rw [← z, HMat.onSet_sub,e,e,sub_self]
  markerless := by
    intro hempty
    have := card_Y d
    rw [hempty,Finset.card_empty] at this
    omega

private theorem volume (ha : ∀ i, 0 < a i) :
    ((yWidth a).restr (Y d)).detP = ∏ k, (a k : ℝ) := by
  have p := yDP ha
  rw [p.diag.restr_eq, HMat.detP_diag]
  calc
    _ = ∏ k : Y d, (yWidth a).diagonal k :=
      Finset.prod_congr rfl fun k _ => max_eq_left (p.pos k.property).le
    _ = ∏ k ∈ Y d, (yWidth a).diagonal k := Finset.prod_attach ..
    _ = _ := by
      rw [Y,Finset.prod_image y_injective.injOn]
      exact Finset.prod_congr rfl fun k _ => diagonal_diagWidth y_injective a k

end


theorem mass_nonneg [SlotTheory] {D : Coh} [D.Here]
    {P : GoodSet} {F : D.C.RF} (f : F.IsRF P)
    {B : Box} {Z} (hZ : D.Reg (F.S B B.mass) Z) :
    0 ≤ D.qdeg (F.S B B.mass) Z :=
  f.qdeg_S_nonneg (f.maxEval.eval_epi le_rfl) hZ

variable {T : Tower} [T.Bridge] {W D : Coh} [W.Coords] [D.Coords]
  {P : GoodSet} [W.RRegular P] [D.RRegular P] [EvalTheory] {G : QGroup}
  {i : W.Strong D} [i.Coords] {Q : Tests T W.N} {R : Rotation (W.evalBase P) G}
  {K : ℝ} {n : ℕ} {M : Mix T D n} {j : Fin n} {o : Renew.Output W D P G T}
  {d : ℕ} {v : PhaseV T W P G} {V : Vertical T D}
  {Q' : Tests T D.N} {s : PhaseV T D P G}
  (h : Stock i Q R K M j o (d := d) v V Q' s)
include h

variable {a : Fin d → ℚ} {w : ℚ}

theorem oldρ (ha : ∀ i, 0 < a i) : (v.q.rf (yWidth a)).ρ = ∏ k, (a k : ℝ) := by
  rw [PacketRF.rf, W.rho_rf, h.before.full.wall.rk (yDP ha).wallPD.valid, one_mul, volume ha]

theorem rho (ha : ∀ i, 0 < a i) : (Vertical.base v o (yWidth a)).ρ = ∏ k, (a k : ℝ) :=
  (base_ρ h (yDP ha)).trans (oldρ h ha)

theorem anchorρ (hw : 0 < w) : (Vertical.base v o (anchor d w)).ρ = (w : ℝ) ^ d := by
  rw [anchor,rho h (fun _ => hw)]
  simp

theorem rank (ha : ∀ i, 0 < a i) (B r) :
    D.r ((V.pen B r).obj (yWidth a)) = (∏ i, (a i : ℝ)) * B.mass := by
  rw [h.base_obj (yDP ha), (baseRF h (yDP ha)).rank_S, rho h ha]


theorem put [SlotTheory] (ha : ∀ i, 0 < a i) (B) :
    (D.slope ((V.pen B B.mass).obj (yWidth a))).put 0 = 0 := by
  have f := baseRF h (yDP ha)
  rw [h.base_obj (yDP ha), ← SLaw.lower_iff, (f.bundle_S ..).lower_iff]
  intro _ hZ
  rw [zero_mul]
  exact mass_nonneg f hZ

private theorem degree [SlotAffine] (ha : ∀ i, 0 < a i) (B r) (c : ℚ) :
    D.d ((V.pen B r).obj (yWidth a + c • (QMat.unitRow va).sq)) =
      (∏ i, (a i : ℝ)) * (D.d ((Vertical.base v o (anchor d 1)).S B r) + B.vol * c) := by
  have p := yDP ha
  have tw : (c • (QMat.unitRow va).sq).Width {va} := by
    rw [QMat.sq_unitRow]; exact (HMat.Width.diagId _).rat_smul _
  have e : (c • (QMat.unitRow va).sq).diagonal va = c := by
    simp [QMat.sq_unitRow,HMat.diagonal_rat_smul,HMat.diagonal_diagId]
  have f := baseRF h (ancDP one_pos)
  have m : (Vertical.base v o (anchor d 1)).ρ = 1 := by rw [anchorρ h one_pos]; simp
  have slope := f.degree_slope B r (r+c)
  rw [m,one_mul,add_sub_cancel_left] at slope
  rw [h.vertical.grid B r p tw, e, ← slope, add_sub_cancel, mul_comm]
  have sd := Coh.RRegular.sd (renewed h p tw) f (.slot B (r+c))
  rw [m,mul_one,renewed_ρ h p tw, oldρ h ha] at sd
  exact sd


theorem input (B r) : Match.Input (Y d) {va} (V.pen B r) where
  toEx := (h.vertical.mixed B r).toEx
  supp := (h.vertical.mixed B r).supp
  dom := (h.vertical.mixed B r).dom
  bun := h.vertical.bun ..
  rank := by
    refine ⟨B.mass,fun q hq => ?_⟩
    have e : q • HMat.diagId (Y d) = yWidth (fun _ : Fin d => q) :=
      (diagWidth_const y_injective q).symm
    rw [e, rank h (fun _ => hq), mul_comm]
    simp

theorem vertical [SlotAffine] (B r) :
    Center.Vertical (@y d) va (V.pen B r) B.mass
      (D.d ((Vertical.base v o (anchor d 1)).S B r)) B.vol where
  toEx := (h.vertical.mixed B r).toEx
  supp := (h.vertical.mixed B r).supp
  dom_eq := (h.vertical.mixed B r).dom
  bun := h.vertical.bun ..
  inj := y_injective
  ne i e := va_notMem_Y d (e ▸ y_mem i)
  color_y := color_y
  color_l := color_va
  rank ha := rank h ha B r
  deg ha := degree h ha B r


variable [SlotAffine] [Center.Service] [T.Laws]

theorem straight (p : D.IsoSatParams) (ha : ∀ i, 0 < a i) (t) :
    ∃ S, Center.Straight D.place p (fun j : Slot => V.pen j.1 j.2) (yWidth a) (yCenter a t) S :=
  Center.Service.straight y va D.extended h.sat p (fun z : Slot => V.pen z.1 z.2)
    (fun z => ⟨_,_,_,vertical h z.1 z.2⟩) ha t

theorem balance [SlotTheory] (B) : Balance d B (V.pen B B.mass) where
  rank ha := (rank h ha B B.mass).trans (mul_comm ..)
  put ha := put h ha B
  iso ha t := by
    obtain ⟨S,hS⟩ := straight h {} ha t
    exact ⟨S (B,B.mass), hS.on _, hS.iso _⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Opening

end

/-!
# Simultaneous maps respecting slot arrows
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Opening
open Sheet Ob Arr Cut
open Translation Cube

section
variable {T : Tower} {D : Coh} (V : Vertical T D)

abbrev pen (j : Slot) := V.pen j.1 j.2

def move : Edge → HMat ℕ → D.G.Arr
  | .res B C w => V.res B C w
  | .rad B p u w => V.rad B p u w

def shift (s : Special) := V.cross s.p s.h s.B s.C s.w

def nodes (A : HMat ℕ) : Slots D where
  node j := (pen V j).obj A
  edge e := move V e A
  special s := shift V s A

variable {ι : Type} (X : Slot → ι → HMat ℕ → D.G.Cut)

/-- All parameters needed for naturality and cut transport. -/
def params : D.IsoSatParams where
  ga := Set.range (Function.uncurry (move V))
  ca := Set.range (Function.uncurry (shift V))
  gc := Set.range (fun k : Slot × ι × HMat ℕ => X k.1 k.2.1 k.2.2)

private theorem ga (e A) : move V e A ∈ (params V X).ga := ⟨(e,A),rfl⟩
private theorem ca (s A) : shift V s A ∈ (params V X).ca := ⟨(s,A),rfl⟩
private theorem gc (j k A) : X j k A ∈ (params V X).gc := ⟨(j,k,A),rfl⟩

end

abbrev dom (d : ℕ) := mixedDom (Y d) {va} 0


variable {T : Tower} [T.Bridge] {W D : Coh} [W.Coords] [D.Coords]
  {P : GoodSet} [W.RRegular P] [D.RRegular P] [EvalTheory] {G : QGroup}
  {i : W.Strong D} [i.Coords] {Q : Tests T W.N} {R : Rotation (W.evalBase P) G}
  {K : ℝ} {n : ℕ} {M : Mix T D n} {j : Fin n} {o : Renew.Output W D P G T}
  {d : ℕ} {v : PhaseV T W P G} {V : Vertical T D}
  {Q' : Tests T D.N} {s : PhaseV T D P G}
  (h : Stock i Q R K M j o (d := d) v V Q' s)
include h

theorem dom_eq (u : Slot) : (pen V u).dom = dom d := (input h u.1 u.2).dom

theorem mem {A} (ha : A ∈ dom d) (u : Slot) : A ∈ (pen V u).dom := by
  rw [dom_eq h]
  exact ha

private theorem bun {A} (ha : A ∈ dom d) (u : Slot) :
    D.Bundle ((pen V u).obj A) :=
  (input h _ _).bun (mem h ha u)

theorem moving (e : Edge) :
    (pen V e.start).gen.Hom (pen V e.stop).gen (move V e) := by
  cases e with
  | res => exact h.vertical.res_hom ..
  | rad => exact h.vertical.rad_hom ..

private theorem shifting (s : Special) (hs : s.OK P) :
    ((pen V s.start).red (D.place s.p) s.h).Hom
      ((pen V s.stop).red (D.place s.p) s.h) (shift V s) :=
  h.vertical.cross_hom hs.hp hs.hh hs.cross _

private theorem nodesTyped {A} (ha : A ∈ dom d) : (nodes V A).Typed P where
  edge e := (moving h e).on ⟨mem h ha _, mem h ha _⟩
  special s hs := (shifting h s hs).on ⟨mem h ha _, mem h ha _⟩

private theorem into_base {A : HMat ℕ} (ha : A.DP (Y d)) {Z f}
    (p : Path P (nodes V A) Z f) :
    Path P (slots (Vertical.base v o A)) Z f :=
  p.congr_left (typed (baseRF h ha))
    (fun _ => (h.base_obj ha ..).symm)
    (fun
      | .res .. => (h.vertical.res_eq _ _ _ ha).symm
      | .rad .. => (h.vertical.rad_eq _ _ _ _ ha).symm)
    (fun _ hs => (h.vertical.cross_eq hs.hp hs.hh hs.cross _ ha).symm)


private theorem straight_path {A C} (ha : A ∈ dom d) (hc : C ∈ dom d)
    {S} (p : Center.Straight D.place
      (params V (fun _ (_ : Unit) _ => ⊥)) (pen V) A C S) :
    Path P (nodes V A) (nodes V C) (fun j => D.η.arr (S j)) where
  left := nodesTyped h ha
  right := nodesTyped h hc
  spec j := Coh.specIso_eta _ (bun h ha j) (p.on j) (p.iso j)
  edge e := p.natural _ _ (moving h e) (ga ..) (ga ..)
  special s hs := by
    have key (j) : shadow (nodes V A) (nodes V C) (fun j => D.η.arr (S j)) s j =
        (D.place s.p).redArr s.h (S j) :=
      ((D.place s.p).specializes_arr hs.hh (bun h ha j) (bun h hc j) (p.on j)).shadow
    rw [key,key]
    exact p.natural_red _ _ _ hs.hh (shifting h s hs) (ca ..) (ca ..)


theorem back [SlotAffine] [Center.Service] [T.Laws] {w : ℚ} (hw : 0 < w)
    (t : Fin d → ℚ) :
    ∃ f : Slot → D.C.Arr,
      (∀ j, (f j :ₒ (pen V j).obj (off w t) ⟶
        (Vertical.base v o (anchor d w)).S j.1 j.2) ∧ (f j).Iso) ∧
      Path P (nodes V (off w t)) (slots (Vertical.base v o (anchor d w)))
        (fun j => D.η.arr (f j)) := by
  obtain ⟨S,p⟩ := straight h (params V (fun _ (_ : Unit) _ => ⊥)) (a := fun _ => w)
    (fun _ => hw) t
  refine ⟨fun j => (S j).inv, fun j => ⟨?_, (p.iso j).inv⟩, ?_⟩
  · rw [← h.base_obj (ancDP hw)]
    have q : S j :ₒ (pen V j).obj (anchor d w) ⟶ (pen V j).obj (off w t) := p.on j
    change (S j).inv :ₒ _ ⟶ (pen V j).obj (anchor d w)
    wt
  · simp only [Map.arr_invT _ (p.iso _)]
    exact (into_base h (ancDP hw)
      (straight_path h (anc_mem hw) (off_mem hw t) p)).symm


variable {ι : Type} (X : Slot → ι → HMat ℕ → D.G.Cut)

private theorem match_path {A L} (ha : A ∈ dom d) (hc : A + L ∈ dom d)
    {F} (m : Match.Matches (Y d) {va} L D.place (params V X) (pen V) F) :
    Path P (nodes V A) (nodes V (A+L)) (fun j => F j A) where
  left := nodesTyped h ha
  right := nodesTyped h hc
  spec j :=
    (m.specIso j (mem h ha j)).reindex (fun p : {p : Nat.Primes // p ∈ P} => some p)
  edge e := m.natural _ _ (mem h ha _) (moving h e) (ga ..) (ga ..)
  special s hs :=
    m.natural_red _ _ _ hs.hh (mem h ha _) (shifting h s hs) (ca ..) (ca ..)

theorem forward [Match.Service] [T.Laws] {w : ℚ} (hw : 0 < w)
    (t : Fin d → ℚ) :
    ∃ f,
      Path P (slots ((model h).rf (anchor d w))) (nodes V (off w t)) f ∧
      ∀ j k, (pen V j).gen.LexCut (X j k) →
        (f j).map (X j k (anchor d w)) = X j k (off w t) := by
  obtain ⟨F,m⟩ := Match.Service.compare (frame h.pos hw t) D.extended h.sat
    (params V X) (pen V) (fun _ => input h ..)
  generalize hl : off w t - anchor d w = L at m
  have e : off w t = anchor d w + L := by rw [← hl,add_sub_cancel]
  rw [e]
  have l := renewalPath h (ancDP hw)
  refine ⟨_, l.trans (into_base h (ancDP hw)
    (match_path h X (anc_mem hw) (e ▸ off_mem hw t) m)), ?_⟩

  intro j k hx
  have he : (F j (anchor d w)).src = (model h).gS (anchor d w) j.1 j.2 := by
    rw [← match_obj h (ancDP hw), ← h.base_obj (ancDP hw)]
    exact (m.specIso j (mem h (anc_mem hw) _)).on.src
  rw [comp_id he]
  refine m.map j (anc_mem hw) (fun _ a => mem h a _) ?_ (gc ..) (gc ..)
  change ((pen V j).gen.over (dom d)).LexCut _
  rw [← dom_eq h j]
  exact hx

end OAI.NumberTheory.BSD.RADCOM.C13.Opening

end

/-!
# Opening the bank from cuts through the vertical pen
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Opening
open Sheet Ob Arr Cut
open Translation Cube Filter Topology

/-- Limit to zero at mass as a fixed box is translated. -/
def Cheap (p : Box → ℝ → ℝ) : Prop :=
  ∀ B : Box, Tendsto (fun t => p (B.translate t) (B.translate t).mass) atBot (𝓝 0)

theorem Cheap.sandwich {p q : Box → ℝ → ℝ} (h : Cheap q)
    (e : ∀ B : Box, 0 ≤ p B B.mass ∧ p B B.mass ≤ q B B.mass) : Cheap p :=
  fun B => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h B)
    (fun _ => (e _).1) (fun _ => (e _).2)

theorem Cheap.add {p q} (h : Cheap p) (k : Cheap q) : Cheap (fun B r => p B r + q B r) :=
  fun B => by simpa only [add_zero] using (h B).add (k B)

theorem vol (x y : ℝ) : Cheap (fun B _ => x * B.vol * y) := by
  intro B
  simp only [Box.vol_translate]
  simpa only [mul_zero, zero_mul] using
    (((Real.tendsto_exp_atBot.const_mul B.vol).const_mul x).mul_const y)

variable {T : Tower} [T.Bridge] {W D : Coh} [W.Coords] [D.Coords]
  {P : GoodSet} [W.RRegular P] [D.RRegular P] [EvalTheory] {G : QGroup}
  {i : W.Strong D} [i.Coords] {Q : Tests T W.N} {R : Rotation (W.evalBase P) G}
  {K : ℝ} {n : ℕ} {M : Mix T D n} {j : Fin n} {o : Renew.Output W D P G T}
  {d : ℕ} {v : PhaseV T W P G} {V : Vertical T D}
  {Q' : Tests T D.N} {s : PhaseV T D P G}
  (h : Stock i Q R K M j o (d := d) v V Q' s)
include h


theorem diag_cheap [SlotTheory] [RFTransport] [PacketRF.Pricing]
    {A : HMat ℕ} (ha : A.DP (Y d)) {k} (hk : k ∈ Y d) (g : T.E.dyadic) (b : ℝ) :
    Cheap (fun B r =>
      D.qdeg ((Vertical.base v o A).S B r) ((model h).axes A k B r g b)) := by
  let a := A.span (Y d) (QMat.unitRow k)
  have pa : 0 < a := (PacketRow.axis hk).span_pos ha.pd
  let c := K * PacketRF.coeff g (b/a)
  let δ := (A.restr (Y d)).detP
  have bound : Cheap (fun B _ => (1 * B.mass * δ) * (c * B.nuLo * (B.h / B.ell + a))) := by
    intro B
    simp only [Box.mass_translate, Box.band_translate, Band.nuLo_translate,
      Box.h_translate, Band.ell_translate]
    simpa only [mul_zero, zero_mul] using ((((Real.tendsto_exp_atBot.const_mul B.nuLo).const_mul c
      ).mul_const (B.h / B.ell + a)).const_mul (1 * B.mass * δ))
  apply bound.sandwich
  intro B
  have pp := packet_price h ha hk B.mass g b (B := B)
  refine ⟨mass_nonneg (baseRF h ha) pp.1, pp.2.trans ?_⟩
  have pr := h.before.full.qdeg_cut_le ha.wallPD.valid ha.pd (.axis hk) B g
    (x := b/a) (b := b) (.inl (div_mul_cancel₀ b pa.ne').symm)
  rw [h.before.full.rk_gS ha.wallPD.valid] at pr
  exact pr


theorem anchor_packets [PacketRF.Transport] {w : ℚ} (hw : 0 < w) :
    ((model h).rf (anchor d w)).IsRFPacketFam P (Y d) (fun _ => (w : ℝ))
      ((model h).axes (anchor d w)) := by
  have p := ancDP (d := d) hw
  have f := (full h).axes p.wallPD.valid p.pd p.diag
  have e {k} (hk : k ∈ Y d) : (anchor d w).diagonal k = w := by
    obtain ⟨z,-,rfl⟩ := Finset.mem_image.mp hk
    exact diagonal_diagWidth y_injective _ _
  refine ⟨fun hk => ?_,fun B r => ?_⟩
  · exact e hk ▸ f.packet hk
  · have m := f.fam B r
    exact ⟨m.le, fun hk => e hk ▸ m.fan hk, fun hk hl n => e hk ▸ m.stable hk hl n⟩

theorem box_lex (B C r) :
    (V.pen B r).gen.LexCut (fun A => (V.res B C r A).ker) := by
  have sub : (V.pen B r).gen.dom ⊆ (V.pen C r).gen.dom := by
    rw [Pen.gen_dom, Pen.gen_dom, (input h _ _).dom, (input h _ _).dom]
  have f := h.vertical.res_hom B C r
  rw [Pen.Hom,Set.inter_eq_left.mpr sub] at f
  exact f.lexCut_ker (input h C r).toEx.gen.toSeparated sub


def Through : Prop :=
  ∀ (B : Box) (r : ℝ) (k : ℕ) (g : T.E.dyadic) (b : ℝ), k ∈ Y d →
    ∃ X, (V.pen B r).gen.LexCut X ∧ (V.pen B r).RegCut X ∧
    ∀ (A : HMat ℕ), A.DP (Y d) → X A = (model h).axes A k B r g b

section
variable {w : ℚ} (hw : 0 < w) (t : Fin d → ℚ)
  (Z : Box → ℝ → HMat ℕ → D.G.Cut)
  (f : Slot → D.C.Arr)
  (fi : ∀ B r, (f (B,r) :ₒ (V.pen B r).obj (off w t) ⟶
        (Vertical.base v o (anchor d w)).S B r) ∧ (f (B,r)).Iso)

include hw fi

theorem cheap [SlotAffine] [Center.Service] [T.Laws] [SlotTheory] [RFTransport] [PacketRF.Pricing]
    {k} (hk : k ∈ Y d) (g b)
    (cuts : ∀ B r, (V.pen B r).gen.LexCut (Z B r) ∧ (V.pen B r).RegCut (Z B r) ∧
      ∀ (A : HMat ℕ), A.DP (Y d) → Z B r A = (model h).axes A k B r g b) :
    Cheap (fun B r => D.qdeg ((Vertical.base v o (anchor d w)).S B r)
      ((D.η.arr (f (B,r))).map (Z B r (off w t)))) := by
  have a : ∀ _ : Fin d, 0 < w := fun _ => hw
  have bpos : ∀ _ : Fin d, 0 < 2 * w := fun _ => mul_pos (by decide) hw
  have p := yDP bpos
  apply ((diag_cheap h p hk g b).add
    (vol (∏ _ : Fin d, 2*(w : ℝ)) (∑ i, 2 * (w : ℝ) * (t i : ℝ)^2))).sandwich
  intro B
  obtain ⟨lx,rx,e⟩ := cuts B B.mass
  obtain ⟨fon,fiso⟩ := fi B B.mass
  have r := rx (mem h (off_mem hw t) (B,B.mass))
  have m := baseRF h (ancDP hw)
  refine ⟨mass_nonneg m (r.map (m.bundle_S ..) fon), ?_⟩
  rw [(D.isom_eta r.bundle fon fiso).qdeg_map r, ← h.base_obj p, ← e _ p]
  exact Center.Service.cost (vertical h B B.mass) rx lx a (put h bpos B) t

end


theorem opens [SlotAffine] [Center.Service] [Match.Service] [T.Laws]
    [SlotTheory] [RFTransport] [PacketRF.Pricing] [PacketRF.Transport]
    (ext : Through h) {w : ℚ} (hw : 0 < w) (t : Fin d → ℚ) :
    ∃ b, Opened (model h) b w t V := by
  classical
  have dp := ancDP (d := d) hw
  unfold Through at ext
  choose! X hX using ext
  obtain ⟨f,fi,pf⟩ := back h hw t
  obtain ⟨g,pg,eg⟩ := forward h
    (fun j (k : ℕ × T.E.dyadic × ℝ) => X j.1 j.2 k.1 k.2.1 k.2.2) hw t
  have path := pg.trans pf
  let bank : Bank D T.E := {
    R := Vertical.base v o (anchor d w)
    σ := fun k B r l b => (D.η.arr (f (B,r))).map (X B r k l b (off w t)) }
  have packets k (hk : k ∈ Y d) B r l b :
      (D.η.arr (f (B,r)) ⊚ g (B,r)).map ((model h).axes (anchor d w) k B r l b) =
        bank.σ k B r l b := by
    obtain ⟨lx,_,e⟩ := hX B r k l b hk
    rw [map_comp, ← e _ dp, eg (B,r) (k,l,b) lx]
  refine ⟨bank, ?_, ?_, ?_⟩
  · refine ⟨baseRF h dp, anchorρ h hw, path.packets (anchor_packets h hw) packets, ?_, ?_⟩
    · intro k hk B r l b
      exact ((hX B r k l b hk).2.1 (mem h (off_mem hw t) (B,r))).map
        ((baseRF h dp).bundle_S ..) (fi (B,r)).1

    · intro k hk B l b
      exact cheap h hw t (fun U r => X U r k l b) f (fun U r => fi (U,r))
        hk l b (fun U r => hX U r k l b hk) B
  · intro B r
    exact ⟨_, path.spec (B,r), fun hk => packets _ hk B r,
      fun C => path.map_ker (.res B C r)⟩
  · intro B r
    refine ⟨f (B,r), (fi (B,r)).1, (fi (B,r)).2, ?_, ?_⟩
    · intro k hk l b
      obtain ⟨lx,_,e⟩ := hX B r k l b hk
      exact ⟨_, lx, e _ dp, rfl⟩
    · intro C
      refine ⟨_, box_lex h B C r, ?_, pf.map_ker (.res B C r)⟩
      rw [h.vertical.res_eq _ _ _ dp, match_res h dp]

end OAI.NumberTheory.BSD.RADCOM.C13.Opening

end

/-!
# Extending through the vertical pen and finishing the bank
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Opening
open Sheet Ob Arr Cut
open Translation Cube Pen


theorem reg_extend {T : Tower} [T.Laws] [Pen.Steps] {D : Coh} [D.Coords]
    {F : Pen T D.C} {m u : Finset ℕ} (h : F.IsMixed m u 0)
    (b : F.Bun) {X} (x : F.gen.LexCut X)
    (r : ∀ A : HMat ℕ, A.DP m → D.Reg (F.obj A) (X A)) :
    F.RegCut X := by
  have s : boxDom (dpDom m) (Pen.all u) ⊆ F.dom := by
    rintro _ ⟨a, ha, w, hw, rfl⟩
    rw [h.dom, ← mixedDom.product_pd_all h.disjoint]
    change w.Width u at hw
    have dp := mem_dpDom.mp ha
    exact mem_hull.mpr
      ⟨(dp.width.mono Finset.subset_union_left).add (hw.mono Finset.subset_union_right),
        _, mem_boxDom (mem_pdDom.mpr dp.toPD) hw, le_rfl⟩
  apply x.reg_cofinal h.toDomain b s
  · rw [h.supp]
    exact (dp_cofinal m).boxDom (cofinal_all u) h.disjoint
  rintro _ ⟨a, ha, w, hw, rfl⟩
  rw [add_comm a w]
  have dom : (F.slice u a).dom = Pen.all u := by
    ext c
    exact ⟨fun k => k.1, fun k => ⟨k, add_comm a c ▸ s (mem_boxDom ha k)⟩⟩
  have f := h.toEx.slice (show u ⊆ F.supp by rw [h.supp]; exact Finset.subset_union_right) a

  have xs : (F.slice u a).gen.LexCut (fun c => X (c+a)) := x.slice u a
  have flat := xs.flatCut_all (ℓ := Length.loc _) f.gen (fun _ _ => trivial) dom
  have mz : 0 ∈ (F.slice u a).dom := by rw [dom]; exact HMat.Width.zero
  exact flat.reg_all f.toDomain (b.slice ..) mz
    (show D.Reg (F.obj (0+a)) (X (0+a)) by rw [zero_add]; exact r a (mem_dpDom.mp ha))
    (show w ∈ (F.slice u a).dom by rw [dom]; exact hw)


section
variable {T : Tower} [T.Bridge] {W D : Coh} [W.Coords] [D.Coords]
  {P : GoodSet} [W.RRegular P] [D.RRegular P] [EvalTheory] {G : QGroup}
  {i : W.Strong D} [i.Coords] {Q : Tests T W.N} {R : Rotation (W.evalBase P) G}
  {K : ℝ} {n : ℕ} {M : Mix T D n} {j : Fin n} {o : Renew.Output W D P G T}
  {d : ℕ} {v : PhaseV T W P G} {V : Vertical T D}
  {Q' : Tests T D.N} {s : PhaseV T D P G}
  (h : Stock i Q R K M j o (d := d) v V Q' s)
include h

theorem through [T.Laws] [T.Levels] [Pen.Laws]
    [RFTransport] [PacketRF.Pricing] [VMark.VerticalTheory] [D.TorComplete] :
    Through h := by
  intro B r k g b hk
  let F := s.vertical B r
  let H := F.gen.prod o.J.gen
  let U := (V.pen B r).gen
  have f : F.PD (Y d) := h.finalStage.vertical_pd ..
  have j := h.renewal.valid.neutral
  have rdy : F.gen.Ready o.J.gen := .of_biexact
    (show Disjoint F.supp o.J.supp by rw [f.supp, j.supp]; exact disj)
    f.toLex.gen j.toLex.gen f.toLinear.gen j.toLinear.gen
  have cu := h.finalStage.packetCuts (fun _ hp => h.good hp)
  let X := s.packetKer B r k g b
  have x : F.gen.LexCut X := (cu.pec hk ..).lex
  let Y' := H.productCut F.gen o.J.gen X o.J.gen.full
  have y : H.LexBoxCut F.dom o.J.dom Y'
      (fun A t => X A * (D.η.ob (o.J.obj t)).full) :=
    rdy.product.productCut rdy.lex rdy.left rdy.right rdy.linear_left rdy.linear_right
      x o.J.gen.lexCut_full
  have dm : H.dom = U.dom := by
    rw [prod_dom, gen_supp, gen_supp, gen_dom, gen_dom, gen_dom,
      f.supp, j.supp, f.dom, j.dom_eq, mixedDom.product_pd_all disj,
      (h.vertical.mixed B r).dom]
  have iso : H.Iso U (V.cmp B r) := by
    unfold H F
    rw [h.gen_eq]
    exact h.vertical.cmp_iso ..

  rw [Pen.Iso, dm, Set.inter_self] at iso
  let Z := fun A => (V.cmp B r A).map (Y' A)
  have z : U.LexCut Z := y.toLexCut.map_iso dm.ge iso
  have za (A : HMat ℕ) (ha : A.DP (Y d)) :
      Z A = (model h).axes A k B r g b := by
    have ma : A ∈ F.dom := by rw [f.dom]; exact mem_pdDom.mpr ha.toPD
    have mz := j.mem HMat.Width.zero
    have ah : A ∈ H.dom := by simpa only [add_zero] using rdy.product.mem ma mz
    have cmp : V.cmp B r A = (H.obj A).id := by
      have eq := h.vertical.cmp_id B r ha HMat.Width.zero
      rw [add_zero] at eq
      rw [← (iso.on (dm ▸ ah)).src, eq]
      rfl
    have ys := y.split ma mz
    rw [add_zero, show X A = _ from cu.dp hk ha B r g b] at ys
    unfold Z
    rw [cmp, map_id, inf_of_le_left (y.le ah), ys]
    rfl
  refine ⟨Z, z, reg_extend (h.vertical.mixed B r) (h.vertical.bun ..) z ?_, za⟩
  intro A ha
  rw [za A ha, h.base_obj ha]
  exact (packet_price h ha hk r g b).1

end


public theorem openBank
    [SlotAffine] [SlotTheory] [Pen.Laws] [RFTransport]
    [PacketRF.Transport] [PacketRF.Pricing] [PacketRF.RetrofitTheory]
    [VMark.VerticalTheory] [Center.Service] [Match.Service] :
    OpenBank where
  exists_opened := by
    intros
    rename_i h
    exact ⟨balance h, model h, ok_model h, fun hw => opens h (through h) hw⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Opening

end
