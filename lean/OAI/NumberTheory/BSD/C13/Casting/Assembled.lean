module

public import OAI.NumberTheory.BSD.C13.Assemble
public import OAI.NumberTheory.BSD.C13.Amplify.API
public import OAI.NumberTheory.BSD.C13.Casting.Exposure.API
public import OAI.NumberTheory.BSD.C13.Change.Move
public import OAI.NumberTheory.BSD.C13.Casting.Panel
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Core
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.AG.Marks.API

import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.C13.Casting.Focus
import OAI.NumberTheory.BSD.C07.Pair.Mean.Slopes
import OAI.NumberTheory.BSD.C13.Casting.Stock
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.Cat.Form.PoleTensor

-- See BSD.AG.Marks.Hom.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

set_option autoImplicit false
noncomputable section

/-!
## Total system

For a fixed box at its mass-width, supply the Total module with
a negative (interface for lifting the geometry and calibration),
ambient calibration, amplification base, and centered projection to
the intended pattern before vertical return, up to a neutral rank-one factor.
All gates and centers are still variable here.

This internal interface lets us hide the XP, mask, probe comparison,
pure-section, pencil, etc arguments in the rest of the assembly.
-/

namespace OAI.NumberTheory.BSD.C13.Casting
open C07 BSD.Mixed OrderDual

variable [RFClosed]
  {X : Case} {S : ArithSys} {G : PhaseGroup}
  {d : ℕ} {D : Kit S X.E G (Fin d)}
  (J : Joint X D)
  (F : Bank X S) (L : Layout X d) (B : Box)

section
variable
  (a c : ℚ) (t : Fin d → ℚ)

abbrev centerObj :=
  (J.V B B.m).eval (vWidth X (fun _ => a) t) ⊗ᵦ F.turn L.dir L.slots t c

def centerPattern : Pattern d (centerObj J F L B a c t).DCut :=
  Pattern.pair
    (fun b => toDual ((J.sub B B.m b).eval (vWidth X (fun _ => a) t)))
    (fun i g r => toDual ((J.packet B B.m i g r).eval (vWidth X (fun _ => a) t)))
    (F.tab L.dir L.slots t c)

end

variable (P : Probes X.E S.A.N)

structure Total where
  T : BLex (widthChart X.E L.total) S.A
  linear : T.IsLinear S.k
  good {W} : L.totalSplit.pos W → T.Good W
  light : Light L.totalSplit T
  tiles : Tiles
  inlay : Inlay tiles light
  pat : Pattern d T.gen.Cutᵒᵈ
  neg : Negative L B D inlay pat
  anchored (a c) : light.Anchored P L.pairs (L.pairs.center a c 0)
  base (g : Gate B) : Amplify.Base L.pairs (g.base L.pairs) g.α g.γ B.band.lower B.m light
  center (a c : ℚ) (hc : 0 < c) (t : Fin d → ℚ) :
    ∃ (K : S.A.Bundle)
      (e : T.eval (Amplify.site L.pairs a c t) ≅ᵦ centerObj J F L B a c t ⊗ᵦ K),
      K.Neutral ∧ K.rank = 1 ∧
        (centerPattern J F L B a c t).Carries
          (pat.eval (Amplify.site L.pairs a c t)) B (project e.fiber)

structure Totals : Prop where
  build {X : Case} {S : ArithSys} {G : PhaseGroup}
    {d : ℕ} {D : Kit S X.E G (Fin d)}
    (J : Joint X D) (F : Bank X S) (L : Layout X d) (B : Box)
    (P : Probes X.E S.A.N) (hp : P.Good S.k.N)
    (hrefs : ∀ i q, (P.dH (F.aux L.refs) 0).entry (L.extra q) (L.mu i) = qb q)
    (hdiag : ∀ i ∈ L.refs, (P.dH (F.aux L.refs) 0).entry i i = 1)
    {K} (hD : D.Valid K) (ha : J.Aligns) (hr : J.Realized F L.dir) :
    Nonempty (Total J F L B P)

end OAI.NumberTheory.BSD.C13.Casting

/-! ## Building Total -/

namespace OAI.NumberTheory.BSD.C13.Casting.Build
open AC AG C07 BSD.Mixed ShaFiniteness Stage Obj OrderDual

variable [RFClosed]
  {X : Case} {S : ArithSys} {G : PhaseGroup}
  {d : ℕ} {F : Bank X S} {L : Layout X d} {B : Box}
  {D : Kit S X.E G (Fin d)}
  {J : Joint X D}
  (p : Panel F L (J.V B B.m))
  (s : Sheet F L)

def split [stage.GradeAPI] (a c t : Fin d → ℚ) :
    p.T.eval (L.pairs.center a c t) ≅ᵦ
      (J.V B B.m).eval (vWidth X a t) ⊗ᵦ (F.side L).eval (L.hWidth c t) :=
  p.box.splitTo L.parts_total_side _ _ _
    (vWidth_good ..) (L.side_width_good ..) (L.center_eq ..)

/-! ### Ambient estimates -/

section

variable [stage.GradeAPI] [SlotAPI] [CenterLaw] {K : ℝ}

include s

theorem ambient (hD : D.Valid K) {a c : Fin d → ℚ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (t : Fin d → ℚ) :
    let T := p.T.eval (L.pairs.center a c t)
    T.rank = B.m * L.totalSplit.vol (L.pairs.coef a c) ∧
    T.mass = (p.T.eval (L.pairs.center a c 0)).mass ∧
    T.SlopesGE 0 := by
  dsimp only
  have b := (J.weighed B B.m).compare_center
    ((vPositive_iff X a).mpr ha) (vShift_centers X t) .zero
  rw [add_zero, add_zero, ← vWidth_eq, ← vWidth_zero_eq] at b
  refine ⟨?_, ?_, ?_⟩
  · rw [(split p a c t).rank_eq, Bundle.rank_tens, s.rank _ hc, b.rank_eq,
      (J.diag B B.m ha).rank_eq, PacketSys.slot, (D.pkt.pre _).slot_rank, hD.rho_diag ha,
      widthProd_eq, L.pairs.vol_coef, Finset.prod_mul_distrib, mul_assoc, mul_left_comm (∏ i, (a i : ℝ))]
  · rw [(split p a c t).mass_eq, (split p a c 0).mass_eq, Bundle.mass_tens, Bundle.mass_tens,
      (s.neutral _ hc t).1, (s.neutral _ hc 0).1, zero_mul, zero_mul, b.mass, b.rank_eq,
      s.rank _ hc, s.rank _ hc]
  · rw [(split p a c t).slopesGE_iff]
    exact (b.slopesGE ((J.diag B B.m ha).slopesGE_iff.mpr
      ((D.pkt.pre _).slopesGE_slot le_rfl))).tens_zero (s.neutral _ hc t).slopesGE

/-- The base for amplification. -/
theorem base (hD : D.Valid K) {l : Light L.totalSplit p.T}
    (hl : l.lamp = L.lamp)
    (lower : ∀ n i, B.band.lower ≤ ‖(l.mesh n).point i‖ ^ 2)
    (g : Gate B) :
    Amplify.Base L.pairs (g.base L.pairs) g.α g.γ B.band.lower B.m l where
  threshold := rfl
  vert := g.alpha_pos.le
  horiz := g.gamma_pos.le
  freq := B.band.lower_pos
  factor := B.m_pos
  lam := by rw [hl]; rfl
  refs i := by rw [hl]; exact L.lamp_mu_mem i
  lower := lower
  good _ := p.good
  rank a c h :=
    have k := (g.tail_center_iff L.pairs).mp h
    (ambient p s hD k.v_pos k.h_pos 0).1
  conserved a c h t :=
    have k := (g.tail_center_iff L.pairs).mp h
    (ambient p s hD k.v_pos k.h_pos t).2.1
  call a c h := by
    refine ⟨(p.T.eval (L.pairs.center a c 0)).mass, fun t => ?_⟩
    have k := (g.tail_center_iff L.pairs).mp h
    obtain ⟨_, m, u⟩ := ambient p s hD k.v_pos k.h_pos t
    rw [Bundle.SlopesGE, Bundle.put_eq, zero_mul, add_zero, sub_eq_zero, m] at u
    exact u.le
  slopes a c h :=
    have k := (g.tail_center_iff L.pairs).mp h
    (ambient p s hD k.v_pos k.h_pos 0).2.2

end

/-- Ambient calibration via the scale rule. -/
theorem anchored {P : Probes X.E S.A.N} (hp : P.Good S.k.N)
    (hrefs : ∀ i q, (P.dH (F.aux L.refs) 0).entry (L.extra q) (L.mu i) = qb q)
    (hdiag : ∀ i ∈ L.refs, (P.dH (F.aux L.refs) 0).entry i i = 1)
    {l : Light L.totalSplit p.T} (hl : l.lamp = L.lamp) (a c) :
    l.Anchored P L.pairs (L.pairs.center a c 0) where
  lam_eq := by rw [hl]; rfl
  mem i := by rw [hl]; exact L.lamp_mu_mem i
  calib i q := by
    obtain ⟨r, h⟩ := p.scale P hp a c
    have hm := L.parts_refs.right (L.extra_mem q)
    have hi : L.mu i ∈ L.refs := L.lamp_mu_mem i
    rw [hl, show L.pairs.mu i = L.mu i from rfl]
    refine ⟨_, hm, L.tag_extra q, r, ?_, ?_, ?_⟩
    · rw [h _ hm _ hi, hrefs]
    · rw [h _ hm _ hm, hdiag _ hm, Algebra.smul_def, mul_one]; rfl
    · rw [h _ hi _ hi, hdiag _ hi, Algebra.smul_def, mul_one]; rfl

/-! ### The packet pattern -/

def pattern : Pattern d p.T.gen.Cutᵒᵈ :=
  Pattern.press p.box (fun b => (J.sub B B.m b).toCut)
    (fun i g r => (J.packet B B.m i g r).toCut) s.pkt

variable [stage.GradeAPI]

/-- Centered decoding: the side lift gives the corresponding
turn packets up to tensoring by a neutral rank-one factor. -/
theorem center [LexCutXP] [LexMod.XPStageAPI]
    (a c : ℚ) (hc : 0 < c) (t : Fin d → ℚ) :
    ∃ (K : S.A.Bundle)
      (e : p.T.eval (Amplify.site L.pairs a c t) ≅ᵦ centerObj J F L B a c t ⊗ᵦ K),
      K.Neutral ∧ K.rank = 1 ∧
        (centerPattern J F L B a c t).Carries
          ((pattern p s).eval (Amplify.site L.pairs a c t)) B (project e.fiber) := by
  obtain ⟨K, e, hn, hr, hh⟩ := s.center t c hc
  refine ⟨K, focus (split p _ _ _) (.refl _) e, hn, hr, ?_⟩
  unfold centerPattern pattern
  refine Pattern.press_focus _ _ _ _ _ _ _ _ _ _ (fun _ _ => ?_) (fun _ _ _ => ?_) hh
  · rfl
  · rfl

/-! ### Raw diagonal decoding -/

def rawSplit (a c : Fin d → ℚ) :
    p.T.eval (L.wt a c) ≅ᵦ
      (J.V B B.m).eval (vWidth X a 0) ⊗ᵦ (F.side L).eval (L.hWidth c 0) :=
  p.box.splitTo L.parts_total_side _ _ _
    (vWidth_good ..) (L.side_width_good ..) (L.wt_eq_add ..)

def alpha {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) (c : Fin d → ℚ) :
    p.T.eval (L.wt a c) ≅ᵦ
      (rawBoard D.pkt B a c).obj ⊗ᵦ (F.aux L.refs).eval 0 :=
  focus (rawSplit p a c) (J.diag B B.m ha) (s.reads c)

theorem alpha_carries [LexCutXP] [LexMod.XPStageAPI] {a c : Fin d → ℚ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    (rawPattern D.pkt B a c).Carries ((pattern p s).eval (L.wt a c)) B
      (project (alpha p s ha c).fiber) := by
  change (Pattern.pair ((D.pkt.R (.diag a)).slotCut B B.m)
    (fun i => D.pkt.Y (.diag a) B B.m (.axis i)) (fun i g => horizPkt S.coord X.E c i g)).Carries _ _ _
  unfold pattern alpha
  exact Pattern.press_focus _ _ _ _ _ _ _ _ _ _
    (fun b _ => J.diag_sub B B.m ha b) (J.diag_packet B B.m ha) (s.raw c hc)

/-- Mask compatibility from stage expansion and the vertical property. -/
theorem alpha_mask {a c : Fin d → ℚ} (ha : ∀ i, 0 < a i)
    {e : Set (Z G)} (me : MeasurableSet e) {m}
    (hm : p.box.gen.IsMap p.box.gen (J.mask B B.m e) (LexMod.id _) m) :
    Sq (alpha p s ha c).fiber.hom (alpha p s ha c).fiber.hom (m.eval (L.wt a c))
      ((((D.mask (.diag a)).label B B.m).proj e ⊗ₕ (horizObj S.coord c).fiber.id)
        ⊗ₕ ((F.aux L.refs).eval 0).fiber.id) := by
  apply focus_end (s := (J.mask B B.m e).eval (vWidth X a 0))
  · exact ⟨hm.splitTo L.parts_total_side _ _ _
      (vWidth_good ..) (L.side_width_good ..) (L.wt_eq_add a c)⟩
  · exact ⟨J.diag_mask B B.m ha me⟩

/-! ### Factoring the raw decoding through the coupled system

This is also how we see the naturality needed for exposure on the raw
diagonal. -/

section

variable [AmbientAPI] {Y Z M : Scope}
  {C : Coupled S X.E X.E .E .E (Fin d) (Fin d) Y Z M}
  (h : C.Valid)

def separate (a c) :
    C.F.eval (C.wt a c) ≅ᵦ C.V.eval (C.view.wt a) ⊗ᵦ C.H.eval (C.zwidth c) :=
  h.box.isBox.split h.parts _ _ h.view.good_wt h.zvalid.good

theorem separate_eq (a c) :
    C.splitMap a c = C.yMap a ⊗ₕᵦ C.zMap c ∘ᵦ (separate h a c).hom := by
  rw [C.splitMap_def, h.box.boxSplitHom_eq h.parts _ _ _
    h.view.good_wt h.zvalid.good (C.wt_eq a c)]
  rfl

theorem separate_nat [EncodeAPI] (a c a' c') (u v)
    (hu : u ∈ marks X.E (C.view.wt a' - C.view.wt a))
    (hv : v ∈ marks X.E (C.zwidth c' - C.zwidth c)) :
    Sq (separate h a c).fiber.hom (separate h a' c').fiber.hom
      (C.F.gen.act (C.wt a c) (C.wt a' c') (u * v))
      (C.V.gen.act (C.view.wt a) (C.view.wt a') u ⊗ₕ
        C.H.gen.act (C.zwidth c) (C.zwidth c') v) :=
  ⟨(h.box.isBox.gen.split_naturality h.parts _ _ h.view.good_wt h.zvalid.good
    _ _ h.view.good_wt h.zvalid.good _ _ hu hv)⟩

end

section

variable [AmbientAPI] [PureAPI] (h : (L.coupled B D).Valid) (j : J.Alignment B B.m)

def beta {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) (c) :
    p.T.eval (L.wt a c) ≅ᵦ
      (L.coupled B D).F.eval (L.wt a c) ⊗ᵦ (F.aux L.refs).eval 0 :=
  focusVia (rawSplit p a c) (j.iso ha) (peel F L c) (separate h a c)

theorem alpha_eq {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) (c) :
    (alpha p s ha c).hom =
      (L.coupled B D).splitMap a c ⊗ₕᵦ ((F.aux L.refs).eval 0).id ∘ᵦ (beta p h j ha c).hom := by
  apply focus_eq_via ((L.coupled B D).yMap a) ((L.coupled B D).zMap c)
  · exact j.diag_eq ha
  · exact peel_eq F L s c
  · exact separate_eq h a c

theorem beta_nat [EncodeAPI] [MarkAPI] {a a' : Fin d → ℚ}
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, 0 < a' i) (c c') (u v)
    (hu : u ∈ marks X.E (diagW (a' ∘ yEquiv X d) - diagW (a ∘ yEquiv X d)))
    (hv : v ∈ marks X.E (diagW (c' ∘ L.zEquiv) - diagW (c ∘ L.zEquiv))) :
    Sq (beta p h j ha c).fiber.hom (beta p h j ha' c').fiber.hom
      (p.T.gen.act (L.wt a c) (L.wt a' c') (u * v))
      ((L.coupled B D).F.gen.act (L.wt a c) (L.wt a' c') (u * v) ⊗ₕ
        ((F.aux L.refs).eval 0).fiber.id) := by
  have hu' : u ∈ marks X.E (vWidth X a' 0 - vWidth X a 0) := by
    rwa [vWidth_diagW, vWidth_diagW]
  have hv' : v ∈ marks X.E (L.hWidth c' 0 - L.hWidth c 0) := by
    rwa [L.hWidth_diagW, L.hWidth_diagW]
  refine focusVia_nat
    (s := (J.V B B.m).gen.act (vWidth X a 0) (vWidth X a' 0) u)
    (r := (F.side L).gen.act (L.hWidth c 0) (L.hWidth c' 0) v)
    ?_ ?_ ?_ (separate_nat h a c a' c' u v hu hv)
  · exact ⟨p.box.gen.splitTo_naturality L.parts_total_side
      _ _ _ (vWidth_good ..) (L.side_width_good ..) (L.wt_eq_add a c)
      _ _ _ (vWidth_good ..) (L.side_width_good ..) (L.wt_eq_add a' c')
      u v hu' hv'⟩
  · exact ⟨congrArg Bundle.Hom.fiber (j.naturality ha ha' hu')⟩
  · exact ⟨congrArg Bundle.Hom.fiber (peel_nat F L hv)⟩

end

/-! ### Assembly -/

theorem totals
    [SlotAPI] [CenterLaw] [SideAPI] [PanelAPI]
    [LexCutXP] [LexMod.XPStageAPI] [PureAPI] [AmbientAPI]
    [EncodeAPI] [MarkAPI] : Totals where
  build J F L B P hp hrefs hdiag _ hD ha hr := by
    obtain ⟨p⟩ := PanelAPI.build F L (J.V B B.m) (J.linear B B.m)
      (fun _ => J.good B B.m)
    obtain ⟨s⟩ := SideAPI.sheet F L
    obtain ⟨j⟩ := ha B B.m
    have h := (L.studio_valid B B.m).pair hD

    -- Raise the mesh decomposition.
    obtain ⟨t, g, l, i, hl, hlower, hm⟩ := hr L rfl B B.m p.other
    obtain ⟨l', i', lamp, col, masker⟩ := p.spread l i
    have lower (n k) : B.band.lower ≤ ‖(l'.mesh n).point k‖ ^ 2 := by
      obtain ⟨b, e⟩ : (l'.mesh n).point k ∈ l.colors n :=
        col ▸ Set.mem_range_self _
      rw [← e]
      exact hlower n b

    exact ⟨{
      T := p.T
      linear := p.linear
      good := p.good
      light := l'
      tiles := t
      inlay := i'
      pat := pattern p s
      anchored := anchored p hp hrefs hdiag (lamp.trans hl)
      base := base p s hD (lamp.trans hl) lower
      center := center p s
      neg := {
        K := (F.aux L.refs).eval 0
        rank := F.aux_rank L.refs_uniform .zero
        neutral := by simpa only [map_zero] using F.aux_stable L.refs_uniform .zero
        cells := g
        alpha ha _ := alpha p s ha _
        beta ha _ := beta p h j ha _
        eq ha _ := alpha_eq p s h j ha _
        nat {_ _} ha _ {_ _} ha' _ u v hu hv := (beta_nat p h j ha ha' _ _ u v hu hv).w
        carries ha hc := alpha_carries p s ha hc
        mask ha _ n k :=
          (alpha_mask p s ha (g.measurableSet n k) (masker n k _ (hm n k))).w
      }
    }⟩

end OAI.NumberTheory.BSD.C13.Casting.Build

/-! ## Trading -/

namespace OAI.NumberTheory.BSD.C13.Casting
open C07 BSD.Mixed

variable [RFClosed]
  {X : Case} {S : ArithSys} {G : PhaseGroup}
  {d : ℕ} {F : Bank X S} {L : Layout X d} {B : Box}
  {D : Kit S X.E G (Fin d)}
  {J : Joint X D}
  {P : Probes X.E S.A.N}

abbrev centered (J : Joint X D) (F : Bank X S) (L : Layout X d) (g : Gate B)
    (a c : ℚ) (t : Fin d → ℚ) :=
  (centerPattern J F L B a c t).stock _ B g.l g.e

namespace Total

variable (p : Total J F L B P)

/-- The Total cone stock. -/
def stock (g : Gate B) (W : Width) :=
  (p.pat.eval W).stock (p.T.eval W) B g.l g.e

/-! ### Two readings of the pattern -/

/-- At raw widths, trade from the kit system to Total. -/
theorem incoming {g : Gate B} (gg : GoodGate D.pkt g)
    {a c : Fin d → ℚ} (hw : g.Above a c) :
    (raw D.pkt B a c g).Trade (p.stock g (L.pairs.center a c 0)) 1 0 := by
  rw [← L.wt_eq_center]
  exact (Stock.trade_tens (p.neg.alpha hw.v_pos hw.h_pos)
    ((p.neg.carries hw.v_pos hw.h_pos).cone_project g.l g.e)
    (p.neg.rank.symm ▸ zero_lt_one) p.neg.neutral (.inl (gg a c hw))).1

/-- At the placement widths (still on the joint system), we may
trade away the extra reference factor. -/
theorem outgoing {g : Gate B} {a c : ℚ} (hc : 0 < c) {t : Fin d → ℚ}
    (u : (p.stock g (Amplify.site L.pairs a c t)).Sound) :
    (p.stock g (Amplify.site L.pairs a c t)).Trade (centered J F L g a c t) 1 0 := by
  obtain ⟨K, e, kn, kr, h⟩ := p.center a c hc t
  exact (Stock.trade_tens e (h.cone_project g.l g.e)
    (kr.symm ▸ zero_lt_one) kn (.inr u)).2

/-! ### Width-change trade within Total -/

variable [ExposureAPI] [ConserveAPI]
  {K : ℝ} (hd : 0 < d) (hD : D.Valid K)
  (hp : P.Good S.k.N) (cal : D.Calibrated P (fun g => g))
  {g : Gate B} (gg : GoodGate D.pkt g)
include hd hD hp cal gg

/-- Lift our whole family of cones to vanishing cuts eligible for
amplification (also works one cone at a time; the family formulation
is what we'll use for simultaneous costs). -/
theorem lift :
    ∃ cuts : Label d → p.T.RCut,
      (∀ i, Amplify.Fresh L.pairs (g.base L.pairs) (cuts i)) ∧
      ∀ W, L.totalSplit.inTail (g.base L.pairs) W →
        Amplify.stock cuts W = p.stock g W := by
  choose cuts good eval adm using p.neg.expose hd hD hp cal p.linear (fun _ h => p.good h) g gg
  refine ⟨cuts, fun σ => ⟨(fun W h => good σ h), ?_⟩, fun W h => ?_⟩
  · intro a c hw
    have e := (g.tail_center_iff L.pairs).mp hw
    exact (adm σ e).conserved hp p.linear (fun _ => p.good) (p.anchored a c)
      (e.positive L.pairs)
      (L.totalSplit.good_diag_m _) (g.base_nonneg L.pairs) hw (fun W h => good σ h)
      ((p.base g).conserved a c hw) ((p.base g).call a c hw)
  · exact congrArg (Stock.mk (p.T.eval W)) (funext fun σ => eval σ h)

variable [Amplify.API]
  {a c a' c' : ℚ} (fit : g.Fits a c) (gain : Gain d B.band.lower a c a' c')
include fit gain

theorem amplify (t : Fin d → ℚ) :
    (p.stock g (Amplify.site L.pairs a' c' 0)).Trade
      (p.stock g (Amplify.site L.pairs a c t)) 2 0 := by
  obtain ⟨cuts, fresh, eval⟩ := p.lift hd hD hp cal gg
  rw [← eval (Amplify.site L.pairs a' c' 0)
      (((fit.gain gain).above d).tail_center L.pairs 0),
    ← eval (Amplify.site L.pairs a c t) ((fit.above d).tail_center L.pairs t)]
  exact Amplify.API.amplify (p.base g) cuts fresh
    (by rwa [Fintype.card_fin]) fit.1 fit.2 t

include p in
theorem trade (hc : 0 < c) (t : Fin d → ℚ) :
    (raw D.pkt B (fun _ => a') (fun _ => c') g).Trade
      (centered J F L g a c t) 2 0 := by
  have i := p.incoming gg ((fit.gain gain).above d)
  have m := p.amplify hd hD hp cal gg fit gain t
  have o := p.outgoing hc m.tgt
  simpa only [one_mul, mul_one, mul_zero, add_zero] using
    (i.trans m (by norm_num)).trans o zero_le_one

end Total

/-! ### Return via coupon -/

variable {Y : Placement S.A (goodPrimes X.E) d}
  {t : Fin d → ℚ} {a c : ℚ} {ε : ℝ}

theorem toPlacement (hy : Coupon J Y t a ε) (g : Gate B)
    (sound : (centered J F L g a c t).Sound) :
    (centered J F L g a c t).Trade
      ((Y.arena F L.dir L.slots t c).stock B B.m g.l g.e) 1 (ε * B.band.upper) := by
  obtain ⟨e, pay, hs, hv⟩ := hy B B.m
  let H := F.turn L.dir L.slots t c
  let U := Y.R.slot B B.m
  let f := e.tens (.refl H.fiber)
  have m : (centerPattern J F L B a c t).Carries
      ((Y.arena F L.dir L.slots t c).pattern B B.m) B f.hom.dmap := by
    change Pattern.Carries _ (Pattern.pair (Y.R.slotCut B B.m)
      (Y.pkt B B.m) (F.tab L.dir L.slots t c)) _ _
    unfold centerPattern
    exact Pattern.carries_pair e (.refl _) (fun b _ => hs b) hv (fun _ _ _ => rfl)
  refine Stock.trade_paid f (m.dmap_cone g.l g.e) ?_ sound
  change (U ⊗ᵦ H).Paid _ _ ((U ⊗ᵦ H).rank * _)
  rw [AC.Bundle.rank_tens, mul_right_comm]
  exact pay.tens_id _

/-! ### The supply -/

variable [ExposureAPI] [ConserveAPI] [Amplify.API]

theorem trading (totals : Totals) {K} (hd : 0 < d)
    (hp : P.Good S.k.N)
    (hrefs : ∀ i q, (P.dH (F.aux L.refs) 0).entry (L.extra q) (L.mu i) = qb q)
    (hdiag : ∀ i ∈ L.refs, (P.dH (F.aux L.refs) 0).entry i i = 1)
    (hD : D.Valid K) (cal : D.Calibrated P (fun g => g))
    (ha : J.Aligns) (hr : J.Realized F L.dir)
    (hy : Coupon J Y t a ε) (hc : 0 < c) :
    Trading D.pkt (Y.arena F L.dir L.slots t c) a c ε := by
  intro B g fit gg a' c' gain
  obtain ⟨p⟩ := totals.build J F L B P hp hrefs hdiag hD ha hr
  have h := p.trade hd hD hp cal gg fit gain hc t
  simpa only [one_mul, zero_add] using h.trans (toPlacement hy g h.tgt) zero_le_one

variable [MoveAPI] [Auction]

theorem assembled (totals : Totals) : Assemble where
  supply X S G P F K hp hrefs hdiag h := by
    let M := 2 * meanMul X.E K
    let C := max (max K M) 1
    have hK : K ≤ C := le_max_of_le_left (le_max_left ..)
    have hM : M ≤ C := le_max_of_le_left (le_max_right ..)
    refine ⟨C, zero_lt_one.trans_le (le_max_right ..), ?_⟩
    intro dir d t a ε hd ha hε
    obtain ⟨D, J, hD, cal, align, hr⟩ := h dir d hd

    -- Placement first, horizontal slots and width arbitrary.
    obtain ⟨Y, sound, coupon⟩ := MoveAPI.place J F dir t hd ha hε hD.pkt
    have deals (z) (c) (hc : 0 < c) : Trading D.pkt (Y.arena F dir z t c) a c ε :=
      trading (L := ⟨dir, z⟩) totals hd hp (hrefs _ _) (hdiag _ _) hD cal align hr coupon hc
    have both (z) (c) (hc : 0 < c) :=
      Auction.settle hD.pkt zero_lt_one hd ha hc (deals z c hc) hM
    exact ⟨Y, sound.mono hK, fun z c hc => (both z c hc).1, fun z c hc => (both z c hc).2⟩

open AG

public theorem assembleFill
    [stage.GradeAPI] [SlotAPI] [CenterLaw] [SideAPI] [PanelAPI]
    [LexCutXP] [LexMod.XPStageAPI] [PureAPI] [AmbientAPI] [EncodeAPI] [MarkAPI] :
    Assemble :=
  assembled Build.totals

end OAI.NumberTheory.BSD.C13.Casting
