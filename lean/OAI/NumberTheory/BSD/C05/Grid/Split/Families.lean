module

public import OAI.NumberTheory.BSD.C05.Grid.Split.Results
public import OAI.NumberTheory.BSD.C05.Grid.Split.Padding
public import OAI.NumberTheory.BSD.C05.Grid.Pad.Ops

/-!
# Splitting with padding

* For conditioning, use pair-test cut at each tier. A point test for
  cut coherence. Daughters: take sub and quotient families.
* For bare families, supply hypotheses of `Bare` results for row
  matching.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

set_option maxSynthPendingDepth 2

variable {M : MarkAlg} {C : Stage}

private theorem Rep.Grid.res_into [C.Full] [SectionAPI]
    {ι : Bool → Type} [∀ j, Finite (ι j)]
    {d : GDiag M ι C} {k : C.Scalars Kalg} {m : ℝ} (hd : d.Grid k m)
    {f : PCFace ι} {W : DWidth ι} {p} (hp : f.val.Large W p) :
    Function.Injective (d.res (f := f) (g := ⟨p,hp.point.tiny⟩) hp.le W) := by
  intro x y h
  obtain ⟨x,rfl⟩ := (hd.hasSections.eval_bijective_tiny f W).2 x
  obtain ⟨y,rfl⟩ := (hd.hasSections.eval_bijective_tiny f W).2 y
  rw [d.res_eval_apply, d.res_eval_apply] at h
  rw [hd.eval_injective hp h]

/-! ## Capacity of padding face -/

namespace PadEdge

variable {a : Type} [Finite a]

theorem asFace_cap (q : Face a ℝ) (V : Herm a ℝ) :
    (asFace q).cap (asWidth V) = q.cap V := by
  change q.cap V * (⊥ : Face Empty ℝ).cap 0 = _
  rw [Face.cap_bot, Subsingleton.elim (0 : Herm Empty ℝ) 1, Herm.delta_one, mul_one]

end PadEdge

/-! ## Coherence of cuts via point test -/

variable [C.Tensor]
variable {b α β : Type} [Finite b] [Finite α] [Finite β] {Y : Pad b C}

namespace Family

open PadEdge

local notation "G" => famShape M b α β (fun _ => DFace.Tiny)

variable {D : GFam M α β Y}
variable (U : ∀ t, (D.tier t).Cut)

/-- Cuts match at point splits. -/
def Match : Prop :=
  ∀ (e : Edge) {x y z} (h : (G).VSplit e x y z),
    x.face.val.Point → z.face.val.Point →
    (D.pads.split e h).hom.map ((U _).app z) =
      ((Y.layer e.layer).obj y).tensRight.cut ((U _).app x)

namespace Match

variable [C.TensorVol]
variable {U} {k : C.Scalars Kalg} {n : Tier → ℝ}
variable (hY : Y.OK) (hU : ∀ t, (U t).sub.Grid k (n t))

include hU

omit [C.TensorVol] in
private theorem lhs (e : Edge) {x y z} (h : (G).VSplit e x y z) :
    HeckeWeil.AR.len ((D.pads.split e h).hom.map ((U _).app z)) =
      n e.dst * z.face.val.cap z.width := by
  rw [Obj.Hom.len_map_of_injective (D.pads.split e h).injective,
    ← Obj.Cut.vol_sub]
  exact (hU e.dst).vol z.face z.width

include hY

private theorem rhs (e : Edge) {x y z} (h : (G).VSplit e x y z) :
    HeckeWeil.AR.len (((Y.layer e.layer).obj y).tensRight.cut ((U _).app x)) =
      n e.src * z.face.val.cap z.width := by
  have hl : HeckeWeil.AR.len ((U e.src).app x) = n e.src * x.face.val.cap x.width :=
    ((Obj.Cut.vol_sub _).symm.trans ((hU e.src).vol x.face x.width))
  have hv : ((Y.layer e.layer).obj y).vol = y.face.cap y.width :=
    hY.vol e.layer y.face y.width
  rw [Obj.scales_tensRight _ |>.len_cut, hl, hv, h.1, h.2,
    joinFace_iso, joinWidth_iso, DIso.cap_joinFace, iso_scale, one_mul,
    asFace_cap, mul_comm, mul_assoc]

private theorem mass_edge (hm : Match U) (e : Edge) :
    n e.dst = n e.src := by
  obtain ⟨p,hp⟩ := DFace.exists_point (ι := e.src.axes b α β)
  obtain ⟨q,hq,-⟩ := hY.detect e.layer 0
  have hr := Bare.point (e.pad b α β) hp hq
  have h : (G).VSplit e ⟨⟨p,hp.tiny⟩,0⟩ ⟨q,0⟩
      ⟨⟨_,hr.tiny⟩,(e.pad b α β).joinWidth 0 0⟩ := ⟨rfl,rfl⟩
  have u := congrArg HeckeWeil.AR.len (hm e h hp hr)
  rw [lhs hU e h, rhs hY hU e h, hr.cap] at u
  exact mul_right_cancel₀ (DFace.b_pos _).ne' u

theorem mass (hm : Match U) (t) : n t = n .lo := by
  cases t
  · rfl
  · exact mass_edge hY hU hm .loMid
  · exact mass_edge hY hU hm .loHi

variable [C.Full] [GridMassAPI] [SectionAPI]
variable {P : DPairing (DPair α β)} {m : ℝ}
variable (hd : D.Good k m P)

include hd

theorem all (hm : Match U) (e : Edge) {x y z} (h : (G).VSplit e x y z) :
    (D.pads.split e h).hom.map ((U _).app z) =
      ((Y.layer e.layer).obj y).tensRight.cut ((U _).app x) := by
  symm
  refine HeckeWeil.AR.eq_of_len_eq ?_ ?_
  · obtain ⟨p,hp⟩ := x.face.val.exists_large x.width
    obtain ⟨q,hq⟩ := (asFace y.face).exists_large (asWidth y.width)
    have hr : z.face.val.Large z.width ((e.pad b α β).joinFace p (q false)) := by
      rw [h.1,h.2, joinFace_iso, joinFace_iso, joinWidth_iso, Bare.asFace_self]
      exact hp.join hq _
    have h' : (G).VSplit e ⟨⟨_,hp.point.tiny⟩,x.width⟩ ⟨q false,y.width⟩
        ⟨⟨_,hr.point.tiny⟩,z.width⟩ := ⟨rfl,h.2⟩
    have g : (G).LSplit e 1 1 1 := (joinLbl_one_one _).symm
    refine pull_cut U e h h' g ⟨hp.le,show _ = x.width by simp⟩
      ⟨hq.le false,show _ = y.width by simp⟩ ⟨hr.le,show _ = z.width by simp⟩
      ?_ (hm e h' hp.point hr.point)
    have hg := Rep.Grid.of_short (hU e.dst) (hd e.dst).toGrid (U e.dst).short
    exact hg.res_into (f := z.face) hr
  · rw [lhs hU e h, rhs hY hU e h, mass_edge hY hU hm e]

variable [C.TensorFlat]

/-- Daughters obtained as sub and quotient by the coherent cut. -/
theorem daughters (hm : Match U) :
    ∃ A : Daughters Y k (D.tier .lo) m P,
      A.subMass = n .lo ∧ A.sub.tier .lo = (U .lo).sub := by
  let c : D.Cut := ⟨U,all hY hU hd hm⟩
  have hb t := (hd t).both
    (show (c.tier t).sub.Grid k (n .lo) by
      rw [← mass hY hU hm t]
      exact hU t)
    (c.tier t).short
  let A : Daughters Y k (D.tier .lo) m P :=
    { sub := c.sub, quotient := c.quot, subMass := n .lo
      good_sub := fun t => (hb t).1
      good_quotient := fun t => (hb t).2
      i := c.incl.tier .lo
      π := c.proj.tier .lo
      short := c.short .lo }
  exact ⟨A,rfl,rfl⟩

end Match
end Family

end OAI.NumberTheory.BSD.C05

namespace OAI.NumberTheory.BSD.C05

set_option maxSynthPendingDepth 2

variable {M : MarkAlg}
variable {ι κ σ : Bool → Type} [∀ j, Finite (ι j)] [∀ j, Finite (κ j)] [∀ j, Finite (σ j)]
variable {C : Stage} {k : C.Scalars Kalg} {m : ℝ}

/-! ## Single-tier conditioning -/

namespace Rep

variable (d : GDiag M σ C) (s : DSplit ι κ σ)
variable {V : DWidth κ} (t : PairTest M V)

def pairMass : ℝ :=
  (2 * (d.frozen s.swap t.V₁ * t.V₁.delta) -
      d.frozen s.swap t.V₂ * t.V₂.delta) * s.scale

variable {q : DFace κ} (hq : q.Point)

include hq in
theorem pairMass_trivial (hV : q.cost = V) :
    d.pairMass s (.trivial M V) = d.frozen s.swap V * s.factor q := by
  unfold pairMass
  dsimp only [PairTest.trivial]
  rw [two_mul, add_sub_cancel_right, mul_assoc, mul_comm V.delta,
    DIso.factor, ← hV, hq.delta_cost]

variable [C.Full] [GridMassAPI] [SectionAPI]

namespace OnSplit

variable {d s} (h : d.OnSplit k m s)

/-- The pair-test cut in the frozen grid. -/
@[implicit_reducible] def conditioned : (d.freeze s hq V).Cut :=
  h.bi.ready.stain h.toGrid.hasSections hq t

include h

theorem cond : (h.bi.ready.cond t).sub.Grid k (d.pairMass s t) := by
  rw [pairMass, sub_mul, mul_assoc]
  exact h.bi.ready.grid_cond t (fun i => (h.bi.right i.face i.width).pencil) (h.row _) (h.row _)

omit [GridMassAPI] in
theorem conditioned_point {p : DFace ι} (hp : p.Point) (U) :
    (h.conditioned t hq).app ⟨⟨p,hp.tiny⟩,U⟩ =
      t.evalCut (d.freezeR s hp U) ⟨q,hq.tiny⟩ :=
  h.bi.ready.stain_point _ hq t hp U

omit [GridMassAPI] in
theorem freezeR {p : DFace ι} (hp : p.Point) (U) :
    ∃ r, (d.freezeR s hp U).Grid k r :=
  ⟨_,(h.bi.right ⟨p,hp.tiny⟩ U).of_iso
    (h.toGrid.hasSections.rightIso s hp U)⟩

variable (hV : q.cost = V)
include hV

omit [GridMassAPI] in
private theorem iso_conditioned :
    Nonempty ((h.bi.ready.cond t).sub ≅ᵣ (h.conditioned t hq).sub) :=
  h.bi.ready.iso_stain _ hq t (h.bi.ready.spot_injective _ hq
    (h.bi.eval_injective (show (⊥ : DFace κ).Large V q by
      rw [← hV]; exact hq.critical.large)))

theorem grid_conditioned :
    (h.conditioned t hq).sub.Grid k (d.pairMass s t) :=
  let ⟨i⟩ := h.iso_conditioned t hq hV
  (h.cond t).of_iso i

theorem conditioned_saturation
    (hb : ∀ U, Function.Bijective (h.bi.again.split U V)) :
    ∃ H, d.Saturated s t.a t.b V H ∧
      ∀ U, HeckeWeil.AR.len (H U) = (h.conditioned t hq).sub.vol ⊥ U := by
  obtain ⟨i⟩ := h.iso_conditioned t hq hV
  have hd := h.cond t
  have he := Grid.of_short hd (h.row V) (h.bi.ready.cond t).short
  exact ⟨_, h.bi.again.saturated t he.hasSections he.pencil, fun U =>
    (h.bi.again.len_saturation t he.hasSections hd.hasSections U (hb U)).trans
      (i.vol_eq _ _)⟩

end OnSplit
end Rep
end OAI.NumberTheory.BSD.C05

namespace OAI.NumberTheory.BSD.C05

set_option maxSynthPendingDepth 2

variable {M : MarkAlg} {C : Stage}
variable {b α β : Type} [Finite b] [Finite α] [Finite β]

/-! ## Compatibility of the pairings -/

theorem Edge.joinPair (b : Type) [Finite b] (e : Edge) (P : DPairing (DPair α β)) :
    (e.pad b α β).iso.joinPair (P.pad (e.src.left b α β)) 0 =
      P.pad (e.dst.left b α β) := by
  rw [DIso.joinPair, PadEdge.iso_left, DPairing.lift_zero, add_zero,
    ← DPairing.pad_eq_lift, DPairing.pad_pad, e.trans_left]

variable {κ : Bool → Type} [∀ j, Finite (κ j)]
variable {α' β' : Type} [Finite α'] [Finite β']
variable {s : DSplit (DPair α β) κ (DPair α' β')}

theorem DIso.tier_joinPair (s : DSplit (DPair α β) κ (DPair α' β'))
    (b : Type) [Finite b] (t : Tier) (P Q) :
    (s.tier b t).joinPair (P.pad (t.left b α β)) Q =
      (s.joinPair P Q).pad (t.left b α' β') := by
  rw [joinPair, joinPair, DPairing.pad_add, DPairing.pad,
    DPairing.lift_lift, tier_left, tier_right,
    ← DPairing.lift_lift, ← DPairing.lift_lift]
  rfl

/-! ## Conditioning the family -/

namespace Family.Good

variable [C.Tensor] {Y : Pad b C}
variable {k : C.Scalars Kalg} {m : ℝ}
variable {D : GFam M α' β' Y}
variable {P : DPairing (DPair α β)} {Q : DPairing κ}
variable (h : D.Good k m (s.joinPair P Q))
variable {q : DFace κ} (hq : q.Point)

include h

theorem tier_split (t) :
    (D.tier t).Good k m ((s.tier b t).joinPair (P.pad (t.left b α β)) Q) := by
  rw [DIso.tier_joinPair]
  exact h t

variable [C.Full] [SectionAPI] [GridMassAPI]

theorem frozen (V) :
    (D.freeze s hq V).Good k (m * s.factor q) P := by
  intro t
  rw [freeze_tier, ← s.tier_factor b t]
  exact (h.tier_split t).freeze _ hq V

variable {V : DWidth κ} (u : PairTest M V)

@[implicit_reducible] def tierCut (t) : ((D.freeze s hq V).tier t).Cut :=
  ((h.tier_split t).onSplit _).conditioned u hq

omit [GridMassAPI] in
theorem cut_point (t : Tier) (x : FVtx (t.axes b α β) DFace.Tiny) (hx : x.face.val.Point) :
    (h.tierCut hq u t).app x =
      u.evalCut (D.onRight s (t := t) x hx) ⟨q,hq.tiny⟩ :=
  ((h.tier_split t).onSplit _).conditioned_point u hq hx x.width

omit [GridMassAPI] in
theorem right_grid (t : Tier) (x : FVtx (t.axes b α β) DFace.Tiny) (hx : x.face.val.Point) :
    ∃ r, (D.onRight s (t := t) x hx).Grid k r :=
  ((h.tier_split t).onSplit _).freezeR hx x.width

theorem cut_grid (hV : q.cost = V) (t) :
    (h.tierCut hq u t).sub.Grid k ((D.tier t).pairMass (s.tier b t) u) :=
  ((h.tier_split t).onSplit _).grid_conditioned u hq hV

variable [C.TensorFlat] [C.TensorVol]

omit [GridMassAPI] in
theorem cut_match : Match (h.tierCut hq u) := by
  intro e x y z g hx hz
  rw [h.cut_point _ _ _ _ hz, h.cut_point _ _ _ _ hx]
  obtain ⟨_,hx'⟩ := h.right_grid _ x hx
  obtain ⟨_,hz'⟩ := h.right_grid _ z hz
  have hp := hz'.of_iso (D.rightPad s e g hx hz)
  exact D.split_evalCut s hq e g hx hz u hz'.hasSections hp.hasSections
    (hx'.postSect_bijective hp)

variable [SplitCompatible]

omit [C.TensorFlat] [C.TensorVol] in
theorem cut_lo (hV : q.cost = V) :
    ∃ H, (D.tier .lo).Saturated s u.a u.b V H ∧
      ∀ U, HeckeWeil.AR.len (H U) = (h.tierCut hq u .lo).sub.vol ⊥ U :=
  (h.lo.onSplit s).conditioned_saturation u hq hV
    (fun U => h.lo.split_bijective s U V)

theorem daughters (hY : Y.OK) (hV : q.cost = V) :
    ∃ A : Daughters Y k ((D.tier .lo).freeze s hq V) (m * s.factor q) P,
      A.subMass = (D.tier .lo).pairMass s u ∧
      ∃ H, (D.tier .lo).Saturated s u.a u.b V H ∧
        ∀ U, HeckeWeil.AR.len (H U) = (A.sub.tier .lo).vol ⊥ U := by
  obtain ⟨A,hm,e⟩ := Match.daughters hY (h.cut_grid hq u hV) (h.frozen hq V) (h.cut_match hq u)
  refine ⟨A,hm,?_⟩
  rw [e]
  exact h.cut_lo hq u hV

theorem condition (V) : D.Condition k m s P hq V where
  freeze := ⟨_, h.frozen hq V, rfl⟩
  sections hY hV := by
    obtain ⟨A,hm,H,hh,hv⟩ := h.daughters hq (.trivial M V) hY hV
    exact ⟨A, hm.trans ((D.tier .lo).pairMass_trivial s hq hV),
      fun U => (hv U).symm.trans (hh.len_one U)⟩
  pencil hY hV {x y} hp hd {V₁ V₂} h₁ h₂ :=
    h.daughters hq ⟨x,y, .inl hp, hd, V₁, V₂, h₁, h₂⟩ hY hV

end Family.Good

/-! ## Bare family -/

variable [C.Tensor] [C.TensorFlat] [C.TensorVol] {m : ℝ}

theorem Rep.Grid.postTens {d : GDiag M κ C} (k : C.KLin Kalg)
    (h : d.Grid k.toScalars m) (L : C.Obj) :
    (d.post L.tensRight).Grid k.toScalars (L.vol * m) where
  toReg := h.toReg.post L.tensRight (k.tensRight_linear L)
  nonneg := mul_nonneg L.vol_nonneg h.nonneg
  vol p U := by
    refine (L.scales_tensRight.vol_obj (d.cell p U)).trans ?_
    rw [h.vol, mul_assoc]

variable [C.Full] [SectionAPI]

omit [C.Tensor] [C.TensorFlat] [C.TensorVol] in
theorem Rep.Grid.bareReady {d : GDiag M κ C} {k : C.Scalars Kalg}
    (h : d.Grid k m) : Bare.Ready d k where
  rels := h.rels.sections
  pencil := h.pencil.sections
  detect W := by
    obtain ⟨p,hp⟩ := (⊥ : DFace κ).exists_large W
    exact ⟨p, hp.point, h.eval_injective hp⟩

namespace Family.Good

open PadEdge

variable [GridMassAPI]
variable {Y : Pad b C} {D : GFam M α β Y} {P}
variable (k : C.KLin Kalg)
variable (h : D.Good k.toScalars m P) (e : Edge) (V : Herm (e.layer.axes b) ℝ)

local notation "d" => D.tier e.dst
local notation "S" => PadEdge.iso (e.pad b α β)
local notation "v" => asWidth V

include h

omit [C.Full] [C.TensorFlat] [C.TensorVol] [GridMassAPI] [SectionAPI] in
theorem edge_split :
    (d).Good k.toScalars m ((S).joinPair (P.pad (e.src.left b α β)) 0) := by
  rw [Edge.joinPair]
  exact h _

theorem match_edge (hY : Y.OK) :
    Bare.Match D e V (h e.dst).toGrid.hasSections
      ((h.edge_split k e).onSplit S).bi.ready := by
  have ho := (h.edge_split k e).onSplit S
  have ht : (Bare.target D e V).Grid k.toScalars ((Y.cell e.layer ⊥ V).vol * m) :=
    (h e.src).toGrid.postTens k _
  obtain ⟨q,hq⟩ := DFace.exists_large ⊥ v
  obtain ⟨p,hp⟩ := DFace.exists_point (ι := e.src.axes b α β)
  have hx : p.cap 0 ≠ 0 := by rw [hp.cap]; exact p.b_pos.ne'
  refine Bare.matches_row D e V _ ho.bi.ready hY ⟨⟨p,hp.tiny⟩,0⟩ hp hx ht (ho.row v)
    (fun hq' => ⟨_,ho.toGrid.freeze S hq' v⟩)
    (ho.bi.ready.spot_injective _ hq.point (ho.bi.eval_injective hq)) ?_
  refine ((ho.bi.right ⟨p,hp.tiny⟩ 0).vol_le ⊥ v).trans_eq
    (Eq.trans ?_ (ht.vol ⟨p,hp.tiny⟩ 0).symm)
  have hv : DFace.cap ⊥ v = (Y.cell e.layer ⊥ V).vol := by
    rw [hY.vol, ← asFace_cap, asFace_bot]
  rw [iso_scale, mul_one, hv, mul_comm, mul_assoc]

variable [SplitCompatible]

theorem bare (hY : Y.OK) :
    ∃ B : EFam M α β Y,
      (∀ t, (B.tier t).Reg k.toScalars) ∧
      ∀ t W, ((B.tier t).cell ⟨⊥,rfl⟩ W).vol = (D.tier t).vol ⊥ W := by
  refine Bare.exists_family D (fun t => (h t).toGrid.bareReady) hY ?_
  intro e U V
  have hg := h.edge_split k e
  have ht := (h e.src).toGrid
  have hf := ht.postTens k (Y.cell e.layer ⊥ V)
  exact Bare.atEdge D e V _ _ (h.match_edge k e V hY) (hg.onSplit _).bi.again
    hf.hasSections U (hg.split_bijective _ _ _)
    (ht.postSect_bijective hf _)

end Family.Good

end OAI.NumberTheory.BSD.C05
