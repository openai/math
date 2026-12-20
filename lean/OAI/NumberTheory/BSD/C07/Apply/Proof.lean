module

public import OAI.NumberTheory.BSD.C07.Apply.Spec
public import OAI.NumberTheory.BSD.C07.Spin.Spec
public import OAI.NumberTheory.BSD.C07.Separator.Spec
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Act
public import OAI.NumberTheory.BSD.C07.Payload.MosaicAPI
public import OAI.NumberTheory.BSD.C12.Test.API
public import OAI.NumberTheory.BSD.C12.Test.Short
import OAI.NumberTheory.BSD.C07.Apply.Film
import OAI.NumberTheory.BSD.C07.Payload.Form
import OAI.NumberTheory.BSD.C07.Apply.Gated
import OAI.NumberTheory.BSD.C07.Payload.Images
import OAI.NumberTheory.BSD.C06.LexCut.Pre

noncomputable section

namespace OAI.NumberTheory.BSD.C07.Apply

open ShaFiniteness Stage Obj Function Set OrderDual
open RankCircuits.EC (Geo)
open Spin
open scoped Quaternion

variable [RFClosed] {E : Geo} {S T U : ArithSys} {κ : Type} [Finite κ]
variable {H : PhaseGroup} {s : Set (Z ⊤)} {R : Portrait κ} {q : ℚ}
variable {D : Kit S E ⊤ κ} {D' : Kit T E ⊤ κ} {K : ℝ} {b : Bool}

/-! ## Two pieces -/

section
variable (H s R D b)

/-- False: the cells of a mask. True: same, intersected with the diagonal vanishing cut. -/
def strip : Stencil (R.pair D).F.gen where
  X := cond b (R.diag D) ⊤
  P A := R.proj D (event H A ∩ s)

theorem piece₀ (A) : (strip H s R D false).piece A = R.cell D (event H A ∩ s) :=
  top_inf_eq _

theorem piece₁ (A) : (strip H s R D true).piece A = R.clip D (event H A ∩ s) := rfl

/-- The vertical voice on the board. -/
abbrev v := (D.act.voice x R.i R.fill).push (rfG _ (.slot R.B R.w))

abbrev gated (g) := (voice D.act g R.i R.fill).push (rfG _ (.slot R.B R.w))

/-- The horizontal voice on the board. -/
def w (S : ArithSys) (E : Geo) :
    Voice (fun e => (horizObj S.coord (fun _ : Unit => e)).fiber) where
  op d e j := (horizOp S.coord E z () (fun _ => d) (fun _ => e) j).fiber

abbrev emb (d e) : (R.pair D).F.gen.eval (wt d e) ⟶ₒ (R.board D d e).obj.fiber :=
  (R.split D d e).fiber

/-- The embedding of either piece into the board, for the full gate branch. -/
def run (d e) : ((strip H s R D b).film .full).eval (wt d e) ⟶ₒ (R.board D d e).obj.fiber :=
  emb R D d e ∘ₒ ((strip H s R D b).piece .full).incl.eval (wt d e)

end

omit [RFClosed] [Finite κ] in
theorem line (h : R.Valid) : LineFit R.i R.fill :=
  ⟨R.fill_i, R.fill_step, fun d j hj => by rw [R.fill_of_ne d hj]; exact h.pos j hj⟩

omit [RFClosed] [Finite κ] in
theorem pos (fit : R.Fit q q) : Ici q ⊆ Ioi 0 := fun _ hd => fit.d_pos.trans_le hd

section
variable (hs : MeasurableSet s) (hr : R.Valid) (h : D.Valid K) (fit : R.Fit q q)
variable {d e : ℚ}
include hr h fit

theorem emb_inter [CoupledActAPI] :
    ((R.pair D).F.gen.duet x z).Intertwines (both (v R D) (w S E)) E x z (Ici q) (Ici q) (emb R D)
    where
  a := by
    intro e he d hd d' hd' j hj
    exact congrArg AC.Bundle.Hom.fiber
      (hr.split_y h (pos fit hd) (pos fit hd') (pos fit he) hj)
  b := by
    intro d hd e he e' he' j hj
    exact congrArg AC.Bundle.Hom.fiber
      (hr.split_z h (pos fit hd) (pos fit he) (pos fit he') hj)

theorem run_inter [CoupledActAPI] :
    ((strip H s R D b).sheet .full).toDuet.Intertwines (both (v R D) (w S E))
      E x z (Ici q) (Ici q) (run H s R D b) :=
  (emb_inter hr h fit).comp (inter ((strip H s R D b).piece .full).incl)

variable [AmbientAPI]

theorem run_inj (d) (hd : d ∈ Ici q) (e) (he : e ∈ Ici q) :
    Injective (run H s R D b d e) :=
  (hr.splitIso h (pos fit hd) (pos fit he)).fiber.injective.comp
    (((strip H s R D b).piece .full).incl_injective _)

variable [MosaicAPI] [CoupledCutsAPI]

theorem range (hd : d ∈ Ici q) (he : e ∈ Ici q) :
    (run H s R D b d e).range =
      cond b (ofDual (R.boardDiag D d e)) ⊤ ⊓ (R.boardProj D s d e).range := by
  let X := ((strip H s R D b).piece .full).eval (wt d e)
  change (emb R D d e ∘ₒ X.incl).range = _
  rw [Hom.range_comp, X.range_incl]
  have pic := hr.picture h (fit.mono hd he)
  unfold X
  cases b
  · rw [Bool.cond_false, top_inf_eq, piece₀, event_full, univ_inter]
    exact pic.map_cell _
  · rw [Bool.cond_true, piece₁, event_full, univ_inter]
    exact pic.map_clip _

include hs

theorem good (b) : (strip H s R D b).Good S.k.G.toScalars (Ici q) := by
  have meas (A : Gate) := (event_meas H A).inter hs
  refine ⟨?_, ?_, ?_, nonempty_Ici, isUpperSet_Ici _, ?_, ?_⟩
  · intro A B
    refine ((hr.mosaic h).proj_inter _ (meas A)).symm.trans ?_
    change R.proj D ((event H B ∩ s) ∩ (event H A ∩ s)) =
      R.proj D ((event H A ∩ event H B) ∩ s)
    rw [← inter_assoc, inter_right_comm _ s, inter_assoc, inter_self, inter_comm (event H B)]
  · intro A B
    have dis : Disjoint (event H (A.cap B) ∩ s) (event H (A.minus B) ∩ s) :=
      disjoint_left.mpr (fun _ hx hy => hy.1.2 hx.1.2)
    refine ((hr.mosaic h).proj_union dis (meas _)).symm.trans ?_
    change R.proj D ((event H A ∩ event H B ∩ s) ∪ ((event H A \ event H B) ∩ s)) =
      R.proj D (event H A ∩ s)
    rw [← union_inter_distrib_right, inter_union_sdiff]
  · intro A
    cases b
    · intro _ _ _; trivial
    exact hr.preserved h _
  · intro A
    exact LexMod.Cut.isLinear _ (hr.pair h).linear.gen
  · intro A d e hd he
    change ((strip H s R D b).piece A).Good _
    have pic := hr.picture h (fit.mono hd he)
    cases b
    · rw [piece₀]; exact pic.good_cell _
    exact pic.good_clip _

theorem run_gate {g} (hg : Coset D H g) (A)
    (d) (hd : d ∈ Ici q) (e) (he : e ∈ Ici q) :
    Sq (run H s R D b d e) (run H s R D b d e)
      (((strip H s R D b).sheet .full).gate A d e)
      ((gated R D g).gate A d ⊗ₕ ((R.board D d e).horiz.fiber.id)) := by
  have eq : (gated R D g).gate A d ⊗ₕ (R.board D d e).horiz.fiber.id =
      R.boardProj D (event H A) d e := by
    exact congrArg (· ⊗ₕ _) (hg A _ _ _)
  erw [eq]
  apply Sq.vert
    ((good hs hr h fit b).sheet_gate (R.proj D (event H A)) _ _ _)
    ⟨hr.split_proj h (pos fit hd) (pos fit he) (event H A)⟩
  have P := hr.mosaic h
  change R.proj D (event H A) * R.proj D (event H .full ∩ s) =
    R.proj D (event H A ∩ s) * R.proj D (event H .full ∩ s)
  rw [event_full, univ_inter, ← P.proj_inter _ hs, ← P.proj_inter _ hs,
    inter_assoc, inter_self]

end

/-! ## Comparison -/

abbrev value (H : PhaseGroup) (s) (R : Portrait κ) (D : Kit S E ⊤ κ)
    (P : Probes E S.A.N) (b) (A) :=
  (P.gen.H ((strip H s R D b).film A) 0).entry x z

variable {V : Visit S T U}
variable {g : Gates D.pkt} {m : κ → Motion V.g}
variable {P : Probes E S.A.N} {Q : Probes E T.A.N}

abbrev Hori (V : Visit S T U) :=
  ∀ e, V.ext.F.G.Link (horizObj S.coord (fun _ : Unit => e)).fiber
    (horizObj T.coord (fun _ : Unit => e)).fiber

variable {l : Link V D.pkt D'.pkt} {r : Hori V}

section
variable (D D' l r)

abbrev board (R : Portrait κ) (d e) :
    V.map.G.Link (R.board D d e).obj.fiber (R.board D' d e).obj.fiber :=
  V.pairing.link ((l.d _).slot _ _).fiber (r _)

/-- The two boards correspond; this carries cuts, masks and horizontal action. -/
structure Window : Prop where
  horiz {e e' j} (hj : j ∈ marks E (z.w (e'-e))) :
    (r e).relHom (r e') ((w S E).op e e' j) ((w T E).op e e' j)
  cut (R d e) (he : 0 < e) : (board D D' l r R d e).relCut
    (ofDual (R.boardDiag D d e)) (ofDual (R.boardDiag D' d e))
  mask (R d e) {s} (hs : MeasurableSet s) :
    (board D D' l r R d e).relHom (board D D' l r R d e)
      (R.boardProj D s d e) (R.boardProj D' s d e)
  law : D.law = D'.law

end

variable [AmbientAPI] [MosaicAPI] [CoupledCutsAPI]
variable [CoupledActAPI] [VoiceBuildAPI]

/-- The output measurement can be taken on the second kit. -/
theorem out (hs : MeasurableSet s) (hr : R.Valid)
    (h : D.Valid K) (h' : D'.Valid K) (fit : R.Fit q q)
    (hg : Coset D H g) (t : Turns m l D.act g D'.act)
    (c : Window D D' l r) (b : Bool) :
    V.OutValue (m R.i) ((strip H s R D b).mosaic (Ici q)) Q.gen
      (value H s R D' Q b .full) := by
  have hv := t.sings (line hr)
  have hg₁ := good (H := H) hs hr h fit b
  have hg₂ := good (H := H) hs hr h' fit b
  have range_link {d e} (hd : d ∈ Ici q) (he : e ∈ Ici q) :
      (board D D' l r R d e).relCut
        (run H s R D b d e).range (run H s R D' b d e).range := by
    rw [range hr h fit hd he, range hr h' fit hd he]
    refine AddFun.Link.relCut.inf ?_ (c.mask R d e hs).range
    cases b
    · exact AddFun.Link.rel_top _
    · exact c.cut R d e (pos fit he)
  have vok : (gated R D g).Valid E S.k.G.toScalars x (Ioi 0) :=
    vertex hv.source _
  obtain ⟨f, hf⟩ := replay hv.good (pos fit) vok (hg₁.sheet_valid .full)
    (hg₂.linear .full) (fun _ hd _ he => hg₂.good .full hd he)
    (run_inter hr h fit) (run_gate hs hr h fit hg) (run_inj hr h fit)
    (run_inter hr h' fit) (run_inj hr h' fit)
    (fun d _ => ((l.d _).slot _ _).fiber) (fun e _ => r e)
    (fun hd hd' hj => hv.rel _ (pos fit hd) (pos fit hd') hj)
    (fun _ _ hj => c.horiz hj)
    range_link
  exact ⟨_, f, hg₂.linear .full, ⟨_, hg₂.good .full self_mem_Ici self_mem_Ici⟩, hf, rfl⟩

/-! ## Calibration -/

variable [Probes.API] [Probes.ShortAPI]

omit [CoupledActAPI] [VoiceBuildAPI] in
theorem eq (hr : R.Valid) (h : D.Valid K) (hp : P.Good S.k.N) (A) :
    value H s R D P false A - value H s R D P true A =
      (R.form D P (event H A ∩ s) 0).entry x z := by
  unfold value Stencil.film
  rw [piece₀, piece₁, hr.form_clip h hp]
  exact (QPair.sub_apply ..).symm

theorem calibrated
    (h : D.Valid K) (h' : D'.Valid K)
    (hg : Coset D H g) (t : Turns m l D.act g D'.act)
    (c : Window D D' l r)
    (link : P.gen.Link V.ext.F.G Q.gen)
    (cal : ∀ i, V.Calibrated (m i) P.gen)
    (hp : P.Good S.k.N) (hq : Q.Good T.k.N)
    (in_cal : D.Calibrated P (fun g => g)) :
    D'.Calibrated Q (fun g => H.demote g) where
  meas := measurable_subtype_coe.comp H.measurable_demote
  mix R hr s hs := by
    obtain ⟨q, fit⟩ := R.exists_fit
    have e := eq (H := H) (s := s) hr h' hq .full
    rw [event_full, univ_inter] at e
    rw [← e, ← c.law, ← right]
    have g := good (H := H) hs hr h fit
    have move := out (Q := Q) hs hr h h' fit hg t c
    refine cal R.i link (g false).valid (g true).valid
      (measurable_angle H) (integrable ..) ?_ (move false) (move true)
    intro A
    exact ⟨value H s R D P false A, value H s R D P true A,
      ⟨_, _, (g false).score A, rfl⟩, ⟨_, _, (g true).score A, rfl⟩,
      (eq hr h hp A).trans ((in_cal.mix R hr ((event_meas H A).inter hs)).trans
        (left H R D.law s A).symm)⟩

/-! ## Persistence -/

variable [SlotAPI] [Horiz.PktAPI] [Horiz.UnaryAPI] [Horiz.OKAPI]

abbrev pushed (V : Visit S T U) (D : Kit S E ⊤ κ) := D.persist (plus V)

abbrev path (V : Visit S T U) (D : Kit S E ⊤ κ) :
    Link V D.pkt (pushed V D).pkt :=
  D.pkt.mapDLink (plus V)

abbrev lifted (V : Visit S T U) (D : Kit S E ⊤ κ)
    (N : Marks (pushed V D).pkt E .E) : Kit T E ⊤ κ :=
  { pushed V D with act := N }

omit [AmbientAPI] [MosaicAPI] [CoupledCutsAPI] [CoupledActAPI] [VoiceBuildAPI]
    [Probes.API] [Probes.ShortAPI] in
theorem window (N) :
    Window D (lifted V D N) (path V D)
      (fun e => (V.ext.horizLink (fun _ => e)).fiber) where
  horiz hj := V.ext.rel_horizOp_unit (z := z) rfl _ _ hj
  cut R d e he :=
    (D.link (plus V)).pkt.rel_diag R.B R.w (.diag (R.fill d)) (fun _ => e)
      (.axis R.i) () he R.τ R.l R.e
  mask R d e _ _ :=
    (D.link (plus V)).rel_mask R.B R.w (.diag (R.fill d)) (fun _ : Unit => e) _
  law := (D.link (plus V)).law

/-! ## Conclusion -/

variable [GeoMarkAlg] [MarkAPI] [MarksVoiceAPI] [Masks.CosetAPI]

theorem rotor {f : ℕ → Motion V.g} (twirl : V.Twirl f P.gen) (hp : P.Good S.k.N) :
    Rotor P (plus V) := by
  constructor
  intro κ _ D K R h cand cal H mem
  obtain ⟨g, hg⟩ := exists_coset cand mem
  have h' : (pushed V D).Valid K := h.persist (plus V) V.rank
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat κ
  obtain ⟨N, t⟩ := exists_turns (m := fun i => f (j i)) (l := path V D)
    (fun _ => twirl.good _) (fun _ _ h => twirl.concurrent (hj.ne h))
    h.pkt.toBase h.act (hg.gated h) h'.pkt.toBase
  have h'' : (lifted V D N).Valid K :=
    t.valid_kit hg h h' (fun _ _ _ _ _ => (D.link (plus V)).rel_proj ..)
  have hq : (P.push V.ext.F.N).Good T.k.N :=
    hp.api.good_push V.ext.linear.N AddFun.Vol.vol_obj
  exact ⟨N, h'', calibrated h h'' hg t (window N) (P.gen.pushLink V.ext.F.G)
    (fun _ => twirl.calibrated _) hp hq cal⟩

public theorem rotation [TwirlAPI] : Rotation where
  rotate h := by
    obtain ⟨T, U, V, f, hd, ht, twirl⟩ := TwirlAPI.exists_twirl h
    exact ⟨T, plus V, hd, ht, V.rank, rotor twirl h⟩

end OAI.NumberTheory.BSD.C07.Apply
