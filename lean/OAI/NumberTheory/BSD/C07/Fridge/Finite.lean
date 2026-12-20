module

public import OAI.NumberTheory.BSD.C07.Fridge.Jar
public import OAI.NumberTheory.BSD.C07.Fridge.Tank
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.Cat.Pt
import OAI.NumberTheory.BSD.C07.Persistence.Packet.Map
import OAI.NumberTheory.BSD.C04.Packet.Slice

/-!
# Refrigeration at finite level

A finite set of trials can be accommodated simultaneously by
one jar on the ambient axis set. For each vertex we slice, then
amplify on the right with a spectator. Thus on thawing an axis,
the desired isomorphism reduces to peeling off one spectator
factor, once we check the width identity and label paddings.
Pair consistency then reduces to coherence of the spectator maps.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.Cooling

open ShaFiniteness Stage Obj RankCircuits.EC OrderDual

theorem coh : Spectator.Coherence :=
  fun _ _ _ V _ _ hn p q => realizePath_unique V p q hn

variable [RFClosed] {S : ArithSys} {E : Geo} {K : ℝ}
variable {ι : Type} [Finite ι] {I : Finset Index}

/-- Fixed data for a finite experiment. -/
structure Experiment (S : ArithSys) (E : Geo) (K : ℝ)
    (ι : Type) [Finite ι] (I : Finset Index) where
  T : Tank S.A Index
  wid : T.a = width
  J : Jar S E (ι ⊕ I) 1 K

namespace Experiment

variable (D : Experiment S E K ι I)
variable {κ τ : Type} [Finite κ] [Finite τ] (v : Vertex ι I κ)

/-- The width, back in the one ambient jar, that underlies this vertex at diagonal width a. -/
abbrev H (a : κ → ℚ) := (v.slice D.T.a).w (.diag a)

abbrev X := D.J.pkt.slice (v.slice D.T.a)
abbrev mu : (D.X v).Mark (geoMarkAlg E .E) := D.J.mark.slice (v.slice D.T.a)

abbrev pkt := (D.X v).amp (D.T.N v)
abbrev mark := (D.X v).ampMark (D.T.N v) (D.mu v)

abbrev therm : Thermos S E κ where
  pkt := D.pkt v
  marks := .ofFull (D.pkt v) (D.mark v)

def jar [SlotAPI] {c} (h : D.T.factor v = c) : Jar S E κ c K where
  pkt := D.pkt v
  mark := D.mark v
  good := by
    rw [← h, D.T.factor_eq]
    exact (D.J.good.slice (v.good D.T.wid)).amp _
  valid := (D.J.valid.slice (v.good D.T.wid).toOk).amp _

theorem pktCut (a B w k g d) :
    ofDual ((D.therm v).pktCut a B w k g d) =
      (D.T.sp v).fiber.tensRight.cut
        (ofDual (D.J.pkt.Y (D.H v a) B w (.axis (v.e k)) g d)) := by
  rw [← Col.pad_axis]
  exact (D.X v).amp_y_cut (D.T.N v) ..

theorem wall (q a b) :
    (D.therm v).wall q a b =
      ((D.J.pkt.D (WallPos.pad v.e q)).run (D.H v a) (D.H v b)).rf.rten (D.T.sp v).id := by
  simpa only [X, PacketSys.slice_D, WallAct.slice_run] using!
    (D.X v).amp_wall (D.T.N v) q (.diag a) (.diag b)

theorem marker (k s a b) :
    (D.therm v).mark k s a b =
      ((D.J.mark (s.pad (axisEmb (v.e k)))).run (D.H v a) (D.H v b)).rf.rten (D.T.sp v).id := by
  rw [show axisEmb (v.e k) = (axisEmb k).trans v.e from rfl, ← MarkAlg.Lbl.pad_pad]
  simpa only [mu, MarkerAct.slice_run] using!
    (D.X v).amp_mark (D.T.N v) (D.mu v) (s.pad (axisEmb k)) (.diag a) (.diag b)

variable {v} {u : Vertex ι I τ} {p : Plug κ τ} {i : Index}
variable (h : v.Step u i p.emb p.peg)

include h

omit [Finite κ] [Finite τ] in
theorem thaw (a : κ → ℚ) :
    D.H u (p.pad (width i) a) = D.H v a :=
  h.thaw_diag (p.pad_emb _ _) (by rw [p.pad_peg, D.wid])

omit [Finite κ] [Finite τ] in
theorem same (a : κ → ℚ) (x) :
    (D.J.pkt.R (D.H u (p.pad (width i) a))).obj x = (D.J.pkt.R (D.H v a)).obj x := by
  rw [D.thaw h]

def ice : Ice (D.therm v) (D.therm u) p (width i) (D.T.fuel i) where
  iso a := {
    app x := D.T.edge h (D.same h a x)
    natural := fun {x y} r => D.T.edge_nat h (D.same h a x) (D.same h a y)
      (a := (D.J.pkt.R (D.H v a)).map r)
      (b := (D.J.pkt.R (D.H u (p.pad (width i) a))).map r)
      (by rw [D.thaw h])
  }

/-- Thawing respects any family of arrows specified on ambient widths. -/
theorem natural (a b)
    (m : ∀ A B, D.J.pkt.R A ⟶ᴰ D.J.pkt.R B) :
    ((D.ice h).iso b).hom ∘ᴰ (m (D.H v a) (D.H v b)).rten (D.T.sp v).id =
      ((m (D.H u (p.pad (width i) a)) (D.H u (p.pad (width i) b))).rten
        (D.T.sp u).id).rten (D.T.fuel i).id ∘ᴰ ((D.ice h).iso a).hom :=
  BDiag.Hom.ext fun x =>
    D.T.edge_nat h (D.same h a x) (D.same h b x)
      (a := (m _ _).app x) (b := (m _ _).app x)
      (by rw [D.thaw h, D.thaw h])

theorem valid : (D.ice h).Valid where
  wall {a b} _ _ q _ := by
    rw [wall, wall, WallPos.pad_pad, h.trans]
    exact D.natural h a b (fun A B => ((D.J.pkt.D _).run A B).rf)
  mark {a b} _ _ k s := by
    rw [marker, marker, h.same]
    exact D.natural h a b (fun A B => ((D.J.mark _).run A B).rf)
  pkt {a} _ B w k g r := by
    let e := (((D.ice h).iso a).slot B w).fiber
    apply ofDual.injective
    change e.hom.comap _ = _
    rw [← Hom.comap_map_of_injective e.injective (ofDual ((D.therm v).pktCut a B w k g r))]
    congr 1
    rw [DCut.ofDual_tens, ofDual_top, Cut.cross_bot, ← tensRight_cut, D.pktCut, D.pktCut]
    symm
    refine D.T.edge_cut h (D.same h a (.slot B w)) ?_
    rw [D.thaw h, h.same]

omit h
variable {i j : Index}

theorem square
    {v : Vertex ι I ι} {x y : Vertex ι I (ι ⊕ Unit)} {z : Vertex ι I (ι ⊕ Bool)}
    (l₀ : v.Step x i Plug.single.emb Plug.single.peg)
    (r₀ : v.Step y j Plug.single.emb Plug.single.peg)
    (l : x.Step z j Plug.left.emb Plug.left.peg)
    (r : y.Step z i Plug.right.emb Plug.right.peg) :
    Square (D.ice l₀).shard (D.ice r₀).shard (D.ice l).shard (D.ice r).shard :=
  fun a b => without_expected_type D.T.exchange coh l₀ l r₀ r
    (D.same l₀ a b) (D.same l (Plug.single.pad (width i) a) b)
    (D.same r₀ a b) (D.same r (Plug.single.pad (width j) a) b)

omit [RFClosed] [Finite ι] in
theorem left (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    (Vertex.one ι hi).Step (.pair ι hi hj hij) j Plug.left.emb Plug.left.peg := by
  rw [show Plug.left.emb = Vertex.toPair ι false by ext k; cases k <;> rfl]
  exact Vertex.left ..

omit [RFClosed] [Finite ι] in
theorem right (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    (Vertex.one ι hj).Step (.pair ι hi hj hij) i Plug.right.emb Plug.right.peg := by
  rw [show Plug.right.emb = Vertex.toPair ι true by ext k; cases k <;> rfl]
  exact Vertex.right ..

omit [RFClosed] [Finite ι] in
theorem single (hi : i ∈ I) :
    (Vertex.root ι I).Step (.one ι hi) i Plug.single.emb Plug.single.peg :=
  Vertex.step_one ..

theorem ready [SlotAPI] :
    Ready D.T.fuel (fun i => (D.T.r i)⁻¹) E ι K I := by
  refine ⟨D.jar _ (D.T.factor_root ι I),
    fun i hi => ⟨D.jar _ (D.T.factor_one ι hi), (D.ice (single hi)).shard⟩, ?_, ?_⟩
  · exact fun _ hi => (D.valid (single hi)).shard
  · intro i hi j hj hij
    have l := left (ι := ι) hi hj hij
    have r := right (ι := ι) hi hj hij
    exact ⟨D.jar _ (D.T.factor_pair ι hi hj hij), (D.ice l).shard, (D.ice r).shard,
      (D.valid l).shard, (D.valid r).shard,
      D.square (single hi) (single hj) l r⟩

end Experiment

/-- A finite set of trials, with prescribed fuels, can be refrigerated
on demand given an ambient jar. -/
public theorem finite_ready [SlotAPI] (T : Tank S.A Index) (hw : T.a = width)
    (J : Jar S E (ι ⊕ I) 1 K) :
    Ready T.fuel (fun i => (T.r i)⁻¹) E ι K I :=
  Experiment.ready ⟨T, hw, J⟩

end OAI.NumberTheory.BSD.C07.Trial.Cooling
