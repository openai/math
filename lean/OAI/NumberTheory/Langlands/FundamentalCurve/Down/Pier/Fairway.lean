module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Pier.Current
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.AtlasLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Lens.ColLens
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Atlas coherence from Studio no-gains under spectators. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Var Gram Spindle
open scoped Ac

variable {C : Ac.{0}} [Abel C]

namespace Pier

open CategoryTheory.Langlands

private theorem col_self {X Y : C} (x : Lens (AF.id C) X Y) (c : Col) (P) :
    (x.col c).cut P = (c.iso x.i).hom.push P := by
  rw [Lens.cut, x.col_eq c, AF.id_sub]
  congr 1
  change (c.pack X).map (c.pack X) (aid X) ≫ₐ (c.iso x.i).hom = _
  rw [Pack.map_id,Mor.aid_seq]

private theorem col_free {X : C} (F : AF C C) (c : Col) (P) :
    let x : Lens F X (F X) := ⟨.refl _⟩
    (x.col c).cut P = (c.af F X).inv.push (F.sub P) := by
  dsimp only
  rw [Lens.cut,Lens.col_eq]
  congr 1
  change (c.af F X).inv ≫ₐ (c.pack (F X)).map (c.pack (F X)) (aid _) = _
  rw [Pack.map_id,Mor.seq_aid]

variable {M : ModeAlg} {w v : Tree}

private theorem phase (e : w.pos ↪ v.pos) (k : w.pos → Knob M) :
    (aim (pad e k)).p ∘ e = (aim k).p := by
  funext i
  change Knob.phase (pad e k (e i)) = _
  rw [pad_apply]
  rfl

open Entangle

private theorem test (k : w.pos → Knob M) :
    (aim k).test = probe 0 (castRay 1 0 (Knob.vol ∘ k)) := by
  simp [Ticket.test,aim,Ticket.hit]

private theorem along (e : w.pos ↪ v.pos) (k : w.pos → Knob M) :
    Studio.along e (aim (pad e k)).test = (aim k).test := by
  rw [test,test]
  funext a
  ext i j
  unfold Studio.along probe
  split <;> simp [Matrix.vecMulVec,castRay_apply,pad_apply]

private theorem left_only (v) (k : w.pos → Knob M) :
    Studio.leftOnly (aim (pad (.inl : w.pos ↪ (w.pair v).pos) k)).test := by
  rw [test]
  intro a i j
  have hz : pad (.inl : w.pos ↪ (w.pair v).pos) k (.inr i.1) = 0 :=
    pad_zero _ _ _ (by rintro ⟨z,h⟩; cases h)
  unfold probe
  split <;> simp [Tree.snd, Matrix.vecMulVec,castRay_apply,hz,show (0 : Knob M).vol = 0 from rfl]

private theorem stitch (e : w.pos ↪ v.pos) (x : w.pos → ℤ) (i j) :
    draw (pad e x) (e i,j) = draw x (i,j) := by
  simp [draw,RankUpper.bothRow,pad_apply]

theorem draw_ne {x : w.pos → ℤ} (h : x ≠ 0) : draw x ≠ 0 := by
  exact fun r => h (funext fun i => congrFun r (i,0))

variable [Tensor C] [Measured C] [LengthComplete C]
    {X : C} {s : Studio M X} {y : Yaw X}
    (hs : s.Valid) (hy : y.Coherent)

private abbrev turn (X : C) (e : w.pos ≃ v.pos) :
    Lens (AF.id C) (w.eval X) (v.eval X) := ⟨Tree.reindex e X⟩

include hs hy

private theorem turn_tracks (e : w.pos ≃ v.pos) :
    Tracks s y (turn X e) e.toEmbedding where
  tight := ⟨AF.Exact.id _,fun _ => rfl⟩
  yaw x hx := by
    apply (turn X e).i.hom_epic.cancel.mp
    rw [Lens.commute]
    exact hy.perm e _ _ (draw_ne hx) (stitch e.toEmbedding x)
  reg {P} hp := by
    change s.reg _ _ (((turn X e).col col).cut _)
    rw [col_self]
    exact (hs.reindex e hp).1
  fee {P} hp k := by
    have g := (hs.reindex e hp).2 (aim (pad e.toEmbedding k)).p (aim (pad e.toEmbedding k)).test
    rw [show ((turn X e).plus (turn X e)).cut P = _ from col_self (turn X e) col P]
    refine g.trans ?_
    change ((s.d _ _ ((aim (pad e.toEmbedding k)).p ∘ e.toEmbedding)).deg P)
      (Studio.along e.toEmbedding (aim (pad e.toEmbedding k)).test) = _
    rw [along, phase]
    rfl

private abbrev drift (X : C) (w v : Tree) :
    Lens (tRight (v.eval X)) (w.eval X) ((w.pair v).eval X) :=
  ⟨.refl _⟩

variable [TensorMeasured C]

omit hs hy [Measured C] [LengthComplete C] [TensorMeasured C] in
private theorem drift_cut (v) (P : Studio.cut X w col) :
    ((drift X w v).plus (drift X w v)).cut P = Studio.cyl v P := by
  rw [Studio.cyl,Sb.tensor_top]
  exact col_free _ col P

private theorem drift_tracks (w v) :
    Tracks s y (drift X w v) .inl where
  tight := ⟨tRight_exact _,fun _ =>
    (len_tObj _ _).trans (by rw [Atlas.len_eval hs.size,mul_one])⟩
  yaw x hx := by
    rw [hy.cyl v (draw x) _ (draw_ne hx)
      (fun i => stitch (v := w.pair v) (.inl : w.pos ↪ (w.pair v).pos) x i.1 i.2)
      (fun i => by
        have g : pad (.inl : w.pos ↪ (w.pair v).pos) x (.inr i.1) = 0 :=
          pad_zero _ _ _ (by rintro ⟨_,h⟩; cases h)
        simp [draw,Tree.snd,RankUpper.bothRow,g])]
    change aid _ ≫ₐ _ ≫ₐ aid _ = _
    rw [Mor.seq_aid,Mor.aid_seq]
    rfl
  reg hp := by rw [drift_cut]; exact (hs.cylinder v hp).1
  fee {P} hp k := by
    let e : w.pos ↪ (w.pair v).pos := .inl
    rw [drift_cut]
    refine ((hs.cylinder v hp).2 _ _).trans ?_
    change ((s.d _ _ ((aim (pad e k)).p ∘ e)).deg P)
      (Studio.along e (aim (pad e k)).test) = _
    rw [along,phase]
    rfl

private theorem drift_surfs (w v : Tree) :
    Surfs (w := w) (v := w.pair v) s y (.inl : w.pos ↪ (w.pair v).pos) := by
  intro x hx hreg b k r c src P hp
  let e : w.pos ↪ (w.pair v).pos := .inl
  let t := aim (pad e k)
  let R := y.y w (draw x)
  have ends : s.reg w col (lo R b) ∧ s.reg w col (hi R b) ∧ lo R b ≤ hi R b := by
    have A := (s.d w col (aim k).p).reg_bot
    have B := (s.d w col (aim k).p).reg_top
    rw [hs.common] at A B
    cases b
    · exact ⟨A,hreg,bot_le⟩
    · exact ⟨hreg,B,le_top⟩
  have g := drift_tracks hs hy w v
  refine hs.spectator v ends.1 ends.2.1 ends.2.2 t.p t.test ?_ (left_only v k) r c
    (fun Q hq gr => ?_) P ?_ hp.1
  · rw [test]
    exact probe_mem _ _
  · change ((s.d _ _ ((aim (pad e k)).p ∘ e)).deg Q)
      (Studio.along e (aim (pad e k)).test) - _ ≤ _
    rw [along,phase]
    exact src Q ⟨gr,hq⟩
  · rw [← drift_cut,← drift_cut,lo_cut _ g.tight.exact,hi_cut _ g.tight.exact]
    unfold R
    rw [g.yaw x hx]
    exact hp.2

/-- Atlas coherence in the presence of cylinder- and permutation-compatible
yaw. Record compatibility alone (plus the local Sounding hypothesis)
is then needed for each of the two transports. -/
theorem coherence {Λ : Type} [MeasurableSpace Λ] (a : Atlas M Λ X)
    (sound : ∀ w, Sounding s y (a.n w))
    (perm : ∀ {w v : Tree} (e : w.pos ≃ v.pos) U, MeasurableSet U →
      (a.n v).cell (Ward.pull e.toEmbedding ⁻¹' (Prod.fst ⁻¹' U)) =
        (Tree.reindex e X).hom.push ((a.n w).cell (Prod.fst ⁻¹' U)))
    (left : ∀ (w v : Spindle.Tree) U, MeasurableSet U →
      (a.n (w.pair v)).cell
        (Ward.pull (.inl : w.pos ↪ (w.pair v).pos) ⁻¹' (Prod.fst ⁻¹' U)) =
        (tRight (v.eval X)).sub ((a.n w).cell (Prod.fst ⁻¹' U))) :
    a.Coherent where
  size := hs.size
  perm {_ _} e {_} hu := by
    have k := (turn_tracks hs hy e).cell (sound _) (sound _)
      (surfs_of_back _ (turn_tracks hs hy e.symm))
    simpa only [Lens.cut,AF.id_sub] using
      k (fun U h => by rw [Lens.cut, AF.id_sub, perm _ _ h]) hu
  left w v {_} hu := by
    have k := (drift_tracks hs hy w v).cell (sound _) (sound _) (drift_surfs hs hy w v)
    simpa [drift,Lens.cut] using k (fun U h => by rw [left _ _ _ h]; simp [Lens.cut]) hu

end Pier
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
