module

public import OAI.NumberTheory.BSD.C11.H.Final.Ship
public import OAI.NumberTheory.BSD.C11.H.Cylinder.API
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C12.Diag.Spec
import OAI.NumberTheory.BSD.C11.H.Final.Crop
import OAI.NumberTheory.BSD.C11.H.Final.Tests
import OAI.NumberTheory.BSD.C12.Amp.Lex
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.C06.XP.Density
import OAI.NumberTheory.BSD.C11.C.Lift.Propagate
import OAI.NumberTheory.BSD.C11.A.Twin.GoodAPI
import OAI.NumberTheory.BSD.C11.A.Twin.EaselAPI
import OAI.NumberTheory.BSD.C11.H.Cylinder.Column

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Focus
open ShaFiniteness Stage Obj LexMod

private lemma crop {C : Stage} [C.Full] {S : LexChart}
    (G : LexMod S C) (he : G.Exact) (hl : S.X.HasLines) :
    CanCrop G where
  rank := he.homRank hl
  integral _ _ hA e h₀ := hA.integral_nt hA hl e 0 h₀

variable [CylinderAPI]
variable {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
variable {Y : C.Obj} {S : Script Y (Fin 2)} {F : Folios S}

private def loft (a : ℕ) : Loft a where
  p := selectRows Sum.inl
  q := selectRows Sum.inr
  geom := CylinderAPI.ok₂ _ _
  sum := front_row_sum

variable [DimensionStep]
variable (k : C.KLin Kalg) {a : ℕ}

open scoped TapeFast in
theorem assemble
    (ha : 0 < a)
    (hY : Y.vol = 1) (hw : S.Warps) (hs : S.Spect)
    (h : F.Good k.toScalars) (hb : F.Bright a) :
    ∃ w : Word Y (Fin 2), ∃ s : StageSet a, ∃ c : Camera s w.obj, ∃ p,
      c.Ready k.toScalars (S.col w) (S.col (w.add w)) p := by
  have : Nonempty (BasisRow a) := ⟨⟨0, by omega⟩⟩
  obtain ⟨t, ht⟩ := hb.tags
  have hc := DimensionStep.calibrate hY F.pages hb.quality ht
    (h.consistent (CylinderAPI.compatible hY hw hs k h))
  obtain ⟨xp, hx⟩ := CylinderAPI.pair k h (BasisRow a) (BasisRow a)
  let w := Word.of Y (Fin 2) (BasisRow a)
  refine ⟨w, (loft a).stage, ?_⟩
  obtain ⟨c, hc⟩ := (loft a).exists_ready
    (h.good (BasisRow a)) (h.good (BasisRow a ⊕ BasisRow a)) (S.col (w.add w))
    (tensorSum (fun _ : BasisRow a ⊕ BasisRow a => Y))
    (fun z z' => (hw.toCovariant.front_sum
      (fun _ : BasisRow a => z) (fun _ : BasisRow a => z')).callForward)
    hc xp hx
  exact ⟨c, _, hc⟩

variable [LexCogenAPI]

theorem focused
    (ha : 0 < a)
    (hY : Y.vol = 1) (hw : S.Warps) (hs : S.Spect)
    (h : F.Good k.toScalars) (hb : F.Bright a) :
    ∃ w : Word Y (Fin 2), ∃ s : StageSet a, ∃ g : Scene s w.obj, ∃ p,
      g.Focused k.toScalars (S.col w) (S.col (w.add w)) p := by
  obtain ⟨w, s, c, p, hc⟩ := assemble k ha hY hw hs h hb
  refine ⟨w, s, ?_⟩
  have cr := crop _ hc.exact₂ s.lines₂
  have hf := hc.focus (crop _ hc.exact s.lines) cr fun u v hv => by
    have hm := c.xp.isMap_map c.xp s.geometry.dense u u
    have he : v = c.xp.map c.xp u u :=
      HomRank.base_injective cr.rank
        ((Hom.cancel_left c.xp.base.injective).mp (hv.trans hm.base.symm))
    rwa [he]
  obtain ⟨g, hg⟩ := hf
  exact ⟨g, p, hg⟩

end OAI.NumberTheory.BSD.C11.Focus

namespace OAI.NumberTheory.BSD.C11.Focus

open ShaFiniteness Stage Deck Screen C12.Recover
open scoped Quaternion

variable {G : PhaseGroup} {D : Deck G} {I : Type} {E : D.Shop I}
variable {X : E.M.Obj} {ι : Type} [Fintype ι]
variable {e : Easel true E X} {C : QColumn ι X} {x : QCol ι}

private theorem fits {L : E.B.Form e.y}
    (h : ∀ s : Sheet X, Matches (e.sheet s).image ((C.d s).probe x) (L.copies s.idx).D) :
    Fits (C.win.probe x) e.all L := by
  rw [QColumn.probe_win]
  apply Fits.windows
  intro s
  rw [← Easel.all_sheet]
  change Degree.Forward ((C.probe x).d s) _ _
  rw [QColumn.d_probe]
  exact ⟨fun hr => (h s _ hr).1, fun hr => (h s _ hr).2⟩

private theorem shows {f : Facet} {L : E.toScreen.Rep f e.y} {z}
    (fit : Fits (C.win.probe x) e.all (L.form z))
    (wit : ∀ (s : Sheet X) (U), (C.d s).reg U →
      (repeatRep L s.idx).Witness ((e.sheet s).image U)) :
    Shows (C.win.probe x) e.all L z := by
  rw [QColumn.probe_win] at fit ⊢
  apply Shows.windows _ _ fit
  intro s U h
  rw [← Easel.all_sheet]
  exact wit s U h

end OAI.NumberTheory.BSD.C11.Focus

namespace OAI.NumberTheory.BSD.C11.Focus

open ShaFiniteness Stage Deck Screen C12.Recover
open scoped Quaternion

variable {G : PhaseGroup} {D : Deck G} {I : Type} {E : D.Shop I}
variable {X : E.M.Obj} {ι : Type}
variable {S : Script X ι} {T : Twins true E ι X}
variable (h : T.Final S) (w : Word X ι)
include h

private theorem show_unary (f x z) :
    Shows ((S.col w).win.probe (Twin.probe E.u x z))
      (T.atWord w).all ((T.atWord w).rep f x) z :=
  shows (fits fun s => h.fit.unary w s f x z) fun s => h.wit w s f x

private theorem show_binary (f x z f' x' z') :
    Fits ((S.col (w.add w)).win.probe
      (Matrix.fromRows (Twin.probe E.u x z) (Twin.probe E.u x' z')))
      ((T.atWord w).tens (T.atWord w).toEasel).all
      ((((T.atWord w).rep f x).form z).tens (((T.atWord w).rep f' x').form z')) :=
  fits fun s => h.fit.binary w w s f x z f' x' z'

private theorem show_spect (f x z) :
    Shows ((S.col (w.add w)).win.probe
      (Matrix.fromRows (Twin.probe E.u x z) 0))
      ((T.atWord w).tens (T.atWord w).toEasel).all
      (((T.atWord w).rep f x).tens (silence (T.atWord w).toEasel f)) z := by
  have b := show_binary h w f x z f none z
  rw [Twin.probe_none, ← Rep.tens_form] at b
  exact shows b (fun s => h.pairWit w w s f x none)

private theorem sees (x) :
    Sees ((S.col w).win.probe x) (T.atWord w).toEasel
      (((T.atWord w).rep .hor (some x)).form 1) (((T.atWord w).rep .ver (some x)).form 1) := by
  rw [QColumn.probe_win]
  apply Sees.windows
  intro s
  unfold ColumnChart.chart
  dsimp only
  rw [QColumn.d_probe]
  exact h.prefixBound w s x

variable {a : ℕ} {s : StageSet a} {g : Scene s w.obj}
variable {r : ℍ → QCol w.axis}

theorem illuminated (hg : g.Focused E.kM.toScalars (S.col w) (S.col (w.add w)) r) :
    Beam (fun x => (S.col w).win.probe (r x))
      (fun x y => (S.col (w.add w)).win.probe (Matrix.fromRows (r x) (r y)))
      (T.atWord w).toEasel (fun p => (T.atWord w).rep p.f (some (r p.r))) := by
  have hr (p : Program) (z : p.f.Zs I G) :
      r (p.q E.u z) = Twin.probe E.u (some (r p.r)) z := by
    rw [Program.q, ← Quaternion.coe_mul_eq_smul]
    exact Matrix.ext (hg.rotate _ _)
  exact {
    valid p := h.valid w _ _
    shows p z := by
      simp only [hr]
      exact show_unary h w _ _ _
    neutral p z := h.neutral_word w _ _ _
    pairs p p' z z' := by
      simp only [hr]
      exact show_binary h w _ _ _ _ _ _
    spectator p z := by
      simp only [hr, hg.zero]
      exact show_spect h w _ _ _
    sees := by
      simp only [Program.one, Quaternion.coe_one]
      exact sees h w _
  }

end OAI.NumberTheory.BSD.C11.Focus

namespace OAI.NumberTheory.BSD.C11
open Focus LexMod Deck Screen

public theorem deliver [CylinderAPI] [DimensionStep] [LexCogenAPI] [DiagramAPI] : Ship where
  ship ha _ _ _ E split _ hy _ hw hs _ t _ good bright := by
    obtain ⟨w, s, g, r, hg⟩ := focused E.kM ha hy hw hs good bright
    obtain ⟨_, front⟩ := hg.unary
    obtain ⟨_, pair⟩ := hg.pair
    exact (illuminated t w hg).realize split hg.good front pair

end OAI.NumberTheory.BSD.C11
