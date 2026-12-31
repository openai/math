module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.Test
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Screening
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Agree
import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# Realized edge and self tests: arithmetic input and slit interpretation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open _root_.Filter _root_.Topology

-- Stronger version of Stage.Cast.eye
private theorem eye_of_limit {K : Type} [TopologicalSpace K] [MeasurableSpace K] [Group K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] {I C : Type}
    {U : UFrame ℕ} {X : ℕ → Stage K I C} (Z : Stage.Cast U X)
    {w : Shape I} {v : Magazine C} {S : Site K} {i j : I}
    (P : ∀ n, (X n).Rough w v S i j)
    (rank : ∀ F, S.Covers (w i) (w j) F →
      Tendsto (fun n => rk ((P n).slit F)) U.f (𝓝 (S.toll F / w i))) :
    ∃ e : Z.Eye w v S i j, ∀ F, e.slit F = Z.map (fun n => (P n).slit F) := by
  let R := Z.rough P
  have e F (hf : S.Covers (w i) (w j) F) : rk (R.slit F) = S.toll F / w i :=
    tendsto_nhds_unique (Z.rank _) (rank _ hf)
  refine ⟨{ R with rank := e, mono := ?_ },fun _ => rfl⟩
  intro F G hf hg le
  let J : Light K := ⟨F.pr ⊓ G.pr,F.continuous.min G.continuous⟩
  have a : J ≤ F := fun _ => min_le_left ..
  have t : S.toll J = S.toll F := MeasureTheory.integral_congr_ae
    (S.ae_vol.mono fun z hz => min_eq_left (le z hz))
  have hj := hf.smaller a
  rw [← eq_of_le_of_rk_ge (R.mono _ _ hj hf a) (by rw [e _ hf,e _ hj,t])]
  exact R.mono _ _ hj hg fun _ => min_le_right ..

open ArithmeticIntersections Arith Tower.Level
open scoped Ac NNReal

namespace Shoot

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} (m : Shoot L)

variable {I C : Type} [Fintype I] [Fintype C]

def boards (w : Shape I) (v : Magazine C) (e) :=
  m.reel.board m.χ.read w v e

/-- An engine common to *all* shrinking-sector measurements, columnwise at χ.
Neither choice of sectors nor their wire labels is synchronized.
These are limits in the ordinary sense, for stage tests with fixed coefficient
layout (including the labels of those chips). -/
structure Common (E : Engine m.site) : Prop where
  measurements {I C : Type} [Fintype I] [Fintype C] (w : Shape I) (v : Magazine C)
      (e : ℕ → I → Sector m.μ) (h : ∀ i, m.Zoom (fun n => e n i)) :
    Stage.Limit atTop (fun n => (m.boards w v (e n)).raw) (E.stage w v)

/-- One realization, on one set of axes, along one array of sectors and
one ultrafilter. Use with a common engine to get this on all such data. -/
structure Realized (e : ℕ → I → Sector m.μ) (U : UFrame ℕ) (E : Engine m.site) : Prop where
  zoom (i) : m.Zoom (fun n => e n i)
  fine : U.f ≤ atTop
  raw {C : Type} [Fintype C] (w : Shape I) (v : Magazine C) :
    Stage.Limit U.f (fun n => (m.boards w v (e n)).raw) (E.stage w v)

variable {e : ℕ → I → Sector m.μ} {U : UFrame ℕ} {E : Engine m.site}
    (w : Shape I) (v : Magazine C) (j : I)

def flash (e : I → Sector m.μ) (i : ExceptOne j) (F : Light L.K) :
    ((m.boards w v e).active j).L :=
  m.reel.wing j ((⟨w,v,e⟩ : Line _ _ _).erase j) (m.χ.read (w j)) i
    (m.cutout (e i) (w i) F)

/-- An enlargement by the actual y-active readings simultaneous with all slits
ending at y. -/
structure Strip (e : ℕ → I → Sector m.μ) (U : UFrame ℕ) (E : Engine m.site)
    extends Stage.Cast U (fun n => (m.boards w v (e n)).active j) where
  via : (E.stage w v).Extension toStage
  eye (i : ExceptOne j) : toStage.Eye w v m.site i j
  real (i : ExceptOne j) (F) :
    (eye i).slit F = map (fun n => m.flash w v j (e n) i F)

variable {m w v j}

lemma Common.realized (h : m.Common E) (he : ∀ i, m.Zoom (fun n => e n i))
    (hu : U.f ≤ atTop) : m.Realized e U E :=
  ⟨he,hu,fun w v x => (h.measurements w v e he x).mono_left hu⟩

def Strip.big {P : Tray L.K I} (z : m.Strip w P.v j e U E) : Rack P w :=
  ⟨_,z.via.basic (E.basic _ _)⟩

def Strip.placement {P : Tray L.K I} (z : m.Strip w P.v j e U E) :
    (E.rack P w).Placement z.big P.idRoute := by
  refine .make (E.small _ _) ⟨z.via.map,z.via.rank,?_⟩
  intro g
  have h : g.byPad (Function.Embedding.refl _) P.idRoute.g 1 = g := by
    cases g <;> simp [Seed.byPad,Tray.idRoute]
  rw [h]
  exact z.via.lit g

variable [HasRoll]

/-- Lens using the arithmetic slit presentation. Thus every `IsSlit` satisfies
the pad formula using this presentation. A fixed active leg houses even
joint slit tests on all incoming edges/width profiles. -/
def stripLens {ι : Type} (A : UFrame ι) [A.CI] {V : ι → Tray L.K I}
    (z : ∀ n, m.Strip w (V n).v j e U E) (i : ExceptOne j) :
    (E.film A V w).Lens m.site i j where
  ne := i.property
  h := E.reads w V
  o n := ⟨_,(z n).placement,(z n).eye i⟩
  Y := Film.get ..

variable (w v j) [U.CI] [HaveTiltTrick] [RectangleTheory] [JetLevelAPI]

theorem Realized.strip (r : m.Realized e U E) : Nonempty (m.Strip w v j e U E) := by
  have := independent (L := L)
  have h := m.streaming (r.zoom j)
  let X n := (m.boards w v (e n)).active j
  obtain ⟨Z⟩ := Stage.Cast.exists_cast (U := U) (Y := X)
    (fun n => (h.sound w v (e n)).activated j)
  obtain ⟨via⟩ := ((r.raw w v).also X
    (fun x => (h.coalesces w v e j x rfl).mono_left r.fine)).extension Z.limit (E.small _ _)
  suffices ∀ i : ExceptOne j, ∃ a : Z.Eye w v m.site i j, ∀ F,
    a.slit F = Z.map (fun n => m.flash w v j (e n) i F) by
      choose eye real using this
      exact ⟨⟨Z,via,eye,real⟩⟩
  intro i
  exact eye_of_limit Z (fun n =>
    (m.splice ((r.zoom i).on n) (w.pos i) (w.pos j)).rough (z := m.reel) j i ⟨w,v,e n⟩ h.valid
      (h.showing (w.pos j))) fun F hf =>
    ((((r.zoom i).tendsto F).div_const (w i)).mono_left r.fine).congr fun n =>
      (((m.splice ((r.zoom i).on n) (w.pos i) (w.pos j)).rough_rank (z := m.reel) j i ⟨w,v,e n⟩ h.valid
        (h.showing (w.pos j)) F).trans
        (m.cutout_rank ((r.zoom i).on n) (w.pos i) (w.pos j) hf)).symm

theorem exists_common (m : Shoot L) : ∃ E, m.Common E := by
  have := independent (L := L)
  obtain ⟨_,h⟩ := m.exists_zoom
  obtain ⟨E,hE⟩ := Reel.common_engine (m.streaming h)
  exact ⟨E,⟨fun w v e he => hE w v e (fun _ hp i => m.streaming ((he i).subseq hp))⟩⟩

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
