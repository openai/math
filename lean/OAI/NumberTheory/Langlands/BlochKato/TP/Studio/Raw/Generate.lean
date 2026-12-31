module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Dust
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Generate
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Bites
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Woven

/-!
# Generation at a fold
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

namespace Raw

open Bar Envelope

local notation "t" => P.hbar I b

theorem inter_fold (g : Grid.Gauge U.system) (d : HD I K) :
    (U.F I).w d ⊓ U.fold I g =
      (hyperScore I K).lift (fun u ↦ (t).sat U.w (d + u) ⊓ U.sheet I g) :=
  ((hyperScore I K).lift_inf (ramp_sat (P.woven I b).loud _ _)
    ((hyperScore I K).ramp_const _)).symm

namespace Clear

variable [Grid.Theory] [RawPortal] (h : U.Clear I) (ha : U.Air I)
include h ha

theorem generate {q : (U.F I).A.Sub} (hq : (U.crew I).elig q) (d) :
    (t).Generated (fun e ↦ ((U.F I).w e).space ⊓ q.space) d := by
  obtain ⟨_,_,_,_,src,-,_,cast⟩ := h.bite_cast ha (h.crew_ok ha).bot hq bot_le
  let p : (U.F I).A.Sub := ⊥
  have hi : Injective (p.cut q).f :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext ((p.cut_zero q x).mp hx)
  rintro N step x ⟨hx,hq⟩
  have gen := (cast.start src).generated d ((N.comap q.incl.f).map (p.cut q).f) (by
    rintro e he hed _ ⟨y,hy,rfl⟩
    exact ⟨y,step e he hed ⟨hy,y.2⟩,rfl⟩)
  obtain ⟨z,hz,e⟩ := gen ⟨⟨x,hq⟩,hx,rfl⟩
  rw [hi e] at hz
  exact hz

theorem generate_fold {g : Grid.Gauge U.system} (hg : g.RectRule) (d) :
    (t).Generated (fun e ↦ ((U.F I).w e).space ⊓ (U.fold I g).space) d :=
  h.generate ha (elig_fold hg) d

end Clear
end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
