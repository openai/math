module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Expo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rule
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.OrbBundle

/-!
# Market recognition with Galois matching

Wrapper for the varying ambient input in over:quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Link

open CategoryTheory Sites

variable {k l : Type} [Field k] [Field l] {C : Type 2} [Category.{1} C]
         {G H : Ground} {F : Frame k G.Z} {F' : Frame l H.Z}
         {p : F.site.Sh ⥤ C} {q : F'.site.Sh ⥤ C}
         [IsSite F.site] [IsSite F'.site]
         (w : Link p q) (V : w.Bridge)

/-- Afterwards `Recovery.Arc.classify` etc. apply. -/
theorem simple_cargos (h : SimpleSite (F.pow 1)) (h' : SimpleSite (F'.pow 1)) :
    SimpleSite (cargo w.dock.realize (leg p true) 1).site ∧
    SimpleSite (cargo w.dock.realize (leg q true) 1).site :=
  ⟨w.here.simple h, (w.right true).simple h'⟩

variable [p.IsEquivalence] [q.IsEquivalence] [AllMoves F] [AllMoves F']

/-- Definitionally `Deck.Alignment V.L V.R`, written also in the
signature expected by the recovery wrappers. -/
abbrev Tether :=
  Deck.Alignment (Recovery.upstairs V.L).view (Recovery.upstairs V.R).view

variable [G.Places] [H.Places]

structure Moored
    (M : Marks G.Pt (F.oneStage true)) (N : Marks G.Z (F.twoStage true))
    (M' : Marks H.Pt (F'.oneStage true)) (N' : Marks H.Z (F'.twoStage true))
    (a : w.Tether V) where
  cross : leg p true ≅ leg q true
  realizes : V.Carries a cross
  motion : Ambient.motion cross = a.motion
  read : Calibrated (w.reading cross) M M' N N'

variable {M : Marks G.Pt (F.oneStage true)} {N : Marks G.Z (F.twoStage true)}
         {M' : Marks H.Pt (F'.oneStage true)} {N' : Marks H.Z (F'.twoStage true)}

theorem moored [HaveCalibration] [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
    (c : Calibrates M N) (c' : Calibrates M' N') (a : w.Tether V) :
    Nonempty (w.Moored V M N M' N' a) := by
  obtain ⟨v,⟨hv,hm⟩,_⟩ := w.overRealize V a
  obtain ⟨r⟩ := HaveCalibration.calibrated c c' (w.reading v)
  exact ⟨⟨v,hv,hm,r⟩⟩


variable {w V} {a : w.Tether V}

/-- Alignment motion is a homeomorphism, with time preserved. -/
abbrev Moored.timeHomeo (m : w.Moored V M N M' N' a) : G.Z ≃ₜ* H.Z :=
  Recovery.motion a m.read.toReadback m.motion

theorem Moored.time (m : w.Moored V M N M' N' a) (z) :
    (m.timeHomeo z).1 = z.1 :=
  Recovery.motion_time ..

variable [GalCompact G.K] [GalCompact H.K] [Stabilizers G.K] [Stabilizers H.K]
         [StabProjection G.K]

abbrev Moored.compass (m : w.Moored V M N M' N' a)
    (i : Recovery.Labels G) (j : Recovery.Labels H) (g : Recovery.Aligned a) :
    Compass G.K H.K :=
  Recovery.compass a m.read.toReadback m.motion i j g

variable [StabProjection H.K] [PrimeDistribution G.K] [PrimeDistribution H.K]

theorem Moored.adjust (m : w.Moored V M N M' N' a)
    (i : Recovery.Labels G) (j : Recovery.Labels H) :
    ∃ z, Recovery.Aligned (a.left z) :=
  Recovery.adjust a m.read.toReadback m.motion i j

variable (w V)

theorem moored_aligned
    [HaveCalibration] [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
    (h : SimpleSite (F.pow 1)) (h' : SimpleSite (F'.pow 1))
    (c : Calibrates M N) (c' : Calibrates M' N')
    (i : Recovery.Labels G) (j : Recovery.Labels H) :
    ∃ a : w.Tether V, Recovery.Aligned a ∧ Nonempty (w.Moored V M N M' N' a) := by
  obtain ⟨a⟩ := w.overAlign V h h'
  obtain ⟨m⟩ := w.moored V c c' a
  obtain ⟨z,hz⟩ := m.adjust i j
  exact ⟨_,hz,w.moored V c c' _⟩

variable {w V}

/-- Bundle comparison over each field, using `Arc`. -/
abbrev Moored.fieldArc (m : w.Moored V M N M' N' a)
    (i : Recovery.Labels G) (j : Recovery.Labels H) (g : Recovery.Aligned a)
    {K : Type} [Field K] [NumberField K] (ι : ClosureHom ℚ K) :
    Recovery.Arc
      ((market w.dock.realize (action p true)).pre (ZF.subtype G.K ι).toMonoidHom)
      ((market w.dock.realize (action q true)).pre (ZF.subtype H.K ι).toMonoidHom)
      ((m.compass i j g).field ι).toMulEquiv :=
  (Recovery.alignedArc a).pre _ _ _ ((m.compass i j g).field_subtype ι)

end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Link
