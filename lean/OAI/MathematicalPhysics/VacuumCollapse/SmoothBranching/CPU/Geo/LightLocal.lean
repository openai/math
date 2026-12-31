module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.WireAPI

/-!
# Locality rules for crossing certificates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

public section

open scoped Ultra.LocalTactic
open Pass Bichar Ultra Param Code

attribute [mk_iff iffJetAt] Ultra.JetAt
attribute [mk_iff iffFaceChart] Face.Chart
attribute [mk_iff iffFaceGap] Face.Gap
attribute [mk_iff iffFaceSoft] Face.Soft
attribute [mk_iff iffSoftFace] SoftFace
attribute [mk_iff iffOnTarget] Pass.OnTarget
attribute [mk_iff iffSighting] Pass.Sighting
attribute [mk_iff iffBright] Bright
attribute [mk_iff iffPassletOK] Passlet.OK
attribute [mk_iff iffTrekSegment] Trek.Segment
attribute [mk_iff iffTrekJoint] Trek.Joint
attribute [mk_iff iffTrekReady] Trek.Ready
attribute [mk_iff iffLocked] Locked
attribute [mk_iff iffRouted] Routed
attribute [mk_iff iffConnected] Connected

@[local_rule] lemma locFaceChart :
    Local YY (fun v : Hy (Face × ℝ × ℕ) =>
      Face.Chart v.1 v.2.1 v.2.2) := by
  simp only [iffFaceChart, iffJetAt]
  show_local

@[local_rule] lemma locSharpFace :
    Local YY (fun v : Hy Face =>
      SharpFace v) := by
  show_local

@[local_rule] lemma locFaceSoft :
    Local YY (fun v : Hy (ℝ × Face × ℝ) =>
      letI : Scale := ⟨v.1⟩
      Face.Soft v.2.1 v.2.2) := by
  simp only [iffFaceSoft]
  show_local

@[local_rule] lemma locSoftFace :
    Local YY (fun v : Hy (ℝ × Face) =>
      letI : Scale := ⟨v.1⟩
      SoftFace v.2) := by
  simp only [iffSoftFace]
  show_local

@[local_rule] lemma locFaceGap :
    Local YY (fun v : Hy ((ℝ × Face) × Face × ℝ × ℝ) =>
      letI : Scale := ⟨v.1.1⟩
      Face.Gap v.1.2 v.2.1 v.2.2.1 v.2.2.2) := by
  simp only [iffFaceGap, iffJetAt]
  show_local

@[local_rule] lemma locNearFace :
    Local YY (fun v : Hy ((ℝ × Face) × Face × ℝ) =>
      letI : Scale := ⟨v.1.1⟩
      NearFace v.1.2 v.2.1 v.2.2) := by
  show_local

@[local_rule] lemma locOnTarget :
    Local YY (fun v : Hy ((ℝ × Bow) × ℝ × ℝ × Aim) =>
      letI : Scale := ⟨v.1.1⟩
      OnTarget v.1.2 v.2.1 v.2.2.1 v.2.2.2) := by
  simp only [iffOnTarget]
  show_local

@[local_rule] lemma locSighting :
    Local YY (fun v : Hy ((ℝ × Bow × Aim) × (ℝ × ℝ) × Track × ℝ) =>
      letI : Scale := ⟨v.1.1⟩
      Sighting v.1.2.1 v.1.2.2 v.2.1.1 v.2.1.2 v.2.2.1 v.2.2.2) := by
  simp only [iffSighting]
  show_local

@[local_rule] lemma locStability (n : Bool) :
    Local YY (fun v : Hy ((ℝ × Bow) × Aim × ℝ) =>
      letI : Scale := ⟨v.1.1⟩
      Stability v.1.2 v.2.1 v.2.2 n) := by
  show_local

@[local_rule] lemma locBowSolved (n : Bool) :
    Local YY (fun v : Hy ((ℝ × Bow) × ℝ × ℝ) =>
      letI : Scale := ⟨v.1.1⟩
      Bow.Solved v.1.2 v.2.1 v.2.2 n) := by
  show_local

@[local_rule] lemma locFullBVP :
    Local YY (fun v : Hy ((ℝ × Bow) × ℝ × ℝ) =>
      letI : Scale := ⟨v.1.1⟩
      FullBVP v.1.2 v.2.1 v.2.2) := by
  show_local

@[local_rule] lemma locBowInner :
    Local YY (fun v : Hy (Bow × ℝ) =>
      Bow.Inner v.1 v.2) := by
  show_local

@[local_rule] lemma locBowRatio :
    Local YY (fun v : Hy Bow =>
      Bow.Ratio v) := by
  show_local

@[local_rule] lemma locOptic :
    Local YY (fun v : Hy (Met × Face) =>
      Optic v.1 v.2) := by
  show_local

@[local_rule] lemma locBright [Built] :
    Local YY (fun v : Hy ((ℝ × Node) × Met × ℝ × Bow) =>
      letI : Scale := ⟨v.1.1⟩
      Bright v.1.2 v.2.1 v.2.2.1 v.2.2.2) := by
  simp only [iffBright]
  show_local

@[local_rule] lemma locPassletOK [Built] :
    Local YY (fun v : Hy (ℝ × Passlet × Met) =>
      letI : Scale := ⟨v.1⟩
      Passlet.OK v.2.1 v.2.2) := by
  simp only [iffPassletOK]
  show_local

@[local_rule] lemma locRanks :
    Local YY (fun v : Hy (Face × Face) =>
      Ranks v.1 v.2) := by
  show_local

@[local_rule] lemma locTouch [Clock] [Drum] :
    Local YY (fun v : Hy (Track × ℝ × Face) =>
      Touch v.1 v.2.1 v.2.2) := by
  show_local

@[local_rule] lemma locTrekSegment [Clock] [Drum] [Built] [Badges] :
    Local YY (fun v : Hy (((ℝ × Finset ℝ) × ℝ × Met) × (ℝ × ℝ) × Track × Passlet) =>
      letI : Scale := ⟨v.1.1.1⟩
      Trek.Segment v.1.1.2 v.1.2.1 v.1.2.2 v.2.1.1 v.2.1.2 v.2.2.1 v.2.2.2) := by
  simp only [iffTrekSegment]
  show_local

@[local_rule] lemma locTrekJoint [Built] [Ribbons] :
    Local YY (fun v : Hy ((Passlet × Passlet) × Spark × Bool) =>
      Trek.Joint v.1.1 v.1.2 v.2.1 v.2.2) := by
  simp only [iffTrekJoint]
  show_local

@[local_rule] lemma locTrekReady [Clock] [Drum] [Built] [Badges] [Ribbons] :
    Local YY (fun v : Hy (((ℝ × Finset ℝ) × ℝ × Met) × (ℝ × ℝ) × Track × Trek) =>
      letI : Scale := ⟨v.1.1.1⟩
      Trek.Ready v.1.1.2 v.1.2.1 v.1.2.2 v.2.1.1 v.2.1.2 v.2.2.1 v.2.2.2) := by
  simp only [iffTrekReady]
  show_local

@[local_rule] lemma locGold [Clock] [Drum] [Built] [Badges] [Ribbons] :
    Local YY (fun v : Hy (ℝ × Track × Spark) =>
      letI : Scale := ⟨v.1⟩
      Gold v.2.1 v.2.2) := by
  show_local

@[local_rule] lemma locFive [Clock] [Drum] [Built] [Badges] [Ribbons] :
    Local YY (fun v : Hy ((ℝ × ℝ) × ℝ × Track × Spark) =>
      letI : Scale := ⟨v.1.1⟩
      Five v.1.2 v.2.1 v.2.2.1 v.2.2.2) := by
  show_local

@[local_rule] lemma locHere [Cal.Device] [Annual] :
    Local YY (fun v : Hy (ℝ × ℝ × Trial) =>
      letI : Scale := ⟨v.1⟩
      Here v.2.1 v.2.2) := by
  show_local

@[local_rule] lemma locLocked :
    Local YY (fun v : Hy ((ℝ × Beam) × Face × ℝ) =>
      letI : Scale := ⟨v.1.1⟩
      Locked v.1.2 v.2.1 v.2.2) := by
  simp only [iffLocked]
  show_local

@[local_rule] lemma locNarrowAt [Cal.Device] [Drum] [Ribbons] :
    Local YY (fun v : Hy ((ℝ × Track) × Spark × ℝ × ℝ) =>
      letI : Scale := ⟨v.1.1⟩
      NarrowAt v.1.2 v.2.1 v.2.2.1 v.2.2.2) := by
  show_local

@[local_rule] lemma locVisit [Cal.Device] [Drum] [Ribbons] :
    Local YY (fun v : Hy ((ℝ × ℝ) × Track × Spark) =>
      Visit v.1.1 v.1.2 v.2.1 v.2.2) := by
  show_local

@[local_rule] lemma locRouted [Cal.Device] [Drum] [Built] [Ribbons] :
    Local YY (fun v : Hy (((ℝ × Trial) × ℝ × ℝ × Track) × (Gate × Terminal × ℤ) × ℤ × ℕ × Route) =>
      letI : Scale := ⟨v.1.1.1⟩
      Routed v.1.1.2 v.1.2.1 v.1.2.2.1 v.1.2.2.2 v.2.1.1 v.2.1.2.1 v.2.1.2.2 v.2.2.1
        v.2.2.2.1 v.2.2.2.2) := by
  simp only [iffRouted]
  show_local

@[local_rule] lemma locConnected [Cal.Device] [Drum] [Built] [Ribbons] :
    Local YY (fun v : Hy (((ℝ × Trial) × ℝ × ℝ) × (Track × Gate) × Terminal × ℤ × ℤ) =>
      letI : Scale := ⟨v.1.1.1⟩
      Connected v.1.1.2 v.1.2.1 v.1.2.2 v.2.1.1 v.2.1.2 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  simp only [iffConnected]
  show_local

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
