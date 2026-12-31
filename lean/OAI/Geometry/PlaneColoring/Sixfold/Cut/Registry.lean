module

public import OAI.Tactic.RelationalAlgebra.Front
public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Base

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Candidate

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Matcher

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.ForcedExits
public import OAI.Geometry.PlaneColoring.Sixfold.Cut.GridPeeling
public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Guide
public import OAI.Geometry.PlaneColoring.Sixfold.Cut.WordSetIsolation
public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Context
public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Sets

/-!
# Inventory of inference rules in the finite derivation
-/

open OAI.Tactic

namespace OAI.Geometry.PlaneColoring.Sixfold.Cut
open SIMD

-- Allow deeper recursion when reifying the candidate alphabet rules.
set_option maxRecDepth 2048 in
ra_schema Schema where
  param tree : Table Node
  param ctxts : Table (Mark × Mark)
  param supplies : Table Supply
  param guides : Table Guide
  param frameGuide : Table G
  param frameSets : Table (S × S × S)
  define d : Db := ⟨tree, ctxts, supplies, guides, frameGuide, frameSets⟩

  predicate Included := Db.Included d
  predicate One := Db.One d
  predicate Split := Db.Split d
  predicate Context := Db.Context d
  predicate Top := Db.Top d
  predicate Lost := Db.Lost d
  predicate Implies := Db.Implies d
  predicate Upper := Db.Upper d
  predicate Single := Db.Single d
  predicate Double := Db.Double d
  predicate Triple := Db.Triple d
  predicate Never := Db.Never d

  -- Candidate enumeration
  predicate cand_Alphabet := Candidate.Alphabet d
  predicate cand_Degree := Candidate.Degree d
  predicate cand_Compat := Candidate.Compat
  predicate cand_Pending := Candidate.Pending d
  forward cand_alphabet := Candidate.alphabet d
  forward cand_alphabet_trim := Candidate.alphabet_trim d
  forward cand_degree_zero := Candidate.degree_zero d
  forward cand_degree_step := Candidate.degree_step d
  forward cand_degree_lost := Candidate.degree_lost d
  forward cand_compat := Candidate.compat
  forward cand_compat_trim := Candidate.compat_trim
  forward cand_test := Candidate.test d
  forward cand_step := Candidate.step d
  forward cand_finish := Candidate.finish d
  forward cand_leaf := Candidate.leaf d

  -- Tile applications
  param atlasN : FiniteModel.Row
  param atlasFlags : Table (BitVec 13)
  param atlasPos : Table Mark
  param atlasNeg : Table Mark
  param atlasWords : Table Raw
  param atlasKeys : Table Matcher.Key
  param atlasBans : Table Mark
  define atlasDB : Atlas :=
    ⟨atlasN, atlasFlags, atlasPos, atlasNeg, atlasWords, atlasKeys, atlasBans⟩
  env (atlasOK : atlasDB.Sound)
  predicate Site := Matcher.Site d atlasDB
  predicate Clear := Matcher.Clear d atlasDB
  predicate Half := Matcher.Half d atlasDB
  forward tile_site := Matcher.site d atlasDB
  forward tile_clear := Matcher.clear d atlasDB
  forward tile_half := Matcher.half d atlasDB
  forward tile_single := Matcher.single_phase d atlasDB atlasOK
  forward tile_double := Matcher.two_phase d atlasDB atlasOK
  forward tile_triple := Matcher.three_phase d atlasDB atlasOK

  -- Cut rules

  -- Sets
  predicate Bounds := Db.Bounds d
  predicate Apart := Db.Apart d
  predicate Meet := Db.Meet d
  forward oneTip := Db.oneTip d
  forward splitFork := Db.splitFork d
  forward boundTip := Db.boundTip d
  forward boundUnion := Db.boundUnion d
  forward apartBounds := Db.apartBounds d
  forward splitSwap := Db.splitSwap d
  forward splitNilLeft := Db.splitNilLeft d
  forward splitNilRight := Db.splitNilRight d
  forward splitGrid := Db.splitGrid d
  forward subRefl := Db.subRefl d
  forward subEmpty := Db.subEmpty d
  forward subTrans := Db.subTrans d
  forward subDownL := Db.subDownL d
  forward subDownR := Db.subDownR d
  forward subGrid := Db.subGrid d
  forward apartSwap := Db.apartSwap d
  forward apartEmpty := Db.apartEmpty d
  forward apartSplit := Db.apartSplit d
  forward meetIntro := Db.meetIntro d
  forward meetSwap := Db.meetSwap d

  -- Context
  predicate Most := Db.Most d
  predicate Plus := Db.Plus d
  predicate Maps := Db.Maps d
  predicate Moves := Db.Moves d
  predicate Missing := Db.Missing d
  predicate Ban := Db.Ban d
  forward mostEmpty := Db.mostEmpty d
  forward mostOne := Db.mostOne d
  forward mostSplit := Db.mostSplit d
  forward plusIntro := Db.plusIntro d
  forward upperEmpty := Db.upperEmpty d
  forward upperOne := Db.upperOne d
  forward upperSplit := Db.upperSplit d
  forward mapsIntro := Db.mapsIntro d
  forward movesEmpty := Db.movesEmpty d
  forward movesOne := Db.movesOne d
  forward movesSplit := Db.movesSplit d
  forward contextGet := Db.contextGet d
  forward impliesRaw := Db.impliesRaw d
  forward impliesMost := Db.impliesMost d
  forward topWeaken := Db.topWeaken d
  forward lostImplies := Db.lostImplies d
  forward lostMove := Db.lostMove d
  forward missingEmpty := Db.missingEmpty d
  forward missingMost := Db.missingMost d
  forward lostMissing := Db.lostMissing d
  forward lostSplit := Db.lostSplit d
  forward banConflict := Db.banConflict d
  forward banTop := Db.banTop d
  forward banSplit := Db.banSplit d
  forward banMove := Db.banMove d
  forward topTrim := Db.topTrim d
  predicate Goal := Db.Goal
  forward done := Db.done d

  -- Iso
  predicate Iso := Db.Iso d
  forward isoTop := Db.isoTop d
  forward isoLocal := Db.isoLocal d
  forward isoMeet := Db.isoMeet d
  forward isoDiff := Db.isoDiff d
  forward isoMove := Db.isoMove d
  forward banMissing := Db.banMissing d
  forward banRotate := Db.banRotate d

  -- Guide
  forward singleGet := Db.singleGet d
  forward doubleGet := Db.doubleGet d
  forward tripleGet := Db.tripleGet d
  forward banRegular := Db.banRegular d
  forward widen := Db.widen d
  forward dropFirst := Db.dropFirst d
  forward dropSecond := Db.dropSecond d

  -- Grid
  predicate No := Db.No d
  predicate Avoid := Db.Avoid d
  predicate Left := Db.Left d
  predicate Right := Db.Right d
  forward noRows := Db.noRows d
  forward noCols := Db.noCols d
  forward avoidRows := Db.avoidRows d
  forward avoidCols := Db.avoidCols d
  forward avoidShrink := Db.avoidShrink d
  forward leftInit := Db.leftInit d
  forward rightInit := Db.rightInit d
  forward leftTrim := Db.leftTrim d
  forward rightTrim := Db.rightTrim d
  forward peel := Db.peel d
  forward retire := Db.retire d
  forward fromAvoid := Db.fromAvoid d
  forward toAvoid := Db.toAvoid d
  forward zoom := Db.zoom d
  forward avoidMove := Db.avoidMove d

  -- Exit
  forward isolate := Db.isolate d
  predicate Advance := Db.Advance d
  forward advanceFirst := Db.advanceFirst d
  forward advanceSecond := Db.advanceSecond d
  forward tail := Db.tail d
