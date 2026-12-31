module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Lift.SampleLift
public import OAI.NumberTheory.Langlands.Digit.CatalystAPI
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.API

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Wave
import OAI.NumberTheory.Langlands.EN.DirDistance
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenSector
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid

/-! # Lift from horizontal lyrics -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open CategoryTheory.Langlands

open LatticeModifications ArithmeticIntersections Meters EN

variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
    {N₀ : Sky finiteKit B.R} [N₀.Grouped] [N₀.Good] {T : PlaceTower}
    {Q : Sky.Screen B N₀ (Physical.script T)} {w : ℝ}

private lemma lacuna [Digit.API] (hq : Q.Valid Set.univ Physical.rate w)
    {q : Nat.Primes} (β : Band q) (m i : ℕ) : β.Lacuna Q m i w := by
  intro p v
  have hm := Physical.valid (hq.good_loc trivial (B.subsector_prime v.property)) hq.pos
    (hq.rate_loc _)
  refine ⟨_,hm,fun _ _ t ht => ?_⟩
  exact Physical.isReading _ (t:=⟨t,ht.le⟩) ht le_rfl v
    (hq.goodAt_loc_sector trivial v.property) hm.hasRate

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  [GenericKit.{0}] [LMS.CompletionTheory.{0}]
variable {p : Nat.Primes}

variable [VelocityKit.{0}] [TensorMeasured (FG C)] {N : Ac.{0}} [Tensor N]
  {S : WireSys N} [S.Complete] {F : TFun N (FB C)}
  {s : Soundcheck p S F} {t : s.Stems}

variable [Digit.CatalystAPI] [∀ p : Nat.Primes, Fr.API p] [Fr.Observation]

public theorem sung_lift (hq : Q.Valid Set.univ Physical.rate w)
    {e : (B.prime p).Eval} (hp : Player (Physical.model (Q.eval e)) w)
    {wire : Lab finiteKit → N}
    {draw : ∀ {A}, State (N₀.fiber e) A → (LForm.base (F (wire A))).Cell}
    (ht : t.Sung B N₀ e wire draw) :
    Lift t (Physical.model (Q.eval e)) wire draw := by
  intro m b i hi
  obtain ⟨n,h⟩ := branch_coeff T p (b.n+i)
  let v : AbovePrime (T.K n) p := ⟨_, B.p_sector p e (T.K n)⟩
  obtain ⟨x,hx,hv⟩ := h v
  let d := i * logPrime p
  have wave : Horizontal.Wave B N₀ (T.K n) (b.β.lyric Q m x d) := by
    refine Band.lyric_wave hq (lacuna hq _ _ _) (n:=b.n+i+1) x ?_ _ ?_
    · exact Subtype.ext hx.pow_eq_one
    · intro u A a b ha hb
      exact (N₀.world (fun _ : Unit => u)).sun_ratio (v:=()) u.weight_pos ha.ne hb.ne
  obtain ⟨f,hf,song⟩ := ht _ _ _ hx _ wave (Band.lyric_fixed x hx d)
  refine ⟨f,hf,fun j l hl => ?_⟩
  obtain ⟨g,hg,k⟩ := song j
  rw [k _ hl.le, t.z_eq]
  exact congrArg draw (b.lyric_sample hq hp hi (v:=v) rfl x hv _ _ _ hg hl)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
