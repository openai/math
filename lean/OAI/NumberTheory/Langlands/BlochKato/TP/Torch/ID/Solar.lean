module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient
public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.Profile.Thin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.AimRegular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-! Positive-side focusing tests -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open Langlands

open Langlands.ArithmeticIntersections Langlands.FundamentalCurve Tower Arith Langlands.TimeGroup Filter
open scoped Langlands.Ac Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} {w : ℝ}


def solar (l : t.Label q.G) : Filter (Profile q.G) :=
  l.source.focusing 1 1 ⊓ 𝓟 {f | ∀ z, f z ≠ 0 → 0 < z.1.toAdd}

lemma solar_aims_one (l : t.Label q.G) :
    l.source.Aims (solar l) (fun _ => 1) 1 id :=
  KernelSource.aims_const.mpr (tendsto_id'.mpr inf_le_left)

lemma solar_thin (l : t.Label q.G) : solar l ≤ Profile.thin q.G := by
  rintro _ ⟨U,u,c,hc,p⟩
  exact (solar_aims_one l U u c hc).mono fun f h =>
    p f (Profile.thin_one.mpr ⟨h.support,h.le⟩)

lemma solar_pos (l : t.Label q.G) :
    ∀ᶠ f in solar l, ∀ z, f z ≠ 0 → 0 < z.1.toAdd :=
  mem_inf_of_right (mem_principal_self _)

lemma solar_moment (l : t.Label q.G) :
    ∀ᶠ f in solar l, f.mass ≤ f.moment := by
  filter_upwards [solar_pos l] with f pos
  rw [Profile.moment_eq_mass_weight]
  apply Profile.mass_le_mass
  intro z
  rw [Profile.weight_apply,one_mul]
  by_cases e : f z = 0
  · simp [e]
  exact le_mul_of_one_le_left (f.nonneg z) (Real.one_le_exp (pos z e).le)

variable [LevelSourceAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K]


lemma solar_neBot (hl : (Level.lie q).IsTape l) : (solar l).NeBot := by
  apply inf_principal_neBot_iff.mpr
  rintro _ ⟨U,u,c,hc,p⟩
  obtain ⟨V,sub,o,m⟩ := mem_nhds_iff.mp u
  have cont : Continuous (fun x : ℝ => ((Multiplicative.ofAdd x,1) : TimeGroup q.G)) := by
    fun_prop
  obtain ⟨x,hx,xv⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin _ (cont.continuousAt (x := 0) (o.mem_nhds m)) :
    _ ∈ 𝓝[>] (0:ℝ))
  let z : TimeGroup q.G := (Multiplicative.ofAdd x,1)
  have n : U ∩ {y | 0 < y.1.toAdd} ∈ 𝓝 z :=
    inter_mem (mem_of_superset (o.mem_nhds xv) sub)
      ((isOpen_lt continuous_const continuous_fst.toAdd).mem_nhds hx)
  obtain ⟨f,hf⟩ := hl.source_good.canFocus zero_lt_one z _ n c hc
  exact ⟨f,p f (hf.mono Set.inter_subset_left le_rfl),fun y h => (hf.support h).2⟩

variable [B.R.Ambient] {r' : ℝ} {s : Tape B.P r'} {m : s.Label q.G}

lemma solar_reg (hl : (Level.lie q).IsTape l) :
    ∀ᶠ f in solar l, l.Regular f := by
  have i : l.Interpolates := fun _ hw f => hl.source_good.rk_ker hw f
  have a := solar_aims_one l
  filter_upwards [a.mass_lt tendsto_const_nhds zero_lt_one,
    a.rational hl.source_good.toRankLaws zero_lt_one tendsto_const_nhds] with f mass rat
  exact (i.kernel_rat_iff hl.label hl.tape mass).mp rat


lemma solar_rat (hl : (Level.lie q).IsTape l) (hw : 0 ≤ w) :
    ∀ᶠ f in solar l, (t.T w).Rational (l.kernel w f) :=
  (solar_reg hl).mono fun _ h => h.kernel_rat hl.label hl.tape hw

lemma solar_slot [Jet.SetupAPI] (hl : (Level.lie q).IsTape l) :
    ∀ᶠ f in solar l, ∀ w, l.SlotOK w f := by
  obtain ⟨_,_,_,ph⟩ := (Level.isTape_lie l).mp hl |>.2
  let C : Box r := ⟨⟨0,r,hl.tape.pos,by simp⟩,1,zero_lt_one⟩
  have a := solar_aims_one l
  have n : {z : TimeGroup q.G | z.1.toAdd < r} ∈ 𝓝 1 :=
    (isOpen_lt continuous_fst.toAdd continuous_const).mem_nhds hl.tape.pos
  filter_upwards [solar_reg hl, solar_pos l, a.support n, a.le zero_lt_one] with
    f reg lo hi small
  refine fun w => ⟨ph.firm reg, .inr ⟨C,fun z => ?_⟩⟩
  by_cases e : f z = 0
  · rw [e]; exact Profile.nonneg _ _
  have x : z.1.toAdd < r := hi e
  rw [Box.profile_apply,ite_eq_left (show _ ∈ C.band.region from ⟨lo z e,x.le⟩)]
  exact small z

variable [KernelAPI]

lemma solar_aims (hl : (Level.lie q).IsTape l) (hw : 0 < w) :
    l.source.Aims (solar l) (fun _ => w) 1 id := by
  rw [KernelSource.aims_const,hl.source_good.regular.focusing_eq hw zero_lt_one]
  exact KernelSource.aims_const.mp (solar_aims_one l)


private lemma solar_le (hl : (Level.lie q).IsTape l) (hm : (Level.lie q).IsTape m) :
    solar l ≤ solar m := by
  apply inf_le_inf_right
  rintro _ ⟨U,u,c,hc,p⟩
  refine ⟨U,u,c,hc,fun f h => p f ⟨h.mass_pos,h.lsc,h.support,h.le,?_⟩⟩
  rw [(hm.source_good.pair hl.source_good).height_eq h.lsc]
  exact h.cheap

lemma solar_eq (hl : (Level.lie q).IsTape l) (hm : (Level.lie q).IsTape m) :
    solar l = solar m :=
  le_antisymm (solar_le hl hm) (solar_le hm hl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
