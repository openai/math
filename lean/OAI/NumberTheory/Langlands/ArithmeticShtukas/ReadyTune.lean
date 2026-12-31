module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Ear.Articulate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Mic.Soundcheck.MicCheck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Serenade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Ascent
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Allowance
import OAI.NumberTheory.Langlands.Cyc.Potential

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open LatticeModifications FundamentalCurve Compression Cyc Audition Real EN Filter

variable [GenericKit.{0}] [VelocityKit.{0}] [LMS.CompletionTheory.{0}]
variable [BT.AptAPI.{0}]

section
variable {K : LabelKit} {G : Geo K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {R : KitRep K (FB C)} {a : Vocal R G}

lemma vocal_flare (h : a.Good) {A : Lab K} (ha : FB.Active (R.wire A))
    (x : RayBeam (State G A)) {t} (ht : 0 ≤ t) :
    ha.row.flare (a.score x.dir) t = a.onRow ha (x.point t) := by
  have k := h.ray x.dir 0 t
  rw [h.cold, x.dir_ray ht] at k
  exact congrArg ha.row.asCell.symm k

end

namespace Pit.Mic

open Combinatorics.Langlands

variable [Rack.MarkGeoAPI.{0,0}] [Rack.TransferAPI.{0,0}] [Rack.NatTransferWorks.{0,0}]
variable [ShellAPI] [SpliceAPI] [ThermalAPI] [ActAPI] [FiniteAPI]
variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {K : LabelKit} {R : RateAtlas K}
variable {S : FieldSetup F} {L : T.Lock}
variable {P : Pit S L R}

theorem articulate (air : P.audition.Air) :
    ∀ᶠ m in comap Micro.M atTop, ∀ d : P.Mic, d.Soundcheck →
      (∀ {M : Lab finiteKit} (w : PosReal) (z : Msg S.Main Unit M) t,
        P.airy d.sys w (d.ear.signal m w z t)) → d.ear.Articulate m := by
  filter_upwards [ShellAPI.fire, soot_small.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/3)),
    soot_discount (by norm_num : (0:ℝ)<1/2) (10 / normalK * 30) 2]
    with m hf hs discount d h sig
  have ha : d.vocal.Good := h.valid.vocal
  have hq : d.choir.Valid := h.valid.choir
  have : Subsingleton (Eval d.C) := h.valid.scalar
  have : PotentialLaw d.p := potentialLaw _
  obtain ⟨mix,host,ch,on⟩ := h.hosts
  constructor
  · intro M w z x y hz hx hy e
    exact congrArg (fun t => d.hears (t.take w)) (hq.sing_eq m hz hx hy e)
  intro M w k z t x hz v ar hb hx
  have hf : Resonant m := ⟨hf, by linarith⟩
  let y := d.ear.signal m w z ∘ t ∘ Pt.at
  have j := d.r.jump_of_strum on ch air (ha.lantern_active (R w M)) (ha.lantern_dim _)
    hx y (fun _ _ => sig ..) (sparkFee_pos m w)
    (v.strum ar ha ha.lantern_active hq host hf hz hb (by
      intro i e he
      simp only [y, Function.comp_apply, Pt.at_val]
      exact vocal_flare ha _ ((d.choir.sing m z (t i)).take w) he.le))
  simp only [y, Function.comp_apply, Pt.at_val] at j
  intro e src
  have jl : e + 10 / normalK * sparkFee m.soot w ≤ e + tolerance m ^ 2 * √w := by
    gcongr 1
    unfold sparkFee
    rw [← mul_assoc, ← mul_assoc, Real.sqrt_eq_rpow m.soot]
    exact mul_le_mul_of_nonneg_right discount (sqrt_nonneg _)
  obtain ⟨a,b⟩ := j e src
  exact ⟨fun n g hg => (a n g hg).trans jl, b.mono fun _ l => l.trans jl⟩

end Pit.Mic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
