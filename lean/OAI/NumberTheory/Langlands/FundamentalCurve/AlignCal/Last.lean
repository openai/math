module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Bud
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Balance
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.API
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Pencil.Cash
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Second.Divvy
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart.Constant

/-!
# Calibration: final selection and extraction

Execute second pass paying full trace per record. Selection gives retained
strength and small deficit, which extraction converts to wire-raw trace.
All costs chosen after the uniform pass parameters.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Recording Var Pivot Entangle Extract Gap MatchRecord Pencil

namespace Second

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  [LengthComplete C] [Tensor C]
variable {S : Stage M N C} {κ : Fin 2 → ℝ} {Pro : Provenance C}
variable {I σ : Type} [Fintype I] [DecidableEq I] [Fintype σ]
  {X : σ → C} {w : Ctx Noise} [DecidableEq w.pos] {r : Roots S w X}
variable {m : Match I σ} {R : Finset I}
variable {A : Room (I × K) N} {P : A.PairLayers Bool}
variable {D : Collection (rep m K) P S w X}

private theorem feed {ε : ℝ} (wing : Wing m R) (hv : Voucher m r ε)
    (h : Resource (rep m K) P κ Pro r (twist M w) D) (z : Roll I) :
    Feed (outMatch m desired z) (D z) (Pivot.scale M ∘ w.lab) z.left (common z) ε where
  price := h.full_price z
  paysB := h.right z
  right := by
    classical
    refine ⟨R.filter (fun i => ∀ k, z.right (i,k) = desired k), ?_⟩
    intro a i
    rw [mem_outMatch, Finset.mem_filter, wing a.1.1]
    change _ ↔ _ ∧ ∀ k, z.right (m.p a.1.1 i, k) = desired k
    simp_rw [agree m a]
    rfl
  bits i hi d t := ((mem_outMatch ..).mp hi).2 (d,t)

  paysA := by
    obtain ⟨tag, inj, pay⟩ := hv
    refine ⟨m.A,tag,fun _ hi => ((mem_outMatch ..).mp hi).1, inj, ?_⟩
    intro a
    obtain ⟨u,v,hu,hv,hprice⟩ := pay a.1.1
    refine ⟨u,v,hu,hv,?_⟩
    intro x q hq
    have eq : q ∘ Sum.inl = Pivot.lift M w (x ∘ tag) := funext hq
    rw [(h.plate z).left a q, eq]
    exact hprice x

variable {l : ℕ} {d : FlagChain (Sb (bipro X)) l}
variable [TensorMeasured C]

local notation "Pass" => A.viaPairs P S.amp
local notation "Full" => full M w (I × K)

private def credits (d : FlagChain (Sb (bipro X)) l)
    (D : Collection (rep m K) P S w X)
    (z : Roll I) (i : Fin (l+1)) :=
  (D z).chart.d Full (printCut m Pass z (d.cut i))

private theorem paid (h : Resource (rep m K) P κ Pro r (twist M w) D)
    (hb : Balanced S) (hr : r.Valid)
    (hp : ∀ i j, (Pass i j).Valid) (hd : ∀ i, r.Regular (d.cut i)) :
    Pays m Pass d (r.trace ∘ d.cut) (credits d D) where
  bot := by simp only [Function.comp_apply, d.cut_zero, hb.trace_bot hr]
  top := by simp only [Function.comp_apply, d.cut_last, hb.trace_top hr]
  total i := (h.collect hb hr (hd i)).2
  lo z := by
    rw [credits,d.cut_zero,(printCut_ok m hp z).2.1,Chart.d,(D z).chart.deg_bot]; rfl
  hi z := by
    rw [credits,d.cut_last,(printCut_ok m hp z).2.2]
    have e := (h.plate z).good.sectors.top_constant (h.full_price z)
    rw [Sb.rk_top] at e
    exact e
  bound z i := (h.plate z).good.sectors.le_constant (h.plate z).good.semi full_mem
    (h.full_price z) ((h.collect hb hr (hd i)).1 z)

variable [ExtractionAPI]
variable {s : Fin l → ℝ} {n : ℕ} {H ε : ℝ}

private theorem extract
    (h : Resource (rep m K) P κ Pro r (twist M w) D)
    (hb : Balanced S) (hr : r.Valid)
    (hp : ∀ i j, (Pass i j).Valid)
    (wing : Wing m R) (hv : Voucher m r ε)
    (hd : ∀ i, r.Regular (d.cut i)) (hs : Antitone s)
    {z : Roll I}
    (hz : Strong (outMatch m desired z) ((printChain m d hp z).score s) n H)
    (le : loss m Pass d s (credits d D) z ≤
      ε * √(outMatch m desired z).r * mass m Pass X z) :
    ∃ R : RawBase C, R.Raw κ H n ε ∧ Pro R.P ∧ RatWire R.wire := by
  obtain ⟨W,hW,cal,tally⟩ :=
    ExtractionAPI.wire (h.plate z).good (feed wing hv h z)
  refine ⟨base (outMatch m desired z) (D z) W, ?_, (h.plate z).origin, hW⟩
  let d' := printChain m d hp z
  have reg i : (D z).chart.reg (d'.cut i) := (h.collect hb hr (hd i)).1 z
  refine ⟨(h.plate z).good,hz.mass,cal,l,d',s,hs,hz.efficient,reg, ?_⟩
  refine le_trans ?_ (tally d' s hs reg)
  rw [neg_mul, neg_mul, ← neg_sub]
  exact neg_le_neg le

end Second

open Second

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  [LengthComplete C] [Tensor C] [TensorMeasured C] [QLinear C]
  {S : Stage M N C} {κ : Fin 2 → ℝ} {Pro : Provenance C}

/-- Execute the second pass and extract seeds. -/
public theorem seeds [MatchRecord.Law] [ExtractionAPI]
    (batt : SmallBattery C)
    (hb : Balanced S) (ha : Buds S) (hp : BPencil S κ Pro) :
    Seeds κ Pro := by
  obtain ⟨H₀, hH₀, buds⟩ := ha
  obtain ⟨η,hη,H,h,c,hc,run⟩ :=
    MatchRecord.Law.pass K (u := 1 / 2) (by norm_num) (by norm_num) hH₀
  have hH := hH₀.trans h
  have hpos := one_pos.trans_le hH
  refine ⟨H,hH,?_⟩
  intro ε hε n₀
  obtain ⟨t,ht,ht'⟩ := exists_between
    (show 0 < ε / (2 * H) * c / 9 by positivity)
  have bound : 9 * t < ε / (2 * H) * c := by linarith only [ht']
  obtain ⟨δ,hδ,need⟩ := run t ht
  obtain ⟨budget,pencil⟩ := hp δ hδ
  obtain ⟨n₁,pass⟩ := need budget
  obtain ⟨n,hn,I,σ,fi,ne,di,fs,m,R,X,w,ne',r,l,d,s,
      wing,hr,hv,hs,strong,hd,trace⟩ := buds ε t hε ht (max n₀ n₁)
  refine ⟨n,(le_max_left ..).trans hn,?_⟩

  let : DecidableEq w.pos := Classical.typeDecidableEq _
  obtain ⟨A,P,hp,D,res⟩ := pencil (rep m K) (twist M w) r hr
  obtain ⟨close,weight⟩ := pass ((le_max_right ..).trans hn) batt strong
    _ hp.pos hp.valid hp.test
  have halves : Halves m (A.viaPairs P S.amp) := fun _ _ _ _ => hp.halves ..
  obtain ⟨z,hz,le⟩ := Second.select hp.valid hs halves close ht.le hp.pos strong.mass
    (paid res hb hr hp.valid hd) trace hε.le hH bound
    (weight desired (by intros; rw [hp.halves, sub_self, abs_zero]; exact hη.le))
  exact extract res hb hr hp.valid wing hv hd hs hz le
