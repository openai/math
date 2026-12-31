module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arioso.Aria
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Hosts
public import OAI.NumberTheory.Langlands.LatticeModifications.Choir.Valid.TuneSpark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.String
public import OAI.NumberTheory.Langlands.VocalLantern
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.BTMetric

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands
open EN LatticeModifications Compression Real BLine Cyc Hum

variable {K : LabelKit} {R : RateAtlas K} {G : Geo K}
variable {p : Nat.Primes} {q : Choir R G p}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Lab finiteKit}
variable {w : PosReal} {m : Micro} {k : ℝ} {z : Msg ι Unit M}

lemma sparkFee_pos (m : Micro) (w : PosReal) : 0 < sparkFee m.soot w := by
  unfold sparkFee
  have : 0 < (w:ℝ) := w.2
  positivity

lemma sparkFee_le (h : Resonant m) (w : PosReal) :
    10*m.soot*√w ≤ sparkFee m.soot w := by
  unfold sparkFee
  have h₁ := m.soot_pos
  have h₂ : m.soot ≤ √m.soot := by
    nlinarith [h.small, sq_sqrt h₁.le, sqrt_nonneg m.soot]
  gcongr
  norm_num

variable [ShellAPI] [SpliceAPI] {t : Pt p → Traj p ι}

section
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}

lemma Vocalise.clear (h : Vocalise t) (hq : q.Valid)
    (hf : Resonant m) (hz : RipeAt m k z) (hb : ∀ i, (t i).Bounded k)
    (r : RackLantern G S)
    {x : Cyc.K p → ℝ → S (r.row (R w M))}
    (hx : ∀ (i : Pt p) d, 0 < d →
      x i.val d = r.draw (((q.sing m z (t i)).take w).point d)) :
    Hum.Clear x (sparkFee m.soot w) := by
  have tune i := hq.inTune hf hz (h.sane i) (hb i)
  constructor
  · refine ⟨√(w.val*z.disp (G.pull (R 1)) 1), ?_⟩
    intro i hi d hd
    let b := (q.sing m z (t ⟨i,hi⟩)).take w
    rw [hx ⟨i,hi⟩ d hd, ← r.zero (R w M), r.dist_draw, ← b.start, b.dist_eq hd.le le_rfl]
    have bv : b.variance = w.val*z.disp (G.pull (R 1)) 1 :=
      congrArg (w.val * ·) (tune _).variance_eq
    rw [bv, sub_zero, abs_of_pos hd, mul_comm]
  intro ε he
  obtain ⟨D,hD,hc⟩ := h.contact
  refine ⟨D,hD, ?_⟩
  intro i j hi hj d hd hij
  refine (BTMetric.gap_le_dist ..).trans ?_
  let a : Pt p := ⟨i,hi⟩
  let b : Pt p := ⟨j,hj⟩
  have e := ((hq.player w).moves hz.valid).see_eq (h.sane a).step (h.sane b).step hd.le
    (hc a b d hd.le hij)
  have ea := (tune a).error w hd.le
  rw [e] at ea
  have eb := (tune b).error w hd.le
  rw [dist_comm] at eb
  rw [S.mass, sqrt_one, one_mul, hx a d hd, hx b d hd, r.dist_draw]

  refine ((dist_triangle _ _ _).trans (add_le_add ea eb)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (sparkFee_le hf w) hd.le]

end

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {R' : KitRep K (FB C)} {a : Vocal R' G} {mix : Mixer p C}

theorem Vocalise.strum [Rack.MarkGeoAPI.{0,0}] [FiniteAPI] [ActAPI] [ThermalAPI]
    (h : Vocalise t) (ar : Arioso t)
    (ha : a.Good) (act : ∀ A, FB.Active (R'.wire A))
    (hq : q.Valid) (host : a.Hosts q mix)
    (hf : Resonant m) (hz : RipeAt m k z) (hb : ∀ i, (t i).Bounded k)
    {x : Cyc.K p → ℝ → FB.system C (act (R w M)).row}
    (hx : ∀ (i : Pt p) d, 0 < d →
      x i.val d = a.onRow (act _) (((q.sing m z (t i)).take w).point d)) :
    Strum mix.watch x (sparkFee m.soot w) := by
  refine ⟨h.clear hq hf hz hb (ha.mkLantern act) hx, (sparkFee_pos m w).le,
    fun b sub d hd hd' J => ?_⟩
  have hd₁ := (J.mem_h (fun i => d i)).mpr ⟨_,hd,rfl⟩
  have hd₂ (i : b.Sample) : 0 < d i := by
    simpa only [(hd _ i.property).extend_pt] using hd' _ i.property
  have bd := J.test.bounded hd₁
  obtain ⟨H,hH⟩ := Bornology.IsBounded.bddAbove bd
  have hHd i := hH (Set.mem_range_self i)
  have Hpos := (hd₂ J.center).trans_le (hHd _)
  obtain ⟨U,hUo,hU,hbU,hu⟩ := ar b sub
  obtain ⟨s,g,hs,hr,watch,mov⟩ := host U hUo hU
  obtain ⟨E,T,hT,he,hht,h₀,h₁⟩ := hu s hs hr H Hpos.le
  let r := (ha.mkLantern act).pull (R w)
  have read {l} (hl : Digit.MovesOn s U (fun i => E.path (T i).M l)) :
      r.Bright J.test (Jensen.sample g b) (fun i => E.point (q.model w) (T i).M l) :=
    (mov w E.lab _ hl (act _)).mark hbU J
  refine ⟨U,g,watch,hbU,?_⟩
  let incl (i : b.Sample) : Pt p := ⟨i.val, pt_mem_punct.mp (sub i.property)⟩
  have eq (i : b.Sample) : T i.val = t (incl i) := hT (incl i) (hbU i.property)
  have eqx (i : b.Sample) :
      x i (d i) = r.draw ((q.sing m z (T i)).point (d i) w) := by
    rw [eq]
    exact hx (incl i) _ (hd₂ i)
  simp only [eqx]
  exact hq.spark hf hz hd₁ (fun i => ⟨(hd₂ i).le,hHd i⟩) Hpos
    (fun i => (eq i).symm ▸ h.sane _) (fun i => (eq i).symm ▸ hb _)
    (fun i => he _) (fun i j => hht _ _) (read h₀) (read h₁)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
