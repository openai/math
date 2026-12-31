module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Clean
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldChoose
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldSight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.VCut.VCutCost

/-!
Vertical cut and literal ray decomposition at the raw level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

open scoped NNRat
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}

open Topology
variable {c : ℝ}

/-- A certified vertical decomposition of Z into pieces with opposite
literal rays. Also visible (localized uniform chart condition). -/
structure Cut (w : World D) (t : ℝ) (Z : Raw p Ls) (b c : ℝ) (Y : Raw p Ls) : Prop where
  right : w.Right t Y b c
  left : w.Left t (Z - Y) b c
  sight_right : w.Sight (Set.Ici t) Y
  sight_left : w.Sight (Set.Iic t) (Z - Y)

theorem Cut.extend (h : u.Cut t Z b c Y) (hs : u ≤ v) :
    v.Cut t Z b c Y where
  right s ht := by
    have hz : u.Val .. := h.right s ht
    exact ⟨hz.live.extend hs,hz.read.extend hs⟩
  left s ht := by
    have hz : u.Val .. := h.left s ht
    exact ⟨hz.live.extend hs,hz.read.extend hs⟩
  sight_right := h.sight_right.extend hs
  sight_left := h.sight_left.extend hs

variable [Process] [Helpers]

/-- Component supplies at moving grades give Full. -/
theorem full_of_supply {B : Ω → ℝ} (hb : Tendsto B D.U (𝓝 b))
    (h : ∀ᶠ n in D.U, Supply (D.c n) (D.bg n) (w.k n) x (Z n) (B n)) :
    w.Full x Z b := by
  intro d hd
  apply Afford.of_charge
  filter_upwards [hb.eventually_const_le hd,h] with _ he h
  exact (h.lower he).charge

variable [Nontrivial N] [GateAPI]

theorem cut_of_installed (C : Ω → VCut) (o : Ω → Var)
    (ht : ∀ᶠ n in D.U, (C n).t = t)
    (hs : Tendsto (fun n => (C n).span) D.U atTop)
    (hb : Tendsto (fun n => (C n).grade) D.U (𝓝 b))
    (hc : Tendsto (fun n => (C n).slope) D.U (𝓝 c))
    (hi : ∀ᶠ n in D.U, (C n).Installed (w.k n) (o n) (Z n))
    (hz : ∀ᶠ n in D.U,
      Supply (D.c n) (D.bg n) (w.k n) (0,(C n).t) (Z n) (C n).grade) :
    w.Cut t Z b c (fun n => (C n).right (o n) (Z n)) := by
  let Y : Raw p Ls := fun n => (C n).right (o n) (Z n)
  have hlo (s) : ∀ᶠ n in D.U, (C n).lo < s := by
    filter_upwards [ht,hs.eventually (eventually_gt_atTop (t-s))] with n ht hs
    rw [VCut.lo,ht]
    linarith
  have hhi (s) : ∀ᶠ n in D.U, s < (C n).hi := by
    filter_upwards [ht,hs.eventually (eventually_gt_atTop (s-t))] with n ht hs
    rw [VCut.hi,ht]
    linarith
  have vr : w.Sight (Set.Ici t) Y := by
    intro k
    filter_upwards [hi,w.good,ht,hhi k] with n hi hg ht hhi s hs hsk
    exact hi.live_right hg (ht.trans_le hs) ((le_abs_self _).trans hsk |>.trans_lt hhi)

  have vl : w.Sight (Set.Iic t) (Z - Y) := by
    intro k
    filter_upwards [hi,w.good,ht,hlo (-k)] with n hi hg ht hlo s hs hsk
    exact hi.live_left hg (ht.symm ▸ hs) (hlo.trans_le (abs_le.mp hsk).1)
  have line (s) : Tendsto (fun n => (C n).line s) D.U (𝓝 (b - (s-t)*c)) :=
    hb.sub ((tendsto_const_nhds.sub (tendsto_const_nhds.congr' (EventuallyEq.symm ht))).mul hc)
  refine ⟨fun s hs => ?_,fun s hs => ?_,vr,vl⟩
  · refine (full_of_supply (line s) ?_).val (vr.liveAt hs)
    filter_upwards [hi,hz,ht,hhi s] with n hi hz ht hhi
    exact (hi.supply hz).1 _ ⟨ht.trans_le hs,hhi.le⟩
  · refine (full_of_supply (line s) ?_).val (vl.liveAt hs)
    filter_upwards [hi,hz,ht,hlo s] with n hi hz ht hlo
    exact (hi.supply hz).2 _ ⟨hlo.le,ht.symm ▸ hs⟩

omit [Nontrivial N] [GateAPI] [Process] [Helpers] in
private lemma grade_purchase (h : w.Full x Z b) (hz : w.Open Z) :
    ∃ v, w.Free v ∧ w.Prints v ∧
      ∃ B : Ω → ℝ, Tendsto B D.U (𝓝 b) ∧
        ∀ᶠ n in D.U, Supply (D.c n) (D.bg n) (v.k n) x (Z n) (B n) := by
  obtain ⟨s,-,hs,ht⟩ := exists_seq_strictMono_tendsto b
  obtain ⟨g,hg,hp⟩ := (tendsto_slow.and (diag_afford
    (.of_forall fun i => h _ (hs i)))).exists
  rw [diag_const] at hp
  refine ⟨_,hp.add,prints_add ?_,_,ht.comp hg,?_⟩
  · exact hz.mono fun _ hh => .span _ hh _
  · exact (w.add _ hp.legal).good.mono fun _ hh => Charge.of_stock hh Set.subset_union_right

lemma prints_cut (h : w.Val t Z b) (hc : c ≠ 0) :
    ∃ v, w.Free v ∧ w.Prints v ∧ ∃ Y, v.Cut t Z b c Y := by
  obtain ⟨u,hu,pu,B,hb,hs⟩ := grade_purchase h.full h.live.isOpen
  let C (n : Ω) : VCut := ⟨t,D.rank n,B n,c⟩
  have span : Tendsto (fun n => (C n).span) D.U atTop :=
    tendsto_natCast_atTop_atTop.comp D.tail
  let ok (n : Ω) (J : Kit (D.c n).s p N (Ls n)) :=
    J.stock = (u.k n).stock ∧ ∃ o, (C n).Installed J o (Z n)
  obtain ⟨v,hv,hi⟩ : ∃ v, u.Free v ∧ ∀ᶠ n in D.U, ok n (v.k n) := by
    refine choose_cost ?_
    filter_upwards [span.eventually (eventually_gt_atTop 0),
      h.live.liveAt.extend hu.le,hs] with n hn hl hs
    have hg : (C n).Good := ⟨hn,hc⟩
    obtain ⟨o,ho⟩ := Infinite.exists_notMem_finset (u.k n).osc.dom
    obtain ⟨_,_,hr⟩ := hg.exists_ready hs.good hl
    exact ⟨_,(hg.cut hs.good ho hr hs).spend (by simp),rfl,_,hg.insert ho⟩
  obtain ⟨o,ho⟩ := eventually_select (fun _ => 0) (hi.mono fun _ h => h.2)
  refine ⟨_,hu.trans hv,pu.trans ?_,_,cut_of_installed C o (.of_forall fun _ => rfl)
    span hb tendsto_const_nhds ho ?_⟩
  · intro hx
    filter_upwards [hi,hx,u.good,v.good,sub hv.le] with n i p a b s
    rw [Printed,i.1]
    exact Program.extend p s a b
  · filter_upwards [hs,sub hv.le,v.good] with _ hs hv hg
    exact hs.extend hv hg

theorem vertical_cut (h : w.Val t Z b) (hc : c ≠ 0) :
    ∃ v, w.Free v ∧ ∃ Y, v.Cut t Z b c Y := by
  obtain ⟨_,hv,_,k⟩ := prints_cut h hc
  exact ⟨_,hv,k⟩

theorem vertical (h : w.Val t Z b) (hc : c ≠ 0) :
    ∃ v, w.Free v ∧ ∃ Y, v.Right t Y b c ∧ v.Left t (Z-Y) b c := by
  obtain ⟨_,hv,_,hc⟩ := vertical_cut h hc
  exact ⟨_,hv,_,hc.right,hc.left⟩

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
