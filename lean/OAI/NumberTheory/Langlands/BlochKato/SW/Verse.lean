module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Manifest.Tender

/-!
# Quotes as sums over active legs

The bill-accounting unit is one clip and one prime. A verse is a desired
local value for each base leg (before the D multiplier), paying its bill
when summed on the active phases. If such verses can be written at each
clip, with their values backed by tickets on every active dot, the
manifest has a bid ready.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter
open scoped Classical Topology
open Test

section
variable {R A : Type}

structure Window (c : Clip R A) : Prop where
  measurable : MeasurableSet c.region
  bound : ∃ b, ∀ x ∈ c.region, |x| ≤ b

lemma abs_pitch (e : Side) (x) : |e.pitch x| = |x| := by
  cases e <;> simp [Side.pitch]

lemma Window.of {c : Clip R A} (m : MeasurableSet c.region) (q)
    (h : ∀ x ∈ c.region, ∀ y ∈ c.region, |c.move.side.pitch x - c.move.side.pitch y| < q) :
    Window c := by
  refine ⟨m,?_⟩
  by_cases e : c.region.Nonempty
  · obtain ⟨y,hy⟩ := e
    refine ⟨q + |c.move.side.pitch y|,fun x hx => ?_⟩
    rw [← abs_pitch c.move.side x]
    simpa only [sub_add_cancel] using
      (abs_add_le (c.move.side.pitch x - c.move.side.pitch y)
        (c.move.side.pitch y)).trans (add_le_add (h x hx y hy).le le_rfl)
  · exact ⟨0,fun _ hx => (e ⟨_,hx⟩).elim⟩

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} {g : Layout d.input R A}
  {W : Wave B} {p : B.C.split} {c : Clip R A}

abbrev Verse (W : Wave B) (p : B.C.split) := ℤ → ∀ i, W.Ray p i → ℝ

def live (g : Layout d.input R A) (W : Wave B) (p : B.C.split)
    (c : Clip R A) (j : ℤ) (i) : Set (W.Ray p i) :=
  {z | Patch.rel.Mask (W.pull (.leg j) i z) ∧
    coord g.s c.move.side (W.pitch (.leg j) i z) ∈ c.region}

def Live (g : Layout d.input R A) (c : Clip R A) (p : B.C.split) (j : ℤ) (w : W.Dot p) : Prop :=
  ∀ᶠ z in w.f, z.2 ∈ live g W p c j z.1

def sing (g : Layout d.input R A) (c : Clip R A) (f : Verse W p) (i) (z : W.Ray p i) :=
  ∑' j, (live g W p c j i).indicator (f j i) z

lemma Window.finite (h : Window c) (hx : 0 < g.s.X) (W : Wave B) (p : B.C.split) :
    ∃ s : Finset ℤ, ∀ j i, ∀ z ∈ live g W p c j i, j ∈ s := by
  obtain ⟨b,bnd⟩ := h.bound
  refine ⟨reelSet p (b*g.s.X), fun j i z hz => W.reel_mem (z:=z) ?_⟩
  have := bnd _ hz.2
  rw [coord,abs_div,abs_pitch,abs_of_pos hx] at this
  exact (div_le_iff₀ hx).mp this

lemma Window.meas (h : Window c) (j i) : MeasurableSet (live g W p c j i) :=
  (W.measurable_pull (p:=p) (.leg j) i Patch.rel.measurable_mask).inter
    ((((continuous_coord g.s c.move.side).measurable.comp Patch.rel.measurable_y).comp
      (W.measurable_pull (p:=p) (.leg j) i)) h.measurable)

lemma sing_sum {s : Finset ℤ} (b : ∀ j i, ∀ z ∈ live g W p c j i, j ∈ s)
    (f : Verse W p) i z :
    sing g c f i z = ∑ j ∈ s, (live g W p c j i).indicator (f j i) z :=
  tsum_eq_sum (fun _ ne => Set.indicator_of_notMem (fun h => ne (b _ _ _ h)) _)

lemma Window.calm (h : Window c) (hx : 0 < g.s.X) {f : Verse W p}
    (hf : ∀ j, Calm (f j)) : Calm (sing g c f) := by
  obtain ⟨s,b⟩ := h.finite hx W p
  refine (Calm.sum s (fun j _ => (hf j).indicator (h.meas j))).congr
    (fun _ _ => (sing_sum b f _ _).symm)

lemma Window.silent (h : Window c) (hx : 0 < g.s.X) {w : W.Dot p}
    (dead : ∀ j, ¬Live g c p j w) (f : Verse W p) :
    ∀ᶠ z in w.f, sing g c f z.1 z.2 = 0 := by
  obtain ⟨s,b⟩ := h.finite hx W p
  have : ∀ᶠ z in w.f, ∀ j ∈ s, z.2 ∉ live g W p c j z.1 :=
    (eventually_all_finset s).mpr fun j _ =>
      not_frequently.mp (mt Ultrafilter.frequently_iff_eventually.mp (dead j))
  filter_upwards [this] with z hz
  rw [sing_sum b]
  exact Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hz j hj) _

namespace Manifest

variable {T : Type} {H : Hall B T} [Fintype T]
  (M : Manifest g H) (L : Leak H W)

structure Earns (c : Clip R A) (b : Receivable g) (f : Verse W p) : Prop where
  calm (j) : Calm (f j)
  tender : M.Tender L p (sing g c f) b

lemma earns_zero (c) (p : B.C.split) :
    M.Earns (p:=p) L c 0 (fun _ _ _ => 0) := by
  refine ⟨fun _ => .const _, ?_⟩
  convert M.tender_zero L p using 1
  funext
  simp [sing]

variable {M L}

lemma Earns.add {a b} {f f' : Verse W p} (e : M.Earns L c a f) (e' : M.Earns L c b f')
    (h : Window c) (hx : 0 < g.s.X) :
    M.Earns L c (a+b) (fun j i z => f j i z + f' j i z) := by
  refine ⟨fun _ => (e.calm _).add (e'.calm _),?_⟩
  convert e.tender.add e'.tender using 1
  obtain ⟨s,bnd⟩ := h.finite hx W p
  funext
  rw [sing_sum bnd,sing_sum bnd,sing_sum bnd,← Finset.sum_add_distrib]
  congr 1
  funext
  simp only [Set.indicator]; split <;> simp

variable [NeZero n]

def Lyric (M : Manifest g H) (L : Leak H W) (p : B.C.split)
    (c : Clip R A) (D : ℝ) : Prop :=
  ∃ f : Verse W p, M.Earns L c (Bill.clip g p c) f ∧
    ∀ j w, Live g c p j w → L.Backed w (D * w.eval (f j))

lemma lyric_empty (e : c.region = ∅) (D) : M.Lyric L p c D := by
  rw [Lyric,Bill.empty g e]
  refine ⟨_,M.earns_zero L c p,?_⟩
  intro j w live
  obtain ⟨z,_,m⟩ := (show ∀ᶠ _ in _, _ from live).exists
  rw [e] at m; contradiction

namespace Valid
variable (v : M.Valid)
include v

theorem bid_ready
    (h : ∀ p ∈ g.primes, ∀ D > 0, ∀ c : Clip R A, Window c → c.Good g p D →
      M.Lyric L p c D) : M.BidReady L := by
  intro I _ r ω good p hp
  let C := r.clip p
  let D := g.D p (r.multiplier p) ω
  have pd : 0 < D :=
    div_pos (good.mul_pos _ hp) (mul_pos
      (mul_pos (mul_pos good.weight_pos (v.input.len_pos _)) v.layout.scale.L_pos)
      (pow_pos v.layout.scale.t_pos _))
  have win (j) : Window (C j) :=
    Window.of (good.clip_ok _ hp j).measurable _ fun x hx y hy =>
      (good.unique _ hp j x hx j y hy).1
  have hx := v.layout.scale.X_pos
  have unique {i} {z} {j k} {l m} (a : z ∈ live g W p (C j) l i)
      (b : z ∈ live g W p (C k) m i) : j = k ∧ l = m := by
    obtain ⟨d,e⟩ := good.unique _ hp j _ a.2 k _ b.2
    change |_ - _| < logPrime p / g.s.X at d
    rw [pitch_coord, pitch_coord,← sub_div,abs_div,abs_of_pos hx,
      div_lt_div_iff_of_pos_right hx] at d
    obtain rfl := W.leg_same d
    exact ⟨e (by rw [pitch_coord,pitch_coord]), rfl⟩
  choose f earn backed using fun j => h _ hp D pd _ (win j) (good.clip_ok _ hp j)
  let q := fun i z => ∑ j, sing g (C j) (f j) i z
  have tend := Tender.sum Finset.univ (fun j _ => (earn j).tender)
  refine ⟨q,tend,(Calm.const D).mul tend.calm, fun w => ?_⟩
  by_cases active : ∃ j l, Live g (C j) p l w
  · obtain ⟨j,l,act⟩ := active
    have agree : ∀ᶠ z in w.f, f j l z.1 z.2 = q z.1 z.2 := by
      filter_upwards [act] with z hz
      symm
      rw [show q z.1 z.2 = _ from Finset.sum_eq_single_of_mem j
        (Finset.mem_univ _) (by
          intro k _ ne
          unfold sing
          rw [tsum_eq_single l]
          · exact Set.indicator_of_notMem (fun mk => ne (unique mk hz).1) _
          · exact fun _ _ => Set.indicator_of_notMem (fun mk => ne (unique mk hz).1) _)]
      rw [sing, tsum_eq_single l]
      · exact Set.indicator_of_mem hz _
      · exact fun _ ne => Set.indicator_of_notMem (fun a => ne (unique a hz).2) _
    rw [w.eval_eq ((((earn j).calm l).tendsto w).congr' agree |>.const_mul D)]
    exact backed j l w act
  · push Not at active
    left
    have zero : ∀ᶠ z in w.f, ∀ j, sing g (C j) (f j) z.1 z.2 = 0 :=
      eventually_all.mpr fun j => (win j).silent hx (active j) _
    apply le_of_eq
    refine w.eval_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [zero] with z e
    simp [q,e]

end Valid
end Manifest

end OAI.NumberTheory.Langlands.BlochKato.SW
