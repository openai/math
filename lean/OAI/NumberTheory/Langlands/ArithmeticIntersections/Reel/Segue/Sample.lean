module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Effects
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Assay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Loom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf.Pins

/-!
# Making the assays

Working from Effects (`Light`) and a funded problem, obtain
the `Assay` interface, thus solutions.

`play` reads all probe effects at a pole: use the maximal
mask possible *there*. This gives a bounded matrix.
One pin reads off a row (`pick`). `play` need **not** move
continuously with pole location. Two properties suffice:

* At exterior poles, maximal mask = all pins. Invoke the
  thinning modulus (`thin` and `rate`, uniform by cost only).
  Hence `hears`: small rents for the difference in effects
  nearby, to prescribed tolerance. Uniform radius even
  over arbitrary pin lists!
* Locally everywhere, can work with a smaller fixed mask;
  this gives a Player by `projects`, continuing play on
  spots at those rows. The omitted rows are where lattice
  equals the one at corresponding pin.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

open CategoryTheory.Langlands

open Literal Panel Filter BLine

variable {p : ℕ} [Fact p.Prime] {S : StudyOf p} {U : Region p} {V : Scan S}
open BF BL Theater Rack
open scoped Ac
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
variable {c : Canvas U V} {δ : PosReal} {r : ℝ} {l : ℕ}
    {d : Shelf p (BF C)} {g : Gens (FB.system C) (Ground p)}

private lemma rent_drag {A B : Row (FB C)} (f g : Wire A B) (L : BL A.obj) (H : BL B.obj) :
    rent (f-g) L H = drag L H f g / A.dim := by
  rw [rent, drag, A.gap_point, gap_eq_bGap, Length.bGap_pull_eq_push,
    div_eq_inv_mul]

variable [Subsingleton (Eval C)] (h : d.Ready)

section
omit [LMS.CompletionTheory]
lemma seats_dim : (seats h δ).dim = δ := h.rank_eq 1 _

lemma pegs_pos (δ : PosReal) (hl : 0 < l) : 0 < (pegs δ l).rank :=
  mul_pos (by exact_mod_cast hl : 0 < (l : ℝ)) δ.prop

def play (δ : PosReal) (r : ℝ) (hl : 0 < l) (a : Fin l → c.T)
    (v : Pt V.P) : Wire (seats h δ) (slot h (pegs_pos δ hl)) :=
  stroke h δ.prop (pegs_pos δ hl) ((band δ a r (mask a v)).entry v)

lemma choir_always (h : Light c δ r) (a : Fin l → c.T) (s : Set (Fin l)) :
    (choir δ a s).OK c.pin (hall a s) r ∅ :=
  choir_ok a s h (Set.empty_subset _) fun _ z => z.elim

end

def Hears (δ : PosReal) (r H : ℝ) (ρ η : PosReal) (c : Canvas U V) : Prop :=
  ∀ l (hl : 0 < l) (a : Fin l → c.T), ∀ x ∈ c.poles, ∀ y ∈ c.poles,
    dist x y ≤ (ρ : ℝ) →
      rent (play h δ r hl a x - play h δ r hl a y)
        (base _) (shift (base _) (-H)) ≤ (η : ℝ)

lemma hears (lh : Light c δ r) (H : ℝ) (η : PosReal) :
    ∃ ρ, Hears h δ r H ρ η c := by
  let m := max (r + H) 0
  have inc : 0 < m + 1 := by unfold m; positivity
  let e := (η : ℝ) * δ
  have e0 : 0 < e := mul_pos η.prop δ.prop
  obtain ⟨t, rate⟩ := rate p r H (div_pos e0 inc)
  refine ⟨⟨_, mul_pos c.pin.pos t.pos⟩, fun l hl a x hx y hy dist => ?_⟩
  rw [rent_drag, seats_dim, div_le_iff₀ δ.prop, play, play, mask_all a hx, mask_all a hy]
  let F := band δ a r Set.univ
  have b (x) (hx : x ∈ c.poles) : x ∈ F.blue :=
    ⟨(mask_all a hx).ge, good_pole hx⟩
  have ok := choir_always lh a Set.univ
  have thin := (ok.thin t (div_pos e0 inc) rate).2
  rw [show -H = -H - 0 by ring] at thin
  have g := h.blue_drag 1 ok.good_t.toClean thin (b x hx) (b y hy) dist
  simp [Shelf.level] at g
  refine g.trans ?_
  · have q : F.rate 1 0 (-H) = m := by simp [Fountain.rate]; rfl
    change F.rate _ _ _ * _ ≤ e
    rw [q, ← mul_div_assoc, div_le_iff₀ inc]
    linarith

variable (lh : Light c δ r) (hl : 0 < l) (a : Fin l → c.T)

def pick (δ : PosReal) (hl : 0 < l) (i : Fin l) : Wire (slot h (pegs_pos δ hl)) (seats h δ) :=
  selectWire h δ.prop (pegs_pos δ hl) fun _ j => (i, j)

section
omit [LMS.CompletionTheory]
include lh

lemma band_safe (s : Set (Fin l)) {v} (good : Good v) (m : s ⊆ mask a v) :
    Safe ((band δ a r s).entry v) r := by
  have f := (choir_always lh a s).good_t.toClean
  refine ⟨f.blue _ ⟨m, good⟩, fun b hb => ?_⟩
  filter_upwards [f.bound] with k g i j
  exact (g _ m i j).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le (by positivity)))

lemma play_bound {v} (good : Good v) : Bound (play h δ r hl a v) r :=
  stroke_bound h _ _ (band_safe lh a _ good Set.Subset.rfl)

lemma band_pick (s : Set (Fin l)) {v} (good : Good v) (m : s ⊆ mask a v)
    (i : Fin l) (hi : i ∈ s) :
    stroke h δ.prop (pegs_pos δ hl) ((band δ a r s).entry v) ≫ₐ pick h δ hl i =
      stroke h δ.prop δ.prop (probe c δ v (peg a i)) :=
  stroke_select h _ _ _ (band_safe lh a s good m) _ _ (band_row δ a s i hi v)

lemma play_pick {v} (good : Good v) (i : Fin l) (hi : i ∈ mask a v) :
    play h δ r hl a v ≫ₐ pick h δ hl i = stroke h δ.prop δ.prop (probe c δ v (peg a i)) :=
  band_pick h lh hl a _ good Set.Subset.rfl i hi

lemma row_jet {n} (v : Fin n → Pt V.P) (vp : ∀ i, v i ∈ c.poles)
    (i : Fin (n+2)) (z) (hz : V.focus z ∈ c.points) :
    rowWire h δ i ≫ₐ jetWire h c δ v z =
      stroke h δ.prop δ.prop (entries δ c.pin (star c) v (V.focus z) i) :=
  stroke_insert h _ _ _ (lh.readings v vp hz) _ _ fun _ _ _ => rfl

end

variable [LengthComplete C]

variable {A : Row (FB C)} {w : Target A p}

include lh

lemma assay (tv : (d.theater S U g).Valid) (margin : c.Margin w.u)
    (ρ : PosReal → PosReal) (works : ∀ η, Hears h δ r w.d (ρ η) η c)
    {n} (v : Fin n → Pt V.P) (vp : ∀ i, v i ∈ c.poles)
    (hl : 0 < l) (a : Fin l → c.T) :
    Nonempty (Assay (d.theater S U g) c w r ρ v (jetWire h c δ v) a) := by
  refine ⟨{
    pins := _
    out := pick h δ hl
    atSpot := fun z => play h δ r hl a (V.focus z)
    outer := fun i => play h δ r hl a (v i)
    out_bound := fun _ => select_bound h ..
    bound := fun _ z _ => play_bound h lh hl a z.2
    localize := ?_
    center_lift := ?_
    outer_lift := ?_
    wiggle := fun _ z i η => works η _ hl a _ ⟨_, z, rfl⟩ _ (vp i)
  }⟩
  · intro y hy
    obtain ⟨W, s, op, yW, sub, sep, ok⟩ := choose_mask a margin tv.isOpen y hy
    have fg := (choir_ok a s lh sub sep).good_t
    have proj := h.projects fg 1 (Shelf.active h 1 δ.prop)
      (Shelf.active h 1 (pegs_pos δ hl))
    refine ⟨W, op, yW, sub, _, proj.plays (tv.onStage op sub), fun z => ?_, ?_⟩
    · have b := proj.bound z
      simp at b
      exact b
    · intro z hz zW j ne
      have jm := ok z zW j ne
      rw [proj.blue zW ⟨sep z zW, hz.2⟩, play_pick h lh hl a hz.2 j (sep z zW jm)]
      exact (band_pick h lh hl a s hz.2 (sep z zW) j jm).symm
  · refine ⟨rowWire h δ (Fin.succ 0), insert_bound h .., ?_, fun j => ?_⟩
    · rw [row_jet h lh v vp _ _ star_mem]
      change stroke h _ _ (center δ _ _ (star c)) = _
      rw [center_self, stroke_id]
    · have far := star_sep a margin j
      rw [row_jet h lh v vp _ _ (peg_mem a j),
        play_pick h lh hl a (good_point star_mem) j far,
        ← probe_center c δ far]
      rfl
  · intro i
    refine ⟨rowWire h δ i.succ.succ, insert_bound h .., ?_, fun j => ?_⟩
    · rw [row_jet h lh v vp _ _ star_mem]
      change stroke h _ _ (outer δ _ _ (v i) (star c)) = _
      rw [outer_self c δ (vp i), stroke_zero]
    · have far := far (vp i) (peg_mem a j)
      rw [row_jet h lh v vp _ _ (peg_mem a j),
        play_pick h lh hl a (good_pole (vp i)) j far,
        ← probe_outer c δ far]
      rfl

variable [NatTransferWorks.{0, 0}]

lemma delivery {m} (fund : Funded (d.theater S U g) c w m)
    (margin : c.Margin w.u) (r0 : 0 < r) :
    Delivered h c δ w r := by
  choose ρ works using hears h lh w.d
  exact delivered (radius := ρ) h δ r0 fund fun _ v vp =>
    ⟨fun _ => lh.readings v vp, fun _ => assay h lh fund.valid margin ρ works v vp⟩

omit lh

theorem success {m m' u} (fit : Fits c u m w) (fund : Funded (d.theater S U g) c w m')
    (margin : c.Margin w.u) :
    Successful h c u (A.point w.o) m := by
  apply successful_of_delivered h fit
  intro r r0
  obtain ⟨t, t0, k⟩ := light c r0
  exact ⟨t, t0, fun δ d => delivery h (k δ d) fund margin r0⟩

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
