module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Stage.Rank
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Two

import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic

/-!
# Soundness and limits of chamber readings

Use the event pens with their event tail; physical widths of all
arena points lie in it for a good chamber. This gives square-affinity
on the arena. The real mixed difference vanishes by the two-pair lemma
(the active-pair event binds both pairs). Finally for diagonal widths
we can compute via the Loom.Net event cuts; thus our rank estimates
give limits, both for the full set of pairs and for active pairs
when spectator widths themselves saturate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Paired.Stage
open SF HMat Cones Sheet Filter
open scoped Topology Quaternion

variable {T : Tower} {h : Color} {W : Coh} {P : GoodSet}
  [W.Coords] [W.RRegular P] {v : VMark T h W P} {K : ℝ}
  [T.Laws] [T.Levels] [T.Bridge]
  {k : Chamber} {p q : Finset Pos} {A C D : HMat ℕ}
  [W.TorComplete] [VMark.PECTheory]

section
variable (v k p q)
abbrev zone := (k.event q).tail (v.y ∪ zAxes p) k.B
  (pairing (Λ := (h.curve T.E).dyadic) p)

abbrev slot := v.slot (zAxes p) k.B 1

abbrev kernel := v.eventKer (zAxes p) k.B 1 (pairing p) (k.event q)

abbrev quot := v.eventQ (zAxes p) k.B 1 (pairing p) (k.event q)
end

variable (S : Session v p K)
include S

lemma pecLaw : v.PECLaw (yAxes p) (zAxes p) 1 :=
  S.strong.pec S.goodE S.room

lemma events : v.EventCuts (yAxes p) (zAxes p) 1 (pairing p) :=
  (pecLaw S).events (pairing_valid p) (pairing_signed p)

lemma pec (sub : q ⊆ p) (k : Chamber) :
    (slot v k p).PEC (zone v k p q) (kernel v k p q) :=
  (events S).pec (k.valid_event sub) 1

omit [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] [VMark.PECTheory] in
lemma zone_mem (g : k.Good) (sub : q ⊆ p) (ha : A ∈ arena p) :
    k.expand p A ∈ zone v k p q := by
  rw [zone, S.y_eq]
  exact g.tail sub ha

lemma kernel_le (g : k.Good) (sub : q ⊆ p) (ha : A ∈ arena p) :
    kernel v k p q (k.expand p A) ≤
      ((slot v k p).gen.obj (k.expand p A)).full :=
  (pec S sub k).flat.le (zone_mem S g sub ha)

lemma measure_eq (g : k.Good) (sub : q ⊆ p) (ha : A ∈ arena p) :
    k.measure v p q A =
      ((slot v k p).gen.obj (k.expand p A)).codim
        (kernel v k p q (k.expand p A)) / k.unit p := by
  rw [Ob.codim_eq_quot (kernel_le S g sub ha)]; rfl

private lemma beam (g : k.Good) (sub : q ⊆ p) :
    Beam (marks p) (arena p) (k.measure v p q) where
  toUpper := arena_upper p
  nonneg _ := div_nonneg (Ob.rk_nonneg _) (g.unit_pos p).le
  mid ha hd := by
    have ex : (quot v k p q).Ex := (pec S sub k).quotient.ex
    have hs : (quot v k p q).supp = marks p := by
      change v.y ∪ zAxes p = _
      rw [S.y_eq, marks_eq]
    unfold Chamber.measure
    rw [← add_div, ← mul_div_assoc, k.expand_add, k.expand_add]
    exact congrArg (· / k.unit p) (ex.rank_affine (Pen.isLocal_loc _)
      (zone_mem S g sub ha) (hs.symm ▸ (k.expand_ray hd).on) (k.expand_ray hd).step)

private lemma measure_le (g : k.Good) (sub : q ⊆ p) (ha : A ∈ arena p) :
    k.measure v p p A ≤ k.measure v p q A := by
  rw [measure_eq S g (Finset.Subset.refl p) ha, measure_eq S g sub ha]
  apply div_le_div_of_nonneg_right _ (g.unit_pos p).le
  apply Ob.codim_anti
  apply ((events S).lattice k.B 1).anti (k.valid_event (Finset.Subset.refl p))
    (k.valid_event sub) (k.event_implies sub)
  have m := g.tail (Λ := (h.curve T.E).dyadic) sub ha
  obtain ⟨D, d, h⟩ := m.2
  exact d.1.toPD.of_le m.1 h

omit S [VMark.PECTheory] in
private lemma binds {x} (hx : x ∈ p) (k : Chamber) : (k.event p).Binds x.b := by
  have j : x.b ∈ yAxes p := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  refine ⟨k.test x.b, by simp, (k.event_mem_vars _).mpr ⟨_, j, rfl⟩, ?_⟩
  intro P hp
  exact (k.event_interpret p P).mp hp _ j

omit [VMark.PECTheory] in
private lemma real_zero [VMark.TwoPair] [W.Scaled] (g : k.Good)
    (σ : Pin p) (f : Fit p A) (a : ℤ) (ha : a = 1 ∨ a = -1) :
    σ.mixed a (k.measure v p σ.pair) A = 0 := by
  have st (i j : ℕ) :
      (QMat.unitRow j + a • QMat.unitRow i).sq = step i j a := by
    rcases ha with rfl|rfl <;> simp [step]
  have hx : σ.x ∈ σ.pair := σ.pair_sw.left
  have hy : σ.y ∈ σ.pair := σ.pair_sw.right
  have w := VMark.TwoPair.vanish S.strong S.goodE S.room
    (pairing_valid p) (pairing_signed p) (k.valid_event σ.pair_subset)
    (binds hy k) (binds hx k) (Pos.b_injective.ne σ.ne.symm) (by simp [Pos.color_b])
    (fun _ => rfl) (fun _ => rfl)
    (g.tail σ.pair_subset f.mem) ha g.s_pos g.c_pos 1
  simp only [pairing_j, mate_b, st] at w
  rw [Pin.mixed, blend_apply]
  unfold Chamber.measure
  rw [k.expand_add, k.expand_add, k.expand_add, k.expand_vy, k.expand_vz]
  unfold Pin.vy Pin.vz
  linear_combination w / k.unit p

lemma sound [VMark.TwoPair] [W.Scaled] (g : k.Good) :
    Sound (k.readings v p) where
  whole := beam S g (Finset.Subset.refl p)
  pair σ := beam S g σ.pair_subset
  le σ _ ha := measure_le S g σ.pair_subset ha
  real σ _ f := by
    have h1 := real_zero S g σ f 1 (Or.inl rfl)
    have h2 := real_zero S g σ f (-1) (Or.inr rfl)
    rw [Int.cast_one] at h1
    rw [Int.cast_neg, Int.cast_one] at h2
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)

lemma kernel_split (g : k.Good) (sub : q ⊆ p) (f : Split p A C) :
    kernel v k p q (k.expand p (A+C)) = cut v k p q A C := by
  rw [f.expand]
  exact (events S).dp (k.valid_event sub) (f.y_scaled g) (f.z_scaled g) 1

lemma measure_split (g : k.Good) (sub : q ⊆ p) (f : Split p A C) :
    k.measure v p q (A+C) =
      (obj v k A C).codim (cut v k p q A C) / k.unit p := by
  have e := congrArg W.η.ob ((pecLaw S).obj_dp (f.y_scaled g) (f.z_scaled g) k.B 1)
  rw [← f.expand] at e
  change (slot v k p).gen.obj _ = obj v k A C at e
  rw [measure_eq S g sub f.fit.mem, kernel_split S g sub f, e]

variable [LoomTheory] [Coh.HorizontalAPI] [PairedThm.{0,1}]
  {L : Filter ℕ} {k : ℕ → Chamber}

lemma measure_limit (w : Chamber.Shrinks L k) (sub : q ⊆ p)
    (fit : Fit p D) (full : Full (p \ q) D) :
    Tendsto (fun i => (k i).measure v p q D) L (𝓝 (weight p D)) := by
  obtain ⟨A,C,f,rfl⟩ := fit.split
  rw [← target_eq sub f full]
  have l := (w.press.pow q.card).mul_const (target p q A C)
  rw [one_pow, one_mul] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
  · filter_upwards [w.good] with i g
    rw [measure_split S g sub f]
    exact (estimates S g f sub).1
  · filter_upwards [w.good] with i g
    rw [measure_split S g sub f]
    exact (estimates S g f sub).2

lemma series [VMark.TwoPair] [W.Scaled] (w : Chamber.Shrinks L k) :
    Series (fun i => (k i).readings v p) L where
  sound := w.good.mono fun _ => sound S
  whole f := measure_limit S w (Finset.Subset.refl p) f (by simp [Full])
  pair σ _ := measure_limit S w σ.pair_subset

end OAI.NumberTheory.BSD.RADCOM.Paired.Stage
