module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Spot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Control
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Clockwork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Light and clocks

Equivariance of archive time operators, given equivariance of
axis paint (including on reindexed families).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Spot
open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real P4.Time
variable {P : Probe} [P.Saturated] {W : Ban ℝ P}
variable {I J D : Type} {G : EdgeKit W D}
variable {u : I → ℝ} {v : J → ℝ} (T : Spot G u)

set_option maxHeartbeats 30000

/-- Jointly equivariant axis paint (one tidy set per row). -/
def Drawn (d : ∀ p, Dial (T.obj p)) : Prop :=
  ∀ ⦃J : Type⦄ (r : J → I) (U : J → Zone),
    (T.pull r (.refl _)).Lit (fun p => (d (row r p)).p (U p.1))

lemma Lit.congr {T : Spot G u} {a b} (ha : T.Lit a) (e : ∀ p, a p = b p) : T.Lit b :=
  funext e ▸ ha

namespace Drawn

variable {T} {d : ∀ p, Dial (T.obj p)}

lemma lit_pull (h : T.Drawn d) (r : J → I) (hr : Poly v (u ∘ r)) (U : J → Zone) :
    (T.pull r hr).Lit (fun p => (d (row r p)).p (U p.1)) :=
  (T.lit_pull_pull r (.refl _) id hr _).mp ((h r U).pull id hr)

lemma pull (h : T.Drawn d) (r : J → I) (hr : Poly v (u ∘ r)) :
    (T.pull r hr).Drawn (fun p => d (row r p)) :=
  fun _ s U => (T.lit_pull_pull r hr s (.refl _) _).mpr
    (h.lit_pull (r ∘ s) (hr.comp s) U)

lemma bit_pref (h : T.Drawn d) (hs : G.Sums)
    (g : I → Ticks) {n : I → ℕ} (hn : Moderate u (fun i => n i)) :
    T.Lit (fun p => ((d p).bits (g p.1)).pref (n p.1)) := by
  let β := fun i => Fin (n i)
  have hb := h Sigma.fst (fun j : Sigma β => ((g j.1).dyadic (j.2.val + 1)).zone)
  have hm : Moderate (u ∘ Sigma.fst) (fun j : Sigma β => Bit.mesh (j.2.val + 1)) :=
    (Moderate.const _ 1).of_le' fun j => by
      rw [abs_of_pos (Bit.mesh_pos _)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine (T.lit_sum β hs (by simpa only [β,Fintype.card_fin]) (hb.smul hm)).congr fun p => ?_
  exact (((d p).bits (g p.1)).pref_fin _).symm

private lemma precise {g : I → Ticks} (hm : Moderate u (fun i => (g i).h))
    {b : I → ℝ} (hb : Moderate u b) :
    ∃ n : I → ℕ, Moderate u (fun i => n i) ∧ ∀ i, log ((g i).dyadic (n i)).h ≤ -b i := by
  let f i := ((g i).h + |b i|) / log 2
  have hf : Moderate u f := (hm.add hb.abs).div_const _
  have h2 : 0 < log 2 := by positivity
  refine ⟨fun i => ⌈f i⌉₊, (hf.add (.const u 1)).of_le' ?_,fun i => ?_⟩
  · intro i
    rw [Nat.abs_cast]
    exact (Nat.ceil_lt_add_one (div_nonneg (add_nonneg (g i).pos.le (abs_nonneg _)) h2.le)).le
  rw [Ticks.log_dyadic]
  have hi : (g i).h + |b i| ≤ log 2 * ⌈f i⌉₊ :=
    (div_le_iff₀' h2).mp (Nat.le_ceil (f i))
  linarith [log_le_sub_one_of_pos (g i).pos, le_abs_self (b i)]

lemma tick_approx (h : T.Drawn d) (hs : G.Sums) (hw : Dial.Weighed T.arch.u d)
    {B} (hB : Moderate T.arch.u B) (hd : ∀ p, (d p).Around (B p))
    {b : I → ℝ} (hb : Moderate u b) :
    ∃ a, T.Lit a ∧ Weight T.arch.u (fun p => -b p.1)
      (fun p => ((d p).tick - a p : T.obj p ⟶ T.obj p)) := by
  obtain ⟨Q,hQ⟩ := hB.bound
  let H i := exp (Q |u i|)
  have hH : Moderate u H := by unfold H; growth_bound
  let g i : Ticks := ⟨-H i, H i + H i + 1, by unfold H; positivity⟩
  have hm : Moderate u (fun i => (g i).h) := (hH.add hH).add (.const ..)
  obtain ⟨n,hn,e⟩ := precise hm hb
  have bd (p) : (d p).Bounded := ⟨_,hd p⟩
  refine ⟨_, ?_, (hw.tick_error bd (fun p => (g p.1).dyadic (n p.1))).of_le (fun p => e p.1)⟩
  refine ((T.lit_scalar hH.neg).add ((h.bit_pref hs g hn).smul hm)).congr fun p => ?_
  symm
  apply Dial.snap_bits (g := g p.1) (bd p)
  refine Dial.Supports.mono (hd p) fun x hx => ?_
  have k := abs_le.mp (show |x| ≤ H p.1 from hx.trans ((le_abs_self _).trans (hQ p)))
  exact ⟨k.1,k.2.trans_lt (show H p.1 < -H p.1 + (H p.1 + H p.1 + 1) by linarith)⟩

/-- Tick equivariance after reduction of precision, by summing bits. -/
lemma tick (h : T.Drawn d) (hs : G.Sums) (hw : Dial.Weighed T.arch.u d)
    {B} (hB : Moderate T.arch.u B) (hd : ∀ p, (d p).Around (B p))
    (f : End T.X) (e : ∀ p, T.eval f p = (d p).tick)
    {A : Base W J} {r : J → I} (q : T.base.Change r A)
    (hp : Moderate A.u A.prec) (ht : A.strict = false) :
    (G.edge A).Equivar ((q.reindex D).functor.map f)
      ((G.pull q).edge T.α) ((G.pull q).edge T.α) := by
  have m : Poly (T.pull r q.poly).arch.u (fun p => T.arch.u (row r p)) := q.poly.comp Prod.fst
  obtain ⟨a,ha,err⟩ := (h.pull r q.poly).tick_approx hs
    ((hw.reindex (row r)).mono m) ((hB.comp (row r)).mono m)
    (fun p => hd _) hp
  apply T.at_pull_prec A r q ht f ha
  exact err.congr fun p => congrArg (· - a p) (e _).symm

end Drawn

lemma light (d : ∀ p, Pane (T.obj p)) (hs : G.Sums)
    (hx : T.Drawn (fun p => (d p).x)) (hy : T.Drawn (fun p => (d p).y))
    (g : Ticks) {r} (hr : Poly u r) :
    T.Lit (fun p => (d p).light g (r p.1)) := by
  -- Count lit cells as in [Resolve](../../../P4/Time/Pane/Resolve.lean).
  classical
  let a i := g.two (r i)
  let m i := Finset.univ.filter (· ∈ (a i).lit)
  have c : Moderate u (fun i => (a i).count) := by
    refine (show Moderate u (fun i => (exp |r i| * 20000 * max g.h 1+1)*2)
      from by growth_bound).of_le' (fun i => ?_)
    rw [Nat.abs_cast]
    exact Ticks.two_count ..
  have hc : Moderate u (fun i => Fintype.card (m i)) := by
    refine (c.mul c).of_le' (fun i => ?_)
    rw [Nat.abs_cast,←Nat.cast_mul,Nat.cast_le,Fintype.card_coe]
    refine (Finset.card_le_univ (m i)).trans ?_
    simp [a,Tile.Cell,Tile.Mark]
  let ρ (q : Σ i, m i) : I := q.1
  have h := (hx ρ (fun q => (a q.1).zone q.2.val.1)).mul
            (hy ρ (fun q => (a q.1).zone q.2.val.2))
  refine (T.lit_sum (fun i => m i) hs hc h).congr fun p => ?_
  exact Finset.sum_attach (m p.1) ((d p).cell (a p.1))

/-- Stripe equivariance in exact archive, by approximation in rank. -/
lemma stripe (d : ∀ p, Pane (T.obj p)) (hs : G.Sums) (h : W.Finite)
    (ht : G.Thorough (matrixRank W)) (hw : Pane.Controlled T.arch.u d)
    (hx : T.Drawn (fun p => (d p).x)) (hy : T.Drawn (fun p => (d p).y))
    (g : Ticks) (f : End T.X) (e : ∀ p, T.eval f p = (d p).stripe g) :
    T.edge.Equivar f T.α T.α := by
  have m : Poly (zoom u) (fun x => x.2) :=
    (Poly.refl _).of_le' fun _ => by rw [Nat.abs_cast]; exact le_add_of_nonneg_left (abs_nonneg _)
  have ha := T.enlarged.light (fun p => d (p.1.1,p.2)) hs
    (hx.pull Prod.fst (zoom_poly u)) (hy.pull Prod.fst (zoom_poly u)) g m
  obtain ⟨Q,err⟩ := hw.light_error
  apply T.of_rank h ht f ha (Q.comp (.id + .const (ell g.loss))) (by norm_num : (0:ℝ) < 1/8)
  intro i k j
  rw [e,Growth.comp_apply,Growth.add_apply,Growth.id_apply,max_eq_right (abs_nonneg _),
      Growth.const_apply,abs_of_nonneg (ell_nonneg _)]
  apply (Ban.costRank (T.arch.finite_eval _ _ h) _).le_iff.mpr
  have eq : (k:ℝ) / 8 = 1 / 8 * k := by ring
  simpa only [Pane.shade,Nat.abs_cast,eq] using! err (i,j) g k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Spot
