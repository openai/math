module

public import OAI.NumberTheory.BSD.C02.Mark.Marker
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section

open Filter
open OAI.NumberTheory.HeckeWeil.T (Price width)
open scoped Classical

namespace OAI.NumberTheory.BSD.C02

namespace Spread

def run (x y : Arena2) : ℝ := x.snd - y.snd

theorem run_width [HeckeWeil.T.WidthRules] {s : Finset Arena2}
    {x y : Arena2} (hx : x ∈ s) (hy : y ∈ s) :
    run x y ≤ width s := by
  calc
    _ ≤ dist x y := by
      rw [WithLp.prod_dist_eq_of_L2, run]
      cash
    _ ≤ _ := by
      rw [← HeckeWeil.T.width_pair]
      exact HeckeWeil.T.width_mono (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))

private theorem dist_wide (x y : Arena2) {ε : ℝ} (hε : 0 < ε)
    (h : (x.fst - y.fst) ^ 2 / ε ≤ x.snd - y.snd) :
    dist x y ≤ x.snd - y.snd + ε := by
  rw [WithLp.prod_dist_eq_of_L2]
  cash

theorem spread (x y z : Arena2) {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) :
    ∃ u v : Arena2, (1/2 : ℝ) • u + (1/2 : ℝ) • v = z ∧
      run x y * m + dist u x * m + dist v y * m ≤ run u v * m + ε := by
  obtain ⟨d,hd,hde⟩ : ∃ d : ℝ, 0 < d ∧ d * m ≤ ε / 2 :=
    ⟨ε / 2 / (m+1), by cash, by cash⟩
  obtain ⟨t,hx,hy⟩ := exists_ge_ge
    ((z.fst - x.fst) ^ 2 / d - z.snd + x.snd)
    ((y.fst - z.fst) ^ 2 / d - y.snd + z.snd)
  let u := z - wall t
  let v := z + wall t
  refine ⟨u,v, ?_, ?_⟩
  · rw [← smul_add]
    unfold u v
    rw [add_comm _ (wall t), ← add_assoc, sub_add_cancel, ← two_smul ℝ, smul_smul]
    norm_num
  have h₁ := dist_wide u x hd (by simp [u]; cash)
  have h₂ := dist_wide y v hd (by simp [v]; cash)
  rw [dist_comm v y, run, run]
  cash

end Spread

variable {I : Type*}

namespace Cost

theorem le_of_eps_wb {U : Ultrafilter I} {x y : WithBot (Cost U)}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ↑(real U ε)) : x ≤ y := by
  cases y
  · simpa using h 1 one_pos
  cases x
  · exact bot_le
  exact WithBot.coe_le_coe.mpr (le_of_forall_pos fun ε hε => WithBot.coe_le_coe.mp (h ε hε))

end Cost

namespace Spread

variable {U : Ultrafilter I}

/-- General spread argument for a price over finite nonempty sets of sites. -/
structure Fluid (P : (s : Finset Arena2) → s.Nonempty → WithBot (Cost U)) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  move {s} (hs : s.Nonempty) (u : Arena2) {x} (hx : x ∈ s) :
    P (insert u s) (Finset.insert_nonempty ..) ≤ P s hs + ↑(Cost.real U (dist u x * m))
  copy {s} (hs : s.Nonempty) {u v z} (hu : u ∈ s) (hv : v ∈ s)
      (hz : (1/2 : ℝ) • u + (1/2 : ℝ) • v = z) :
    P (insert z s) (Finset.insert_nonempty ..) ≤ P s hs

def Reward (P : (s : Finset Arena2) → s.Nonempty → WithBot (Cost U)) (m : ℝ)
    (q : WithBot (Cost U)) (N : Finset Arena2) : Prop :=
  ∀ s hs, N ⊆ s → ∀ x ∈ s, ∀ y ∈ s, q + ↑(Cost.real U (run x y * m)) ≤ P s hs

variable {P : (s : Finset Arena2) → s.Nonempty → WithBot (Cost U)}
  {m : ℝ} {q : WithBot (Cost U)}

theorem drop (f : Fluid P m) {N : Finset Arena2} {z : Arena2}
    (h : Reward P m q (insert z N)) :
    Reward P m q N := by
  intro s hs hN x hx y hy
  refine Cost.le_of_eps_wb fun ε hε => ?_
  obtain ⟨u,v,hz,hd⟩ := spread x y z f.nonneg hε
  let t := insert v (insert u s)
  have ht : t.Nonempty := Finset.insert_nonempty ..
  have hu : u ∈ t := by simp [t]
  have hv : v ∈ t := by simp [t]
  have hb : insert z N ⊆ insert z t := Finset.insert_subset_insert z
    (hN.trans ((Finset.subset_insert ..).trans (Finset.subset_insert ..)))
  have k := h _ (Finset.insert_nonempty ..) hb u (Finset.mem_insert_of_mem hu) v
    (Finset.mem_insert_of_mem hv)
  have k' := ((k.trans (f.copy ht hu hv hz)).trans
    (f.move (Finset.insert_nonempty ..) v (Finset.mem_insert_of_mem hy))).trans
      (add_le_add (f.move hs u hx) le_rfl)
  let d := dist u x * m + dist v y * m
  refine (WithBot.add_le_add_iff_right (z := ↑(Cost.real U d)) WithBot.coe_ne_bot).mp ?_
  rw [add_right_comm (P s hs)]
  rw [add_assoc (P s hs), ← WithBot.coe_add, ← map_add] at k'
  refine le_trans ?_ (add_le_add k' le_rfl)
  simp only [add_assoc, ← WithBot.coe_add, ← map_add]
  rw [add_assoc] at hd
  exact add_le_add le_rfl (WithBot.coe_le_coe.mpr (Cost.real_le_real.mpr hd))

theorem collect [HeckeWeil.T.WidthRules] (f : Fluid P m) {N : Finset Arena2}
    (h : ∀ s hs, N ⊆ s → q + ↑(Cost.real U (width s * m)) ≤ P s hs)
    (a : ℝ) :
    q + ↑(Cost.real U (a * m)) ≤ P {0, wall a} (by simp) := by
  have shrink {N : Finset Arena2} : Reward P m q N → Reward P m q ∅ := by
    induction N using Finset.induction_on with
    | empty => exact id
    | insert _ _ _ ih => exact fun h => ih (drop f h)
  have r : Reward P m q ∅ := shrink (N := N) fun s hs hn _ hx _ hy =>
    (add_le_add le_rfl (WithBot.coe_le_coe.mpr (Cost.real_le_real.mpr
      (mul_le_mul_of_nonneg_right (run_width hx hy) f.nonneg)))).trans (h s hs hn)
  simpa [run] using r {0, wall a} (by simp) (Finset.empty_subset _) 0 (by simp) (wall a) (by simp)

end Spread

variable {K : Type} [Field K] {D : Catalog Arena2} {R : Rack D}
  {C : Canvas I K} {p : Ink C D}

namespace Tile

variable (T : Tile I K R)

/-- Mark shared at any nonempty set of sites. -/
@[implicit_reducible] def burst (s : Finset Arena2) (hs : s.Nonempty) : Tile I K R where
  fmt i := Format.shared s hs (Slot.of R.Aut) * T.fmt i
  data i x r := T.data i x.2 ((x.1 : R.Aut).perm.symm r)

/-- Explicit uncompressed version of burst on `insert u s`. -/
@[implicit_reducible] def twin (s : Finset Arena2) (hs : s.Nonempty) (u : Arena2) :
    Tile I K R where
  fmt i := Format.atom u (Slot.of R.Aut) * (T.burst s hs).fmt i
  data i x := if (x.1 : R.Aut) = x.2.1 then (T.burst s hs).data i x.2 else 0

theorem burst_twin (U : Ultrafilter I) (s : Finset Arena2) (hs : s.Nonempty)
    (u : Arena2) :
    Match U (T.burst (insert u s) (Finset.insert_nonempty ..)) (T.twin s hs u) := by
  refine Eventually.of_forall fun i =>
    Format.Emb.match_of (e := fun x => (x.1,x)) ⟨?_, fun _ => zero_add _⟩ ?_ ?_
  · intro v x y
    simp only [twin, burst, Format.rel_mul, Format.rel_atom, Format.rel_shared,
      Finset.mem_insert, or_imp, and_assoc]
  · exact fun _ => ite_eq_left rfl
  · rintro ⟨g,x⟩ hx
    have he : g = x.1 := by
      by_contra k
      exact hx (ite_eq_right k)
    exact ⟨x, Prod.ext he.symm rfl⟩

theorem burst_twin_mem (U : Ultrafilter I) (s : Finset Arena2) (hs : s.Nonempty)
    {u : Arena2} (hu : u ∈ s) :
    Match U (T.burst s hs) (T.twin s hs u) := by
  have h (t : Finset Arena2) (ht : t.Nonempty) (e : s = t) :
      T.burst s hs = T.burst t ht := by cases e; rfl
  rw [h _ (Finset.insert_nonempty ..) (Finset.insert_eq_of_mem hu).symm]
  exact T.burst_twin U s hs u

end Tile

namespace Format

private theorem atom_mix [Price.ScoreRules] (C : Canvas I K) (i : I)
    (A : Slot) (F : Format Arena2) (t : A × F → K) (u v : Arena2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (atom (a • u + b • v) A * F).cost (C.price i) t ≤
      Cost.mixB a b ((atom u A * F).cost (C.price i) t)
        ((atom v A * F).cost (C.price i) t) := by
  have := C.full i
  have e (p : Unit → Arena2) :
      ((atom () A).map p * F).cost (C.price i) t =
        (atom (p ()) A * F).cost (C.price i) t :=
    Match.cost_eq _ (((emb_atom_map A 0 () p).prodCongr (emb_refl F)).match_equiv (fun _ => rfl))
  simpa only [e, Pi.add_apply, Pi.smul_apply] using cost_map_mix (C.price i) (C.na i) (atom () A)
    (fun _ => u) (fun _ => v) ha hb hab F t

end Format

namespace Ink.Sound

variable [Price.ScoreRules] (hp : p.Sound)
include hp

theorem twin_mix (T : Tile I K R) (s : Finset Arena2) (hs : s.Nonempty) (u v : Arena2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    p.val (T.twin s hs (a • u + b • v)) ≤
      Cost.mixB a b (p.val (T.twin s hs u)) (p.val (T.twin s hs v)) := by
  refine hp.test_mix ha hb hab (Eventually.of_forall fun i G L => ?_)
  have := C.full i
  simp only [Canvas.probe_cost, Tile.twin, Format.cost_assoc]
  exact Format.atom_mix C i _ _ _ u v ha hb hab

theorem fluid (T : Tile I K R) :
    Spread.Fluid (fun s hs => p.val (T.burst s hs)) (Real.log (Fintype.card R.Aut)) where
  nonneg := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := R.Aut))
  move {s} hs u {x} hx := by
    rw [hp.match_eq (T.burst_twin C.U s hs u), hp.match_eq (T.burst_twin_mem C.U s hs hx),
      ← Cost.mk_const]
    exact hp.move_atom (fun _ => u) (fun _ => x) (fun _ => Slot.of R.Aut) (fun _ => 0)
      (T.burst s hs).fmt (T.twin s hs u).data
  copy {s} hs {u v z} hu hv hz := by
    have h : (0 : ℝ) ≤ 1/2 := by norm_num
    have e : (1/2 : ℝ) + 1/2 = 1 := by norm_num
    rw [hp.match_eq (T.burst_twin C.U s hs z), ← hz]
    refine (hp.twin_mix T s hs u v h h e).trans ?_
    rw [← hp.match_eq (T.burst_twin_mem C.U s hs hu),
      ← hp.match_eq (T.burst_twin_mem C.U s hs hv), Cost.mixB_self e]

theorem pad_shared (T : Tile I K R) (s : Finset Arena2) (hs : s.Nonempty) (A : Slot) :
    p.val (T.pad (fun _ => Format.shared s hs A)) =
      p.val T + ↑(Cost.real C.U (width s * Real.log (Fintype.card A))) := by
  rw [hp.pad, add_comm, ← Cost.mk_const, ← Cost.mkB_coe]
  refine congrArg (p.val T + ·) (Cost.mkB_congr (Eventually.of_forall fun i => ?_))
  exact Format.cost_shared_ones _ (C.na i) hs A

theorem lower_of_burst [HeckeWeil.T.WidthRules] (T : Tile I K R) (N : Finset Arena2)
    (undo : ∀ s hs, N ⊆ s →
      p.val (T.burst s hs) = p.val (T.pad (fun _ => Format.shared s hs (Slot.of R.Aut))))
    (a : ℝ) :
    p.val T ≤ p.d a T := by
  have h := Spread.collect (q := p.val T) (N := N) (hp.fluid T) (fun s hs hn => by
    rw [undo s hs hn, hp.pad_shared]) a
  change _ ≤ p.val (T.mark a) at h
  refine le_trans ?_ (add_le_add h le_rfl)
  rw [add_assoc, ← WithBot.coe_add, ← map_add, add_neg_cancel, map_zero,
    WithBot.coe_zero, add_zero]

end Ink.Sound

namespace Canvas

variable (C) [Price.ScoreRules]

/-- For ordinary price, permutation invariance if readable at every rack site. -/
theorem unscramble (T : Tile I K R) (e : ∀ i, T.fmt i → R.Aut)
    (he : ∀ i, ∀ v ∈ R.format.supp, ∀ x y, (T.fmt i).rel v x y → e i x = e i y) :
    (C.orig D).val (T.scramble e) = (C.orig D).val T := by
  refine Cost.mkB_congr (Eventually.of_forall fun i => ?_)
  have := C.full i
  rw [cashAt, cashAt, score_cost, score_cost]
  symm
  apply Format.Match.cost_eq
  let f : T.fmt i × R ≃ T.fmt i × R :=
    ⟨fun x => (x.1,(e i x.1).perm x.2), fun x => (x.1,(e i x.1).perm.symm x.2),
      fun x => by simp, fun x => by simp⟩
  refine Format.Match.of_equiv f ?_ (fun _ => rfl) ?_
  · intro v x y
    simp only [Format.rel_mul, f, Equiv.coe_fn_mk, Tile.scramble]
    by_cases h : (T.fmt i).rel v x.1 y.1
    · by_cases hv : v ∈ R.format.supp
      · rw [he i v hv _ _ h, Rack.Iso.format_rel_perm]
      · have htot (r s : R) : R.format.rel v r s :=
          by_contra fun h => hv ⟨_,_,h⟩
        simp only [htot]
    · simp only [h, false_and]
  · intro x; simp [Tile.scramble, f]

theorem orig_lower [HeckeWeil.T.WidthRules] (a : ℝ) (T : Tile I K R) :
    (C.orig D).val T ≤ (C.orig D).d a T := by
  have hf := R.format.view.finite_supp
  refine (C.orig_sound D).lower_of_burst T hf.toFinset ?_ a
  intro s hs hn
  exact C.unscramble (T.pad (fun _ => Format.shared s hs (Slot.of R.Aut)))
    (fun _ x => x.1) (fun _ _ hv _ _ h => h.1 (hn (hf.mem_toFinset.mpr hv)))

end Canvas

namespace Ink

variable [Price.ScoreRules] [HeckeWeil.T.WidthRules]

theorem Sharp.lower {b : ℝ} (hp : p.Sharp b) (a : ℝ) (T : Tile I K R) :
    p.val T ≤ p.d a T := by
  refine hp.toSound.lower_of_burst T {0, wall b} ?_ a
  intro s hs hn
  refine hp.control (T.pad (fun _ => Format.shared s hs (Slot.of R.Aut)))
    (fun _ x => x.1) (Eventually.of_forall fun _ _ _ _ _ h => ?_)
  rcases h with h|h
  · exact h.1 (hn (by simp))
  · exact h.1 (hn (by simp))

theorem Start.lower {a : ℝ} (h : p.Start a) (T : Tile I K R) :
    p.val T ≤ p.d a T := by
  rcases h with rfl|⟨_,_,hp⟩
  · exact C.orig_lower a T
  · exact hp.lower a T

end Ink
end OAI.NumberTheory.BSD.C02
