module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.SpanBasic

/-!
# Asymptotic full span transports linear calculations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open Filter
open scoped Ac Topology

variable {U V H : RankPP Mat} {M : Mill} {a b : Mat}

namespace Sleeve

variable (L : Sleeve U H M) (D : M.α → H.pred Mat.one)

theorem amp_base (i) : L.amp (rep a L.base) i = rep a (L.hem i) := by
  simp [amp, hem]

theorem amp_sup (x y : U.pred a) (i) :
    L.amp (x ⊔ y) i = L.amp x i ⊔ L.amp y i := by
  simp only [amp, L.enter.app_sup, sup_assoc]
  rw [sup_left_comm (rep ..), sup_idem]

theorem amp_mono {x y : U.pred a} (h : x ≤ y) (i) : L.amp x i ≤ L.amp y i :=
  sup_eq_right.mp (by rw [← L.amp_sup, sup_eq_right.mpr h])

theorem hem_le {x : U.pred a} (h : rep a L.base ≤ x) (i) :
    rep a (L.hem i) ≤ L.amp x i := L.amp_base i ▸ L.amp_mono h i

theorem grab_base (i) : L.grab D L.base i = D i ⊓ L.hem i := by
  simp [grab, amp, hem]

theorem grab_rep (i) :
    L.grab D (rep a L.base) i = rep a (L.grab D L.base i) := by
  rw [L.grab_base, grab, L.amp_base, rep_inf]

theorem grab_le (x : U.pred a) (i) : L.grab D x i ≤ rep a (D i) := inf_le_left

namespace Fit

variable {L D} (g : L.Fit D) {x y : U.pred a}
include g

theorem cover (hx : rep a L.base ≤ x) :
    M.Close (L.amp x) (fun i => L.grab D x i ⊔ rep a (L.hem i)) := by
  let t := (Mill.Close.refl (x := L.amp x)).inf (g.dense.symm.replicate a)
  refine (.trans (.of_eq fun i => ?_) (.trans t (.of_eq fun i => ?_)))
  · rw [rep_top, inf_top_eq]
  · rw [rep_sup, ← inf_sup_assoc_of_le _ (L.hem_le hx i), grab, inf_comm]

theorem grab_inf :
    M.Close (L.grab D (x ⊓ y)) (fun i => L.grab D x i ⊓ L.grab D y i) := by
  apply Mill.Close.of_ev
  filter_upwards [g.pass] with i e
  have e' : L.amp (x ⊓ y) i = L.amp x i ⊓ L.amp y i := by
    refine H.strict.eq_of_le (le_inf (L.amp_mono inf_le_left _) (L.amp_mono inf_le_right _)) ?_
    have s := H.len.sup_add_inf (L.amp x i) (L.amp y i)
    rw [← L.amp_sup] at s
    linarith only [s, e x, e y, e (x ⊓ y), e (x ⊔ y),
      congrArg (fun t => L.rate * M.m i * t) (U.len.sup_add_inf x y)]
  simp only [grab, e']
  rw [inf_assoc, inf_left_comm (L.amp x i), inf_left_idem]

omit g in
private theorem restore (z : M.α → H.pred a) (hz : ∀ i, z i ≤ rep a (D i))
    (h : M.Close (L.amp x) (fun i => z i ⊔ rep a (L.hem i))) :
    M.Close (L.grab D x) (fun i => z i ⊔ L.grab D (rep a L.base) i) := by
  refine ((Mill.Close.refl (x := fun i => rep a (D i))).inf h).trans (.of_eq fun i => ?_)
  rw [grab, L.amp_base, sup_comm (z i), ← inf_sup_assoc_of_le _ (hz i), sup_comm]

theorem grab_sup (hx : rep a L.base ≤ x) (hy : rep a L.base ≤ y) :
    M.Close (L.grab D (x ⊔ y)) (fun i => L.grab D x i ⊔ L.grab D y i) := by
  refine (.trans (restore (fun i => L.grab D x i ⊔ L.grab D y i)
    (fun i => sup_le inf_le_left inf_le_left) ?_) (.of_eq fun i => ?_))
  · refine (.trans (.of_eq (L.amp_sup x y)) (((g.cover hx).sup (g.cover hy)).trans
      (.of_eq fun i => ?_)))
    rw [sup_assoc, sup_left_comm (rep ..), sup_idem, sup_assoc]
  · apply sup_eq_left.mpr
    exact (inf_le_inf_left _ (L.amp_mono hx _)).trans le_sup_left

theorem grab_map (hx : rep a L.base ≤ x) (f : Mor a b) :
    M.Close (L.grab D (U.map f x ⊔ rep b L.base))
      (fun i => H.map f (L.grab D x i) ⊔ L.grab D (rep b L.base) i) := by
  refine restore _ (fun i => (H.map_mono f inf_le_left).trans (map_rep_le ..)) ?_
  refine (.trans (.of_eq fun i => ?_) ((((g.cover hx).map f).sup
    (.refl (x := fun i => rep b (L.hem i)))).trans (.of_eq fun i => ?_)))
  · rw [L.amp_sup, L.amp_base, amp, amp, L.enter.app_map, H.map_sup]
    have p : rep b (L.aux i) ≤ rep b (L.hem i) := by
      rw [hem, rep_sup]; exact le_sup_right
    rw [sup_assoc, sup_eq_right.mpr p, sup_assoc, sup_eq_right.mpr ((map_rep_le ..).trans p)]
  · rw [H.map_sup, sup_assoc, sup_eq_right.mpr (map_rep_le ..)]

theorem grab_len (hx : rep a L.base ≤ x) :
    M.pos.Match
      (fun i => L.rate * (U.len x - U.len (rep a L.base)) * M.m i)
      (fun i => H.len (L.grab D x i) - H.len (L.grab D (rep a L.base) i)) := by
  apply (g.cover hx).len.transfer
  filter_upwards [g.pass] with i e
  have p := e (rep a L.base)
  rw [L.amp_base] at p
  have t := H.len.sup_add_inf (L.grab D x i) (rep a (L.hem i))
  rw [show L.grab D x i ⊓ rep a (L.hem i) = L.grab D (rep a L.base) i by
    rw [grab, grab, L.amp_base, inf_assoc, inf_eq_right.mpr (L.hem_le hx _)]] at t
  linarith only [t, p, e x]

end Fit
end Sleeve

namespace Rig

variable {L : Sleeve U H M} {R : Sleeve V H M} {D : M.α → H.pred Mat.one} (g : Rig L R D)
include g

theorem bot : Tracks L R D (rep a L.base) (rep a R.base) := by
  refine ⟨le_rfl, le_rfl, .trans (.of_eq (L.grab_rep D)) ?_⟩
  exact (g.base.close.replicate a).trans (.of_eq fun _ => (R.grab_rep ..).symm)

theorem related : Related L R D where
  toRig := g
  bot := g.bot
  top := by
    refine ⟨le_top, le_top, .of_eq fun _ => ?_⟩
    simp [Sleeve.grab, Sleeve.amp]
  inf t u := ⟨le_inf t.left u.left, le_inf t.right u.right,
    g.left.grab_inf.trans ((t.close.inf u.close).trans g.right.grab_inf.symm)⟩
  sup t u := ⟨t.left.trans le_sup_left, t.right.trans le_sup_left,
    (g.left.grab_sup t.left u.left).trans ((t.close.sup u.close).trans
      (g.right.grab_sup t.right u.right).symm)⟩
  map f _ _ t := ⟨le_sup_right, le_sup_right,
    (g.left.grab_map t.left f).trans (((t.close.map f).sup g.bot.close).trans
      (g.right.grab_map t.right f).symm)⟩
  length t := by
    have w := (g.left.grab_len t.left).trans
      ((t.close.len.sub g.bot.close.len).trans (g.right.grab_len t.right).symm)
    exact le_antisymm (M.pos.le_const_iff.mp w.le) (M.pos.le_const_iff.mp w.ge)

end Rig

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
