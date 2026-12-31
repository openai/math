module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Lite
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Day
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Axle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.GleamCap
import OAI.NumberTheory.Langlands.BlochKato.TP.Lantern

/-!
# pp interpolation on an edge

The hem budget can be spent on a timer once; this is enough for
interpolation on leg because Nat level one is enough.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday

open Local Studio Function
open scoped DC LiftChain Tower

section

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {p : ℕ} [Fact p.Prime]
  {K : Set D} {d : D} {a : ℝ} {f : Light p}

local notation:max "Γ" v:arg => DC.Hom.cycles v 0

private lemma interpolate_one {F : Fabric R D} {e : ℝ →+o D} {l : Local.Lit p F e}
    (spd : l.Speed) (reg : F.RadReg e K) (fast : f.Fast a)
    (kill : (p : DC.End (F.cap [e] K d))^1 = 0)
    (van : (F.slot K (d - e a)).Van 1)
    (z) :
    ∃ v w, Γ (F.slotCap [e] K d) v + Γ (l.capOne K d f) w = z := by
  have ha := fast.nonneg
  let ev := F.capEval [e] K d a ha
  obtain ⟨v, hv⟩ := (((reg.monic ha).short d).ses_cycles 0 van).surj (Γ ev z)
  let u := z - Γ (F.slotCap [e] K d) v
  have zero : (F.capEval [e] K d a ha).f u = 0 := by
    change (F.capEval [e] K d a ha).f (z.1 - (F.slotCap [e] K d).f v) = _
    rw [map_sub, F.capEval_slot]
    exact sub_eq_zero.mpr (congrArg Subtype.val hv.symm)

  suffices ∃ w, Γ (l.capOne K d f) w = u by
    obtain ⟨w, hw⟩ := this
    exact ⟨v, w, eq_sub_iff_add_eq'.mp hw⟩
  have seen : F.CapSeen e [e] K d := F.capSeen_of_mem (by simp)
  have r : ∀ t, 0 ≤ t → F.RadReg e (panes [] K t) := fun _ _ => reg
  refine Local.Lit.Speed.cycle_lift (l.capOne K d f) (spd.red_injective r seen fast.ne kill) _ _ ?_
  refine spd.fast_image r seen fast kill u ?_
  rw [Nat.cast_one, one_mul,
    F.capRes_eq [e] (Set.subset_insert _ K) ha (Fabric.To.refl ..), zero,
    map_zero, map_zero]

private lemma span_lift {A B : LiftChain R} {p : ℕ}
    (f : A ⟶l B) (g : B ⟶l B)
    (af : A.Flat p) (bf : B.Flat p) (av : (A.X 1).Van 1) (bv : (B.X 1).Van 1)
    (base : ∀ z, ∃ v w, Γ (f.f 1) v + Γ (g.f 1) w = z)
    (m z) :
    ∃ v w, Γ (f.f m) v + Γ (g.f m) w = z := by
  let h := (f.cycles 0).comp (Tower.fst _ _) + (g.cycles 0).comp (Tower.snd _ _)
  have one : Surjective (h.f 1) := by
    intro z
    obtain ⟨v, w, e⟩ := base z
    exact ⟨(v, w), e⟩
  have a := LiftChain.Flat.cycles_flat af 0 av
  have b := LiftChain.Flat.cycles_flat bf 0 bv
  obtain ⟨⟨v, w⟩, e⟩ := h.surjective_of_one (a.prod b) b.budget one m z
  exact ⟨v, w, e⟩

variable {X : Warp R D} {ι : Type} {n : ι → Pin →+o D} (g : Gleam p X n) (i : ι)
local notation "e" => timer p (n i)

/-- Interpolate any capped section modulo an operator of controlled fast cost. -/
private lemma interpolate
    (h : X.Flat p) (fast : f.Fast a) (reg : (X.F 1).RadReg e K)
    (sf : (X.slot K d).Flat p) (cf : (X.cap [e] K d).Flat p)
    (sv : ((X.F 1).slot K d).Van 1) (cv : ((X.F 1).cap [e] K d).Van 1)
    (van : ((X.F 1).slot K (d - e a)).Van 1)
    (m z) :
    ∃ v w, Γ ((X.F m).slotCap [e] K d) v + Γ ((g.lit m i).capOne K d f) w = z :=
  span_lift (X.slotCap [e] K d) (g.capOne i K d f) sf cf sv cv
    (interpolate_one ((g.clock 1).speed i) reg fast (h.cap_kills (RingHom.id _)) van) m z

end

variable {R : Type} [Ring R]

/-- Unit-degree cap vanishing by the pane criterion. -/
private lemma vanish
    {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {F : Fabric R D} {J : Set D} {d : D} {e : ℝ →+o D}
    (reg : F.RadReg e J)
    (van : ∀ s t, 0 ≤ s → 0 ≤ t → (F.slot (insert (e t) J) (d - e s)).Van 1) :
    (F.cap [e] J d).Van 1 := by
  refine F.van_cap _ _ _ _ ?_ ?_
  · intro t ht
    simpa only [map_zero, sub_zero] using! van 0 t le_rfl ht
  intro s t hs st
  have hp := map_nonneg e hs
  have ht := map_nonneg e (hs.trans st)
  have hu := map_nonneg e (sub_nonneg.mpr st)
  have eq : d - e s - e (t-s) = d - e t := by
    rw [map_sub, sub_sub, add_sub_cancel]
  have g := F.insertTo J hu ht (sub_le_self d hp) eq.le
  have h := F.shortenTo e J d hs st
  have ses := DC.Short.ofSES (f := g.map) (g := h.map) ⟨
    (reg.monic hs).insert_injective hu ht (sub_add_cancel _ _) eq.ge g,
    F.exact_segment hp rfl (Set.subset_insert ..) g h,
    h.same_surj⟩
  exact (ses.ses_cycles 0 (van _ _ hs (sub_nonneg.mpr st))).surj

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {q : Floor K} {p : ℕ} [Fact p.Prime]
  {A : Fabric R (Paint K)}
  {x y : ℕ} {E : Seam K} {d : Paint K}

local notation "T" => timer p (tack K x)
local notation "b" => (seam x y E : Paint K)

lemma tree (ne : x ≠ y) (nn : 0 ≤ E) (cpt : HasCompactSupport E) :
    LoomTree (shortRoad K) {x,y} ({b}) :=
  LoomTree.edge ne nn cpt (Seam.compact_flip cpt)

private lemma van_lit (w : Woven q 0 A) (lit : D1.Lit q 0 y d) :
    (A.slot ∅ d).AtMost 1 :=
  (LoomTree.nil y).upper w.boost w.ok (Skirts.unary lit.rect) {y}
    (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    (fun i _ hi => lit.hot i (by simpa using hi))

private lemma van_pp (w : Woven q 0 A) (nn : 0 ≤ E)
    (lit : D1.Lit q 0 y d)
    (bake : Bake q 0 (d + b)) :
    (A.slot {b} (d + b)).Van 1 :=
  pure_pp w (seam_nonneg nn) (van_lit w lit) bake 1 (by decide)

private lemma van_shift (w : Woven q 0 A) (nn : 0 ≤ E)
    {r : ℝ} (lit : D1.Lit q (hem x r) y d)
    (bake : Bake q (hem x r) (d + b)) (P : Pole K) (cost : Pole.width P ≤ r) :
    (A.slot {b} (d + b - mark x P)).Van 1 := by
  have hle (i) : Finsupp.single x (Pole.width P) i ≤ hem x r i := by
    rcases eq_or_ne i x with rfl|h
    · simpa using cost
    · simp [h]
  rw [add_sub_right_comm]
  refine van_pp w nn (y := y) ⟨by simp [lit.rect], ?_⟩ ?_
  · intro i ne
    rw [Floor.w_sub_mark]
    exact sub_nonneg.mpr ((hle i).trans (lit.hot i ne))
  · rw [← add_sub_right_comm]
    obtain ⟨t, ht, le⟩ := bake.ready
    refine ⟨⟨t, shift_tax ht (by simp), ?_⟩⟩
    intro i
    rw [Floor.w_sub_mark, Pi.zero_apply, zero_add, le_sub_iff_add_le']
    exact (add_le_add_left (hle i) _).trans (le i)

lemma radial {c : ℕ → ℝ} {I : Finset ℕ} {J : Set (Paint K)}
    (p : ℕ) [Fact p.Prime]
    (w : Woven q c A) (tr : LoomTree (shortRoad K) I J) (z : ℕ) :
    A.RadReg (timer p (tack K z)) J := by
  rw [Fabric.radReg_iff]
  intro t ht
  rw [timer_apply, tack_eq]
  exact tr.monic_mark w.toLoom _ ((Pole.pin_nonneg ..).mpr (map_nonneg _ ht))

private lemma seam_spindle
    (tr : LoomTree (shortRoad K) {x,y} {b})
    (t) (ht : 0 ≤ t) :
    Spindle (shortRoad K) {x,y} {x,y} (insert (T t) {b}) := by
  rw [timer_apply, tack_eq]
  exact tr.mark_at (by simp) ((Pole.pin_nonneg ..).mpr (map_nonneg _ ht))

private lemma van_pp_cap
    (w : Woven q 0 A) (ne : x ≠ y)
    (tr : LoomTree (shortRoad K) {x,y} {b}) (lit : D1.Lit q 0 y d) :
    (A.cap [T] {b} (d + b)).Van 1 := by
  refine vanish (radial p w tr x) ?_
  intro s t _ ht
  refine (seam_spindle tr t ht).upper w.boost w.ok ?_ ∅ (by simp) ?_ 1 (by decide)
  · exact ((Skirts.unary lit.rect).add (Skirts.of_seam _ (by simp))).sub (Skirts.unary rfl)
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [Floor.bed_rug, Floor.bed_w, timer_apply, tack_eq, Floor.w_sub_mark, q.w_seam _ ne]
    simpa [hi] using lit.hot i hi.2

local notation:max "Γ" v:arg => DC.Hom.cycles v 0

lemma interpolate_pp {X : Warp R (Paint K)} (g : Gleam p X (tack K))
    (h : X.Flat p) (w : ∀ m, Woven q 0 (X.F m))
    (ne : x ≠ y) (nn : 0 ≤ E) (cpt : HasCompactSupport E)
    {r : ℝ} (r0 : 0 ≤ r)
    (lit : D1.Lit q (hem x r) y d)
    (bake : Bake q (hem x r) (d + b))
    {a} {f : Light p} (fast : f.Fast a) (cost : a * Real.log p ≤ r)
    (m z) :
    ∃ v w', Γ ((X.F m).slotCap [T] {b} (d + b)) v +
      Γ ((g.lit m x).capOne {b} (d + b) f) w' = z := by
  have lit' : D1.Lit q 0 y d :=
    ⟨lit.rect, fun i h => (hem_nonneg x r0 i).trans (lit.hot i h)⟩
  have tr := tree ne nn cpt
  refine interpolate g x h fast (radial p (w 1) tr x)
    (h.slot (Set.finite_singleton _) (fun m => (w m).reg tr.forest) _)
    (h.cap (S := [T]) (Set.finite_singleton b)
      (fun m t ht => (w m).reg (seam_spindle tr t ht).forest) _)
    (van_pp (w 1) nn lit' (bake.mono (hem_nonneg x r0)))
    (van_pp_cap (w 1) ne tr lit') ?_ m z
  rw [timer_apply, tack_eq]
  apply van_shift (w 1) nn lit bake
  simpa only [Pole.width_pin, Spot.tick_top_width] using cost

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday
