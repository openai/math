module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Merit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Guard
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Forest
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools

/-!
# Uniform timer torsion exponent after forest cuts

* At an unpaid axis the timer acts injectively.
* At a marked axis: cover the mark by timer and unary away from the timer.
* Propagate boundedness backward along edges: kernels of increases
  by timers on the endpoints are cofinal, by the mutual guards.

After same-edge cuts this also works by diversion, if monic and guarded
by some unary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Local DC Function

section Relay

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {L : Set D}

private theorem annihilate {a b : D} {S : Set D}
    (ma : F.Monic S a) (gb : F.Guard (insert a S) b)
    (sub : S ⊆ L) {d : D} (z : F.slot L d)
    (ha : (F.up L (le_add_of_nonneg_right ma.nonneg)).f z = 0) :
    (F.up L (le_add_of_nonneg_right gb.nonneg)).f z = 0 := by
  have h : d + a + (b - a) ≤ d + b := by rw [add_assoc, add_sub_cancel]
  rw [← ((ma.relay_ok gb).cut sub).pre
    (le_add_of_nonneg_right ma.nonneg) h le_rfl]
  simp [ha]

end Relay
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R]
  {F : Fabric R (Paint K)} {L : Set (Paint K)} {p : ℕ} [Fact p.Prime]
  {t : Bed (Pole K) (Seam K) ℝ}

private theorem cover_tick (a : Pole K) :
    ∃ r, 0 ≤ r ∧ ∃ c, a ≤ Pole.pin K (Spot.tick (⊤ : Spot p) r) + c ∧
      ∀ b, 0 ≤ b → Pole.pin K (Spot.tick (⊤ : Spot p) b) ⊓ c = 0 := by
  obtain ⟨M, hM⟩ := Pin.bdd a.1
  let r := max M 0 / Real.log p
  have hp : 0 < Real.log p := Ray.logFact.out
  let T : ℝ → Pole K := fun r => Pole.pin K (Spot.tick (⊤ : Spot p) r)
  refine ⟨r, div_nonneg (le_max_right ..) hp.le, (a - T r) ⊔ 0,
    (sub_le_iff_le_add'.mp le_sup_left), ?_⟩
  intro b hb
  have ht := map_nonneg (Spot.tick (⊤ : Spot p)) hb
  refine Prod.ext (Voice.ext fun x => ?_) (inf_eq_left.mpr le_sup_right)
  change Spot.tick _ b x ⊓ ((a.1 x - Spot.tick _ r x) ⊔ 0) = 0
  by_cases hx : x ∈ Spot.zone (⊤ : Spot p)
  · have ha : a.1 x ≤ Spot.tick (⊤ : Spot p) r x := by
      rw [Spot.tick_on hx]
      change _ ≤ max M 0 / Real.log p * Real.log p
      rw [div_mul_cancel₀ _ hp.ne']
      exact ((le_abs_self _).trans (hM x)).trans (le_max_left ..)
    rw [sup_eq_right.mpr (sub_nonpos.mpr ha)]
    exact inf_eq_right.mpr (ht x)
  · rw [Spot.tick_off hx b, inf_eq_left.mpr le_sup_right]

private theorem change_timer (loom : F.Loom t (shortRoad K))
    (h : F.Cotuned p) {i j : ℕ} (ne : i ≠ j)
    {e : Seam K} (he : 0 ≤ e) (hc : HasCompactSupport e)
    (mem : seam i j e ∈ L)
    (bound : F.PinBounded (timer p (tack K j)) L) :
    F.PinBounded (timer p (tack K i)) L := by
  obtain ⟨a, hr⟩ := bound
  obtain ⟨b, hb, gb⟩ := h ne.symm (turn_nonneg.mpr he) (Seam.compact_flip hc) a hr.nonneg
  rw [seam_turn] at gb
  have tree : LoomTree (P := Pole K) (shortRoad K) {i, j} {seam i j e} :=
    LoomTree.edge ne he hc (Seam.compact_flip hc)
  have mon (x) {a : ℝ} (ha : 0 ≤ a) :
      F.Monic {seam i j e} (timer p (tack K x) a) :=
    tree.monic_mark loom x (mark_nonneg.mp (map_nonneg (timer p (tack K x)) ha))
  refine ⟨b, hb, ?_⟩
  intro d c hc' z hz
  obtain ⟨v, hv, gv⟩ := h ne he hc c hc'
  have sub := Set.singleton_subset_iff.mpr mem
  exact annihilate (mon j hr.nonneg) gb sub z (hr.dies v hv _ (annihilate (mon i hc') gv sub z hz))

private theorem paid_aux (loom : F.Loom t (shortRoad K))
    (h : F.Cotuned p) (hs : Forest (shortRoad K) L)
    {l : Route (Pole K) (Seam K)} (hl : l.Legal (shortRoad K))
    (sub : l.cuts ⊆ L)
    (roots : ∀ x ∈ l.used, x ∉ l.pay → F.PinBounded (timer p (tack K x)) L) :
    ∀ x ∈ l.pay, F.PinBounded (timer p (tack K x)) L := by
  induction l with
  | nil => simp
  | cons c l ih =>
    obtain ⟨hc, hfresh, hl⟩ := hl
    have hi := ih hl ((Set.subset_insert ..).trans sub) (fun x hx hx' =>
      roots x (Finset.mem_union_right _ hx)
        (Finset.mem_insert.not.mpr (not_or.mpr ⟨fun e => hfresh (e ▸ hx), hx'⟩)))
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · have mem := sub (Set.mem_insert ..)
      cases c with
      | tag i a =>
        obtain ⟨r, hr, c, hc', hc''⟩ := cover_tick (p := p) a
        apply PinBounded.of_crt hs.finite (loom.reg hs)
          (F.guard_mem mem (mark_nonneg.mpr hc)) hr (c := mark i c)
        · exact (mark_le_mark.mpr hc').trans (map_add _ _ _).le
        · exact fun b hb => loom.covered i (hc'' b hb)
      | edge i j e =>
        apply change_timer loom h hc.1 hc.2.1 hc.2.2 mem
        by_cases hp : j ∈ l.pay
        · exact hi j hp
        · exact roots j (by simp) (by simp [hp, hc.1.symm])
    · exact hi x hx

theorem Cotuned.bounded (h : F.Cotuned p) (loom : F.Loom t (shortRoad K))
    (hs : Forest (shortRoad K) L) (x : ℕ) :
    F.PinBounded (timer p (tack K x)) L := by
  obtain ⟨l, hl, rfl⟩ := hs
  have roots (x : ℕ) (hx : x ∉ l.pay) : F.PinBounded (timer p (tack K x)) l.cuts :=
    PinBounded.of_monic fun _ ha =>
      (loom.woods.pinOpen (fun _ => ⟨_, rfl⟩) hl hx).monic (Set.Subset.refl _) ha
  by_cases hx : x ∈ l.pay
  · exact paid_aux loom h ⟨l, hl, rfl⟩ hl (Set.Subset.refl _) (fun i _ => roots i) x hx
  · exact roots x hx

theorem Probe.OK.traces {G : Fabric R (Paint K)} {x : ℕ} {b : ℝ}
    {w : F.Probe G (timer p (tack K x)) b} (s : w.OK)
    (loom : F.Loom t (shortRoad K)) (h : F.Cotuned p) : F.Traces G where
  monic ha hm := s.monic_singleton ha hm
  crt := s.crt
  forest f := s.guard (h.bounded loom f x)
  split := by
    intro i j e ne he hc b hm k a hg _ q
    apply s.guard _ q
    rw [Set.pair_comm] at hg ⊢
    have tree : LoomTree (P := Pole K) (shortRoad K) {i, j} {seam i j e} :=
      LoomTree.edge ne he hc (Seam.compact_flip hc)
    have ha := mark_nonneg.mp hg.nonneg
    exact PinBounded.divert (tree.monic_mark loom k ha) hg hm
      (h.bounded loom (tree.forest_insert_mark k ha) x)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
