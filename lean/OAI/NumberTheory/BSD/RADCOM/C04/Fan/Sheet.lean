module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map

/-!
# Maps respecting fans

Here we work on full object intervals. A map need only send packets
*into* the corresponding packets of a second fan. Because partitions
of the two fans give complementary pairs, we get exact formulas:

* direct/inverse image sends stable cuts to stable cuts;
* direct image of a packet: intersect corresponding packet with image.
  More generally direct image of (stable cut ∩ packet) = image of the
  stable cut intersect corresponding packet;
* dually for inverse image;
* similarly packet meets, and rectangles for a family.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {Λ ι : Type*} {C : Sheet} {X Y : C.Ob} {f : C.Arr}
variable {u v x y x' y' : C.Cut}

/-- A map of split objects. -/
structure SplitMap (X Y : C.Ob) (f : C.Arr) (x y x' y' : C.Cut) : Prop where
  typed : f :ₒ X ⟶ Y
  source : IsComplOn ⊥ X.full x y
  target : IsComplOn ⊥ Y.full x' y'
  left : f.map x ≤ x'
  right : f.map y ≤ y'

/-- A map of objects equipped with a fan. -/
structure FanMap (X Y : C.Ob) (f : C.Arr) (a : ℝ) (P Q : Λ → ℝ → C.Cut) : Prop where
  typed : f :ₒ X ⟶ Y
  source : IsFan ⊥ X.full a P
  target : IsFan ⊥ Y.full a Q
  map_le (g t) : f.map (P g t) ≤ Q g t

/-- A map of objects equipped with compatible fan families. -/
structure FanFamMap (X Y : C.Ob) (f : C.Arr) (s : Set ι) (a : ι → ℝ)
    (P Q : ι → Λ → ℝ → C.Cut) : Prop where
  typed : f :ₒ X ⟶ Y
  source : IsFanFam ⊥ X.full s a P
  target : IsFanFam ⊥ Y.full s a Q
  map_le {i} : i ∈ s → ∀ g t, f.map (P i g t) ≤ Q i g t

namespace IsComplOn

variable (h : IsComplOn ⊥ X.full x y)
include h

theorem disjoint : Disjoint x y :=
  disjoint_iff.mpr h.inf

theorem project : (X.project x y).ProjOn X x :=
  Ob.projOn_project h.disjoint h.sup

theorem ker_project : (X.project x y).ker = y :=
  Ob.ker_project h.disjoint h.sup

theorem project_map_le_iff (hu : u ≤ X.full) :
    (X.project x y).map u ≤ u ↔ SplitsAt x y u := by
  rw [h.project.stable_iff hu, h.project.im, h.ker_project]
  exact ⟨fun he => h.splits ⟨bot_le, hu⟩ he.ge, SplitsAt.sup⟩

end IsComplOn

namespace SplitMap

variable (h : SplitMap X Y f x y x' y')
include h

theorem project :
    f ⊚ X.project x y = Y.project x' y' ⊚ f := by
  rw [h.source.project.intertwine_iff h.target.project.toProj h.typed,
    h.source.project.im, h.target.project.im, h.source.ker_project, h.target.ker_project]
  exact ⟨h.left, h.right⟩

theorem symm : SplitMap X Y f y x y' x' :=
  ⟨h.typed, h.source.symm, h.target.symm, h.right, h.left⟩

theorem map_inf (hu : SplitsAt x y u) :
    f.map (u ⊓ x) = f.map u ⊓ x' := by
  have hd : f.map (u ⊓ y) ⊓ x' = ⊥ :=
    bot_unique ((inf_le_inf ((f.map_mono inf_le_right).trans h.right) le_rfl).trans
      h.target.symm.inf.le)
  have he := congrArg f.map hu.sup
  rw [f.map_sup] at he
  rw [← he, sup_inf_assoc_of_le _ ((f.map_mono inf_le_right).trans h.left), hd, sup_bot_eq]

theorem map_splits (hu : SplitsAt x y u) :
    SplitsAt x' y' (f.map u) := by
  apply SplitsAt.mk' (h.target.inf.le.trans bot_le)
  rw [← h.map_inf hu, ← h.symm.map_inf hu.symm, ← f.map_sup, hu.sup]

theorem map :
    f.map x = f.im ⊓ x' := by
  simpa only [inf_eq_right.mpr h.source.left.2, Arr.map_full h.typed.src] using
    h.map_inf h.source.splits_hi

theorem le_comap_sup (v : C.Cut) : x ≤ f.comap (v ⊔ x') := by
  rw [← Arr.map_le_iff_le_comap (h.typed.src ▸ h.source.left.2)]
  exact h.left.trans le_sup_right

theorem comap_sup (hv : SplitsAt x' y' v) :
    f.comap (v ⊔ x') = f.comap v ⊔ x := by
  have hd : f.comap (v ⊔ x') ≤ f.comap (v ⊔ y') ⊔ x :=
    (h.typed.src ▸ f.comap_le_full _ : f.comap (v ⊔ x') ≤ X.full).trans <|
      h.source.symm.sup.ge.trans (sup_le_sup (h.symm.le_comap_sup _) le_rfl)
  have he := congrArg f.comap hv.inf
  rw [f.comap_inf] at he
  rw [← he, inf_sup_assoc_of_le _ (h.le_comap_sup v), inf_eq_left.mpr hd]

theorem comap_splits (hv : SplitsAt x' y' v) :
    SplitsAt x y (f.comap v) := by
  have hb : f.comap v ≤ x ⊔ y := by rw [h.source.sup, ← h.typed.src]; exact f.comap_le_full _
  have he : f.comap v = (f.comap v ⊔ x) ⊓ (f.comap v ⊔ y) := by
    rw [← h.comap_sup hv, ← h.symm.comap_sup hv.symm, ← f.comap_inf, hv.inf]
  rw [he]
  exact (SplitsAt.of_left_le le_sup_right (sup_le hb le_sup_left)).meet
    (SplitsAt.of_right_le le_sup_right (sup_le hb le_sup_right))

theorem comap :
    f.comap x' = f.ker ⊔ x := by
  simpa only [bot_sup_eq, Arr.comap_bot] using h.comap_sup h.target.splits_lo

end SplitMap

namespace FanMap

variable {a : ℝ} {P Q : Λ → ℝ → C.Cut} (h : FanMap X Y f a P Q)
include h

theorem map_packetMeet_le (s d) :
    f.map (packetMeet X.full P s d) ≤ packetMeet Y.full Q s d :=
  le_packetMeet (h.typed.tgt ▸ f.map_le_full _) fun _ hi =>
    (f.map_mono (packetMeet_le _ _ _ hi)).trans (h.map_le ..)

theorem splitMap {s t : Finset Λ} {d e : Λ → ℝ} (hdj : Disjoint s t)
    (hd : ∀ i ∈ s, 0 ≤ d i) (he : ∀ i ∈ t, 0 ≤ e i)
    (htot : s.sum d + t.sum e = a) :
    SplitMap X Y f (packetMeet X.full P s d) (packetMeet X.full P t e)
      (packetMeet Y.full Q s d) (packetMeet Y.full Q t e) :=
  ⟨h.typed, h.source.compl (.mk hdj hd he htot), h.target.compl (.mk hdj hd he htot),
    h.map_packetMeet_le .., h.map_packetMeet_le ..⟩

theorem map_stable (hu : FanStable ⊥ X.full a P u) :
    FanStable ⊥ Y.full a Q (f.map u) := by
  refine ⟨⟨bot_le, h.typed.tgt ▸ f.map_le_full _⟩, ?_⟩
  rintro x y ⟨_, _, _, _, hj, hd, he, ht, rfl, rfl⟩
  exact (h.splitMap hj hd he ht).map_splits (hu.splits (.mk hj hd he ht))

theorem comap_stable (hv : FanStable ⊥ Y.full a Q v) :
    FanStable ⊥ X.full a P (f.comap v) := by
  refine ⟨⟨bot_le, h.typed.src ▸ f.comap_le_full _⟩, ?_⟩
  rintro x y ⟨_, _, _, _, hj, hd, he, ht, rfl, rfl⟩
  exact (h.splitMap hj hd he ht).comap_splits (hv.splits (.mk hj hd he ht))

theorem im_stable : FanStable ⊥ Y.full a Q f.im :=
  Arr.map_full h.typed.src ▸ h.map_stable h.source.stable_hi

theorem ker_stable : FanStable ⊥ X.full a P f.ker :=
  h.comap_stable h.target.stable_lo

section Packet

variable [Nontrivial Λ]

theorem exists_splitMap (i b) :
    ∃ y z, SplitMap X Y f (P i b) y (Q i b) z ∧
      FanPair X.full a P (P i b) y ∧ FanPair Y.full a Q (Q i b) z := by
  obtain ⟨j,hne⟩ := exists_ne i
  rw [← h.source.clip i b, ← h.target.clip i b]
  have h1 := le_min (le_max_right b 0) h.source.pos.le
  have h2 := sub_nonneg.mpr (min_le_right (max b 0) a)
  have hp := h.source.pair_two hne.symm h1 h2 (add_sub_cancel ..)
  have hq := h.target.pair_two hne.symm h1 h2 (add_sub_cancel ..)
  exact ⟨_, _, ⟨h.typed, h.source.compl hp, h.target.compl hq, h.map_le .., h.map_le ..⟩,
    hp, hq⟩

theorem map_inf (hu : FanStable ⊥ X.full a P u) (i b) :
    f.map (u ⊓ P i b) = f.map u ⊓ Q i b := by
  obtain ⟨_, _, hs, hp, _⟩ := h.exists_splitMap i b
  exact hs.map_inf (hu.splits hp)

theorem comap_sup (hv : FanStable ⊥ Y.full a Q v) (i b) :
    f.comap (v ⊔ Q i b) = f.comap v ⊔ P i b := by
  obtain ⟨_, _, hs, _, hq⟩ := h.exists_splitMap i b
  exact hs.comap_sup (hv.splits hq)

theorem map (i b) :
    f.map (P i b) = f.im ⊓ Q i b := by
  obtain ⟨_, _, hs, _, _⟩ := h.exists_splitMap i b
  exact hs.map

theorem comap (i b) :
    f.comap (Q i b) = f.ker ⊔ P i b := by
  obtain ⟨_, _, hs, _, _⟩ := h.exists_splitMap i b
  exact hs.comap

theorem map_of_epi (he : f.Epi) (i b) :
    f.map (P i b) = Q i b := by
  rw [h.map, show f.im = Y.full by rw [← h.typed.tgt]; exact he,
    inf_eq_right.mpr (h.target.le_hi ..)]

theorem comap_of_mono (hm : f.Mono) (i b) :
    f.comap (Q i b) = P i b := by
  rw [h.comap, show f.ker = ⊥ from hm, bot_sup_eq]

end Packet

section Meet

variable [Infinite Λ]

theorem exists_splitMap_packetMeet (s d) :
    ∃ y z, SplitMap X Y f (packetMeet X.full P s d) y (packetMeet Y.full Q s d) z ∧
      FanPair X.full a P (packetMeet X.full P s d) y ∧
      FanPair Y.full a Q (packetMeet Y.full Q s d) z := by
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset s
  have hp := h.source.pair_packetMeet d hi
  have hq := h.target.pair_packetMeet d hi
  exact ⟨_, _, ⟨h.typed, h.source.compl hp, h.target.compl hq, h.map_packetMeet_le ..,
    h.map_le ..⟩, hp, hq⟩

theorem map_inf_packetMeet (hu : FanStable ⊥ X.full a P u) (s d) :
    f.map (u ⊓ packetMeet X.full P s d) = f.map u ⊓ packetMeet Y.full Q s d := by
  obtain ⟨_, _, hs, hp, _⟩ := h.exists_splitMap_packetMeet s d
  exact hs.map_inf (hu.splits hp)

theorem comap_sup_packetMeet (hv : FanStable ⊥ Y.full a Q v) (s d) :
    f.comap (v ⊔ packetMeet Y.full Q s d) = f.comap v ⊔ packetMeet X.full P s d := by
  obtain ⟨_, _, hs, _, hq⟩ := h.exists_splitMap_packetMeet s d
  exact hs.comap_sup (hv.splits hq)

theorem map_packetMeet (s d) :
    f.map (packetMeet X.full P s d) = f.im ⊓ packetMeet Y.full Q s d := by
  obtain ⟨_, _, hs, _, _⟩ := h.exists_splitMap_packetMeet s d
  exact hs.map

theorem comap_packetMeet (s d) :
    f.comap (packetMeet Y.full Q s d) = f.ker ⊔ packetMeet X.full P s d := by
  obtain ⟨_, _, hs, _, _⟩ := h.exists_splitMap_packetMeet s d
  exact hs.comap

end Meet
end FanMap

namespace FanFamMap

variable {s : Set ι} {a : ι → ℝ} {P Q : ι → Λ → ℝ → C.Cut}
  (h : FanFamMap X Y f s a P Q) {S : Finset ι}
include h

theorem fan {i} (hi : i ∈ s) :
    FanMap X Y f (a i) (P i) (Q i) :=
  ⟨h.typed, h.source.fan hi, h.target.fan hi, h.map_le hi⟩

theorem subset {s' : Set ι} (hs : s' ⊆ s) :
    FanFamMap X Y f s' a P Q :=
  ⟨h.typed, h.source.subset hs, h.target.subset hs, fun hi => h.map_le (hs hi)⟩

theorem map_stable (hu : FamStable ⊥ X.full s a P u) :
    FamStable ⊥ Y.full s a Q (f.map u) :=
  ⟨⟨bot_le, h.typed.tgt ▸ f.map_le_full _⟩,
    fun hi => (h.fan hi).map_stable (hu.stable hi)⟩

theorem comap_stable (hv : FamStable ⊥ Y.full s a Q v) :
    FamStable ⊥ X.full s a P (f.comap v) :=
  ⟨⟨bot_le, h.typed.src ▸ f.comap_le_full _⟩,
    fun hi => (h.fan hi).comap_stable (hv.stable hi)⟩

theorem im_stable : FamStable ⊥ Y.full s a Q f.im :=
  Arr.map_full h.typed.src ▸ h.map_stable h.source.stable_hi

theorem ker_stable : FamStable ⊥ X.full s a P f.ker :=
  h.comap_stable h.target.stable_lo

variable [Nontrivial Λ]

theorem map_inf_packetRect (hu : FamStable ⊥ X.full s a P u) (hs : ↑S ⊆ s) (g d) :
    f.map (u ⊓ packetRect ⊥ P S g d) = f.map u ⊓ packetRect ⊥ Q S g d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hn ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    have hi := hs.1
    have hp := h.source.packetRect_stable hi (h.source.stable_lo.stable hi) hs.2 hn g d
    have hq := h.target.packetRect_stable hi (h.target.stable_lo.stable hi) hs.2 hn g d
    rw [packetRect_insert, packetRect_insert, sup_comm (P ..), sup_comm (Q ..),
      (h.source.fan hi).inf_sup_left (hu.stable hi) hp,
      (h.target.fan hi).inf_sup_left ((h.map_stable hu).stable hi) hq,
      f.map_sup, (h.fan hi).map_inf (hu.stable hi), ih hs.2]

theorem comap_packetRect_base (hv : FamStable ⊥ Y.full s a Q v) (hs : ↑S ⊆ s) (g d) :
    f.comap (packetRect v Q S g d) = packetRect (f.comap v) P S g d := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i S hn ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    have hi := hs.1
    have hq := h.target.packetRect_stable hi (hv.stable hi) hs.2 hn g d
    rw [packetRect_insert, packetRect_insert, sup_comm (Q ..), sup_comm (P ..),
      (h.fan hi).comap_sup hq, ih hs.2]

theorem comap_sup_packetRect (hv : FamStable ⊥ Y.full s a Q v) (hs : ↑S ⊆ s) (g d) :
    f.comap (v ⊔ packetRect ⊥ Q S g d) = f.comap v ⊔ packetRect ⊥ P S g d := by
  rw [← packetRect_base bot_le, ← packetRect_base bot_le]
  exact h.comap_packetRect_base hv hs g d

theorem map_packetRect (hs : ↑S ⊆ s) (g d) :
    f.map (packetRect ⊥ P S g d) = f.im ⊓ packetRect ⊥ Q S g d := by
  have hh := h.map_inf_packetRect h.source.stable_hi hs g d
  rw [inf_eq_right.mpr (h.source.packetRect_le_hi bot_le hs ..),
    Arr.map_full h.typed.src] at hh
  exact hh

theorem comap_packetRect (hs : ↑S ⊆ s) (g d) :
    f.comap (packetRect ⊥ Q S g d) = f.ker ⊔ packetRect ⊥ P S g d := by
  simpa only [bot_sup_eq, Arr.comap_bot] using
    h.comap_sup_packetRect h.target.stable_lo hs g d

end FanFamMap

namespace Sheet.Arr

theorem On.lat_map (h : f :ₒ X ⟶ Y) :
    LatMapOn f.ker X.full ⊥ f.im f.map where
  lo := f.map_ker
  hi := Arr.map_full h.src
  sup _ _ := f.map_sup ..
  inf _ hx := Arr.map_inf hx.1 _

theorem On.lat_comap (h : f :ₒ X ⟶ Y) :
    LatMapOn ⊥ f.im f.ker X.full f.comap where
  lo := f.comap_bot
  hi := by rw [f.comap_im, h.src]
  sup _ hx := Arr.comap_sup hx.2 _
  inf _ _ := f.comap_inf ..

theorem On.epi_lat_map (h : f :ₒ X ⟶ Y) (he : f.Epi) :
    LatMapOn f.ker X.full ⊥ Y.full f.map := by
  simpa only [show f.im = f.tgt.full from he, h.tgt] using h.lat_map

theorem On.mono_lat_comap (h : f :ₒ X ⟶ Y) (hm : f.Mono) :
    LatMapOn ⊥ f.im ⊥ X.full f.comap := by
  simpa only [show f.ker = ⊥ from hm] using h.lat_comap

private theorem map_ok (he : f.map x = y) : f.map (f.ker ⊔ x) = y := by
  rw [f.map_sup, f.map_ker, bot_sup_eq, he]

private theorem comap_ok (he : f.comap x = y) : f.comap (f.im ⊓ x) = y := by
  rw [f.comap_inf, f.comap_im, inf_eq_right.mpr (f.comap_le_full _), he]

end Sheet.Arr

namespace IsFan

variable {a : ℝ} {P Q : Λ → ℝ → C.Cut}

theorem map_epi (h : IsFan ⊥ X.full a P) (t : f :ₒ X ⟶ Y) (he : f.Epi)
    (hs : FanStable ⊥ X.full a P f.ker) (hp : ∀ g b, f.map (P g b) = Q g b) :
    IsFan ⊥ Y.full a Q :=
  (h.upper hs).map (t.epi_lat_map he) fun g b => Arr.map_ok (hp g b)

theorem comap_mono (h : IsFan ⊥ Y.full a Q) (t : f :ₒ X ⟶ Y) (hm : f.Mono)
    (hs : FanStable ⊥ Y.full a Q f.im) (hp : ∀ g b, f.comap (Q g b) = P g b) :
    IsFan ⊥ X.full a P :=
  (h.lower hs).map (t.mono_lat_comap hm) fun g b => Arr.comap_ok (hp g b)

end IsFan

namespace IsFanFam

variable {s : Set ι} {a : ι → ℝ} {P Q : ι → Λ → ℝ → C.Cut}

theorem map_epi (h : IsFanFam ⊥ X.full s a P) (t : f :ₒ X ⟶ Y) (he : f.Epi)
    (hs : FamStable ⊥ X.full s a P f.ker)
    (hp : ∀ i ∈ s, ∀ g b, f.map (P i g b) = Q i g b) :
    IsFanFam ⊥ Y.full s a Q :=
  (h.upper hs).map (t.epi_lat_map he) fun i hi g b => Arr.map_ok (hp i hi g b)

theorem comap_mono (h : IsFanFam ⊥ Y.full s a Q) (t : f :ₒ X ⟶ Y) (hm : f.Mono)
    (hs : FamStable ⊥ Y.full s a Q f.im)
    (hp : ∀ i ∈ s, ∀ g b, f.comap (Q i g b) = P i g b) :
    IsFanFam ⊥ X.full s a P :=
  (h.lower hs).map (t.mono_lat_comap hm) fun i hi g b => Arr.comap_ok (hp i hi g b)

/-- Shortening with one exceptional axis. On that axis we are given exact
preimage of one packet (here, `v` can be any stable extra term at target, e.g.
bottom). No condition on other packets there. On remaining axes simple packet
preservation suffices as long as spans are unchanged. -/
theorem comap_packetRect_shorten [Nontrivial Λ]
    (h : IsFanFam ⊥ Y.full s a Q) (i : ι)
    (hm : ∀ j ∈ s, j ≠ i → FanMap X Y f (a j) (P j) (Q j))
    (hv : FamStable ⊥ Y.full s a Q v)
    (hu : f.comap v = u)
    {g : ι → Λ} {d : ι → ℝ} {S : Finset ι} (hs : ↑S ⊆ s)
    (he : i ∈ S → f.comap (v ⊔ Q i (g i) (d i)) = u ⊔ P i (g i) (d i)) :
    f.comap (packetRect v Q S g d) = packetRect u P S g d := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hsmall : S ⊆ {i}
    · rcases Finset.subset_singleton_iff.mp hsmall with rfl|rfl
      · exact hu
      · rw [packetRect_singleton, packetRect_singleton, sup_comm (P ..), sup_comm (Q ..)]
        exact he (Finset.mem_singleton_self i)
    obtain ⟨j, hj, ne⟩ := Finset.not_subset.mp hsmall
    have ht := Finset.erase_ssubset hj
    have hts : (S.erase j : Set ι) ⊆ s := fun _ hh => hs (ht.1 hh)
    have hh := h.packetRect_stable (hs hj) (hv.stable (hs hj)) hts (S.notMem_erase j) g d
    rw [← Finset.insert_erase hj, packetRect_insert, packetRect_insert,
      sup_comm (Q ..), sup_comm (P ..),
      (hm j (hs hj) (mt Finset.mem_singleton.mpr ne)).comap_sup hh,
      ih _ ht hts (fun hi => he (ht.1 hi))]

end IsFanFam
end OAI.NumberTheory.BSD.RADCOM
