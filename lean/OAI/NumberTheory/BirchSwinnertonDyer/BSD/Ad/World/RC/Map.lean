module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RC.Cabin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.EnergyBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Temperature
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

/-! Properties of recentering via exact swap. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CAT RS

/-! Caps API -/

variable {S : World} {X Y : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]

theorem caps_probe (S : World) {Q K : Type} [Finite Q] [AddCommGroup Q] [Finite K] [AddCommGroup K]
    (F : Flag X Q K) {t : ℝ} (ht : 0 ≤ t) :
    (F.e.symm ◂ₛ (S.beacon Q t ⊗ₛ S.beacon K 0)).Caps 0 t := by
  rw [← Sky.read_flag F ht]
  exact Sky.caps_read _ ht

def send (x : S.Sky X) (t : ℝ) : S.Flight X :=
  Classical.epsilon fun y => cool t x = both (S.beacon X 0) y

variable {t : ℝ} {x : S.Sky X}

theorem cool_eq (hx : x.Caps 0 t) : cool t x = both (S.beacon X 0) (send x t) :=
  Classical.epsilon_spec (factor hx).2

theorem send_eq {y : S.Flight X} (hy : cool t x = both (S.beacon X 0) y) : send x t = y := by
  apply ((tensor_both S X).isometry_right (S.beacon X 0)).injective
  rw [← hy]
  exact (Classical.epsilon_spec
    (show ∃ w, cool t x = both (S.beacon X 0) w from ⟨y,hy⟩)).symm

theorem dist_send {y : S.Sky X} (hx : x.Caps 0 t) (hy : y.Caps 0 t) :
    dist (send x t) (send y t) = dist x y := by
  rw [← dist_both_left (S.beacon X 0), ← cool_eq hx, ← cool_eq hy,
    ← dist_loadTop t x y]
  apply (fan S X).dist_flow_horo (topPair S X t) _ _ _ hx.le
  intro a _
  rw [← (Isometry.of_dist_eq (dist_loadTop t)).catMix,
    (factor (hx.mix hy a)).1, (factor hx).1]

section
variable {M : Type} [MetricSpace M] [Surface M] [GoodMetric M] [CompactSpace M] [ConnectedSpace M]
    {ι : Type} [Finite ι] [Nonempty ι] (H : Config M ι)

omit [AddCommGroup X] in
private theorem j_both [Nonempty X] (x : ι → S.Sky X) (y : ι → S.Flight X) :
    W.j H (fun i => both (x i) (y i)) = W.j H x + W.j H y := by
  unfold both Cabin base stack
  rw [Neb.j_rebase, Neb.j_perm, Neb.preserves_ten.j_eq (fun _ _ _ _ => Neb.dist_sq_ten ..)]
  rfl

theorem j_send {x : ι → S.Sky X} (hx : ∀ i, (x i).Caps 0 t) :
    W.j H (fun i => send (x i) t) ≤ W.j H x := by
  have h : W.j H (fun i => cool t (x i)) ≤ W.j H (fun i => loadTop t (x i)) :=
    (fan S X).j_flow_le H _ t
  simp only [cool_eq (hx _)] at h
  unfold loadTop fly at h
  rw [Neb.j_rebase, Neb.j_perm, j_both, j_both, W.j_const, W.j_const, add_zero, zero_add] at h
  exact h

end

theorem cool_beacon (S : World) (X : Type) [Finite X] [AddCommGroup X]
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cool t (S.beacon X s) = both (S.beacon X 0) (S.breeze X s) := by
  have hd := sub_nonneg.mpr hst
  have h : (fan S X).flow (loadTop t (S.beacon X s)) (t-s) = topPair S X s := by
    apply (fan S X).saturate_sq (topPair S X t) _ _ hd
    · rw [(factor (Sky.caps_beacon (S:=S) (X:=X) hs hst)).1, show topPair S X s = both _ _ from rfl,
        (pairing S X t).bus,
        Direction.zero_bus, add_zero]
      have he := (S.beacon X).neg.bus_flow_self (S.beacon X t) hd
      rw [flow_beacon S X t hd, sub_sub_cancel, Axis.neg_speed, speed_beacon_sq] at he
      rw [he, speed_sq, zero_sub]
    · rw [← load_anchor S X hs, speed_sq]
      unfold loadTop
      rw [(isometry_fly _ _).dist_eq, dist_both_left, dist_breeze_sq _ _ (hs.trans hst) hs]
  calc
    _ = (fan S X).flow (topPair S X s) s := by
      rw [cool, ← h, ← Direction.flow_add _ _ hd hs, sub_add_cancel]
    _ = _ := by rw [ray _ _ _ hs, sub_self]

/-! Change of both coordinates -/

private theorem base_relabel (S : World) (e : X ≃ Y) :
    e.prodCongr e ◂ₛ base S X = base S Y := by
  unfold base
  convert show _ = e ◂ₛ old (S.beacon X 0) ⊗ₛ e ◂ₛ (0 : S.Room X) from ?_ using 1
  · simp
  · dance; intros; rfl

def relabel (e : X ≃ Y) : Cabin S X → Cabin S Y :=
  fly _ (base_relabel S e)

theorem pic_relabel (e : X ≃ Y) (z : Cabin S X) :
    pic (relabel e z) = e.prodCongr e ◂ₛ pic z := pic_fly ..

theorem relabel_both (e : X ≃ Y) (x : S.Sky X) (y : S.Flight X) :
    relabel e (both x y) = both (e ◂ₛ x) (e ◂ₛ y) := by
  apply pic_ext
  rw [pic_relabel, pic_both, pic_both, old_perm, now_perm]
  dance; intros; rfl

theorem matches_relabel (S : World) (e : X ≃ Y) (t : ℝ) :
    (fan S X).Matches (fan S Y) (topPair S X t) (topPair S Y t) (relabel e) := by
  refine ⟨(isometry_fly _ (base_relabel S e)).dist_eq, fun s hs => ?_⟩
  rw [ray _ _ _ hs, ray _ _ _ hs, relabel_both, perm_beacon, perm_breeze]

private theorem load_perm (x : S.Sky X) (t : ℝ) (e : X ≃+ Y) :
    loadTop t (e.toEquiv ◂ₛ x) = relabel e.toEquiv (loadTop t x) := by
  apply pic_ext
  rw [pic_relabel, pic_loadTop, pic_loadTop,
    ← S.perm_breeze e.toEquiv, old_perm, now_perm]
  dance
  intro x p
  exact Prod.ext rfl (map_sub e x p).symm

theorem send_perm (e : X ≃+ Y) (hx : x.Caps 0 t) :
    send (e.toEquiv ◂ₛ x) t = e.toEquiv ◂ₛ send x t := by
  apply send_eq
  rw [cool, load_perm, (matches_relabel S _ t).flow _ hx.le, ← cool,
    cool_eq hx, relabel_both, perm_beacon]

/-! Tensor product -/

private theorem base_tensor (S : World) (X Y : Type) [Finite X] [Finite Y]
    [Nonempty X] [Nonempty Y] :
    Equiv.prodProdProdComm X X Y Y ◂ₛ (base S X ⊗ₛ base S Y) =
      base S (X × Y) := by
  have hz : (0 : S.Room (X × Y)) = (0 : S.Room X) ⊗ₛ (0 : S.Room Y) :=
    Room.ext (by simp)
  unfold base
  rw [hz, ← ten_old]
  dance; intros; rfl

private def fuse (a : Cabin S X) (b : Cabin S Y) : Cabin S (X × Y) :=
  fly _ (base_tensor S X Y) (stack a b)

private theorem fuse_both (x : S.Sky X) (u : S.Flight X) (y : S.Sky Y) (v : S.Flight Y) :
    fuse (both x u) (both y v) = both (x ⊗ₛ y) (u ⊗ₛ v) := by
  apply pic_ext
  rw [fuse, pic_fly, pic_stack, pic_both, pic_both, pic_both, old_ten, now_ten]
  dance; intros; rfl

private theorem fuse_load (x : S.Sky X) (y : S.Sky Y) (t : ℝ) :
    fuse (loadTop t x) (loadTop t y) = loadTop t (x ⊗ₛ y) := by
  apply pic_ext
  rw [fuse, pic_fly, pic_stack, pic_loadTop, pic_loadTop, pic_loadTop,
    old_ten, ← ten_breeze, now_ten]
  dance; intros; rfl

theorem cool_ten {y : S.Sky Y} {u : S.Flight X} {v : S.Flight Y}
    (ht : 0 ≤ t) (hx : cool t x = both (S.beacon X 0) u) (hy : cool t y = both (S.beacon Y 0) v) :
    cool t (x ⊗ₛ y) = both (S.beacon (X × Y) 0) (u ⊗ₛ v) := by
  have h : (fan S X).Pairing (fan S Y) (fan S (X × Y))
      (topPair S X t) (topPair S Y t) (topPair S (X × Y) t) fuse := by
    constructor
    · intro a b c d
      rw [fuse, fuse, (isometry_fly _ _).dist_eq, (tensor_stack _ _).dist_sq]
    · intro s hs
      rw [ray _ _ _ hs, ray _ _ _ hs, ray _ _ _ hs, fuse_both, ten_beacon, ten_breeze]
  rw [cool, ← fuse_load, h.flow _ _ ht, ← cool, ← cool, hx, hy, fuse_both, ten_beacon]

theorem send_ten {y : S.Sky Y} (hx : x.Caps 0 t) (hy : y.Caps 0 t) :
    send (x ⊗ₛ y) t = send x t ⊗ₛ send y t :=
  send_eq (cool_ten hx.le (cool_eq hx) (cool_eq hy))

/-! Reading comparison. Given coordinates `e`, compare loading the old
reading via actual wires or via coordinatewise addition. The difference
is the displacement under control by the associated carry. -/

open scoped ENNReal

variable {Q K : Type} [Finite Q] [Finite K] [AddCommGroup Q] [AddCommGroup K]

private def group (Q K : Type) :
    K × ((Q × Q) × K) ≃ (Q × K) × (Q × K) where
  toFun p := ((p.2.1.1,p.1),(p.2.1.2,p.2.2))
  invFun p := (p.1.2,((p.1.1,p.2.1),p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Displacement of the mixed register on which the carry acts. -/
@[expose] def carryCost (S : World) (c : Q × Q → Equiv.Perm K) (a t : ℝ) : ℝ≥0∞ :=
  let z := old (S.beacon Q a) ⊗ₛ now (S.breeze Q t) ⊗ₛ now (S.breeze K t)
  edist (control c ◂ₛ z) z

variable (e : X ≃ Q × K) (c : Q × Q → Equiv.Perm K)
    (he : ∀ q k r m,
      e.symm (q,k) - e.symm (r,m) = e.symm (q-r,k-c (q,r) m))

include he

private theorem cost (a b t : ℝ) :
    edist (loadTop t (e.symm ◂ₛ (S.beacon Q a ⊗ₛ S.beacon K b)))
        (relabel e.symm (loadTop t (S.beacon Q a ⊗ₛ S.beacon K b))) =
      carryCost S c a t := by
  rw [← edist_pic, pic_relabel, pic_loadTop, pic_loadTop,
    ← S.perm_breeze e.symm, ← S.ten_breeze Q K, old_perm, old_ten, now_perm, now_ten]
  unfold carryCost
  dsimp only
  let r := (group Q K).trans ((rho (Q × K)).trans (e.symm.prodCongr e.symm))
  refine Eq.trans ?_ ((Room.edist_perm _ _ r).trans (Room.edist_ten_left (old (S.beacon K b)) _ _))
  congr 1
  · dance
    intro q k r m
    exact Prod.ext rfl (he q k r m)
  · dance; intros; rfl

theorem compare_split (hx : x.Caps 0 t) {a b : ℝ} (ha : a ∈ Set.Icc 0 t) (hb : b ∈ Set.Icc 0 t)
    {D : ℝ} (hD : 0 ≤ D) (hc : carryCost S c a t ≤ ENNReal.ofReal D) :
    dist (send x t) (e.symm ◂ₛ (S.breeze Q a ⊗ₛ S.breeze K b)) ≤
      dist x (e.symm ◂ₛ (S.beacon Q a ⊗ₛ S.beacon K b)) + D := by
  have h :
      dist (cool t x) ((fan S X).flow
        (relabel e.symm (loadTop t (S.beacon Q a ⊗ₛ S.beacon K b))) t) ≤
      dist x (e.symm ◂ₛ (S.beacon Q a ⊗ₛ S.beacon K b)) + D := by
    rw [← dist_loadTop t x]
    refine ((fan S X).short (loadTop t x) _ t).trans
      ((dist_triangle ..).trans (add_le_add le_rfl ?_))
    rwa [← ENNReal.ofReal_le_ofReal_iff hD, ← edist_dist, cost e c he]
  rw [cool_eq hx, (matches_relabel S _ t).flow _ hx.le, ← cool,
    cool_ten hx.le (cool_beacon S Q ha.1 ha.2) (cool_beacon S K hb.1 hb.2),
    relabel_both, perm_beacon, dist_both_left] at h
  exact h

omit he

theorem send_probe (S : World) (F : Flag X Q K) (ht : 0 ≤ t) :
    send (F.e.symm ◂ₛ (S.beacon Q t ⊗ₛ S.beacon K 0)) t =
      F.e.symm ◂ₛ (S.breeze Q t ⊗ₛ (0 : S.Flight K)) := by
  let σ (p : Q × Q) := Equiv.subRight (F.e (F.sec p.1 - F.sec p.2)).2
  have hσ (q : Q) (k : K) (r : Q) (m : K) :
      F.e.symm (q,k) - F.e.symm (r,m) = F.e.symm (q-r,k-σ (q,r) m) := by
    rw [← F.sec_add, ← F.sec_add,
      add_sub_add_comm, ← map_sub]
    apply F.e.injective
    rw [F.step, map_sub, F.proj_sec, F.proj_sec, F.e.apply_symm_apply]
    congr 1
    change _ = k - (m - (F.e (F.sec q - F.sec r)).2)
    abel
  have hc : carryCost S σ t t = 0 := by
    unfold carryCost
    apply edist_eq_zero.mpr
    exact taps_control ((taps_old S Q ht le_rfl).ten (taps_now S Q ht le_rfl))
      _ (fun _ => rfl)
  have h := compare_split F.e σ hσ (caps_probe S F ht) (show t ∈ Set.Icc 0 t from ⟨ht,le_rfl⟩)
    (show 0 ∈ Set.Icc 0 t from ⟨le_rfl,ht⟩) le_rfl (by simp [hc])
  rw [dist_self, add_zero, breeze_zero] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RC
