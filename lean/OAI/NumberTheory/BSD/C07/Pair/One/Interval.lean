module

public import OAI.NumberTheory.BSD.C04.Panel.Stable
public import OAI.NumberTheory.BSD.C07.Pair.One.Shave
public import OAI.NumberTheory.ShaFiniteness.Flags.Interval

/-!
# Panel restriction to a stable interval

Also including restriction of coupled panels and comparison maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR Set

variable {L G : Type*} [RankLat L]
  {lo hi : L} [Fact (lo ≤ hi)]

namespace C07.PairOne

/-- Finite join in an interval, also valid for empty index set. -/
theorem coe_finset_sup_Icc {ι : Type*} (s : Finset ι) (x : ι → Icc lo hi)
    (y : ι → L) (h : ∀ i, (x i : L) = lo ⊔ y i) :
    (s.sup x : Icc lo hi).val = lo ⊔ s.sup y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sup_empty, sup_bot_eq]
    rfl
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Icc.coe_sup, h, ih, sup_sup_sup_comm,
      sup_idem]

omit [Fact (lo ≤ hi)] in
/-- Meeting a restricted element. -/
theorem inf_clip_Icc (x : Icc lo hi) (y : L) :
    (x : L) ⊓ (lo ⊔ (hi ⊓ y)) = lo ⊔ ((x : L) ⊓ y) := by
  rw [inf_comm, sup_inf_assoc_of_le _ x.property.1,
    inf_comm (hi ⊓ y), ← inf_assoc, inf_of_le_left x.property.2]

end C07.PairOne

open C07.PairOne

variable [Infinite G]

namespace Panel

variable (P : Panel L G)

/-- Restriction to an interval of stable endpoints. -/
def interval (hlo : P.Stable lo) (hhi : P.Stable hi) : Panel (Icc lo hi) G where
  width := P.width
  pos := P.pos
  pkt g t := ⟨lo ⊔ (hi ⊓ P.pkt g t),
    le_sup_left, sup_le Fact.out inf_le_left⟩
  mono g := fun _ _ h => sup_le_sup le_rfl (inf_le_inf le_rfl (P.mono g h))
  law s d := by
    rw [len_top, ShaFiniteness.total_Icc, ShaFiniteness.len_Icc,
      coe_finset_sup_Icc _ _ (fun i => hi ⊓ P.pkt i (d i)) (fun _ => rfl),
      ← hhi.inf_span, sup_comm, ← gap_eq_sup, gap_eq, inf_comm _ lo, ← inf_assoc,
      inf_of_le_left (show lo ≤ hi from Fact.out),
      hhi.len_inf_span, hlo.len_inf_span, sub_mul]

variable (hlo : P.Stable lo) (hhi : P.Stable hi)

theorem interval_width : (P.interval hlo hhi).width = P.width := rfl

theorem coe_interval_pkt (g : G) (t : ℝ) :
    ((P.interval hlo hhi).pkt g t : L) = lo ⊔ (hi ⊓ P.pkt g t) := rfl

theorem inf_interval_pkt (x : Icc lo hi) (g : G) (t : ℝ) :
    ((x ⊓ (P.interval hlo hhi).pkt g t : Icc lo hi) : L) = lo ⊔ ((x : L) ⊓ P.pkt g t) :=
  inf_clip_Icc ..

theorem stable_interval (x : Icc lo hi) :
    (P.interval hlo hhi).Stable x ↔ P.Stable (x : L) := by
  unfold Stable
  rw [P.interval_width]
  refine forall_congr' fun s => forall_congr' fun d => forall_congr' fun hd => ?_
  have le : lo ≤ s.sup fun g => (x : L) ⊓ P.pkt g (d g) :=
    calc
      _ = _ := (hlo s d hd).symm
      _ ≤ _ := Finset.sup_mono_fun fun _ _ => inf_le_inf x.property.1 le_rfl
  rw [Subtype.ext_iff, coe_finset_sup_Icc _ _ _
    (fun i => P.inf_interval_pkt hlo hhi x i (d i)), sup_eq_right.mpr le]

variable {P hlo hhi}

theorem Comm.interval {H : Type*} [Infinite H] {Q : Panel L H} (hc : P.Comm Q)
    {hlo' : Q.Stable lo} {hhi' : Q.Stable hi} :
    (P.interval hlo hhi).Comm (Q.interval hlo' hhi') := by
  intro g t
  rw [stable_interval, coe_interval_pkt]
  exact hlo.sup (hhi.inf (hc g t))

end Panel

namespace C07

namespace Coupling

section

variable (p : Coupling L G) (hlo : p.Stable lo) (hhi : p.Stable hi)

def interval (hlo : p.Stable lo) (hhi : p.Stable hi) : Coupling (Icc lo hi) G :=
  ⟨p.v.interval hlo.1 hhi.1, p.h.interval hlo.2 hhi.2⟩

theorem stable_interval (x : Icc lo hi) :
    (p.interval hlo hhi).Stable x ↔ p.Stable (x : L) :=
  and_congr (p.v.stable_interval hlo.1 hhi.1 x) (p.h.stable_interval hlo.2 hhi.2 x)

theorem inf_interval_v (x : Icc lo hi) (g : G) (b : ℝ) :
    ((x ⊓ (p.interval hlo hhi).v.pkt g b : Icc lo hi) : L) =
      lo ⊔ ((x : L) ⊓ p.v.pkt g b) :=
  inf_clip_Icc ..

theorem coe_interval_rect (hc : p.v.Comm p.h) (g : G) (b c : ℝ) :
    ((p.interval hlo hhi).rect g b c : L) = lo ⊔ (hi ⊓ p.rect g b c) := by
  rw [rect, inf_comm, inf_interval_v]
  change lo ⊔ ((lo ⊔ (hi ⊓ p.h.pkt g c)) ⊓ p.v.pkt g b) = _
  rw [inf_comm, hlo.1.pkt_inf_sup (hhi.1.inf (hc g c)), ← sup_assoc,
    sup_eq_left.mpr (show p.v.pkt g b ⊓ lo ≤ lo from inf_le_right), inf_left_comm]
  rfl

theorem inf_interval_rect (hc : p.v.Comm p.h) (x : Icc lo hi) (g : G) (b c : ℝ) :
    ((x ⊓ (p.interval hlo hhi).rect g b c : Icc lo hi) : L) =
      lo ⊔ ((x : L) ⊓ p.rect g b c) := by
  rw [Icc.coe_inf, coe_interval_rect _ _ _ hc, inf_clip_Icc]

end

variable {p : Coupling L G} {hlo : p.Stable lo} {hhi : p.Stable hi}

theorem directAt_interval (hc : p.v.Comm p.h) (x y : Icc lo hi) :
    (p.interval hlo hhi).DirectAt x y ↔ p.DirectAt (x : L) (y : L) := by
  unfold DirectAt
  have gap_aux (z : L) : gap (lo ⊔ z) (x : L) = gap z x := by
    rw [gap_eq_sup, sup_comm lo, sup_assoc, sup_eq_right.mpr x.property.1, gap_eq_sup]
  refine forall_congr' fun s => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun g => forall_congr' fun _ => forall_congr' fun d => ?_
  rw [ShaFiniteness.gap_Icc, Icc.coe_sup, inf_interval_v,
    coe_finset_sup_Icc _ _ _ (fun i => p.inf_interval_rect hlo hhi hc y i (b i) (c i)),
    sup_sup_sup_comm, sup_idem, gap_aux, ShaFiniteness.len_Icc, ShaFiniteness.len_Icc, sub_sub_sub_cancel_right]
  rfl

end Coupling

variable {L' : Type*} [RankLat L'] {lo' hi' : L'} [Fact (lo' ≤ hi')] {f : L → L'}

def mapInterval (hf : Monotone f) (h₀ : f lo = lo') (h₁ : f hi = hi')
    (x : Icc lo hi) : Icc lo' hi' :=
  ⟨f x, h₀.ge.trans (hf x.property.1), (hf x.property.2).trans h₁.le⟩

namespace Shaves

variable {Y : Panel L G} {Y' : Panel L' G} {g : G} {d : ℝ}

theorem interval (s : Shaves Y Y' g d f) (h₀ : f lo = lo') (h₁ : f hi = hi')
    (hlo : Y.Stable lo) (hhi : Y.Stable hi) (hlo' : Y'.Stable lo') (hhi' : Y'.Stable hi') :
    Shaves (Y.interval hlo hhi) (Y'.interval hlo' hhi') g d (mapInterval s.mono h₀ h₁) where
  width := s.width
  map_sup x y := Subtype.ext (s.map_sup x y)
  len_map x := by
    rw [ShaFiniteness.len_Icc, ShaFiniteness.gap_Icc]
    change len (f x) - len lo' = gap (x : L) (lo ⊔ _)
    rw [← h₀, ← gap_of_ge (s.mono x.property.1), s.gap_map,
      gap_eq, gap_eq, inf_clip_Icc, inf_comm, sup_inf_assoc_of_le _ x.property.1,
      inf_comm]
  pkt c := by
    apply Subtype.ext
    change f (lo ⊔ (hi ⊓ Y.pkt g c)) = _
    rw [s.map_sup, s.stable_inf_pkt hhi, h₀, h₁, s.pkt]
    rfl
  pkt_of_ne i h c := by
    apply Subtype.ext
    change f (lo ⊔ (hi ⊓ Y.pkt i c)) = _
    rw [s.map_sup, s.stable_inf_pkt hhi, h₀, h₁, s.pkt_of_ne i h]
    rfl

end Shaves

namespace Coupling

variable {p : Coupling L G} {p' : Coupling L' G}

theorem Shortens.interval {g : G} {d : ℝ} (s : p.Shortens p' g d f)
    (hc : p.v.Comm p.h) (h₀ : f lo = lo') (h₁ : f hi = hi')
    (hlo : p.Stable lo) (hhi : p.Stable hi) (hlo' : p'.Stable lo') (hhi' : p'.Stable hi') :
    Shortens (p.interval hlo hhi) (p'.interval hlo' hhi') g d (mapInterval s.mono h₀ h₁) where
  toShaves := s.toShaves.interval h₀ h₁ hlo.2 hhi.2 hlo'.2 hhi'.2
  vwidth := s.vwidth
  vpkt i b := by
    apply Subtype.ext
    change f (lo ⊔ (hi ⊓ p.v.pkt i b)) = _
    rw [s.map_sup, s.stable_inf hhi.2 (hc.symm i b), h₀, h₁, s.vpkt]
    rfl

theorem Appends.interval {w : ℝ} (t : p.Appends p' w f)
    (h₀ : f lo = lo') (h₁ : f hi = hi')
    (hlo : p.Stable lo) (hhi : p.Stable hi) (hlo' : p'.Stable lo') (hhi' : p'.Stable hi') :
    Appends (p.interval hlo hhi) (p'.interval hlo' hhi') w (mapInterval t.mono h₀ h₁) where
  map_sup x y := Subtype.ext (t.map_sup x y)
  map_inf x y := Subtype.ext (t.map_inf x y)
  len_map x := by
    rw [ShaFiniteness.len_Icc, ShaFiniteness.len_Icc]
    change len (f x) - len lo' = _
    rw [← h₀, t.len_map, t.len_map, mul_sub]
  vwidth := t.vwidth
  hwidth := t.hwidth
  vpkt i b := by
    apply Subtype.ext
    change f (lo ⊔ (hi ⊓ p.v.pkt i b)) = _
    rw [t.map_sup, t.map_inf, h₀, h₁, t.vpkt]
    rfl
  hpkt i c := by
    apply Subtype.ext
    change f (lo ⊔ (hi ⊓ p.h.pkt i c)) = _
    rw [t.map_sup, t.map_inf, h₀, h₁, t.hpkt]
    rfl

end Coupling

end C07
end OAI.NumberTheory.BSD
