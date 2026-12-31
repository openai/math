module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Canopy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PinPure
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tuner
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.CRT.Duo

/-! Slot concentration at active pin caps, and splitting calibrated bands. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function CMP Local Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
variable {F : Fabric R (Paint K)} {L : Set (Paint K)} {a b : Paint K}
variable {t : Season K} {T : Finset ℕ}

lemma Canopy.rad (h : Canopy F t T) (l : LoomTree (shortRoad K) T L) (u : Tuner) (x) :
    F.RadReg (u.trig K x) L :=
  (F.radReg_iff ..).mpr fun _ hs => h.monic l _ (map_nonneg u.arrow hs)

lemma Canopy.clean (h : Canopy F t T) (l : LoomTree (shortRoad K) T L)
    (ha : Pegs K T a) (u : Tuner) {x} (hx : x ∈ T) : F.CapClean (u.trig K x) L a :=
  ⟨h.rad l u x,fun s _ _ hr =>
    h.pin l hx (map_nonneg u.arrow hr) (ha.sub (Pegs.tack hx (u.arrow s)))⟩

lemma tuner_drip (u : Tuner) (x : ℕ) (s : ℝ) :
    u.trig K x s = drip K x (Finsupp.single u.v (s*u.gain)) :=
  (u.trig_eq ..).trans (drip_single ..).symm

variable (g : F.Covered) {x : ℕ}
include g

lemma drip_crt (x) {d e : Holes} (h : d ⊓ e = 0) :
    F.CRT (drip K x d) (drip K x e) := by
  exact g _ (p := Pole.pin K (jet d)) (q := Pole.pin K (jet e))
    (by rw [← Pole.pin_inf,← jet_inf,h,map_zero,map_zero])


lemma off_place_pin (u : Tuner) (hab : a ≤ b) {d : Holes} (hd : 0 ≤ d)
    (hne : d u.v = 0) (eq : a = b - drip K x d)
    {r : ℝ} (hr : 0 ≤ r) :
    Bijective (F.up (insert (u.trig K x r) L) hab).f := by
  subst a
  have c : F.CRT (drip K x d) (u.trig K x r) := by
    rw [tuner_drip]; apply drip_crt g
    have nr := mul_nonneg hr u.pos.le
    ext v
    rcases eq_or_ne u.v v with h|h
    · subst v; simp [hne,nr]
    · simpa [h] using hd v
  exact c.bij_guard_sub (F.guard_mem (Set.mem_insert ..) (map_nonneg _ hr)) _

lemma off_place (u : Tuner) (hab : a ≤ b) {d : Holes} (hd : 0 ≤ d)
    (hne : d u.v = 0) (eq : a = b - drip K x d) :
    Bijective (F.capUp [u.trig K x] L hab).f := by
  let p := F.capUpBy [u.trig K x] L hab
  have h (t ht) : Bijective (p.stage t ht).f := off_place_pin g u hab hd hne eq ht
  have i := p.proInj (fun t ht => (h t ht).1)
  exact ⟨p.inj i,fun y => p.image i y (fun t ht => (h t ht).2 _)⟩


lemma tuned_ses (u : Tuner) (reg : F.RadReg (u.trig K x) L)
    (hab : a ≤ b) {d : Holes} (hd : 0 ≤ d) (eq : a = b - drip K x d)
    {s : ℝ} (hs : 0 ≤ s) (tim : d u.v = s*u.gain) :
    SES (F.capUp [u.trig K x] L hab).f (F.capEval _ L b s hs).f := by
  let e := d-Finsupp.single u.v (s*u.gain)
  have ne : 0 ≤ e := by
    rw [sub_nonneg]
    intro v
    rcases eq_or_ne u.v v with rfl | h
    · simp [tim]
    · simpa [h] using hd v
  have eq' : a = b - u.trig K x s - drip K x e := by
    rw [tuner_drip,sub_sub,← map_add,eq]
    congr 2; simp [e]
  have hc : a ≤ b - u.trig K x s :=
    eq' ▸ sub_le_self _ (drip_nonneg _ _ ne)
  have h := off_place (L := L) g u hc ne (by simp [e,tim]) eq'
  have k := sub_le_self b (map_nonneg (u.trig K x) hs)
  have S := F.capShort _ reg b hs
  refine ⟨fun y z q => h.1 (S.inj (by rwa [F.capUp_up,F.capUp_up])),fun y => ?_,S.surj⟩
  rw [S.ex y]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := h.2 z
    exact ⟨w,(F.capUp_up _ _ hc k w).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,F.capUp_up _ _ hc k z⟩


lemma tuned_inj (u : Tuner) (reg : F.RadReg (u.trig K x) L)
    (hab : a ≤ b) {d : Holes} (hd : 0 ≤ d) (eq : a = b - drip K x d) :
    Injective (F.capUp [u.trig K x] L hab).f :=
  (tuned_ses g u reg hab hd eq (div_nonneg (hd _) u.pos.le)
    (div_mul_cancel₀ _ u.pos.ne').symm).inj

lemma tuned_cancel (u : Tuner) (reg : F.RadReg (u.trig K x) L)
    (hab : a ≤ b) {d : Holes} (hd : 0 ≤ d) (eq : a = b - drip K x d)
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (tim : s*u.gain + d u.v = r*u.gain)
    (z : F.cap [u.trig K x] L a) :
    (F.capEval _ _ _ r hr).f ((F.capUp _ _ hab).f z) = 0 ↔
      (F.capEval _ _ _ s hs).f z = 0 := by
  let k := sub_le_self a (map_nonneg (u.trig K x) hs)
  let e := Finsupp.single u.v (s*u.gain)
  have ne : (0 : Holes) ≤ e := Finsupp.single_nonneg.mpr (mul_nonneg hs u.pos.le)
  rw [(tuned_ses g u reg (k.trans hab) (add_nonneg hd ne)
    (by rw [map_add,eq,tuner_drip,sub_sub]) hr
    (by simpa [e,add_comm] using tim)).ex,
    (F.capShort _ reg a hs).ex]

  exact exists_congr fun y => (F.capUp_up _ _ k hab y).symm ▸ (tuned_inj g u reg hab hd eq).eq_iff


lemma tuned_reflect (u : Tuner) (reg : F.RadReg (u.trig K x) L)
    (hab : a ≤ b) {d : Holes} (hd : 0 ≤ d) (eq : a = b - drip K x d)
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (tim : s*u.gain + d u.v ≤ r*u.gain)
    (z : F.cap [u.trig K x] L a)
    (hz : (F.capEval _ _ _ r hr).f ((F.capUp _ _ hab).f z) = 0) :
    (F.capEval _ _ _ s hs).f z = 0 := by
  let r' := (s*u.gain + d u.v) / u.gain
  have h : 0 ≤ r' := div_nonneg
    (add_nonneg (mul_nonneg hs u.pos.le) (hd _)) u.pos.le
  have e : s*u.gain + d u.v = r'*u.gain := (div_mul_cancel₀ _ u.pos.ne').symm
  rw [← tuned_cancel g u reg hab hd eq hs h e,
      ← F.capEval_short _ _ _ h ((div_le_iff₀ u.pos).mpr tim),hz,map_zero]

omit g
open DC

lemma quasi_cycles {X Y : DC R} {f : X ⟶d Y}
    (h : f.Quasi) (x : X.Nonneg) (y : Y.Nonneg) : Bijective (f.cycles 0) := by
  apply (y.bij.of_comp_iff' _).mp
  have p : ⇑(Y.mkH 0) ∘ f.cycles 0 = ⇑(f.H 0) ∘ X.mkH 0 :=
    funext fun z => (f.H_mkH 0 z).symm
  rw [p]
  exact (h 0).comp x.bij


lemma Canopy.critical_cap
    (h : Canopy F t T) (l : LoomTree (shortRoad K) T L)
    {x y} {s : Seam K}
    (hy : y ∉ T) (hx : x ∈ T) (yr : t.rug y = 0) (sm : s.mass = t.b y)
    (ha : Pegs K T a)
    {L' : Set (Paint K)} (l' : LoomTree (shortRoad K) (insert y T) L')
    (eq : L' = insert (seam y x s) L)
    (u : Tuner) {z} (hz : z ∈ T)
    (le : L ⊆ L' := by rw [eq]; exact Set.subset_insert ..) :
    Bijective ((F.capRes [u.trig K z] le a).cycles 0) :=
  (F.capResBy _ le a).cycle_bij (fun _ ht =>
    quasi_cycles (h.critical l hy hx yr sm ha l' eq hz (map_nonneg u.arrow ht))
      (h.loom.pos.slot _ _) (h.loom.pos.slot _ _))

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
