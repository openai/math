module
public import OAI.NumberTheory.Langlands.BlochKato.TP.LocalLit

/-!
# Transferring the speed bounds to satellite slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {K L : Set D} {a b c d : D} {s t : ℝ}

namespace Studio.Fabric

/-- If the vertical increase is regular, vanishing past a bottom bound upstairs
implies vanishing to the same absolute bottom downstairs. -/
theorem Monic.pull_den {F : Fabric R D} {r : D} (h : F.Monic K r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (eq : c + r = d) (bot : d - b ≤ c - a) :
    F.w c ⊓ F.den (insert b K) d ≤ F.den (insert a K) c := by
  have hc : c = d - r := eq_sub_of_add_eq eq
  have hh : F.w c ⊓ F.den K d ≤ F.den K c := by
    rw [hc]
    exact (F.monic_iff h.nonneg K).mp h d
  rw [F.den_insert hb,F.den_insert ha]
  rintro x ⟨hx,hx'⟩
  rw [Sub.sup_space] at hx' ⊢
  rcases Submodule.mem_sup.mp hx' with ⟨y,hy,z,hz,rfl⟩
  refine Submodule.mem_sup.mpr ⟨y,F.mono bot hy,z,hh ⟨?_,hz⟩,rfl⟩
  simpa using (F.w c).space.sub_mem hx
    (F.mono (bot.trans (sub_le_self _ ha)) hy)

theorem insertTo (K : Set D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c ≤ d) (bot : c - a ≤ d - b) :
    F.To (insert a K) c (insert b K) d := by
  refine ⟨F.mono h, ?_⟩
  rw [F.den_insert ha,F.den_insert hb]
  exact sup_le_sup (F.mono bot) (F.den_mono K h)

theorem winTo (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c ≤ d) (bot : c - a ≤ d - b) :
    F.To {a} c {b} d := by simpa using F.insertTo ∅ ha hb h bot

theorem Monic.insert_injective {F : Fabric R D} {r : D} (h : F.Monic K r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (eq : c + r = d) (bot : d - b ≤ c - a)
    (g : F.To (insert a K) c (insert b K) d) :
    Injective g.map.f := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  rw [To.map_rf,rf_zero,rf_zero]
  exact fun hx => h.pull_den ha hb eq bot ⟨x.2,hx⟩

omit [IsOrderedAddMonoid D] in
theorem peelTo (K : Set D) (a d : D) : F.To {a} d (insert a K) d :=
  F.to_res (by simp) _

/-- The basic segment splicing exactness in a convenient flexible form.
Here `c = d - b` and `L` maps to `insert b K` (with `K ⊆ L`). -/
theorem exact_segment {J : Set D} (hb : 0 ≤ b)
    (eq : c = d - b) (sub : K ⊆ L)
    (g : F.To J c L d) (h : F.To L d (insert b K) d) :
    Exact g.map.f h.map.f := by
  subst c
  intro x
  constructor
  · obtain ⟨x,rfl⟩ := F.rf_surj L d x
    intro hx
    have hx' : (F.cut K b d).f ((F.rf K d).f x) = 0 := by
      rw [To.map_rf] at hx; rw [cut_rf]; exact hx
    obtain ⟨y,hy⟩ := (F.exact_cut K hb d _).mp hx'
    obtain ⟨y,rfl⟩ := F.rf_surj K _ y
    refine ⟨(F.rf J _).f y,?_⟩
    have z := congrArg (F.res sub d).f hy
    rw [up_rf, res_rf,res_rf] at z
    rw [To.map_rf]
    exact z
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := F.rf_surj J _ y
    rw [To.map_rf,To.map_rf,rf_zero]
    exact F.le_den (Set.mem_insert ..) hb d y.2

theorem peel_lift (hs : 0 ≤ s) (hle : s ≤ t)
    (x : F.slot (insert (e t) K) d)
    (hx : (F.shortenTo e K d hs hle).map.f x = 0) :
    ∃ y : F.slot {e t} d,
      (F.peelTo K (e t) d).map.f y = x ∧ (F.winShort e d hs hle).f y = 0 := by
  have nn := map_nonneg e hs
  have i := F.to_up {e t} (sub_le_self d nn)
  have j := F.peelTo K (e t) d
  obtain ⟨z,hz⟩ := (F.exact_segment nn rfl (Set.subset_insert ..)
    (i.trans j) (F.shortenTo e K d hs hle) x).mp hx
  exact ⟨_,(i.map_trans j z).trans hz,(F.winShortTo e d hs hle).ker_gen (Set.mem_singleton _) nn z⟩

end Studio.Fabric

namespace Local

theorem act_mul {X : DC R} (f : Light p →+* End X) (a b) (x) :
    (f (a*b)).f x = (f a).f ((f b).f x) := by simp

theorem act_comm {X : DC R} (f : Light p →+* End X) (a b) (x) :
    (f a).f ((f b).f x) = (f b).f ((f a).f x) := by
  rw [← act_mul, mul_comm, act_mul]

theorem act_ind {X : DC R} (f : Light p →+* End X) (U : Sector p) (x) :
    (f U.ind).f ((f U.ind).f x) = (f U.ind).f x := by
  rw [← act_mul, Sector.ind_mul_self]

namespace Lit
variable {F e}

def sat (l : Lit p F e) (K : Set D) (d : D) {t} (ht : 0 ≤ t) :
    Light p →+* DC.End (F.slot (insert (e t) K) d) :=
  l.act (F.seen_insert e ht)

omit [IsOrderedAddMonoid D] in
theorem peel (l : Lit p F e) (K : Set D) (d : D) (ht : 0 ≤ t) (r) (x) :
    (F.peelTo K (e t) d).map.f ((l.win d ht r).f x) =
      (l.sat K d ht r).f ((F.peelTo K (e t) d).map.f x) :=
  l.natural (F.seen_win e ht) (F.seen_insert e ht) le_rfl (F.peelTo _ _ _) r x

omit [IsOrderedAddMonoid D] in
theorem win_nat (l : Lit p F e) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : c ≤ d) (i : F.To {e s} c {e t} d) (r) (x) :
    i.map.f ((l.win c hs r).f x) = (l.win d ht r).f (i.map.f x) :=
  l.natural (F.seen_win e hs) (F.seen_win e ht) h i r x

omit [IsOrderedAddMonoid D] in
theorem sat_nat (l : Lit p F e) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : c ≤ d) (i : F.To (insert (e s) K) c (insert (e t) L) d) (r) (x) :
    i.map.f ((l.sat K c hs r).f x) = (l.sat L d ht r).f (i.map.f x) :=
  l.natural (F.seen_insert e hs) (F.seen_insert e ht) h i r x

namespace Speed
open Studio.Fabric

variable {l : Lit p F e} (h : l.Speed)
include h

theorem sat_send (K : Set D) (d : D) (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    (ht : 0 ≤ t) (hu : ∀ x : Ray p, x ∈ U → t ≤ x.h * tv b) :
    l.sat K d ht (U.ind * Light.teich b) = 0 := by
  ext x
  obtain ⟨x,rfl⟩ := (F.peelTo K (e t) d).same_surj x
  rw [← peel, h.send d U b hb ht hu]; simp

theorem sat_image (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    (hs : 0 ≤ s) (hle : s ≤ t)
    (hu : ∀ x : Ray p, x ∈ U → x.h * tv b ≤ s)
    (x : F.slot (insert (e t) K) d)
    (hx : (F.shortenTo e K d hs hle).map.f x = 0) :
    ∃ y, (l.sat K d (hs.trans hle) (Light.teich b)).f y =
      (l.sat K d (hs.trans hle) U.ind).f x := by
  obtain ⟨x,rfl,hx'⟩ := F.peel_lift e hs hle x hx
  obtain ⟨y,hy⟩ := h.image d U b hb hs hle hu x hx'
  refine ⟨(F.peelTo K (e t) d).map.f y, ?_⟩
  rw [← peel,← peel,hy]

/-- Pay an increase upstairs inside the arbitrary sum of satellite denominators. -/
theorem pay_den (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    (hs : 0 ≤ s) {v : ℝ} (hv : 0 ≤ v) (htv : v ≤ t)
    (hu : ∀ x : Ray p, x ∈ U → x.h * tv b ≤ v)
    (bot : c - e s ≤ d - e t) (eq : c + e v = d)
    (j : F.To {e s} c {e t} d)
    (x : F.slot {e s} c) (hx : (F.peelTo K (e s) c).map.f x = 0) :
    ∃ y, (F.peelTo K (e t) d).map.f y = 0 ∧
      (l.win d (hv.trans htv) (Light.teich b)).f y =
      (l.win d (hv.trans htv) U.ind).f (j.map.f x) := by
  let peel := F.peelTo K (e t) d
  let A := l.win d (hv.trans htv)
  let P (x) := ∃ y, peel.map.f y = 0 ∧
    (A (Light.teich b)).f y = (A U.ind).f (j.map.f x)
  have zero : P 0 := ⟨0,by simp⟩
  refine (F.peelTo K (e s) c).ker_induction P ?_ zero ?_ x hx
  · rintro z (rfl|hz) hn u
    · rw [(F.guard_mem (Set.mem_singleton _) hn).zero _ (by simp)]
      exact zero
    have le : c ≤ d := eq ▸ le_add_of_nonneg_right (map_nonneg e hv)
    have ht := hv.trans htv
    have bot' : c - z - e s ≤ d - z - e t := by
      rw [sub_right_comm c, sub_right_comm d]
      exact sub_le_sub_right bot _
    have k := F.winTo (map_nonneg e hs) (map_nonneg e ht)
      (sub_le_sub_right le z) bot'
    have tail : (F.winShort e (d-z) hv htv).f (k.map.f u) = 0 := by
      obtain ⟨u,rfl⟩ := F.rf_surj _ _ u
      rw [winShort, To.map_rf, To.map_rf, Fabric.rf_zero,
        F.den_singleton (map_nonneg e hv)]
      exact F.mono (show c-z ≤ d-z-e v by rw [← eq, sub_right_comm (c+_),add_sub_cancel_right])
        u.2
    obtain ⟨y,hy⟩ := h.image (d-z) U b hb hv htv hu _ tail
    have i := F.to_up {e t} (sub_le_self d hn)
    refine ⟨i.map.f y,peel.ker_gen (Set.mem_insert_of_mem _ hz) hn y,?_⟩
    change (l.win d ht _).f _ = (l.win d ht _).f (j.map.f ((F.to_up _ (sub_le_self c hn)).map.f u))
    rw [(F.to_up _ (sub_le_self c hn)).diamond j k i,
      ← win_nat l ht ht (sub_le_self d hn) i,
      ← win_nat l ht ht (sub_le_self d hn) i, hy]
  · rintro _ _ ⟨y,g,i⟩ ⟨z,k,n⟩
    exact ⟨y+z,by simp [g,i,k,n]⟩

theorem pay_lift (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    (hs : 0 ≤ s) {v : ℝ} (hv : 0 ≤ v) (htv : v ≤ t)
    (hu : ∀ x : Ray p, x ∈ U → x.h * tv b ≤ v)
    (bot : c - e s ≤ d - e t) (eq : c + e v = d)
    (i : F.To (insert (e s) K) c (insert (e t) K) d)
    (x : F.slot (insert (e s) K) c)
    (hx : (l.sat K c hs (Light.teich b)).f x = 0) :
    ∃ y : F.slot {e t} d, (l.win d (hv.trans htv) (Light.teich b)).f y = 0 ∧
      (F.peelTo K (e t) d).map.f y = (l.sat K d (hv.trans htv) U.ind).f (i.map.f x) := by
  have ht := hv.trans htv
  have le : c ≤ d := eq ▸ le_add_of_nonneg_right (map_nonneg e hv)
  have j := F.winTo (map_nonneg e hs) (map_nonneg e ht) le bot
  have k := F.peelTo K (e s) c
  have k' := F.peelTo K (e t) d
  obtain ⟨x,rfl⟩ := k.same_surj x
  rw [← peel] at hx
  obtain ⟨z,hz,eqz⟩ := h.pay_den U b hb hs hv htv hu bot eq j _ hx
  refine ⟨(l.win d ht U.ind).f (j.map.f x) - z,?_,?_⟩
  · rw [map_sub, eqz, act_comm, win_nat l hs ht le j, sub_self]
  · rw [map_sub, hz, sub_zero, peel, j.diamond k' k i]

/-- Kernel test after taking arbitrary satellite slots.
In addition to the kernel condition, this uses the image bound upstairs:
give each denominator term a separate lift, by first increasing the top
by the cost that was budgeted. -/
theorem sat_ker (reg : F.RadReg e K)
    (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    (hs : 0 ≤ s) (hle : s ≤ t)
    (hu : ∀ x : Ray p, x ∈ U → x.h * tv b ≤ t - s)
    (x : F.slot (insert (e t) K) c)
    (hx : (l.sat K c (hs.trans hle) (Light.teich b)).f x = 0) :
    (l.sat K c hs U.ind).f ((F.shortenTo e K c hs hle).map.f x) = 0 := by
  let v := t - s
  let u := t + v
  have ht := hs.trans hle
  have hv : 0 ≤ v := sub_nonneg.mpr hle
  have htu : t ≤ u := le_add_of_nonneg_right hv
  have hvu : v ≤ u := le_add_of_nonneg_left ht
  have nn := ht.trans htu
  let d := c + e v
  have le : c ≤ d := le_add_of_nonneg_right (map_nonneg e hv)
  have bot : c - e t ≤ d - e u := by simp [d,u]
  have bot' : c - e s = d - e t := by unfold d v; rw [map_sub]; abel
  have i := F.insertTo K (map_nonneg e ht) (map_nonneg e nn) le bot
  have j := F.insertTo K (map_nonneg e hs) (map_nonneg e ht) le bot'.le
  obtain ⟨y,hy,eq⟩ := h.pay_lift U b hb ht hv hvu hu bot rfl i x hx
  have hv' : ∀ x : Ray p, x ∈ U → x.h * tv b ≤ u - t := by simpa [u,v] using hu
  have kill := h.ker d U b hb ht htu hv' y hy
  have g := F.shortenTo e K d ht htu
  have w := congrArg (F.peelTo K (e t) d).map.f kill
  rw [map_zero, peel, winShort,
    (F.winShortTo e d ht htu).diamond (F.peelTo K (e t) d) (F.peelTo K (e u) d) g,
    eq, sat_nat l nn ht le_rfl g,act_ind] at w
  apply (reg.monic hv).insert_injective (map_nonneg e hs) (map_nonneg e ht) rfl bot'.ge j
  rw [map_zero, sat_nat l hs ht le j, (F.shortenTo e K c hs hle).diamond j i g]
  exact w
