module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Lens
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Canopy
import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Gallery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Visible
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Test

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

section Firm
/-! Monicity. -/

open Function Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R]

section

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  (F : Fabric R D) (k : Set D)

private def cone : AddSubmonoid D where
  carrier := {a | F.Monic k a}
  zero_mem' := by
    refine ⟨le_rfl, fun d => ?_⟩
    suffices ∀ e (h : e ≤ d), e = d → Injective (F.up k h).f from this _ _ (sub_zero _)
    rintro _ _ rfl _ _ eq
    rwa [F.up_self,F.up_self] at eq
  add_mem' {a b} (ha : F.Monic k a) (hb : F.Monic k b) := by
    refine ⟨add_nonneg ha.nonneg hb.nonneg, fun d x y eq => ?_⟩
    have i : d - (a+b) ≤ d - a := by
      rw [← sub_sub]
      exact sub_le_self _ hb.nonneg
    apply hb.inj_of i (by rw [←sub_sub,sub_add_cancel])
    apply ha.inj d
    rwa [F.up_up,F.up_up]

end

open FIN
variable (s : Splint K)

theorem Splint.tree : LoomTree (shortRoad K) {s.x,s.y} s.cuts :=
  .edge s.ne s.nn s.cp (Seam.compact_flip s.cp)

variable {H : Fabric R (Paint K)} {t : Season K} {J : Finset ℕ}

private theorem monic_rect (c : Canopy H t J) {a : Panel K} (ha : 0 ≤ a) :
    rect a ∈ cone H s.cuts := by
  have eq : a = ∑ i ∈ a.support, Finsupp.single i (a i) :=
    (Finsupp.sum_single a).symm
  rw [eq,map_sum]
  exact AddSubmonoid.sum_mem _ (fun i _ => s.tree.monic_mark c.loom i (ha i))

theorem firm (c : Canopy H t J) : Firm H s.cuts := by
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ h
  have m : H.Monic s.cuts (rect (b-a)) :=
    monic_rect s c (sub_nonneg.mpr (rect_le_rect.mp h))
  exact m.inj_of h (by rw [← map_add,add_sub_cancel])

theorem Splint.reg (F : Fabric R (Paint K)) : F.Reg s.cuts := by
  rintro _ rfl L h k
  have : L = ∅ := Set.eq_empty_of_forall_notMem (by
    intro x hx
    have : x = s.cut := h hx
    exact k (this ▸ hx))
  exact this.symm ▸ F.monic_empty s.ncut

end Firm

section Heat
/-! Hot lift at corners. -/

open Function Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R]

open FIN

variable {H : Fabric R (Paint K)} {t : Season K} {x : ℕ}

namespace Splint

variable (s : Splint K)

abbrev touches (i : ℕ) := i = s.x ∨ i = s.y

def corner (d : Panel K) (a b : Place ℚ) (z : ℝ) : Panel K :=
  d + boost K s.x a z + boost K s.y b z

private theorem pays (ok : t.OK) :
    ∃ σ : Bills ℝ,
      t.Pays Set.univ (-s.cut.2) σ ∧ ∀ i, ¬s.touches i → t.due σ i = t.rug i := by
  obtain ⟨r,p,e,hi,hj⟩ :
      ∃ (r : Pair) (p : Seam K), s.cut = stitch r p ∧ s.touches r.i ∧ s.touches r.j := by
    rcases s.ne.lt_or_gt with h|h
    · exact ⟨_,_,seam_of_lt h s.E, .inl rfl,.inr rfl⟩
    · exact ⟨_,_,seam_of_gt h s.E, .inr rfl,.inl rfl⟩
  obtain ⟨b,nn,ask⟩ := ok.cover (-p)
  refine ⟨Finsupp.single r b, ⟨Finsupp.single_nonneg.mpr nn, ?_⟩, ?_⟩
  · intro r' _
    rw [e,stitch_snd,Finsupp.neg_apply]
    by_cases h : r = r'
    · simpa [h]
    · simpa [h] using ok.free
  · intro i hn
    have n : r.i ≠ i := by rintro rfl; contradiction
    have m : r.j ≠ i := by rintro rfl; contradiction
    simp [Bed.due,Bills.total_single,n,m]

private theorem corner_width (c : Canopy H t {x}) (d : Panel K) (a b z i) :
    t.pole (s.corner d a b z i) = t.pole (d i) +
      (if s.x = i then z else 0) + (if s.y = i then z else 0) := by
  have B (x) (a : Place ℚ) :
      t.pole (boost K x a z i) = if x = i then z else 0 := by
    rw [boost,Finsupp.single_apply]
    split
    · simp [c.pole,Pole.width_pin,Pin.width_base]
    · rw [map_zero]
  simp only [corner,Finsupp.add_apply,map_add,B]

/-- If d supported on the touched axes and owner touched,
then corners simultaneously hot after losing the seam. -/
theorem hot (c : Canopy H t {x}) (hx : s.touches x)
    (d : Panel K) (hd : ∀ i, ¬s.touches i → d i = 0) :
    ∀ᶠ z in atTop, ∀ a b,
      t.Hot Set.univ (rect (s.corner d a b z) - s.cut) := by
  obtain ⟨σ,h,hσ⟩ := s.pays c.loom.ok
  let f (i : ℕ) := t.due σ i + t.shift s.cut i - t.b i - t.pole (d i)
  filter_upwards [eventually_ge_atTop (f s.x),eventually_ge_atTop (f s.y)]
    with z ZX ZY a b
  refine ⟨σ,?_,?_⟩
  · simpa using h
  intro i _
  rw [Bed.w_sub,Bed.w_rect,s.corner_width c]
  by_cases ex : s.x = i
  · subst i
    rw [ite_eq_left rfl,ite_eq_right s.ne.symm,add_zero]
    dsimp only [f] at ZX
    linarith only [ZX]
  rw [ite_eq_right ex,add_zero]
  by_cases ey : s.y = i
  · subst i
    rw [ite_eq_left rfl]
    dsimp only [f] at ZY
    linarith only [ZY]

  have hn : ¬s.touches i := not_or.mpr ⟨Ne.symm ex, Ne.symm ey⟩
  have zero : t.shift s.cut i = 0 := by simp [cut,Bed.shift_seam _ s.ne,ex,ey]
  rw [ite_eq_right ey,hd i hn,hσ i hn,map_zero,add_zero,add_zero,zero,sub_zero]
  exact c.rug i (by rintro h; simp at h; exact hn (h ▸ hx))

theorem corner_trim (c : Canopy H t {x}) (hx : s.touches x)
    (d : Panel K) (hd : ∀ i, ¬s.touches i → d i = 0) :
    ∀ᶠ z in atTop, ∀ a b,
      Surjective (trim H s.cuts (rect (s.corner d a b z))) := by
  filter_upwards [s.hot c hx d hd] with z hz a b
  have e : s.cuts = insert s.cut (∅ : Set (Paint K)) := by simp [cuts]
  rw [e]
  exact (((H.monic_empty s.ncut).short _).ses_cycles 0 (warm c (hz a b))).surj

end Splint

end Heat

section Leg
/-! Legs are precisely seam sections, via full visibility. -/

open Function Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R]

open FIN CMP

theorem boost_nn (x) (a) {z} (hz : 0 ≤ z) : 0 ≤ boost K x a z :=
  Finsupp.single_nonneg.mpr ((Pole.pin_nonneg ..).mpr
    (smul_nonneg hz (Pin.base_nonneg a)))

theorem Splint.le_corner (s : Splint K) (d a b) {z} (hz : 0 ≤ z) :
    d ≤ s.corner d a b z :=
  (le_add_of_nonneg_right (boost_nn _ _ hz)).trans (le_add_of_nonneg_right (boost_nn _ _ hz))

variable {H : Fabric R (Paint K)}

private theorem split (c : H.Covered) (x) {a b : Place ℚ} (ne : a ≠ b)
    {z : ℝ} (hz : 0 ≤ z) :
    H.CRT (rect (boost K x a z)) (rect (boost K x b z)) := by
  classical
  suffices h : z • Pin.base a ⊓ z • Pin.base b = 0 from
    c x (by rw [← Pole.pin_inf,h,map_zero])
  ext u
  change (z * Pin.base a u) ⊓ (z * Pin.base b u) = 0
  rw [Pin.base_apply,Pin.base_apply]
  by_cases ha : u.rational = a
  · simp [ha,ne,hz]
  · split_ifs <;> simp_all

/-- The test relation speaks exactly about sections, modulo being
related by visibility (total in both directions). -/
structure Conveys {X V : Type} (R : X → V → Prop) (P : V → Prop) : Prop where
  forward (x) : ∃ v, P v ∧ R x v
  back (v) : P v → ∃ x, R x v

namespace Lens

variable {F G : Fabric R (Paint K)} {M : Ob R} [Fintype I]
  (A : Paper F M) (S : F.Spokes G I)

variable (L : Lens G H) (s : Splint K)
  {w : Place ℚ} {z : ℝ} {d : Panel K}

private theorem leg_out (hz : 0 ≤ z)
    (surj : ∀ a b, Surjective (trim H s.cuts (rect (s.corner d a b z))))
    (x : Cloth H s.cuts (rect d)) :
    ∃ v, Leg A.j w z s.x s.y s.E (L.lath A S) d v ∧ L.Visible A S s.full x v := by
  have one (a b) : ∃ v ∈ L.lath A S (s.corner d a b z),
      L.Visible A S s.full x v := by
    obtain ⟨y,e⟩ := surj a b (loosen H _ (rect_le_rect.mpr (s.le_corner d a b hz)) x)
    have h := L.ink_visible A S s (plain_rect _) y
    rw [e] at h
    exact ⟨_,⟨y,rfl⟩,h.of_loosen⟩
  obtain ⟨v,h,t⟩ := one arch arch
  refine ⟨v,⟨h,?_⟩,t⟩
  intro a _ b _
  obtain ⟨u,q,k⟩ := one a b
  exact ⟨u,q,(k.sub t).null (sub_self x)⟩

private def echo (v : I → M) (e : Panel K) :=
  ∃ x : Cloth H s.cuts (rect e), L.Visible A S s.full x v

private theorem echo_mem {v} {e} (h : v ∈ L.lath A S e) :
    L.echo A S s v e := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨_,L.ink_visible A S s (plain_rect _) x⟩

private theorem leg_enter (ok : L.OK) (firm : Firm H s.cuts)
    (c : H.Covered) (hw : w ≠ arch) (hz : 0 ≤ z)
    (v) (l : Leg A.j w z s.x s.y s.E (L.lath A S) d v) :
    L.echo A S s v d := by
  let U := {u : I → M // ∀ i, u i - v i ∈ A.j s.x s.y s.E}
  have merge (u u' : U) (e j) (ha : L.echo A S s u.val (e + boost K j arch z))
      (hb : L.echo A S s u'.val (e + boost K j w z)) :
      L.echo A S s u.val e := by
    refine cleave (fun (u : U) _ x => L.Visible A S s.full x u.val)
      ?_ ?_ (Set.finite_singleton _) (s.reg H) firm (split c j hw.symm hz)
      (v := u) (w := u') ha hb
    · exact fun _ _ _ _ _ => ⟨fun h => h.of_loosen, fun h => h.loosen _ (plain_rect _)⟩
    · intro a b _ x y p q
      rw [← sub_eq_zero]
      apply ((p.sub q).ker ok firm (plain_rect _)).mpr
      intro i
      simpa using (A.j ..).sub_mem (a.property i) (b.property i)
  obtain ⟨r,hr,h⟩ := l.2 arch (.inl rfl) w (.inr rfl)
  obtain ⟨a,ha,p⟩ := l.2 w (.inr rfl) arch (.inl rfl)
  obtain ⟨b,hb,q⟩ := l.2 w (.inr rfl) w (.inr rfl)
  let self : U := ⟨v, by simp⟩

  exact merge self ⟨a,p⟩ d s.x
    (merge self ⟨r,h⟩ _ s.y (echo_mem _ _ _ _ l.1) (echo_mem _ _ _ _ hr))
    (merge ⟨a,p⟩ ⟨b,q⟩ _ s.y (echo_mem _ _ _ _ ha) (echo_mem _ _ _ _ hb))

theorem legs (ok : L.OK) {t : Season K} {x} (c : Canopy H t {x})
    (hx : s.touches x) (hd : ∀ i, ¬s.touches i → d i = 0)
    {e} (eq : e = rect d) (hw : w ≠ arch) :
    ∀ᶠ z in atTop,
      Conveys (L.Visible A S s.full (d := e))
        (Leg A.j w z s.x s.y s.E (L.lath A S) d) := by
  subst e
  filter_upwards [eventually_ge_atTop 0, s.corner_trim c hx d hd] with z nn surj
  exact ⟨L.leg_out A S s nn surj,
    L.leg_enter A S s ok (firm s c) c.loom.covered hw nn⟩

end Lens

end Leg

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
