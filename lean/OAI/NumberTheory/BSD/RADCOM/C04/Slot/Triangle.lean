module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cap
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.A.CellAnalysis

/-!
# Variable-denominator triangles

Take the join over subbands of the constant-denominator capped triangles,
always using the frequency at left endpoint (times a fixed scale).
Use a translated band to allow coordination between different flags.

By subdivision and constant-denominator squeeze, the area rule generalizes
to these triangles. This works even for paired super/sub masks, and also
intersected with any thinner packet; in particular the actual intersection
is precisely the capped triangle there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Overlap

namespace Mask
variable {I : Band} {m mν : Band → ℝ}
open Filter Topology

private theorem squeeze (mass : I.Weighted m mν) {k} (hk : 0 ≤ k) (f : Band → ℝ)
    (sub : ∀ ⦃J L R⦄, J ≤ I → J.Bin L R → f J ≤ f L + f R)
    (bound : ∀ ⦃J⦄, J ≤ I → f J ≤ m J * (J.nuHi - J.nuLo) * k) :
    f I ≤ 0 := by
  have t : Tendsto (fun ε ↦ m I * ε * k) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ)) (a := 0) (s := Set.Ioi 0)).const_mul (m I)).mul_const k
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  apply Band.patch (P := fun J ↦ f J ≤ m J * ε * k)
  · intro J L R h b l r
    refine (sub h b).trans ((add_le_add l r).trans ?_)
    rw [← mass.add h b.subdivision, Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    exact (by ring : _ = _).le
  · intro x _
    have c := Real.continuous_exp.continuousAt (x := x)
    refine ⟨_, c (Ioo_mem_nhds
      (sub_lt_self _ (half_pos he)) (lt_add_of_pos_right _ (half_pos he))), ?_⟩
    intro J h _ sub
    have l : Real.exp x - ε / 2 < J.nuLo := (sub Band.lo_mem_cc).1
    have r : J.nuHi < Real.exp x + ε / 2 := (sub Band.hi_mem_cc).2
    exact (bound h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (mass.nonneg h)) hk)

variable {α : Type*} [Lattice α] [OrderBot α] (M : Mask α)

/-- Darboux squeeze. -/
theorem weighted (bot : M.Has ⊥ 0) (mass : I.Weighted m mν)
    {k} (hk : 0 ≤ k) (X : Band → α)
    (bin : ∀ ⦃J L R⦄, J ≤ I → J.Bin L R → X J = X L ⊔ X R ∧ X L ⊓ X R = ⊥)
    (bounds : ∀ ⦃J⦄, J ≤ I → m J * J.nuLo * k ≤ M.low (X J) ∧
      M.high (X J) ≤ m J * J.nuHi * k) :
    M.Has (X I) (mν I * k) := by
  apply M.has
  · apply sub_nonpos.mp
    refine squeeze mass hk (fun J ↦ mν J * k - M.low (X J)) ?_ ?_
    · intro J L R h b
      have v := M.sup_low (X L) (X R)
      rw [← (bin h b).1, (bin h b).2, bot.1] at v
      rw [← mass.addν h b.subdivision, Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false]
      linarith only [v]
    · intro J h
      linarith only [(bounds h).1, mul_le_mul_of_nonneg_right (mass.hi h) hk]
  · apply sub_nonpos.mp
    refine squeeze mass hk (fun J ↦ M.high (X J) - mν J * k) ?_ ?_
    · intro J L R h b
      have v := M.sup_high (X L) (X R)
      rw [← (bin h b).1, (bin h b).2, bot.2] at v
      rw [← mass.addν h b.subdivision, Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false]
      linarith only [v]
    · intro J h
      linarith only [(bounds h).2, mul_le_mul_of_nonneg_right (mass.lo h) hk]

end Mask

namespace Scene

private theorem bin_restrict {I L R J : Band} (b : I.Bin L R) (h : J ≤ I) :
    J ≤ L ∨ J ≤ R ∨ ∃ l r, J.Bin l r ∧ l ≤ L ∧ r ≤ R := by
  have left := b.lo.le.trans h.1
  have right := h.2.trans b.hi.ge
  rcases le_or_gt J.hi L.hi with a|a
  · exact .inl ⟨left, a⟩
  rcases le_or_gt L.hi J.lo with c|c
  · exact .inr (.inl ⟨b.mid.ge.trans c,right⟩)
  right; right
  exact ⟨⟨_,_,c,(sub_le_sub a.le le_rfl).trans J.small⟩,
    ⟨_,_,a,(sub_le_sub le_rfl c.le).trans J.small⟩,
    ⟨rfl,rfl,rfl⟩, ⟨left, le_rfl⟩, b.mid.ge,right⟩

private theorem box_bin {I L R : Band} (b : I.Bin L R) (z a : ℝ) :
    ((I.translate z).box a).Bin ((L.translate z).box a) ((R.translate z).box a) :=
  ⟨⟨congrArg (· + z) b.lo, congrArg (· + z) b.hi, congrArg (· + z) b.mid⟩, rfl, rfl⟩

variable {W : Coh} [W.Here] (s : Scene W)

/-- Capped variable-denominator triangle on band translated by z,
using denominators corresponding to scale g on original band. -/
def tri (I : Band) (z g t a w : ℝ) : s.L w :=
  ⨆ J : Band, ⨆ (_ : J ≤ I), s.cap (J.translate z) (g*J.nuLo) t a w

/-- Room to use triangles at level t through packet width H. -/
structure Fits (I : Band) (z g t H : ℝ) : Prop where
  nn : 0 ≤ g
  dur : g*I.nuHi*t ≤ s.D
  see : s.Sees ((I.translate z).box H)

/-- Mask hypothesis throughout generating grids. -/
def Laws {w} (M : Mask (s.L w)) (m : Band → ℝ) (I : Band) (z H : ℝ) : Prop :=
  ∀ ⦃J⦄, J ≤ I → s.AreaLaw M (m J) (J.translate z) H

variable {s} {I J : Band} {z g t t' a b y H w : ℝ}

theorem tri_le_iff {X : s.L w} :
    s.tri I z g t a w ≤ X ↔
      ∀ J : Band, J ≤ I → s.cap (J.translate z) (g*J.nuLo) t a w ≤ X := by
  simp only [tri, iSup_le_iff]

theorem cap_le_tri (h : J ≤ I) :
    s.cap (J.translate z) (g*J.nuLo) t a w ≤ s.tri I z g t a w :=
  tri_le_iff.mp le_rfl J h

theorem tri_mono (ji : J ≤ I) (le : b ≤ a) :
    s.tri J z g t b w ≤ s.tri I z g t a w :=
  tri_le_iff.mpr fun _ h ↦ (cap_mono_width le).trans (cap_le_tri (h.trans ji))

theorem tri_bot (ht : t < 0) : s.tri I z g t a w = ⊥ :=
  bot_unique <| tri_le_iff.mpr fun _ _ ↦ cap_le_iff.mpr fun _ hy _ yt ↦
    False.elim (ht.not_ge (hy.trans yt))

theorem tri_full (le : t ≤ a) :
    s.tri I z g t a w = s.tri I z g t t w :=
  le_antisymm (tri_le_iff.mpr fun _ h ↦
    (cap_le_iff.mpr fun _ hy _ yt ↦ rect_le_cap hy yt yt).trans (cap_le_tri h))
    (tri_mono le_rfl le)

private theorem fit_mono {q q'} (fit : q*t ≤ s.D) (nn : 0 ≤ q') (le : q' ≤ q) :
    q'*t ≤ s.D := by
  rcases le_total t 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos nn h).trans s.nn
  exact (mul_le_mul_of_nonneg_right le h).trans fit

namespace Fits
variable (f : s.Fits I z g t H)
include f

theorem lo : 0 ≤ g*I.nuLo := mul_nonneg f.nn I.nuLo_pos.le

theorem hi : 0 ≤ g*I.nuHi := mul_nonneg f.nn I.nuHi_pos.le

theorem lo_hi : g*I.nuLo ≤ g*I.nuHi :=
  mul_le_mul_of_nonneg_left I.nuLo_lt_nuHi.le f.nn

theorem dur_lo : g*I.nuLo*t ≤ s.D := fit_mono f.dur f.lo f.lo_hi

theorem earlier (le : t' ≤ t) : s.Fits I z g t' H :=
  ⟨f.nn,(mul_le_mul_of_nonneg_left le f.hi).trans f.dur,f.see⟩

theorem sub (le : J ≤ I) : s.Fits J z g t H :=
  ⟨f.nn, fit_mono f.dur (mul_nonneg f.nn J.nuHi_pos.le)
    (mul_le_mul_of_nonneg_left (Band.nuHi_le_nuHi le) f.nn),
   f.see.mono (box_le (Band.translate_le_translate le z) le_rfl)⟩

theorem enter (aH : a ≤ H) (h : J ≤ I) {d}
    (hy : 0 ≤ y) (ya : y ≤ a) (yt : y ≤ t) (hd : 0 ≤ d) (le : d ≤ g*J.nuLo*(t-y)) :
    s.rect ((J.translate z).box y) d w ≤ s.tri I z g t a w :=
  let e := f.sub h
  ((e.see.thinner (ya.trans aH)).rect_longer hd le (dur_le e.lo e.dur_lo hy) w).trans
    ((rect_le_cap hy ya yt).trans (cap_le_tri h))

theorem mono (le : t' ≤ t) (aH : a ≤ H) :
    s.tri I z g t' a w ≤ s.tri I z g t a w :=
  tri_le_iff.mpr fun _ h ↦ cap_le_iff.mpr fun _ hy ya yt ↦
    f.enter aH h hy ya (yt.trans le) (dur_nonneg (f.sub h).lo yt)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right le _) (f.sub h).lo)

private theorem top_cap (aH : a ≤ H) :
    s.tri I z g t a w ≤ s.cap (I.translate z) (g*I.nuHi) t a w := by
  refine tri_le_iff.mpr fun J h ↦ cap_le_iff.mpr fun y hy ya yt ↦ ?_
  apply le_trans _ (rect_le_cap hy ya yt)
  refine (f.see.thinner (ya.trans aH)).rect_mono
    (box_le (Band.translate_le_translate h z) le_rfl)
    (dur_nonneg (f.sub h).lo yt) ?_ (dur_le f.hi f.dur hy) w
  exact mul_le_mul_of_nonneg_right (((f.sub h).lo_hi).trans
    (mul_le_mul_of_nonneg_left (Band.nuHi_le_nuHi h) f.nn)) (sub_nonneg.mpr yt)

theorem pkt_bound (aH : a ≤ H) :
    s.tri I z g t a w ≤ s.pkt (I.translate z) a w :=
  (f.top_cap aH).trans ((f.see.thinner aH).cap_le_pkt f.hi f.dur)

private theorem bin {A B} (bin : I.Bin A B) (aH : a ≤ H) :
    s.tri I z g t a w = s.tri A z g t a w ⊔ s.tri B z g t a w := by
  apply le_antisymm _ (sup_le (tri_mono bin.left le_rfl) (tri_mono bin.right le_rfl))
  refine tri_le_iff.mpr fun J h ↦ ?_
  rcases bin_restrict bin h with l|r|⟨X,Y,splt,l,r⟩
  · exact (cap_le_tri l).trans le_sup_left
  · exact (cap_le_tri r).trans le_sup_right
  refine cap_le_iff.mpr fun y hy ya yt ↦ ?_
  have e := f.sub h
  have pd := dur_nonneg e.lo yt
  rw [((e.see.thinner (ya.trans aH)).rect_bin pd (dur_le e.lo e.dur_lo hy)
    (box_bin splt z y) w).1]
  have le {K} (k : K ≤ J) : g*J.nuLo*(t-y) ≤ g*K.nuLo*(t-y) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Band.nuLo_le_nuLo k) f.nn) (sub_nonneg.mpr yt)
  exact sup_le_sup
    ((f.sub bin.left).enter aH l hy ya yt pd (le splt.left))
    ((f.sub bin.right).enter aH r hy ya yt pd (le splt.right))

omit f in
private theorem direct {A B x y u v : s.L w} (d : A ⊓ B = ⊥)
    (xA : x ≤ A) (yB : y ≤ B) (uA : u ≤ A) (vB : v ≤ B) :
    (x ⊔ y) ⊓ (u ⊔ v) = (x ⊓ u) ⊔ (y ⊓ v) ∧ (x ⊓ u) ⊓ (y ⊓ v) = ⊥ := by
  have dz {i j} (l : i ≤ A) (r : j ≤ B) : i ⊓ j = ⊥ :=
    bot_unique ((inf_le_inf l r).trans d.le)
  have val {i j} (l : i ≤ A) (r : j ≤ B) :
      s.wtL (i ⊔ j) = s.wtL i + s.wtL j := by
    rw [← wtL_val, dz l r, wtL_bot, add_zero]
  refine ⟨Eq.symm (eq_of_ge (sup_le (inf_le_inf le_sup_left le_sup_left)
    (inf_le_inf le_sup_right le_sup_right)) ?_),
    dz (inf_le_left.trans xA) (inf_le_left.trans yB)⟩
  rw [val (inf_le_left.trans xA) (inf_le_left.trans yB)]
  have e := s.wtL_val (x ⊔ y) (u ⊔ v)
  rw [sup_sup_sup_comm, val (sup_le xA uA) (sup_le yB vB),
    val xA yB, val uA vB] at e
  linarith only [e, s.wtL_val x u, s.wtL_val y v]

variable {M : Mask (s.L w)} {m mν : Band → ℝ}

private theorem has_inter (mass : I.Weighted m mν) (laws : s.Laws M m I z H)
    (aH : a ≤ H) (hb : 0 ≤ b) (ba : b ≤ a) (bt : b ≤ t) :
    M.Has (s.tri I z g t a w ⊓ s.pkt (I.translate z) b w)
      (g * mν I * area t b) := by
  have bH := ba.trans aH
  have zbot : M.Has ⊥ 0 := by
    have l := laws le_rfl hb bH le_rfl s.nn
    rwa [(f.see.thinner bH).rect_eq le_rfl s.nn, pref_zero, inf_bot_eq, mul_zero] at l
  rw [mul_comm g, mul_assoc]
  refine M.weighted zbot mass (mul_nonneg f.nn (area_nonneg hb bt))
    (fun J ↦ s.tri J z g t a w ⊓ s.pkt (J.translate z) b w) ?_ ?_
  · intro J A B h bin
    have e := f.sub h
    have l := e.sub bin.left
    have r := e.sub bin.right
    rw [e.bin bin aH, pkt,
      ((e.see.thinner bH).rect_bin s.nn le_rfl (box_bin bin z b) w).1]
    exact direct ((e.see.thinner aH).rect_bin s.nn le_rfl (box_bin bin z a) w).2
      (l.pkt_bound aH) (r.pkt_bound aH)
      ((l.see.thinner aH).pkt_mono ba) ((r.see.thinner aH).pkt_mono ba)
  · intro J h
    have e := f.sub h
    have see := e.see.thinner bH
    constructor
    · apply le_trans _ (M.mono_low (le_inf
        ((cap_mono_width ba).trans (cap_le_tri le_rfl)) (see.cap_le_pkt e.lo e.dur_lo)))
      rw [(see.mask_cap e.lo e.dur_lo (laws h) bH hb bt).1]
      exact (by ring : _ = _).le
    · apply (M.mono_high (inf_le_inf (e.top_cap aH) le_rfl)).trans
      rw [(e.see.thinner aH).cap_inf_pkt e.hi e.dur hb ba,
        (see.mask_cap e.hi e.dur (laws h) bH hb bt).2]
      exact (by ring : _ = _).le

theorem has (mass : I.Weighted m mν) (laws : s.Laws M m I z H)
    (aH : a ≤ H) (ha : 0 ≤ a) (ht : a ≤ t) :
    M.Has (s.tri I z g t a w) (g * mν I * area t a) := by
  have k := f.has_inter mass laws aH ha le_rfl ht
  rwa [inf_of_le_left (f.pkt_bound aH)] at k

theorem has_full (mass : I.Weighted m mν) (laws : s.Laws M m I z H)
    (ht : 0 ≤ t) (tH : t ≤ H) :
    M.Has (s.tri I z g t H w) (g * mν I * area t t) := by
  rw [tri_full tH]
  exact f.has mass laws tH ht le_rfl

omit f in
private theorem weighted (s : Scene W) (I : Band) :
    I.Weighted (fun J ↦ s.F.ρ * J.ell) (fun J ↦ s.F.ρ * J.dNu) where
  nonneg _ := mul_nonneg s.F.ρ_nonneg (Band.ell_pos _).le
  lo {J} _ := by
    rw [mul_assoc, mul_comm J.ell]
    exact mul_le_mul_of_nonneg_left J.nuLo_mul_ell_lt_dNu.le s.F.ρ_nonneg
  hi {J} _ := by
    rw [mul_assoc, mul_comm J.ell]
    exact mul_le_mul_of_nonneg_left J.dNu_lt_nuHi_mul_ell.le s.F.ρ_nonneg
  add _ _ _ _ part := by rw [← Finset.mul_sum, part.sum_ell]
  addν _ _ _ _ part := by rw [← Finset.mul_sum, part.sum_dNu]

private theorem standard_laws :
    s.Laws (s.standard w) (fun J ↦ s.F.ρ * J.ell) I z H := by
  intro J h
  simpa only [Band.ell_translate] using (f.sub h).see.standard_law (w := w)

theorem weight (aH : a ≤ H) (ha : 0 ≤ a) (ht : a ≤ t) :
    s.wtL (s.tri I z g t a w) = g * (s.F.ρ * I.dNu) * area t a :=
  (f.has (weighted s I) f.standard_laws aH ha ht).1

theorem inter (ha : 0 ≤ a) (aH : a ≤ H) :
    s.tri I z g t H w ⊓ s.pkt (I.translate z) a w = s.tri I z g t a w := by
  rcases le_total t a with ta|ht
  · rw [show s.tri I z g t H w = s.tri I z g t a w from
      (tri_full (ta.trans aH)).trans (tri_full ta).symm]
    exact inf_of_le_left (f.pkt_bound aH)
  symm
  apply eq_of_ge (le_inf (tri_mono le_rfl aH) (f.pkt_bound aH))
  rw [f.weight aH ha ht]
  exact (f.has_inter (weighted s I) f.standard_laws le_rfl ha aH ht).1.le

end Fits
end Scene
end OAI.NumberTheory.BSD.RADCOM.C04.Overlap
