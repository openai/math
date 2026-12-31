module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.Regular.PackRead
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.PackTail
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rewind

/-!
# Interpolating a common cap
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pack

open ED Cap

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {M : ℕ}

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {ι κ : Type} {P : Pack B ι κ}

open Projector

/-- Left error group. -/
def shift (P : Pack B ι κ) : AddSubgroup B.Trunc :=
  P.L.route P.v 0 0 ⊓ ⨅ i, (P.F i).route (P.u i) 0 0

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
lemma mem_shift {x : B.Trunc} :
    x ∈ P.shift ↔ x ∈ P.L.route P.v 0 0 ∧ ∀ i, x ∈ (P.F i).route (P.u i) 0 0 := by
  simp only [shift, AddSubgroup.mem_inf, AddSubgroup.mem_iInf]

namespace Regular

variable (h : P.Regular)
include h

/-- Error group for right interpolation. -/
def error (h : P.Regular) (b : ℝ) (i : ι) : AddSubgroup B.Trunc where
  carrier := {x | ∀ n, ∃ d ∈ P.D i n, x ∈ (P.T i n).route d 0 b}
  zero_mem' n := by
    obtain ⟨d, hd, _⟩ := h.reaches i n
    exact ⟨d, hd, zero_mem _⟩
  add_mem' hx hy n := by
    obtain ⟨a, ha, hx⟩ := hx n
    obtain ⟨a', ha', hy⟩ := hy n
    obtain ⟨d, hd, h1, h2⟩ := h.directed i n a ha a' ha'
    exact ⟨d, hd, add_mem ((h.test i n).route_mono h1 le_rfl le_rfl hx)
      ((h.test i n).route_mono h2 le_rfl le_rfl hy)⟩
  neg_mem' hx n := by
    obtain ⟨a, ha, hx⟩ := hx n
    exact ⟨a, ha, neg_mem hx⟩

lemma shift_closed : B.clock.Closed P.shift := by
  intro t _ _ _ hx
  obtain ⟨hx, hm⟩ := mem_shift.mp hx
  exact mem_shift.mpr ⟨h.left.cut_mem_route hx t,
    fun i => (h.mid i).cut_mem_route (hm i) t⟩

lemma error_closed (b : ℝ) (i : ι) : B.clock.Closed (h.error b i) := by
  intro t _ _ _ hx n
  obtain ⟨a, ha, hx⟩ := hx n
  exact ⟨a, ha, (h.test i n).cut_mem_route hx t⟩

variable {b : ℝ}

lemma tail_interp (hb : 0 < b) (hbu : b ≤ 1) (solve : P.Interpolates b)
    (x : ι → B.Trunc)
    (high : ∀ i, B.clock.cut b (x i) = 0)
    (hx : ∀ i, x i ∈ (P.F i).route (P.u i) 0 0) :
    Clock.Interpolates P.shift (h.error b) x := by
  let I : Band := ⟨b, 1, hb.le, hbu, one_pos⟩
  have sx i : B.slice I (x i).val = (x i).val := by
    rw [B.slice_apply, (x i).below.eq, sub_eq_self]
    exact congrArg Spectrum.Trunc.val (high i)
  have ix i : (x i).val ∈ (P.F i).cone I (P.u i) 1 := by
    simpa only [neg_zero, Shape.strip_zero, sx] using
      (h.mid i).slice_route_strip (hx i) I
  obtain ⟨y, hl, hm, hr⟩ := solve I ⟨hb.le, le_rfl⟩ hb _ ix
  refine ⟨B.truncate y, mem_shift.mpr ⟨?_, fun i => ?_⟩, fun i n => ?_⟩
  · apply h.left.truncate_mem_route (I := I)
    rwa [neg_zero, Shape.strip_zero]
  · apply (h.mid i).truncate_mem_route (I := I)
    rw [neg_zero, Shape.strip_zero]
    exact hm i
  · obtain ⟨a, ha, hm⟩ := hr i n
    exact ⟨a, ha, by simpa using (h.test i n).truncate_mem_route_of_cone hb.le hm⟩

lemma step (hb : 0 < b) (hbu : b ≤ 1) (solve : P.Interpolates b)
    (p : Mat B.Trunc) (hp : In P.shift p) (q : ι → Mat B.Trunc)
    (hd : ∀ i, B.clock.matrix.cut b (p - q i) = 0)
    (hq : ∀ i, In ((P.F i).route (P.u i) 0 0) (q i))
    (g : Mat B.Trunc) (hg : In P.shift g) (hz : B.clock.matrix.cut b g = 0) :
    Clock.Interpolates P.shift.matrix (fun i => (h.error b i).matrix)
      (fun i => interpoland p (q i) g) := by
  refine Clock.Interpolates.matrix fun j k =>
    h.tail_interp hb hbu solve _ (fun i =>
      B.clock.matrix_entry_zero (B.clock.matrix.through_interpoland hb (hd i) hz) j k)
      (fun i => ?_)
  have lift : P.shift ≤ (P.F i).route (P.u i) 0 0 :=
    fun _ hx => (mem_shift.mp hx).2 i
  have aq := (h.mid i).adjust_route le_rfl le_rfl le_rfl (hq i) (hg.mono lift)
  have ap := (h.mid i).adjust_route le_rfl le_rfl le_rfl (hp.mono lift) (hg.mono lift)
  simp only [add_zero] at aq ap
  exact (((hp.mono lift).sub (hq i)).add (aq.sub ap)) j k

/-- Enlarge the test budget to cover a whole matrix in one go. -/
lemma error_matrix {i : ι} {n : κ} {k : Mat B.Trunc}
    (hk : In (h.error b i) k) {u : U} (hu : u ∈ P.D i n) :
    ∃ a ∈ P.D i n, u ≤ a ∧ In ((P.T i n).route a 0 b) k := by
  classical
  have aux (s : Finset (Fin 4 × Fin 4)) :
      ∃ a ∈ P.D i n, u ≤ a ∧ ∀ ij ∈ s, k ij.1 ij.2 ∈ (P.T i n).route a 0 b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨u, hu, le_rfl, by simp⟩
    | @insert ij s _ ih =>
      obtain ⟨a, ha, hua, hak⟩ := ih
      obtain ⟨d, hd, hdk⟩ := hk ij.1 ij.2 n
      obtain ⟨e, he, h1, h2⟩ := h.directed i n a ha d hd
      refine ⟨e, he, hua.trans h1, ?_⟩
      rw [Finset.forall_mem_insert]
      exact ⟨(h.test i n).route_mono h2 le_rfl le_rfl hdk,
        fun _ hj => (h.test i n).route_mono h1 le_rfl le_rfl (hak _ hj)⟩
  obtain ⟨_, he, hue, hek⟩ := aux Finset.univ
  exact ⟨_, he, hue, fun i j => hek (i,j) (Finset.mem_univ _)⟩

variable [Algebra K0 R] [Quartic] [Package]

lemma glued (hb : 0 < b) (hbu : b ≤ 1) (solve : P.Interpolates b)
    {ℓ : Line B.Trunc} {p : Mat B.Trunc} (hpl : Caps p ℓ) (hp : In P.shift p)
    (q : ι → Mat B.Trunc) (hql : ∀ i, Caps (q i) ℓ)
    (hd : ∀ i, B.clock.matrix.cut b (p - q i) = 0)
    (hm : ∀ i, In ((P.F i).route (P.u i) 0 0) (q i))
    (hr : ∀ i n, ∃ d ∈ P.D i n, In ((P.T i n).route d 0 (30 * b)) (q i)) :
    ∃ p, Caps p ℓ ∧ ∀ j k, P.Across (100 * b) (p j k) := by
  obtain ⟨g, hg, _, right⟩ := B.clock.matrix.glue _ _
    h.shift_closed.matrix (fun _ => (h.error_closed b _).matrix)
    p q hb hbu (fun i => hpl.same (hql i)) hd (h.step hb hbu solve p hp q hd hm)
  refine ⟨_, hpl.sub_adjust g, fun j k => ⟨?_, fun i n => ?_⟩⟩
  · have pg := hp.mono (show P.shift ≤ P.L.route P.v 0 0 from inf_le_left)
    have gg := (show In P.shift g from hg).mono (show P.shift ≤ P.L.route P.v 0 0 from inf_le_left)
    have adj := h.left.adjust_route le_rfl le_rfl le_rfl pg gg
    simp only [add_zero] at adj
    exact (pg.sub adj) j k
  · obtain ⟨z, hz, _, he⟩ := right i
    obtain ⟨d, hd, hq⟩ := hr i n
    obtain ⟨u, hu, hdu, hz⟩ := h.error_matrix hz hd
    rw [he]
    have q' := hq.mono ((h.test i n).route_mono hdu le_rfl le_rfl)
    have adj := (h.test i n).adjust_route le_rfl (by positivity) hb.le q' hz
    simp only [add_zero] at adj
    refine ⟨_, hu, add_mem ((h.test i n).route_mono le_rfl le_rfl ?_ (q' j k))
      ((h.test i n).route_mono le_rfl le_rfl ?_ (adj j k))⟩ <;> linarith

variable [B.Scalar] [NeZero M]

lemma common (hb : 0 < b) (hbu : b ≤ 1) (solve : P.Interpolates b)
    {y : Pulse B (J M)} (hy : P.Target y) (hc : P.Capped b y) :
    ∃ ℓ, Color.of B.quiet ℓ = y ∧ ∃ p, Caps p (J.tor M _ ℓ) ∧
      ∀ j k, P.Across (100 * b) (p j k) := by
  obtain ⟨ℓ, rfl, hq⟩ := hc
  choose q hql qm qr using hq
  let p := J.reference ℓ
  have hp := J.caps_reference ℓ
  have pm i : In ((P.F i).route (P.u i) 0 0) p := by
    rw [(h.mid i).route_zero]
    exact (h.mid i).reference_sensor (hy.mid i)
  refine ⟨ℓ, rfl, h.glued hb hbu solve hp ?_
    (fun i => rewind B.toSpectrum b p (q i)) (fun i => (hql i).rewind b p)
    (fun i => ?_) (fun i => ?_) (fun i n => ?_)⟩
  · have pl : In (P.L.route P.v 0 0) p := by
      rw [h.left.route_zero]
      exact h.left.reference_sensor hy.left
    exact fun j k => mem_shift.mpr ⟨pl j k, fun i => pm i j k⟩
  · rw [map_sub, cut_rewind hb (hp.same (hql i))]
    exact sub_self _
  · have qmi : In ((P.F i).route (P.u i) 0 0) (q i) := by
      rw [(h.mid i).route_zero]
      exact qm i
    simpa only [add_zero] using (h.mid i).rewind_route le_rfl le_rfl le_rfl
      ((h.mid i).mat_cut_route (pm i) b) qmi
  · obtain ⟨d, hd, qri⟩ := qr i n
    obtain ⟨u, hu, hdu, huu⟩ := h.lift_d hd
    have qri' := qri.mono ((h.test i n).route_mono hdu le_rfl le_rfl)
    have cut := (h.test i n).mat_cut_route_of_route (h.mid i) (pm i) b
    refine ⟨u, hu, ?_⟩
    rw [show 30 * b = 10 * b + 10 * b + 10 * b by ring]
    simpa only [add_zero] using (h.test i n).rewind_route le_rfl (by positivity) le_rfl
      (cut.mono ((h.test i n).route_mono huu le_rfl (by linarith))) qri'

end Regular
end OAI.NumberTheory.Langlands.BlochKato.TP.Pack
