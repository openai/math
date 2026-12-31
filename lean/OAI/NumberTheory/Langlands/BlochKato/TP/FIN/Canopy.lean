module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Peg
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-! Slot concentration core for FIN, via LoomTree. All pin cuts. Both extremes for a deep or hot twist at one active pin. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open CMP Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]

abbrev Season (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] :=
  Bed (Pole K) (Seam K) ℝ

structure Canopy (F : Fabric R (Paint K)) (t : Season K) (T : Finset ℕ) : Prop where
  loom : F.Loom t (shortRoad K)
  boost : F.Boost t (shortRoad K)
  rug : ∀ i, i ∉ T → t.rug i ≤ t.b i
  pole (q) : t.pole q = Pole.width q
  mass (s) : t.mass s = s.mass

variable {F : Fabric R (Paint K)} {t : Season K}
  {T : Finset ℕ} {L : Set (Paint K)} {x y : ℕ} {e : Paint K}

lemma unary (he : Pegs K T e) : e.2 = 0 := by
  induction he with
  | zero => rfl
  | cons _ _ p ih => exact Eq.trans (congrArg (0+·) ih) (add_zero _)

lemma skirts (he : Pegs K T e) : Skirts T e :=
  .unary (unary he)


lemma dormant (he : Pegs K T e) {i} (hi : i ∉ T) (t : Season K) :
    t.w e i = t.b i := by
  induction he with
  | zero => simp
  | @cons j d hj _ p ih =>
    have ne : j ≠ i := by rintro rfl; exact hi hj
    rw [add_comm,t.w_add,ih]
    simp [tack_eq,ne]

namespace Canopy

variable (h : Canopy F t T)
include h

lemma mono {T' : Finset ℕ} (g : T ⊆ T') : Canopy F t T' :=
  ⟨h.loom,h.boost,fun _ hi => h.rug _ fun k => hi (g k),h.pole,h.mass⟩

lemma shift (x d) :
    t.shift (drip K x d) = Finsupp.single x (charge d) := by
  change t.shift (tack K x (jet d)) = _
  rw [tack_eq,t.shift_mark,h.pole,Pole.width_pin,jet_width]

lemma margin (he : Pegs K T e) {i} (hi : i ∉ T) :
    t.rug i ≤ t.w e i :=
  (dormant he hi t).symm ▸ h.rug i hi

variable (l : LoomTree (shortRoad K) T L)
include l

lemma monic (x : ℕ) {q : Pin} (hq : 0 ≤ q) : F.Monic L (tack K x q) :=
  l.monic_mark h.loom x (by simpa using hq)

lemma lower (he : Pegs K T e) : (F.slot L e).AtLeast 0 :=
  l.lower h.boost h.loom.ok (skirts he) ∅ (by simp) (by simp)

lemma upper (he : Pegs K T e) : (F.slot L e).AtMost 1 := by
  obtain ⟨x,hx⟩ := l.nonempty
  simpa using l.upper h.boost h.loom.ok (skirts he) {x} hx (by simp)
    (fun _ _ k => h.margin he k)

omit h in
lemma spindle (hx : x ∈ T) {q : Pin} (hq : 0 ≤ q) :
    Spindle (shortRoad K) T T (insert (tack K x q) L) :=
  l.mark_at hx (by simpa using hq)

lemma pin (hx : x ∈ T) {q : Pin} (hq : 0 ≤ q) (he : Pegs K T e) :
    (F.slot (insert (tack K x q) L) e).Pure 0 := by
  have s := spindle l hx hq
  rw [DC.pure_iff]
  exact ⟨s.lower h.boost h.loom.ok (skirts he) ∅ (by simp) (by simp),
    s.upper h.boost h.loom.ok (skirts he) ∅ (by simp) (fun _ _ k => h.margin he k)⟩

theorem threshold [Fabric.ForestTheorem] (hx : x ∈ T) (he : Pegs K T e) :
    ∃ C, ∀ d, (C ≤ charge d → (F.slot L (e - drip K x d)).Pure 1) ∧
      (charge d ≤ -C → (F.slot L (e - drip K x d)).Pure 0) := by
  obtain ⟨r,legal,rfl,use,pay⟩ := l.root hx
  let M := fun i => t.rug i + |t.w e i|
  obtain ⟨s,n⟩ := h.loom.bounds.threshold legal 0 M
  refine ⟨M x + s x, fun d => ?_⟩
  have p := he.sub (Pegs.drip hx d)
  have free (U) : t.Pays U (e - drip K x d).2 0 := by
    rw [unary p]
    exact ⟨le_rfl,fun _ _ => h.loom.ok.free⟩

  have ww (i) (hi : i ∈ r.pay) : t.w (e - drip K x d) i = t.w e i := by
    rw [t.w_sub,h.shift,Finsupp.single_eq_of_ne,sub_zero]
    exact (Finset.mem_erase.mp (pay ▸ hi)).1
  constructor
  · intro k
    rw [DC.pure_iff]
    refine ⟨?_, h.upper l p⟩
    have g := n.lower (unary p) {x} (by simp [pay]) (free _)
      (fun i hi => by
        rw [t.due_zero,ww i hi]
        exact add_le_add le_rfl (le_abs_self _))
      (by
        intro i hi; obtain rfl := Finset.mem_singleton.mp hi
        rw [t.due_zero,t.w_sub,h.shift,Finsupp.single_eq_same]
        unfold M at k
        linarith [le_abs_self (t.w e i)])
    simpa using g
  · intro k
    rw [DC.pure_iff]
    refine ⟨h.lower l p,n.upper (unary p) ∅ (free _) (fun i hi => ?_) ?_⟩
    · rw [t.due_zero,ww i hi,sub_eq_add_neg]
      exact add_le_add le_rfl (neg_le_abs _)
    · intro i _ hi
      rw [t.due_zero]
      by_cases a : i=x
      · rw [a,t.w_sub,h.shift,Finsupp.single_eq_same]
        unfold M at k
        linarith [neg_le_abs (t.w e x)]
      have u : i ∉ T := fun g => hi (pay.symm ▸ Finset.mem_erase.mpr ⟨a,g⟩)
      rw [n.support i (mt (@use i) u),add_zero]
      exact h.margin p u

/-- Restriction quasi-isomorphism on pin cuts when adding a width-
matched fresh leaf. This does not require slot temperature control. -/
theorem critical {s : Seam K}
    (hy : y ∉ T) (hx : x ∈ T) (yr : t.rug y = 0) (sm : s.mass = t.b y)
    (he : Pegs K T e)
    {L' : Set (Paint K)} (l' : LoomTree (shortRoad K) (insert y T) L')
    (eq : L' = insert (seam y x s) L)
    {z q} (hz : z ∈ T) (hq : (0 : Pin) ≤ q) :
    (F.res (K := insert (tack K z q) L) (Set.insert_subset_insert
      (show L ⊆ L' by rw [eq]; exact Set.subset_insert ..)) e).Quasi := by
  let I := insert (tack K z q) L
  let c : Paint K := seam y x s
  have ins : insert (tack K z q) L' = insert c I := by
    rw [eq,Set.insert_comm]
  have fore : Forest (shortRoad K) (insert c I) :=
    ins ▸ (spindle l' (Finset.mem_insert_of_mem hz) hq).forest
  by_cases hc : c ∈ I
  · suffices ∀ (I') (e' : I'=I) (a : I ⊆ I'), (F.res a e).Quasi by
      exact this _ (ins.trans (Set.insert_eq_of_mem hc)) _
    rintro _ rfl a
    apply DC.Hom.quasi_of_bijective
    have f : ⇑(F.res a e).f = id := funext (Fabric.To.map_self _)
    rw [f]
    exact Function.bijective_id
  suffices ∀ (I') (e' : I'=insert c I) (a : I ⊆ I'), (F.res a e).Quasi by
    exact this _ ins _
  rintro _ rfl a
  change (F.cut I c e).Quasi
  rw [(((h.loom.reg fore).monic hc).short e).quasi_second]
  have sp := spindle l hz hq
  have sk := (skirts he).sub (show Skirts T c from .of_seam _ (.inr hx))
  have ne : y ≠ x := by rintro rfl; exact hy hx
  have wc : t.w (e-c) y = 0 := by
    unfold c
    rw [t.w_sub,dormant he hy,t.shift_seam ne,h.mass]
    simp [sm,ne.symm]
  have low : (F.slot I (e-c)).AtLeast 1 := by
    simpa using sp.lower h.boost h.loom.ok sk {y} (by simp [hy])
      (by simp [wc,yr])
  have high : (F.slot I (e-c)).AtMost 0 := by
    refine sp.upper h.boost h.loom.ok sk ∅ (by simp) ?_
    intro i _ hi
    by_cases p : i = y
    · simp [p,wc,yr]
    · have : x ≠ i := by rintro rfl; exact hi hx
      unfold c
      rw [t.w_sub,t.shift_seam ne]
      simpa [Ne.symm p,this] using h.margin he hi
  intro i
  by_cases b : 0 < i
  · exact high i b
  · exact low i (by omega)

end Canopy

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
