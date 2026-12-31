module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Band
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Stretch
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Rigidity

/-!
# A cross lemma

If x and y agree on a slot i,j, x is supported in a narrower i
gate than the slot width, and y in a sufficiently narrow j gate,
then x=y (given fixed support bounds on y in i). In any upper
truncation.
-/


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Cap

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} (C : Cap D)
  {i j k l : ι} {a b r t : ℝ} {x y : X}
  {v η : ℝ} {n : ℕ}

public theorem K_le {C' : Cap D} (h : C'.b ≤ C.b) : C.K i j r ≤ C'.K i j r :=
  sup_le_sup_left (D.part_mono (high_mono h)) _

/-- Reduce a vanishing test with support to arbitrarily thin bands. -/
private theorem by_bands {s t : Set (ι → ℝ)} (pos : 0 < η)
    (van : ∀ (T : Cap D) (x y : X), D.On x (T.band η) → D.On y (T.band η) →
      D.On x s → D.On y t → x ≡ y [SMOD T.K i j r] → x = y)
    (hx : D.On x C.below) (hy : D.On y C.below)
    (hs : D.On x s) (ht : D.On y t) (he : x ≡ y [SMOD C.K i j r]) : x = y := by
  let z := x-y
  have step (u : ℝ) (hu : u ≤ C.b) (hz : D.On z (high total (u-η))) :
      D.On z (high total u) := by
    let T : Cap D := ⟨u⟩
    have eq : D.cut (T.band η) z = T.cut z :=
      hz.congr (fun _ hp => and_iff_right hp)
    have hk := T.stable_cut T.high_le (C.K_le (C' := T) hu (SModEq.sub_mem.mp he))
    have hh : D.cut (T.band η) x = D.cut (T.band η) y := by
      refine van T _ _ (D.on_cut ..) (D.on_cut ..) (hs.cut _) (ht.cut _) ?_
      rw [SModEq.sub_mem, ← map_sub]
      change D.cut _ z ∈ _
      rwa [eq]
    have hb : T.cut z = 0 := by rw [← eq]; unfold z; rw [map_sub,hh,sub_self]
    exact D.mem_part.mp (T.zero_cut.mp hb)
  have reach (m : ℕ) (u : ℝ) (hu : u ≤ C.b) (hz : D.On z (high total (u-m • η))) :
      D.On z (high total u) := by
    induction m generalizing u with
    | zero => simpa using hz
    | succ m ih => exact step u hu (ih _ (by linarith) (by rwa [succ_nsmul', ← sub_sub] at hz))
  obtain ⟨p,hp⟩ := D.cover z
  obtain ⟨m,hm⟩ := Archimedean.arch (C.b - total p) pos
  have hz := reach m C.b le_rfl (hp.total.hi (by linarith))
  exact sub_eq_zero.mp (((hx.sub hy).inter hz).zero (fun _ h => (mem_low.mp h.1).not_ge h.2))

/-- Narrow-cross lemma. Both gates tiny. -/
private theorem narrow (h : i ≠ j) (step : Step D n)
    (pos : 0 < η) (small : 40*η ≤ v) (hn : n*(4*η) ≤ v)
    (hx : D.On x (C.band η)) (hy : D.On y (C.band η))
    (hi : D.On x (gate i a η)) (hj : D.On y (gate j b η))
    (hb : D.On y (strip (axis i) (a-n*v) (a+n*v)))
    (he : x ≡ y [SMOD C.K i j (20*v)]) : x = y := by
  by_contra ne
  -- Force both endpoints narrow by slicing the remaining subtotal.
  obtain ⟨c,hc⟩ := (C.boxed_rest h (hx.sub hy).right).exists_slice (cont_rest ..)
    pos (sub_ne_zero.mpr ne)
  let F := D.slice (rest i j) c η
  have hne : F x ≠ F y := by simpa [F, sub_eq_zero] using hc
  have e := (C.stable_slice_rest c η).mod he
  change F x ≡ F y [SMOD _] at e
  have hyne : F y ≠ 0 := by
    intro hz
    rw [hz] at hne e
    exact hne (C.separate ((hi.slice ..).widen (by linarith))
      (hx.slice ..).right (SModEq.zero.mp e))
  let s := C.b - c - a - b - 3*η
  have gx : D.On (F x) (gate j (b+s) (4*η)) := by
    refine (((hi.inter hx).slice ..).inter (D.on_slice ..)).mono ?_
    simp only [Set.subset_def, gate, band, window, strip, Set.mem_inter_iff,
      mem_high, mem_low, axis_apply, s]
    intro p hp
    constructor <;> linarith [total_pair h p]
  have gy : D.On (F y) (gate i (a+s) (4*η)) := by
    refine (((hj.inter hy).slice ..).inter (D.on_slice ..)).mono ?_
    simp only [Set.subset_def, gate, band, window, strip, Set.mem_inter_iff,
      mem_high, mem_low, axis_apply, s]
    intro p hp
    constructor <;> linarith [total_pair h p]
  have hs : |s| ≤ 10*(n*v)/4 := by
    obtain ⟨p,hp⟩ := (gy.inter (hb.slice ..)).nonempty hyne
    simp only [gate, window, strip, Set.mem_inter_iff, mem_high, mem_low, axis_apply] at hp
    obtain ⟨T⟩ := step.stretch h
    have := mul_le_mul_of_nonneg_right T.large (show 0 ≤ v by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let S : Square C := ⟨i,j,h,v,4*η,by linarith,by linarith,a,b+s,s⟩
  apply hne
  refine S.coincide step hn hs ?_ ?_ e
  · exact ((hx.slice ..).expand (show C.b-4*η ≤ _ by linarith) le_rfl).inter
      (((hi.slice ..).widen (show η ≤ 4*η by linarith)).inter gx)
  · have gy' : D.On (F y) (gate j (b+s + -s) (4*η)) := by
      rw [add_neg_cancel_right]
      exact (hj.slice ..).widen (by linarith)
    exact ((hy.slice ..).expand (show C.b-4*η ≤ _ by linarith) le_rfl).inter (gy.inter gy')

/-- Given the initial bounds and widths, there is a positive width on
the second axis making any agreement literal. -/
public theorem cross (broad : D.Broad) (h : i ≠ j)
    (a c d : ℝ) (hr : 0 ≤ r) (ht : r < t) :
    ∃ η : ℝ, 0 < η ∧ ∀ b x y,
      D.On x C.below → D.On y C.below →
      D.On x (gate i a r) → D.On y (gate j b η) →
      D.On y (strip (axis i) c d) →
      x ≡ y [SMOD C.K i j t] → x = y := by
  let v := (t-r)/20
  have pv : 0 < v := by unfold v; linarith
  have et : r + 20*v = t := by unfold v; ring
  obtain ⟨n,hn,step⟩ := broad (max (a+r-c) (d-a+v) / v)
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp ((div_le_iff₀ pv).mp hn)
  obtain ⟨k,_,_,⟨ki,kj⟩,_⟩ := fresh_two step.many i j i j
  obtain ⟨T⟩ := step.stretch h
  let η := (v/40) / n
  have pos : 0 < η := div_pos (by linarith) T.pos
  have size : n*η = v/40 := mul_div_cancel₀ _ T.pos.ne'
  have small : 40*η ≤ v := by linarith [mul_le_mul_of_nonneg_right T.large pos.le]
  have tiny : n*(4*η) ≤ v := by linarith
  refine ⟨η,pos,fun b x y hx hy hi hj hb he =>
    C.by_bands pos ?_ hx hy hi (hj.inter hb) he⟩
  -- In a band, pass to the path i-k-j of widths r and 20v.
  clear hx hy hi hj hb he x y
  intro C x y hx hy hi hyb he
  by_contra ne
  obtain ⟨u,hu⟩ := (D.boxed_axis (hx.sub hy).right k).exists_slice
    (cont_axis k) pos (sub_ne_zero.mpr ne)
  let F := D.slice (axis k) u η
  have e : F x ≡ F y [SMOD C.K i j t] := (C.stable_slice ki kj ..).mod he
  let z := C.R i k r a (F y)
  have ez : F x ≡ z [SMOD C.K k j (20*v)] := by
    rw [SModEq.sub_mem]
    unfold z
    nth_rw 1 [← C.fix_R k (hi.slice (axis k) u η) (hx.slice ..).right]
    rw [← map_sub]
    apply C.kill_mod (C.stable_R ki.symm h)
    exact C.tri _ _ _ hr (by linarith) (et.symm ▸ SModEq.sub_mem.mp e)
  have gz : D.On z (strip (axis k) (u-n*v) (u+n*v)) :=
    ((C.move_up ki.symm r a (hyb.right.left.slice ..)
      (D.on_slice (axis k) u η y).left).hi (by linarith)).inter
    ((C.move_down ki.symm r a (hyb.right.right.slice ..)
      (D.on_slice ..).right (hy.left.slice ..)).lo (by linarith))
  have zj : D.On z (gate j b η) :=
    (C.watch_R h.symm kj.symm).on (hyb.left.slice ..)
  have same : F x = z :=
    C.narrow kj step pos small tiny (hx.slice ..) (C.band_R (hy.left.slice ..))
      (D.on_slice ..) zj gz ez
  -- Thus F x has the narrow j gate too.
  apply hu
  rw [map_sub, sub_eq_zero]
  rw [C.sym] at e
  exact C.unique ((same.symm ▸ zj).widen (by linarith))
    ((hyb.left.slice ..).widen (by linarith))
    (hx.slice ..).right (hy.slice ..).right e

end Cap
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
