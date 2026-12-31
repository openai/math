module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Square
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Stretch

/-!
# Return via relift

On stretching by m, the total changes to

  m * total - (m - 1) * rest.

On a thin rest ribbon we can use square partners for a suitable
truncated band in the stretched system. This shifts an interval by
m*s modulo a possible error near the top of the original band.
Internal rewrites (disjoint from the square) are triangular in rest,
so this error stays high, and arbitrarily thin ribbons eliminate it.
For integer m this forces a return of the m-th power of each of the
original shifts, on a slot of depth scaled up by m.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Cap

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} (C : Cap D)
  {i j k l : ι} {a b r t : ℝ} {x y : X}

theorem boxed_rest (h : i ≠ j) (hx : D.On x C.below) : D.Boxed x (rest i j) := by
  obtain ⟨s, hs⟩ := D.cover x
  refine ⟨rest i j s, C.b - (s i + s j), (hs.inter hx).mono (fun p hp => ?_)⟩
  have ht : total p < C.b := hp.2
  exact ⟨subtotal_mono _ (fun k _ => hp.1 k),
    by linarith [total_pair h p, hp.1 i, hp.1 j]⟩

theorem R_cut (i j r a x) : C.R i j r a (C.cut x) = C.R i j r a x :=
  C.congr_R.mpr ((C.mod_cut x).mono C.high_le)

/-- If the retained part of y obeys a support condition,
the error with respect to that condition lives high. -/
theorem residual {s} (h : D.On (C.cut y) s) :
    D.On (y - D.cut s y) (high total C.b) :=
  D.mem_part.mp <| C.zero_cut.mp (by
    rw [map_sub]
    change D.cut C.below y - D.cut C.below (D.cut s y) = _
    rw [D.cut_cut]; exact sub_eq_zero.mpr h.eq.symm)

end Cap

namespace Stretch

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} {α ζ : ι} {m : ℝ}
  (T : Stretch D α ζ m) {i j : ι} {x : X}

theorem R_away (hne : i ≠ j)
    (hi : i ≠ α ∧ i ≠ ζ) (hj : j ≠ α ∧ j ≠ ζ) (r a x) :
    T.sys.R i j r a x = D.R i j r a x := by
  refine T.sys.eq_R ((T.gate_away hi).mpr (D.gate_R hne ..)) ?_
  rw [T.away hi hj]
  exact (D.mod_R ..).symm

theorem push_high (h : α ≠ ζ) {b d}
    (hr : D.On x (low (rest α ζ) d)) (hb : D.On x (high total b)) :
    T.sys.On x (high total (m*b - (m-1)*d)) := by
  rw [T.on]
  refine ((hr.inter hb).mono (fun p hp => ?_))
  change _ ≤ total _
  rw [total_stretch h]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hp.2 T.pos.le)
    (mul_le_mul_of_nonneg_left (mem_low.mp hp.1).le (sub_nonneg.mpr T.large))

theorem pull_high (h : α ≠ ζ) {b v c} (hv : v < b)
    (hr : D.On x (high (rest α ζ) c))
    (hb : T.sys.On x (high total (m*b - (m-1)*(c+(b-v))))) :
    D.On x (high total v) := by
  rw [T.on] at hb
  refine ((hr.inter hb).mono (fun p hp => (mul_le_mul_iff_right₀ T.pos).mp ?_))
  obtain ⟨hc,hb'⟩ := hp
  change _ ≤ total _ at hb'
  rw [total_stretch h] at hb'
  linarith [mul_le_mul_of_nonneg_left (mem_high.mp hc) (sub_nonneg.mpr T.large)]

end Stretch

namespace Square

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} {C : Cap D} (S : Square C)
  {i j k l : ι} {r t u w : ℝ} {x y : X}
  {m : ℝ} (T : Stretch D S.α S.ζ m)

private def scaledCap (d : ℝ) : Cap T.sys := ⟨m*C.b - (m-1)*d⟩

private def scaled (d) : Square (S.scaledCap T d) where
  α := S.α
  ζ := S.ζ
  ne := S.ne
  v := m*S.v
  h := m*S.h
  a := m*S.a
  b := m*S.b
  s := m*S.s
  pos := mul_pos T.pos S.pos
  small := by linarith [mul_le_mul_of_nonneg_left S.small T.pos.le]

private theorem cell_push {a b d}
    (hr : D.On x (low (rest S.α S.ζ) d))
    (hx : D.On x (S.cell a b)) :
    T.sys.On ((S.scaledCap T d).cut x) ((S.scaled T d).cell (m*a) (m*b)) := by
  let C' := S.scaledCap T d
  have ht : T.sys.On x (high total (C'.b - m*S.h)) := by
    rw [show C'.b - m*S.h = m*(C.b-S.h) - (m-1)*d by dsimp [C', scaledCap]; ring]
    exact T.push_high S.ne hr hx.left.left
  exact ((C'.keeps_cut _ ht).inter (C'.on_cut x)).inter
    (C'.keeps_cut _ (((T.gate_here (.inl rfl)).mpr hx.right.left).inter
      ((T.gate_here (.inr rfl)).mpr hx.right.right)))

private theorem push (hx : x ∈ S.H) {d}
    (hr : D.On x (low (rest S.α S.ζ) d)) :
    (S.scaledCap T d).cut x ∈ (S.scaled T d).H := by
  let C' := S.scaledCap T d
  have hp := S.cell_push T ((C.rest_R.lo d).keeps hr) (S.there hx)
  rw [mul_add, mul_add m S.b, mul_neg] at hp
  refine (S.scaled T d).mem_H (S.cell_push T hr (S.here hx)) hp ?_
  refine ((C'.mod_cut x).mono C'.high_le).trans
    (SModEq.trans ?_ (((C'.mod_cut (S.P x)).mono C'.high_le).symm))
  let y := D.R S.α S.ζ (20*S.v) (S.a+S.s) x
  -- agreement with partner in C' follows because high errors move high
  -- on the ribbon
  have he : y ≡ S.P x [SMOD C'.highPart] := by
    rw [SModEq.sub_mem]
    have hyr := (D.rest_R (r := 20*S.v) (a := S.a+S.s) |>.lo d).keeps hr
    exact (T.push_high S.ne (hyr.sub (C.keeps_cut _ hyr)) (D.above cont_total C.b y)).mem
  apply SModEq.trans _ (he.mono C'.high_le)
  apply SModEq.mono C'.base_le
  change x ≡ y [SMOD T.sys.K S.α S.ζ (20*(m*S.v))]
  rw [mul_left_comm, T.here]
  exact (D.mod_R ..).symm

include T in
private theorem shift_scaled (e : S.Edge i j) (hx : x ∈ S.H)
    (hi : D.On x (gate i u w)) (hw : w + 4*(m*S.h) ≤ 10*(m*S.v)) :
    D.On (C.R i j (10*(m*S.v)) (u+m*S.s-2*(m*S.h)) x)
      (gate i (u+m*S.s-2*(m*S.h)) (w + 4*(m*S.h))) := by
  let a := u+m*S.s-2*(m*S.h)
  let g := gate i a (w + 4*(m*S.h))
  let F := D.R i j (10*(m*S.v)) a
  let err (x : X) := F x - D.cut g (F x)
  suffices D.On (err x) (high total C.b) by
    have z : C.cut (F x - D.cut g (F x)) = 0 := this.below_zero
    rw [map_sub, sub_eq_zero] at z
    change D.On (C.cut (F x)) g
    rw [z]
    exact C.keeps_cut _ (D.on_cut ..)
  refine D.on_ge cont_total C.b (fun t ht => ?_)
  let restF := rest S.α S.ζ
  -- Slice by subtotal of all axes outside the pair; preserves H.
  refine (C.boxed_rest S.ne (S.below hx)).induction (cont_rest ..) (sub_pos.mpr ht)
    (fun y => D.On (err y) (high total t)) ?_ ?_
  · intro y z hy hz
    rw [show err (y+z) = err y + err z by unfold err; rw [map_add, map_add]; abel]
    exact hy.add hz
  intro c
  let y := D.slice restF c (C.b-t) x
  let d := c + (C.b-t)
  have hy : y ∈ S.H := S.slice_rest _ _ hx
  have hr : D.On y (strip restF c d) := D.on_slice ..
  -- Error in a relifted cap is zero, and the full error stays above
  -- the rest lower bound, so pull back.
  let C' := S.scaledCap T d
  have hF : D.On (F y) (high restF c) :=
    (D.subtotal_R (mem_aside.mpr ⟨e.src.1,e.src.2,Finset.mem_univ _⟩)
      (mem_aside.mpr ⟨e.dst.1,e.dst.2,Finset.mem_univ _⟩)).on hr.left
  refine T.pull_high S.ne ht (hF.sub (hF.cut g)) ?_
  have eq : T.sys.cut g = D.cut g := by
    rw [T.cut]; congr 1; ext
    simp [g,gate,window,strip, stretch_away e.src]
  change T.sys.On (F y - D.cut g (F y)) (high total C'.b)
  rw [← eq]
  apply C'.residual
  unfold F
  rw [← T.R_away e.ne e.src e.dst]
  let S' := S.scaled T d
  change T.sys.On (C'.R i j (10*S'.v) (u+S'.s-2*S'.h) y) g
  have hy' := S.push T hy hr.right
  have hi' : T.sys.On (C'.cut y) (gate i u w) :=
    C'.keeps_cut _ ((T.gate_away e.src).mpr (hi.slice ..))
  have e' : S'.Edge i j := ⟨e.src,e.dst,e.ne⟩
  rw [← C'.R_cut, ← S'.as_rewrite e' hy' hi' hw]
  exact S'.move_U e' hy' hi'

/-- Return of the power on the slot of scaled thickness. -/
theorem returns_step {n : ℕ} (step : Step D n) (hn : n * S.h ≤ S.v) :
    S.Returns n (10*(n*S.v)) := by
  obtain ⟨T⟩ := step.stretch S.ne
  have hv : 10*S.v ≤ 10*(n*S.v) := by
    linarith [mul_le_mul_of_nonneg_right T.large S.vpos.le]
  intro i j e
  refine S.localize e.src ?_ ?_
  · intro x y hx hy
    rw [map_add]
    exact hx.add hy
  intro x hx u hi
  let a := u+n*S.s-2*(n*S.h)
  have hw : S.v + 4*(n*S.h) ≤ 10*S.v := by linarith [S.vpos]
  let y := C.R i j (10*(n*S.v)) a x
  -- Same narrow shift, and same modulo the base slot.
  have he : y ≡ x [SMOD C.K i j (10*(n*S.v))] := C.mod_R ..
  have eq : (S.U i j ^ n) x = y :=
    C.unique ((S.move_power e hx hi n).widen hw)
      ((S.shift_scaled T e hx hi (hw.trans hv)).widen hw)
      (S.below ((S.stable_U e).pow n hx)) (C.below_R ..)
      ((S.still.returns n e _ hx).trans (he.mono (C.anti hv)).symm)
  rwa [eq]

end Square
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
