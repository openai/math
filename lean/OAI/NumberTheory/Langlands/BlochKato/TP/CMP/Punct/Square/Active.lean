module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Square
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Stretch

/-!
# A possible first active edge depth

On the image of the shift difference on a slot, it acts injectively
under the return hypothesis. A two-input test and a path lemma allow
us to detect slots in a transverse edge in two orientations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Square

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} {C : Cap D} (S : Square C)
  {i j k l : ι} {r t u w : ℝ} {x y : X}

/-- Active reps: slot classes in the image of the shift difference,
taken in a fixed gate at the source. -/
def active (i j : ι) (r : ℝ) :=
  S.H.map (C.R i j r 0 * (S.U i j - 1))

theorem active_le (e : S.Edge i j) : S.active i j r ≤ S.H := by
  rintro _ ⟨x,hx,rfl⟩
  exact S.rewrite e.src e.dst _ _ (S.H.sub_mem (S.stable_U e hx) hx)

theorem active_zero (e : S.Edge i j) (hx : x ∈ S.active i j r)
    (hk : x ∈ C.K i j r) : x = 0 := by
  obtain ⟨y,-,rfl⟩ := hx
  exact C.separate (C.gate_R e.ne ..) (C.below_R ..) hk

theorem active_mod (hx : x ∈ S.active i j r) :
    ∃ z ∈ S.H, S.U i j z ≡ z + x [SMOD C.K i j r] := by
  obtain ⟨z,hz,rfl⟩ := hx
  refine ⟨z,hz,?_⟩
  simpa using (SModEq.add (.refl z) (C.mod_R i j r 0 (S.U i j z - z)).symm)

theorem still_of_zero (h : ∀ ⦃i j⦄, S.Edge i j → S.active i j r = ⊥) : S.Still r := by
  intro i j e x hx
  rw [SModEq.sub_mem, ← C.zero_R (a := 0)]
  change _ ∈ (⊥ : Submodule E.R X)
  rw [← h e]
  exact ⟨x,hx,rfl⟩

private theorem active_stable (F : Module.End E.R X) (hf : Stable S.H F)
    (hR : ∀ x, C.R i j r 0 (F x) = F (C.R i j r 0 x))
    (hU : ∀ x, S.U i j (F x) = F (S.U i j x)) :
    Stable (S.active i j r) F := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨F x,hf hx,?_⟩
  change C.R i j r 0 (S.U i j (F x) - F x) = F (C.R i j r 0 (S.U i j x - x))
  rw [hU, ← map_sub, hR]

theorem active_slice (hk : S.Free k) (hi : k ≠ i) (hj : k ≠ j) (a w) :
    Stable (S.active i j r) (D.slice (axis k) a w) :=
  S.active_stable _ (S.slice hk _ _) ((C.watch_R hi hj).slice _ _)
    ((S.watch_U hk hi hj).slice _ _)

theorem active_R (e : S.Edge i j) (f : S.Edge k l)
    (hi : k ≠ i) (hj : k ≠ j) (hl : l ≠ i) (t a) :
    Stable (S.active i j r) (C.R k l t a) :=
  S.active_stable _ (S.rewrite f.src f.dst ..)
    (C.commute_R e.ne hi.symm hl.symm hj r 0 t a)
    (fun x => (S.commute_U f hi hj t a x).symm)

/-- Two orientations on one edge, summed. -/
def testMap (i j : ι) : X × X →ₗ[E.R] X :=
  (S.U i j - 1).coprod (S.U j i - 1)

/-- Vanishing of the two-input test. -/
def Null (i j : ι) (r : ℝ) (x y : X) :=
  S.U i j x - x + (S.U j i y - y) ∈ C.K i j r

variable {S}

theorem Null.symm (h : S.Null i j r x y) : S.Null j i r y x := by
  rwa [Null, C.sym, add_comm]

theorem Still.null (h : S.Still r) (e : S.Edge i j) (hx : x ∈ S.H) (hy : y ∈ S.H) :
    S.Null i j r x y := by
  refine (C.K i j r).add_mem (SModEq.sub_mem.mp (h e _ hx)) ?_
  rw [C.sym]
  exact SModEq.sub_mem.mp (h e.symm _ hy)

theorem Null.slice (h : S.Null i j r x y)
    (hk : S.Free k) (hi : k ≠ i) (hj : k ≠ j) (a w) :
    S.Null i j r (D.slice (axis k) a w x) (D.slice (axis k) a w y) := by
  rw [Null, (S.watch_U hk hi hj).slice, (S.watch_U hk hj hi).slice,
    ← map_sub, ← map_sub, ← map_add]
  exact C.stable_slice hi hj _ _ h

/-- Transfer vanishing along a path, using one controlled leaf. -/
theorem Null.via (h : S.Null i j t x y) (e : S.Edge i j) (f : S.Edge k j)
    (hne : i ≠ k) (hx : x ∈ S.H) (hy : y ∈ S.H)
    (hg : D.On x (gate i u w)) (hg' : D.On y (gate i u w))
    (hw : 0 ≤ w) (hw' : w ≤ 5*S.v) (hr : 0 ≤ r) (ht : w + r ≤ t) :
    S.Null k j r x y := by
  have gate_x := (S.watch_U e.src hne e.ne).on hg
  have gate_y := (S.watch_U e.src e.ne hne).on hg'
  refine C.peel_K (j := k) hne e.ne ((gate_x.sub hg).add (gate_y.sub hg')) ?_
  have md := ((S.replace_left e f hx).sub (.refl x)).add
    ((S.replace_right e.symm f.symm _ hy).sub (.refl y))
  rw [← SModEq.zero]
  apply (md.symm.mono ((C.anti hw').trans le_sup_left)).trans
  exact SModEq.zero.mpr ((C.tri _ _ _ hw hr) (C.anti ht h))

namespace Returns

variable {n : ℕ}

/-- The fixed space cannot meet the image of shift-minus-one on a slot. -/
private theorem rigid (ret : S.Returns n r) (step : Step D n) (e : S.Edge i j)
    (hf : S.U i j x ≡ x [SMOD C.K i j r])
    (hd : ∃ z ∈ S.H, S.U i j z ≡ z + x [SMOD C.K i j r]) :
    x ∈ C.K i j r := by
  obtain ⟨z,hz,h⟩ := hd
  have hp (m : ℕ) : (S.U i j ^ m) z ≡ z + m • x [SMOD C.K i j r] := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      apply ((S.stable_K (i := i) (j := j) e.src e.dst).mod ih).trans
      rw [map_add, map_nsmul, succ_nsmul', ← add_assoc]
      exact h.add (hf.nsmul _)
  have hn := SModEq.sub_mem.mp ((hp n).symm.trans (ret e _ hz))
  rw [add_sub_cancel_left] at hn
  rw [← C.zero_R (a := 0)] at hn ⊢
  exact step.inj (by dsimp; rw [smul_zero, ← map_nsmul, hn])

private theorem cross (ret : S.Returns n r) (step : Step D n) (e : S.Edge i j)
    (hx : x ∈ S.active i j r) (hy : y ∈ S.active i j r)
    (h : S.Null i j r x y) :
    S.U i j x ≡ y [SMOD C.K i j r] := by
  have stable : Stable (C.K i j r) (S.U i j) := S.stable_K e.src e.dst
  rw [SModEq.sub_mem]
  apply ret.rigid step e
  · have hb := stable h
    rw [map_add, map_sub, map_sub, S.inverse e.symm _ (S.active_le e hy)] at hb
    rw [map_sub, SModEq.sub_mem]
    convert hb using 1; abel
  · obtain ⟨u,hu,hu'⟩ := S.active_mod hx
    obtain ⟨v,hv,hv'⟩ := S.active_mod hy
    refine ⟨_, S.H.sub_mem (S.stable_U e hu) hv, ?_⟩
    rw [map_sub]
    have hm := (stable.mod hu').sub hv'
    rwa [map_add, add_sub_add_comm] at hm

/-- The two tests detect a pair of active representatives. -/
theorem detect (ret : S.Returns n r) (step : Step D n) (e : S.Edge i j)
    (hx : x ∈ S.active i j r) (hy : y ∈ S.active i j r)
    (h : S.Null i j r x y) (h' : S.Null j i r x y) :
    x = 0 ∧ y = 0 := by
  have he := ret.cross step e hx hy h
  have he' := ret.cross step e hy hx h'.symm
  have stable : Stable (C.K i j r) (S.U i j) := S.stable_K e.src e.dst
  have fix (m : ℕ) : (S.U i j ^ (2*m)) x ≡ x [SMOD C.K i j r] := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, pow_succ', pow_succ']
      exact (stable.mod ((stable.mod ih).trans he)).trans he'
  obtain ⟨m,rfl⟩ := step.odd
  have hfix : S.U i j x ≡ x [SMOD C.K i j r] := by
    have hr := ret e x (S.active_le e hx)
    rw [pow_succ'] at hr
    exact (stable.mod (fix m)).symm.trans hr
  have hz := S.active_zero e hx (ret.rigid step e hfix (S.active_mod hx))
  rw [hz,map_zero] at he
  exact ⟨hz, S.active_zero e hy (SModEq.zero.mp he.symm)⟩

end Returns
end Square
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
