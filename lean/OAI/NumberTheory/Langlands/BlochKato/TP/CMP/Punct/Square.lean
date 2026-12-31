module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Band

/-!
# Square shifts

Two tiny squares on an edge α,ζ, at a displacement (s,-s).
We work on the submodule H of elements in the first square
partnered, modulo the edge of thickness 20v, with the second.
The band and squares have width h ≪ v.

This forces shift operators on H at all remaining pairs i,j,
acting like the identity on the pair slot at depth 10v. We give
a construction out of rewrites and prove the key identities on
edge paths, without fine grading or exact shift assertions.
Cf. Synthetic II lines around 11798.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

/-- Square parameters. -/
structure Square {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} (C : Cap D) where
  α : ι
  ζ : ι
  ne : α ≠ ζ
  v : ℝ
  h : ℝ
  pos : 0 < h
  small : 10*h ≤ v
  a : ℝ
  b : ℝ
  s : ℝ

namespace Square

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} {C : Cap D} (S : Square C)
  {i j k l : ι} {r t u w : ℝ} {x y : X}

/-- Remaining axes. -/
def Free (i : ι) : Prop := i ≠ S.α ∧ i ≠ S.ζ

/-- Oriented remaining edge. -/
structure Edge (i j : ι) : Prop where
  src : S.Free i
  dst : S.Free j
  ne : i ≠ j

variable {S}

theorem Edge.symm (e : S.Edge i j) : S.Edge j i := ⟨e.dst, e.src, e.ne.symm⟩

variable (S)

theorem vpos : 0 < S.v := by linarith [S.pos, S.small]

theorem hle : S.h ≤ S.v := by linarith [S.pos, S.small]

/-- First or second square, with band. -/
abbrev cell (a b : ℝ) := C.band S.h ∩ (gate S.α a S.h ∩ gate S.ζ b S.h)

/-- Partnering map if a partner exists. -/
def P := C.R S.α S.ζ (20*S.v) (S.a + S.s)

/-- Elements with partners. -/
def H := D.part (S.cell S.a S.b) ⊓
  (D.part (S.cell (S.a+S.s) (S.b + -S.s))).comap S.P

theorem here (hx : x ∈ S.H) : D.On x (S.cell S.a S.b) := D.mem_part.mp hx.1

theorem there (hx : x ∈ S.H) : D.On (S.P x) (S.cell (S.a+S.s) (S.b + -S.s)) :=
  D.mem_part.mp hx.2

theorem below (hx : x ∈ S.H) : D.On x C.below := (S.here hx).left.right

theorem mod_P (x) : S.P x ≡ x [SMOD C.K S.α S.ζ (20*S.v)] := C.mod_R ..

theorem mem_H (hx : D.On x (S.cell S.a S.b))
    (hy : D.On y (S.cell (S.a+S.s) (S.b + -S.s)))
    (he : x ≡ y [SMOD C.K S.α S.ζ (20*S.v)]) : x ∈ S.H := by
  have e : S.P x = y :=
    C.eq_R (hy.right.left.widen (by linarith [S.hle, S.vpos])) hy.left.right he
  subst y
  exact ⟨hx.mem, hy.mem⟩

theorem stable {F : Module.End E.R X} (hc : ∀ a b, D.Keeps F (S.cell a b))
    (hk : Stable (C.K S.α S.ζ (20*S.v)) F) : Stable S.H F :=
  fun x hx => S.mem_H (hc _ _ (S.here hx)) (hc _ _ (S.there hx))
    (hk.mod (S.mod_P x).symm)

theorem slice (hi : S.Free i) (a w) : Stable S.H (D.slice (axis i) a w) :=
  S.stable (fun _ _ _ h => h.slice ..) (C.stable_slice hi.1 hi.2 _ _)

theorem slice_rest (a w) : Stable S.H (D.slice (rest S.α S.ζ) a w) :=
  S.stable (fun _ _ _ h => h.slice ..) (C.stable_slice_rest _ _)

theorem rewrite (hi : S.Free i) (hj : S.Free j) (r a) :
    Stable S.H (C.R i j r a) :=
  S.stable (fun _ _ _ h =>
    (C.band_R h.left.left).inter
      (((C.watch_R hi.1.symm hj.1.symm).on h.right.left).inter
        ((C.watch_R hi.2.symm hj.2.symm).on h.right.right)))
    (C.stable_R hi.1 hi.2)

/-- Reduce additive assertions on H to narrow inputs. -/
theorem localize (hi : S.Free i) {Q : X → Prop}
    (add : ∀ x y, Q x → Q y → Q (x+y))
    (leaf : ∀ x ∈ S.H, ∀ u, D.On x (gate i u S.v) → Q x) :
    ∀ x ∈ S.H, Q x :=
  fun _ hx => (D.boxed_axis (S.below hx) i).induction (cont_axis i) S.vpos Q add
    (fun _ => leaf _ (S.slice hi _ _ hx) _ (D.on_slice ..))

/-- Shift an edge via the partner. -/
def U (i j : ι) :=
  C.R S.ζ j S.h S.b * (C.R S.α i S.h S.a * S.P)

theorem mod_U (e : S.Edge i j) (hx : x ∈ S.H) :
    S.U i j x ≡ x [SMOD C.K i j (10*S.v)] := by
  -- Remove both outer edges from the path α-i-j-ζ via rewrites.
  let A := C.K S.α i S.h
  let B := C.K S.ζ j S.h
  let K := C.K i j (10*S.v)
  have path : C.K S.α S.ζ (20*S.v) ≤ A ⊔ (B ⊔ K) := by
    have tri := C.tri i j S.ζ (show 0 ≤ 10*S.v by linarith [S.vpos]) S.pos.le
    rw [C.sym j S.ζ, sup_comm] at tri
    apply le_trans _ (sup_le_sup_left tri A)
    exact (C.anti (by linarith [S.hle, S.vpos])).trans
      (C.tri S.α i S.ζ S.pos.le (show 0 ≤ 10*S.v + S.h by linarith [S.vpos, S.pos]))
  have h₁ : C.R S.α i S.h S.a (S.P x - x) ∈ B ⊔ K :=
    C.kill_mod ((C.stable_R S.ne e.dst.1.symm).sup
      (C.stable_R e.src.1.symm e.dst.1.symm))
      (path (SModEq.sub_mem.mp (S.mod_P x)))
  have h₂ := C.kill_mod (a := S.b) (C.stable_R e.src.2.symm e.dst.2.symm) h₁
  rw [map_sub, C.fix_R _ (S.here hx).right.left (S.below hx), map_sub,
    C.fix_R _ (S.here hx).right.right (S.below hx)] at h₂
  exact SModEq.sub_mem.mpr h₂

theorem below_U (i j x) : D.On (S.U i j x) C.below := C.below_R ..

theorem watch_P (hi : S.Free i) : D.Watches S.P (axis i) :=
  C.watch_R hi.1 hi.2

theorem move_U (e : S.Edge i j) (hx : x ∈ S.H) (hi : D.On x (gate i u w)) :
    D.On (S.U i j x) (gate i (u + S.s - 2*S.h) (w + 4*S.h)) :=
  (C.watch_R e.src.2 e.ne).on
    (C.move e.src.1.symm (S.there hx).right.left
      ((S.watch_P e.src).on hi) (S.there hx).left.left S.pos.le)

theorem move_U' (e : S.Edge i j) (hx : x ∈ S.H) (hj : D.On x (gate j u w)) :
    D.On (S.U i j x) (gate j (u + -S.s - 2*S.h) (w + 4*S.h)) :=
  C.move e.dst.2.symm
    ((C.watch_R S.ne.symm e.src.2.symm).on (S.there hx).right.right)
    ((C.watch_R e.dst.1 e.ne.symm).on ((S.watch_P e.dst).on hj))
    (C.total_R.on (S.there hx).left.left) S.pos.le

theorem stable_K (hk : S.Free k) (hl : S.Free l) : Stable (C.K k l r) (S.U i j) :=
  (C.stable_R hk.2.symm hl.2.symm).comp
    ((C.stable_R hk.1.symm hl.1.symm).comp (C.stable_R hk.1.symm hl.1.symm))

theorem watch_U (hk : S.Free k) (hi : k ≠ i) (hj : k ≠ j) :
    D.Watches (S.U i j) (axis k) :=
  (C.watch_R hk.2 hj).comp ((C.watch_R hk.1 hi).comp (S.watch_P hk))

theorem commute_U (e : S.Edge k l) (hi : k ≠ i) (hj : k ≠ j) (r a x) :
    C.R k l r a (S.U i j x) = S.U i j (C.R k l r a x) :=
  C.eq_R ((S.watch_U e.src hi hj).on (C.gate_R e.ne ..)) (S.below_U ..)
    ((S.stable_K e.src e.dst).mod (C.mod_R ..).symm)

theorem as_rewrite (e : S.Edge i j) (hx : x ∈ S.H)
    (hi : D.On x (gate i u w)) (hw : w + 4*S.h ≤ 10*S.v) :
    S.U i j x = C.R i j (10*S.v) (u+S.s-2*S.h) x :=
  (C.eq_R ((S.move_U e hx hi).widen hw) (S.below_U ..) (S.mod_U e hx).symm).symm

theorem stable_via (e : S.Edge i j) {p : Submodule E.R X} (hp : p ≤ S.H)
    (hs : ∀ a w, Stable p (D.slice (axis i) a w))
    (hr : ∀ r a, Stable p (C.R i j r a)) :
    Stable p (S.U i j) := by
  intro x hx
  refine (D.boxed_axis (S.below (hp hx)) i).induction (cont_axis i) S.vpos
    (fun y => S.U i j y ∈ p) (fun _ _ hu hv => by rw [map_add]; exact p.add_mem hu hv) ?_
  intro a
  rw [S.as_rewrite e (hp (hs _ _ hx)) (D.on_slice ..) (by linarith [S.hle, S.vpos])]
  exact hr _ _ (hs _ _ hx)

theorem stable_U (e : S.Edge i j) : Stable S.H (S.U i j) :=
  S.stable_via e le_rfl (S.slice e.src) (S.rewrite e.src e.dst)

theorem inverse (e : S.Edge i j) : ∀ x ∈ S.H, S.U j i (S.U i j x) = x := by
  refine S.localize e.src (fun x y hx hy => by rw [map_add,map_add,hx,hy]) ?_
  intro x hx u hi
  have hm := S.move_U' e.symm (S.stable_U e hx) (S.move_U e hx hi)
  have he := S.mod_U e.symm (S.stable_U e hx)
  rw [C.sym] at he
  refine C.unique (hm.widen (by linarith [S.hle,S.vpos])) (hi.expand ?_ ?_)
    (S.below_U ..) (S.below hx) (he.trans (S.mod_U e hx))
    <;> linarith [S.pos,S.hle]

/-- Replace one endpoint modulo a short edge. -/
theorem replace_right (e : S.Edge i j) (f : S.Edge i k) :
    ∀ x ∈ S.H, S.U i j x ≡ S.U i k x [SMOD C.K j k (5*S.v)] := by
  refine S.localize e.src ?_ ?_
  · intro x y hx hy
    rw [map_add,map_add]
    exact hx.add hy
  intro x hx u hi
  have hg := (S.move_U e hx hi).sub (S.move_U f hx hi)
  have hw : 0 ≤ 5*S.v := by linarith [S.vpos]
  rw [SModEq.sub_mem]
  refine C.peel_K (j := j) (r := 5*S.v) e.ne f.ne (hg.widen (by linarith [S.hle])) ?_
  rw [← SModEq.sub_mem]
  apply ((S.mod_U e hx).mono
    ((C.anti (show 5*S.v ≤ 10*S.v by linarith [S.vpos])).trans le_sup_left)).trans
  apply (S.mod_U f hx).symm.mono
  exact (C.anti (by linarith)).trans (C.tri _ _ _ hw hw)

theorem replace_left (e : S.Edge j i) (f : S.Edge k i) (hx : x ∈ S.H) :
    S.U j i x ≡ S.U k i x [SMOD C.K j k (5*S.v)] := by
  have hu := S.stable_U f hx
  have he := (S.stable_K (i := j) (j := i) e.src f.src).mod
    (S.replace_right e.symm f.symm _ hu)
  rwa [S.inverse e.symm _ hu, S.inverse f _ hx, SModEq.comm] at he

theorem move_power (e : S.Edge i j) (hx : x ∈ S.H) (hi : D.On x (gate i u w)) (n : ℕ) :
    D.On ((S.U i j ^ n) x)
      (gate i (u + n * S.s - 2 * (n * S.h)) (w + 4 * (n * S.h))) := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ]
    exact (S.move_U e ((S.stable_U e).pow n hx) ih).expand (by linarith) (by linarith)

/-- Shifts act trivially at a depth. -/
def Still (r : ℝ) : Prop :=
  ∀ ⦃i j⦄, S.Edge i j → ∀ x ∈ S.H, S.U i j x ≡ x [SMOD C.K i j r]

/-- Return of the power. -/
def Returns (n : ℕ) (r : ℝ) : Prop :=
  ∀ ⦃i j⦄, S.Edge i j → ∀ x ∈ S.H, (S.U i j ^ n) x ≡ x [SMOD C.K i j r]

theorem still : S.Still (10*S.v) := fun _ _ e _ => S.mod_U e

variable {S}

theorem Still.mono (h : S.Still t) (hle : r ≤ t) : S.Still r :=
  fun _ _ e _ hx => (h e _ hx).mono (C.anti hle)

theorem Returns.mono {n : ℕ} (h : S.Returns n t) (hle : r ≤ t) : S.Returns n r :=
  fun _ _ e _ hx => (h e _ hx).mono (C.anti hle)

theorem Still.returns (h : S.Still r) (n) : S.Returns n r := by
  intro i j e x hx
  induction n with
  | zero => rw [pow_zero]; exact .rfl
  | succ n ih =>
    rw [pow_succ']
    exact (h e _ ((S.stable_U e).pow n hx)).trans ih

theorem Still.bound (h : S.Still r) (hr : 10*S.v ≤ r) (hs : |S.s| ≤ r/4)
    (e : S.Edge i j) (hx : x ∈ S.H) (hn : x ≠ 0) : |S.s| ≤ 2*S.v := by
  obtain ⟨u,hu⟩ := (D.boxed_axis (S.below hx) i).exists_slice (cont_axis i) S.vpos hn
  let y := D.slice (axis i) u S.v x
  have hy : y ∈ S.H := S.slice e.src _ _ hx
  have hi : D.On y (gate i u S.v) := D.on_slice ..
  have hm := S.move_U e hy hi
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  have eq : S.U i j y = y := by
    refine C.unique (a := u-r/2) (hm.expand ?_ ?_) (hi.expand ?_ ?_)
      (S.below_U ..) (S.below hy) (h e _ hy)
      <;> linarith [S.small, S.pos]
  rw [eq] at hm
  obtain ⟨p,hp⟩ := (hi.inter hm).nonempty hu
  simp only [gate, window, strip, Set.mem_inter_iff, mem_high, mem_low, axis_apply] at hp
  exact abs_le.mpr ⟨by linarith [S.pos, S.small], by linarith [S.pos, S.small]⟩

end Square
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
