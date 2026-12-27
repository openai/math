module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Belfry

/-!
# Sharp slope in the minimal model

Take the frame-system module and base-change the model's own
resolution to it. The result gives a representable-cell resolution;
the width-zero block reads out the slots of the model. A sharp
bound on such cell resolutions thus imposes a bound on slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
open Plate Paint CategoryTheory

variable {F : Type} [Field F] {a b : VI F} {r : ℕ} {m : ℤ}

namespace Fan

/-- Slots on representable cells. -/
@[instance_reducible] def slots (P : Fan F) (ι : Type) : Fan F where
  Cell := P.Cell × ι
  width p := P.width p.1
  Idx a := P.Idx a × ι
  repr a :=
    ((P.repr a).prodCongr (Equiv.refl ι)).trans {
      toFun p := ⟨(p.1.1, p.2), p.1.2⟩
      invFun p := (⟨p.1.1, p.2⟩, p.1.2)
    }

variable (P : Fan F) {ι : Type}

theorem slots_one (t : P.Cell) (i : ι) :
    (P.slots ι).one (t, i) = slot i (P.one t) :=
  (slot_dot i (P.mkIdx t (𝟙 _))).symm

theorem slots_pull (f : a ⟶ b) :
    (P.slots ι).pull f = slotsMap (P.pull f) := by
  refine LinearMap.ext fun x => ?_
  induction x using Free.ind with
  | atom p =>
    rcases p with ⟨t, i⟩
    erw [pull_dot, ← slot_dot i t, slotsMap_slot, pull_dot, slot_dot]
    rfl
  | zero => simp
  | add _ _ h k => simp [h, k]
  | smul _ _ h => simp [h]

theorem slots_bare :
    ((P.slots ι).bare (a := a)) = slotsMap P.bare := by
  refine LinearMap.ext fun x => ?_
  induction x using Free.ind with
  | atom p =>
    rcases p with ⟨t, i⟩
    erw [bare_dot, ← slot_dot i t, slotsMap_slot, bare_dot, slot_dot]
    rfl
  | zero => simp
  | add _ _ h k => simp [h, k]
  | smul _ _ h => simp [h]

theorem slots_bare_apply (x : (P.slots ι).Val a) (t : P.Cell) (i : ι) :
    (P.slots ι).bare x (t, i) = P.bare (coord i x) t := by
  erw [slots_bare, ← coord_apply, coord_slotsMap]

end Fan

namespace Lacuna
variable {α : Type} {A : Alg α} (L : Lacuna A r)

theorem deg_nonneg (i : L.Θ) : 0 ≤ L.C.deg i := by
  by_cases hi : i = L.peg
  · rw [hi, L.deg_peg]
  · exact (L.other i hi).2.trans' (by decide)

end Lacuna

namespace Carillon

variable (S : Carillon F) (L : Lacuna S.A r)

/-- Restrict the frame module to act by the algebra model. -/
def restrict (a : VI F) : Action (S.fiber a) L.P :=
  (S.action a).restrict L.maps

theorem restrict_pull (f : a ⟶ b) :
    (S.restrict L b).Maps (S.restrict L a) (S.pull f) where
  toMaps := S.pull_maps f
  map_act x y := S.pull_act f x (L.φ y)

/-- Tensor differential on frame-module slots, for varying argument. -/
def diff : Op (S.slots L.Θ) (S.slots L.Θ) where
  app := L.C.δ (S.restrict L _)
  natural f x := by
    rw [Fan.slots_pull]
    exact (L.C.slotsMap_δ (S.restrict_pull L f) x).symm

theorem diff_peg (x : S.Val a) :
    (S.diff L).app (slot L.peg x) = slot L.peg (S.δ.app x) := by
  change L.C.δ _ _ = _
  rw [Curtain.δ_slot, L.pitch_peg, map_zero, add_zero, Belfry.fiber_δ]

theorem pure_diff_row (p : S.Cell × L.Θ) :
    ((S.fiber (S.width p.1)).pair L.C.toGrade).Pure ((S.diff L).row p)
      (S.rk p.1 + L.C.rk p.2) (S.deg p.1 + L.C.deg p.2 - 1) := by
  refine L.C.δ_pure (S.restrict L _) L.full.toSound
    (x := (S.slots L.Θ).one p) ?_
  exact Fan.On.one (P := S.slots L.Θ) (t := p)
    (H := fun q => S.rk q.1 + L.C.rk q.2 = _ ∧ S.deg q.1 + L.C.deg q.2 = _)
    ⟨rfl, rfl⟩

theorem vertex_diff (t : S.Cell) (i : L.Θ) (n : ℕ) :
    (S.slots L.Θ).bare ((S.diff L).row (t, i)) (S.vertex n, L.peg) = 0 := by
  by_cases hi : i = L.peg
  · erw [hi, Fan.slots_bare_apply, Operator.row, Fan.slots_one, S.diff_peg, coord_slot_self]
    exact S.vertex_δ t n
  · have h : Over (fun p : S.Cell × L.Θ => 0 < S.deg p.1 + L.C.deg p.2)
        ((S.slots L.Θ).bare ((S.diff L).row (t, i))) := by
      refine (S.pure_diff_row L (t, i)).map ?_
      rintro ⟨j, k⟩ ⟨-, hk⟩
      change S.deg j.cell + L.C.deg k = S.deg t + L.C.deg i - 1 at hk
      erw [Fan.bare_dot]
      refine .atom ?_
      change 0 < S.deg j.cell + L.C.deg k
      have := S.deg_nonneg t
      have := (L.other i hi).2
      omega
    by_contra hne
    exact (by simpa [L.deg_peg] using h _ hne : False)

/-- Tensor frame module with the model's stabilization resolution. -/
@[instance_reducible] def peal : Belfry F where
  toFan := S.slots L.Θ
  deg t := S.deg t.1 + L.C.deg t.2
  rk t := S.rk t.1 + L.C.rk t.2
  δ := S.diff L
  square := L.C.δδ (S.restrict L _) L.full.toSound
  deg_δ t j hj := (S.pure_diff_row L t j hj).2
  rk_δ t j hj := (S.pure_diff_row L t j hj).1
  le_rk t := (S.le_rk _).trans (le_add_of_nonneg_right (L.full.rk_nonneg _))
  deg_nonneg t := add_nonneg (S.deg_nonneg _) (L.deg_nonneg _)
  vertex n := (S.vertex n, L.peg)
  deg_vertex n := by rw [S.deg_vertex, L.deg_peg, add_zero]
  rk_vertex n := by rw [S.rk_vertex, L.rk_peg, add_zero]
  width_vertex n := S.width_vertex n
  eq_vertex := by
    rintro ⟨t, i⟩ h
    change S.deg t + L.C.deg i = 0 at h
    by_cases hi : i = L.peg
    · rw [hi, L.deg_peg, add_zero] at h
      exact Prod.ext (S.eq_vertex t h) hi
    · have := S.deg_nonneg t
      have := (L.other i hi).2
      omega
  vertex_δ t := S.vertex_diff L t.1 t.2

theorem peal_quiet : (S.peal L).Quiet := by
  rintro ⟨t, i⟩ ⟨j, k⟩ hj
  change 0 < (S.width j.cell).rank
  by_contra! h
  have hj0 : (S.width j.cell).rank = 0 := by omega
  have hle : (S.width t).rank ≤ (S.width j.cell).rank := j.mat.rank_le
  have ht0 : (S.width t).rank = 0 := by omega
  obtain ⟨hr, hd⟩ := S.pure_diff_row L (t, i) (j, k) hj
  change S.rk j.cell + L.C.rk k = S.rk t + L.C.rk i at hr
  rw [S.rk_eq, S.rk_eq, hj0, ht0, add_right_inj] at hr
  have hki : k ≠ i := by
    change S.deg j.cell + L.C.deg k = S.deg t + L.C.deg i - 1 at hd
    intro he
    rw [S.width_zero _ hj0, S.width_zero _ ht0, he] at hd
    omega
  -- Distinct slots in the same rank: no differential component by triangularity.
  apply hj
  change L.C.δ (S.restrict L (S.width t)) ((S.slots L.Θ).one (t, i)) (j, k) = 0
  rw [Fan.slots_one, ← coord_apply,
    L.full.coord_δ _ (n := L.C.rk i) (.slot le_rfl) hr.ge, coord_slot_ne hki, map_zero]
  rfl

/-!
## Clear through the rank bound

The fiber at `a` is quasi-isomorphic, through rank `r`, to
the regular-module curtain, shifted up in rank by `a.rank`.
The latter resolves the stabilization module, whose rank-by-rank
augmentation transports to detection by the frame vertex.
-/

/-- Algebra model to the fiber of the frame module. -/
def strike (a : VI F) : Free L.β →ₗ[ℚ] S.Val a := (S.enter a).comp L.φ

theorem strike_maps (a : VI F) :
    L.P.reg.Maps (S.restrict L a) (S.strike L a) a.rank where
  toMaps := by simpa only [strike, zero_add] using (S.enter_maps a).toMaps.comp L.maps.toMaps
  map_act x y := by
    change S.enter a (L.φ (L.P.mul x y)) = _
    rw [L.maps.map_mul]
    exact (S.enter_maps a).map_act ..

theorem strike_qi (a : VI F) (n : ℤ) (hn : n ≤ r) :
    L.P.QI (S.fiber a) (S.strike L a) a.rank n := by
  rw [← zero_add (a.rank : ℤ)]
  exact D.QI.comp (S.enter_qi a _) (L.qi n hn) (S.enter_maps a).toMaps L.maps.toMaps

theorem bare_strike_u (a : VI F) (n : ℕ) :
    S.bare (S.strike L a (L.P.u n)) = dot (S.vertex (n + a.rank)) := by
  rw [strike, LinearMap.comp_apply, L.maps.map_u, S.bare_enter]

theorem peal_clear (n : ℕ) (hn : n ≤ r) : (S.peal L).Clear n := by
  intro a ha x d hx hxδ haug
  obtain ⟨k, rfl⟩ : ∃ k, n = k + a.rank := ⟨n - a.rank, by omega⟩
  rw [Nat.cast_add] at hx ⊢
  obtain ⟨w, z, hw, hz, hwδ, hzδ⟩ := D.QI.surj
    (L.full.tensor_qi (r := k) (S.strike_maps L a)
      (fun i hi => S.strike_qi L a i (by omega))) hx hxδ
  obtain ⟨y, c, hy, hyδ⟩ := L.resolve k (by omega) hw hwδ
  let v := slotsMap (S.strike L a) y + z
  refine ⟨v, ((S.strike_maps L a).slotsMap_pure hy).add hz, ?_⟩
  have hv : (S.peal L).δ.app v = x - c • slot L.peg (S.strike L a (L.P.u k)) := by
    change L.C.δ (S.restrict L a) (_ + _) = _
    rw [map_add, ← L.C.slotsMap_δ (S.strike_maps L a), hyδ, map_sub, map_smul, slotsMap_slot,
      sub_add_eq_add_sub, ← hzδ]
    rfl
  rw [hv]
  have he := (S.peal L).vertex_coeff_δ v (k + a.rank)
  rw [hv, map_sub, map_smul, Finsupp.sub_apply, haug, zero_sub, neg_eq_zero,
    Finsupp.smul_apply] at he
  change c • (S.slots L.Θ).bare _ (S.vertex (k + a.rank), L.peg) = 0 at he
  rw [Fan.slots_bare_apply, coord_slot_self, bare_strike_u, dot, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at he
  rw [he, zero_smul, sub_zero]

/-- Sharp belfry test forces model slots onto or above the line.
Take width zero, putting each slot next to the rank-zero vertex. -/
theorem blocked (h : SharpBelfry F) : L.Blocked := by
  intro i
  obtain ⟨n, hn⟩ : ∃ n : ℕ, L.C.rk i = n :=
    ⟨(L.C.rk i).toNat, (Int.toNat_of_nonneg (L.full.rk_nonneg i)).symm⟩
  have := L.rk_le i
  have h' := h (S.peal L) n (S.peal_clear L n (by omega)) (S.peal_quiet L)
    (S.vertex 0, i) (by change S.rk (S.vertex 0) + L.C.rk i = _; simp [hn])
    (S.width_vertex 0)
  change _ ≤ S.deg (S.vertex 0) + L.C.deg i at h'
  rwa [← hn, S.deg_vertex, zero_add] at h'

namespace Reply

variable {S : Carillon F} {u : Request F r m} (R : S.Reply u)

theorem chain (x : u.T.Val a) :
    S.δ.app (R.f.app x) = R.f.app (u.T.δ.app x) := by
  induction x using Free.ind with
  | atom i =>
    rw [u.T.dot_eq i, R.f.natural₀, u.T.δ.natural₀, R.f.natural₀, S.δ.natural₀]
    exact congrArg _ (R.chain_row i.cell)
  | zero => simp
  | add _ _ h k => simp [h, k]
  | smul _ _ h => simp [h]

variable (M : Lacuna S.A r)

/-- `c` is an admissible representative relative to this reply. -/
structure Represents (c : Free M.β) : Prop where
  pure : M.P.Pure c r (2 * m - 2)
  cycle : M.P.δ c = 0
  class_eq : ∃ z, (S.fiber ⟨0⟩).Pure z r (2 * m - 1) ∧
    S.strike M ⟨0⟩ c + S.δ.app z = R.f.app u.z

theorem exists_representative : ∃ c, R.Represents M c := by
  have hx : (S.fiber ⟨0⟩).Pure (R.f.app u.z) r (2 * m - 2) :=
    R.f.on (K := fun i => S.rk i = r ∧ S.deg i = 2 * m - 2) u.deg_z fun i hi =>
      (R.pure_row i).change rfl hi
  obtain ⟨c, z, hc, hz, hd, h⟩ := D.QI.surj₀ (S.strike_qi M ⟨0⟩ r le_rfl) hx
    (by rw [Belfry.fiber_δ, R.chain, u.closed_z, map_zero])
  exact ⟨c, hc, hd, z, hz.change rfl (by omega), h⟩

end Reply
end Carillon

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
