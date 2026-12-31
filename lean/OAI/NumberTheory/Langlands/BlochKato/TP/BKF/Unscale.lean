module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Horizon
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Moves

/-!
## No residual p-denominators

By the boundary equation a forward platform for fee p^l c is
divisible by p^l (test after Z-localization and at colors).
This yields integral forward platforms, invertible up to fee
on the boundary, so backward platforms similarly unscale.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u
variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type u} [CommRing A]
variable {T : Test p A}

lemma Kit.fee_z (K : Kit p ι) (h : T.Sound) : ∃ n : ℕ, K.Fee T (T.Z ^ n) := by
  obtain ⟨a, r⟩ := h.ratio
  obtain ⟨m, d⟩ := r.1
  obtain ⟨n, g⟩ := T.exists_maskBound K.colors
  exact ⟨m + n, Or.inr ⟨_, _, r, g, by rw [pow_add]; exact mul_dvd_mul_right d _⟩⟩

omit [Fintype ι] [DecidableEq ι] in
lemma Test.Sound.unscale (h : T.Sound) (l : ℕ) (M : Sq ι A)
    (z : ∀ {B : Type u} [CommRing B], (p : B) ^ l = 0 → ∀ f : T.S →+* B, ∀ g, T.Color f g → M.map (f.comp T.loc) = 0) :
    ∃ N, M = (p : A) ^ l • N := by
  have c : CongMat (T.loc ((p : A) ^ l)) (M.map T.loc) 0 := by
    refine CongMat.check fun q e => h.checkMat q ?_
    intro B _ f g hg
    rw [mmap_zero, mmap_zero]
    exact z (by simpa using congrArg f e) (f.comp q) g hg
  rw [← sub_zero M]
  exact CongMat.of_entry fun i j =>
    (h.pair.pow_left l).dvd_of_away T.S (by simpa using c.entry i j)

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : Cut} {f : ℤ}
variable {x y : AinfC p →+* A} {c d : A} {M N : Sq ι A}

lemma in_unit (hx : IsUnit (x (δ p i))) : IsUnit ((F.inlet i).map x) :=
  unit_pair (B := (F.outlet i).map x)
    (by rw [← Matrix.map_mul, in_out, mmap_smul, mmap_one, map_pow]) (hx.pow _)

structure AtEdge (i : Cut) (x y : AinfC p →+* A) (g : Gp p) (c : A) (M : Sq ι A) : Prop where
  hx : IsUnit (x (δ p i))
  hy : IsUnit (y (δ p i))
  obs : F.num i x y M = F.den i x y c • (V.ρ g).map (scal x)

namespace AtEdge
variable {F} {g} (e : F.AtEdge i x y g c M)
include e

lemma eq :
    x (δ p i) ^ s.n • (M * (F.inlet i).map y) =
      c • y (δ p i) ^ s.n • ((F.inlet i).map x * (V.ρ g).map (scal x)) := by
  have t := e.obs
  rw [num, den, ← Matrix.mul_smul] at t
  apply smul_cancel (e.hx.pow s.w).isRegular
  have a := congrArg ((F.inlet i).map x * ·) t
  rw [← mul_assoc, ← Matrix.map_mul, in_out, mmap_smul, mmap_one, map_pow, Matrix.smul_mul, one_mul, Matrix.mul_smul] at a
  rw [a, mul_smul, mul_smul, smul_comm c]

lemma zero (d : c = 0) : M = 0 :=
  (F.in_unit e.hy).mul_right_cancel (smul_cancel (e.hx.pow s.n).isRegular (by rw [e.eq, d, zero_smul, zero_mul, smul_zero]))

lemma unit (d : IsUnit c) : IsUnit M := by
  have t : IsUnit ((V.ρ g).map (scal x)) := mmap_unit _ ((Group.isUnit g).map V.ρ)
  have u := unit_smul d (unit_smul (e.hy.pow s.n) ((F.in_unit e.hx).mul t))
  rw [← e.eq] at u
  have a := (unit_smul (back_unit (e.hx.pow s.n)) u).mul (back_unit (F.in_unit e.hy))
  rwa [← mul_smul, back_mul (e.hx.pow s.n), one_smul, mul_assoc, mul_back (F.in_unit e.hy), mul_one] at a

end AtEdge

variable (D : S.Sees) (h : T.Sound) {i : ℤ} (hi : T.Clean i)
include D hi

variable {F} in
lemma Platform.edge (pl : F.Platform h.bench i T.x T.y c M)
    {B : Type u} [CommRing B] (hp : IsNilpotent (p : B)) {l : T.S →+* B} {g} (hg : T.Color l g) :
    F.AtEdge i (l.comp T.xl) (l.comp T.yl) g (l (T.loc c)) (M.map (l.comp T.loc)) := by
  refine ⟨depth_unit (depth_δ p _) (T.Z_unit.map l) hp, depth_unit (depth_δ p _) (h.Y_unit.map l) hp, ?_⟩
  have t := pl.horizon D h hi hp hg
  rw [num, den, mmap_smul, mmap_smul, map_mul, map_mul, map_pow, map_pow, map_pow, Matrix.map_mul, Matrix.map_mul] at t
  exact t

lemma forward (hc : F.kit.Fee T c) : ∃ M, F.Platform h.bench i T.x T.y c M := by
  obtain ⟨l, M, pl⟩ := (F.platforms D h hi hc).1
  obtain ⟨N, rfl⟩ := h.unscale l M (fun z f _ hg => (pl.edge D h hi ⟨l, z⟩ hg).zero (by simp [z]))
  exact ⟨N, pl.remove⟩

lemma backward (hc : F.kit.Fee T c) : ∃ M, F.Platform h.bench i T.y T.x c M := by
  obtain ⟨n, d⟩ := F.kit.fee_z h
  obtain ⟨M, pf⟩ := F.forward D h hi d
  obtain ⟨l, N, pb⟩ := (F.platforms D h hi hc).2
  have e := pf.product D (h.run hi) pb
  obtain ⟨W, rfl⟩ : ∃ W, N = (p : A) ^ l • W := by
    refine h.unscale l N ?_
    intro B _ z f _ hg
    have u : IsUnit (M.map (f.comp T.loc)) := (pf.edge D h hi ⟨l, z⟩ hg).unit
      (by rw [map_pow]; exact (T.Z_unit.pow _).map f)
    exact u.mul_right_eq_zero.mp (by
      rw [← Matrix.map_mul, e, mmap_smul, map_mul, map_mul, map_pow _ (p : A), map_natCast, z, zero_mul, mul_zero, zero_smul])
  exact ⟨W, pb.remove⟩

variable {F}

lemma Platform.moves (pl : F.Platform h.bench i T.x T.y c M) (hc : IsUnit (T.loc c))
    {Mv} (e : M.map T.loc = T.loc c • Mv) :
    F.kit.Moves T i Mv := by
  refine Kit.moves_of_eval h ?_
  intro B _ hp f g hg
  have t := (pl.edge D h hi hp hg).eq
  rw [← mmap_comp, e, mmap_smul, Matrix.smul_mul, smul_comm] at t
  simp only [kit, F.up_bot]
  exact smul_cancel (hc.map f).isRegular t

end Packet.Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
