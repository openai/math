module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Link

/-!
## Lowering the cutoff

A high comparison may be lowered across any aligned interval
(with regular jump), by testing divisibility at its legs. The
key is the diagonal/step law for reading the image from the low
frame. We keep quantitative control when doing this on a page.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u
variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type u} [CommRing A]

def Paired (i : ℤ) (x y : AinfC p →+* A) := ∀ f, i ≤ f → Associated (x (ξ p f)) (y (ξ p f))

namespace Paired
variable {i j : ℤ} {x y : AinfC p →+* A} (h : Paired i x y)
include h

lemma symm : Paired i y x := fun _ le => (h _ le).symm
lemma mono (le : i ≤ j) : Paired j x y := fun _ g => h _ (le.trans g)
lemma map {B : Type*} [CommRing B] (l : A →+* B) : Paired i (l.comp x) (l.comp y) :=
  fun _ le => (h _ le).map l

lemma jump_pair (le : i ≤ j) : Associated (x (jump p i j)) (y (jump p i j)) := by
  have g := jump_assoc p le
  refine (g.map x).trans (Associated.trans ?_ (g.map y).symm)
  rw [map_prod, map_prod]
  exact Associated.prod _ _ _ fun _ hf => h _ (Finset.mem_Ico.mp hf).1

end Paired

lemma ξ_dvd_jump (p : ℕ) [Fact p.Prime] {i j f : ℤ} (lo : i ≤ f) (hi : f < j) : ξ p f ∣ jump p i j :=
  dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_Ico.mpr ⟨lo, hi⟩)) (jump_assoc p (lo.trans hi.le)).symm.dvd

omit [Fintype ι] [DecidableEq ι] in
lemma jump_dvd {x : AinfC p →+* A} {i j : ℤ} (le : i ≤ j) (hp : IsUnit (p : A))
    {M : Sq ι A} {w : ℕ}
    (h : ∀ f, i ≤ f → f < j → CongMat (x (ξ p f) ^ w) M 0) :
    ∃ N, M = x (jump p i j) ^ w • N := by
  rw [← sub_zero M]
  refine CongMat.of_entry fun a b => dvd_trans (((jump_assoc p le).map x).pow_pow.dvd) ?_
  rw [map_prod, ← Finset.prod_pow]
  exact Finset.prod_dvd_of_coprime (fun _ _ _ _ e => (ξ_ξ_coprime _ hp e).pow) fun _ hf =>
    let ⟨lo, hi⟩ := Finset.mem_Ico.mp hf
    (h _ lo hi).entry a b

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : ℤ} {f : ℤ}
variable {x y : AinfC p →+* A} {c d : A} {M N : Sq ι A}

variable (D : S.Sees)

include D in
lemma step_germ (lo : i ≤ f) (hi : f < j) {P} (hx : S.Germ f x P) :
    ∃ L, IsUnit L ∧ (F.read f j).map P * (F.up i j).map x = (s.diag.map P) * L := by
  obtain ⟨L, u, e⟩ := F.step D (WithBot.coe_le_coe.mpr lo) (WithBot.coe_lt_coe.mpr hi)
  exact ⟨_, mmap_unit P u, by rw [← hx.read_map, ← Matrix.map_mul, e, Matrix.map_mul]⟩

variable {F}

lemma diag_factor (s : V.Size) {P Q : S.O →+* A} (h : P S.uniform ∣ Q S.uniform) :
    ∃ L, s.diag.map Q = s.diag.map P * L := by
  obtain ⟨u, e⟩ := h
  refine ⟨Matrix.diagonal fun i => u ^ s.weight i, ?_⟩
  rw [Size.diag, mmap_diag, mmap_diag, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; rw [map_pow, map_pow, e, mul_pow]

section
variable (pair : Paired i x y)
include D pair

lemma step_compatible (lo : i ≤ f) (hi : f < j) {P Q}
    (hx : S.Germ f x P) (hy : S.Germ f y Q)
    (eq : (F.read f j).map P * N = c • (F.read f j).map Q) :
    ∃ L, N * (F.up i j).map y = (F.up i j).map x * L := by
  obtain ⟨X, u, sx⟩ := F.step_germ D lo hi hx
  obtain ⟨Y, _, sy⟩ := F.step_germ D lo hi hy
  obtain ⟨W, e⟩ := diag_factor s (P := P) (Q := Q) (by rw [hx.xi, hy.xi]; exact (pair _ lo).dvd)
  refine ⟨c • (back X * (W * Y)), unit_cancel (mmap_unit P (F.read_unit (WithBot.coe_lt_coe.mpr hi))) ?_⟩
  rw [← Matrix.mul_assoc, eq, Matrix.smul_mul, sy, e, ← Matrix.mul_assoc _ ((F.up _ _).map x), sx, Matrix.mul_smul, mul_assoc,
    mul_assoc, mul_back_mul u]

variable (le : i ≤ j) (hp : IsUnit (p : A))
include le hp

lemma Seam.factor (h : F.Seam j x y c N) :
    ∃ W, (F.dn i j).map x * (N * (F.up i j).map y) = x (jump p i j) ^ s.w • W := by
  refine jump_dvd le hp fun f lo hi => CongMat.check ?_
  intro B _ l z
  have pu : IsUnit (p : B) := by simpa using hp.map l
  have nx : IsNilpotent ((l.comp x) (ξ p f)) := ⟨s.w, by rw [RingHom.comp_apply, ← map_pow, z]⟩
  obtain ⟨P, hx⟩ := S.germ pu nx
  obtain ⟨Q, hy⟩ := S.germ pu (nil_of_assoc nx (pair.map l f lo))
  obtain ⟨L, e⟩ := step_compatible D (pair.map l) lo hi hx hy (h l (WithBot.coe_lt_coe.mpr hi) hx hy)
  rw [Matrix.map_mul, Matrix.map_mul, mmap_comp, mmap_comp, e, mmap_zero, ← Matrix.mul_assoc, ← Matrix.map_mul, F.dn_up D (WithBot.coe_le_coe.mpr le),
    mmap_smul, RingHom.comp_apply, map_pow x]
  have t := map_dvd l (pow_dvd_pow_of_dvd (map_dvd x (ξ_dvd_jump p lo hi)) s.w)
  rw [z, zero_dvd_iff] at t
  rw [t, zero_smul, Matrix.zero_mul]

lemma Seam.solve (reg : IsRegular (x (jump p i j))) (h : F.Seam j x y c N) :
    ∃ W, (F.dn i j).map x * (N * (F.up i j).map y) = x (jump p i j) ^ s.w • W ∧
      ∀ r, x (jump p i j) = y (jump p i j) * r → F.Pass i j x y (r ^ s.n • W) N := by
  obtain ⟨W, e⟩ := h.factor D pair le hp
  have t : (F.up i j).map x * W = N * (F.up i j).map y := by
    apply smul_cancel (reg.pow s.w)
    rw [← Matrix.mul_smul, ← e, ← Matrix.mul_assoc, ← Matrix.map_mul, F.up_dn D (WithBot.coe_le_coe.mpr le),
      mmap_smul, mmap_one, map_pow, Matrix.smul_mul, one_mul]
  exact ⟨_, e, fun r d => by rw [Pass, d, Matrix.mul_smul, t, mul_pow, mul_smul]⟩

end

end Packet.Frame

namespace Bench
variable (b : Bench p A) {m : ℕ} {i j : ℤ} {x y : AinfC p →+* A}

structure Run (i : ℤ) (x y : AinfC p →+* A) : Prop where
  pair : Paired i x y
  axis : x (BKF.z p) = b.z ∨ y (BKF.z p) = b.z

variable {b}

lemma jump_ok (hx : x (BKF.z p) = b.z) (le : i ≤ j) (hi : j ≤ height m) :
    b.Good (rad p m) (x (jump p i j)) 2 := by
  refine (good_top hx m).of_dvd (map_dvd _ (dvd_trans ?_ (δ_dvd p (WithBot.coe_le_coe.mpr hi))))
  rw [← δ_mul_jump p (WithBot.coe_le_coe.mpr le)]
  exact dvd_mul_left ..

namespace Run
variable (h : b.Run i x y)
include h

lemma symm : b.Run i y x := ⟨h.pair.symm, h.axis.symm⟩
lemma mono (le : i ≤ j) : b.Run j x y := ⟨h.pair.mono le, h.axis⟩

lemma good (le : i ≤ j) (hi : j ≤ height m) :
    b.Good (rad p m) (x (jump p i j)) 2 := by
  rcases h.axis with a|a
  · exact jump_ok a le hi
  · exact (jump_ok a le hi).of_dvd (h.pair.jump_pair le).dvd

lemma sep (hi : i < height m) : Separated (b.put m (x (ξ p i))) := by
  rcases h.axis with a|a
  · exact sep_ξ a hi
  · exact sep_assoc (sep_ξ a hi) ((h.pair _ le_rfl).symm.map _)

end Run

variable (b)
abbrev pen (m : ℕ) (x : AinfC p →+* A) := (b.put m).comp x
abbrev Bill (m k : ℕ) {ι κ : Type*} (M : Matrix ι κ (b.page m)) := Cost (b.skin m) ((p : b.page m) ^ k) M
variable {b}

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
lemma Good.bill {d : A} {u k : ℕ} (h : b.Good (rad p m) d u) {M : Sq ι (b.page m)}
    (c : b.Bill m k (b.put m d • M)) : b.Bill m (u + k) M := by
  intro i j
  rw [pow_add, mul_assoc]
  apply h.cost
  rw [mul_left_comm]
  exact c i j
end Bench

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : ℤ} {f : ℤ}
variable {x y : AinfC p →+* A} {b : Bench p A} {m : ℕ}

variable {F} (D : S.Sees) (run : b.Run i x y) (le : i ≤ j) (hi : j ≤ height m)
    {N : Sq ι (b.page m)} {k : ℕ} {c : b.page m}
include D run le hi

lemma Seam.lower (h : F.Seam j (b.pen m x) (b.pen m y) c N)
    (cost : b.Bill m k N) :
    ∃ M, F.Pass i j (b.pen m x) (b.pen m y) M N ∧ b.Bill m (s.w * 2 + k) M := by
  have g := run.good le hi
  obtain ⟨r, e⟩ := (run.pair.jump_pair le).symm.dvd
  obtain ⟨W, t, a⟩ := h.solve D (run.pair.map (b.put m)) le (b.unit_p _) g.regular
  refine ⟨_, a (b.put m r) (by simp only [RingHom.comp_apply, e, map_mul]), ?_⟩
  refine Cost.smul ((g.pow s.w).bill ?_) (pow_mem (b.i_ball _ _) _)
  change b.Bill m k (b.put m _ • _)
  rw [map_pow]
  change b.Bill m k ((b.pen m x) (jump p i j) ^ s.w • W)
  rw [← t]
  exact (Cost.mul_right cost (Cost.map (fun _ => b.i_ball _ _) _)).mul_left (Cost.map (fun _ => b.i_ball _ _) _)

end Packet.Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
