module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Lower

/-!
## Reaching the formal base

Lower through an anchor cutoff one step above target. On every
sufficiently large page this gives a matrix linked both to its
top cutoff and the anchor. Coherence in the expansion ring
follows from uniqueness at the anchor. Uniform growth thus lands
us in the rational base, or in the actual base after scaling.
We keep track of the existence of links on all those pages,
to later check the boundary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u
variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type u} [CommRing A]

abbrev startPage (i : ℤ) := i.toNat
lemma page_le {m i} : startPage i ≤ m ↔ i < height m := by unfold startPage height; omega

namespace Bench
variable {b : Bench p A}

omit [Fintype ι] [DecidableEq ι] in
lemma returned {n : ℕ} (M : Sq ι b.E)
    (h : ∀ m, n ≤ m → ∀ i j, b.Bound (rad p m) (M i j)) :
    ∃ N : Sq ι A, N.map b.base = M := by
  refine mmap_lift _ fun i j => ?_
  obtain ⟨r, e⟩ := b.base_of_all (fun k => b.bound_mono (h (max n k) (le_max_left ..) i j)
    ((le_max_right n k).trans ((Nat.le_succ _).trans (Nat.lt_pow_self (Fact.out : p.Prime).two_le).le)))
  exact ⟨r, e.symm⟩

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
lemma Bill.bound {m k} {M : Sq ι (b.page m)} (h : b.Bill m k M) (i j) :
    b.Bound (rad p m) ((((p : b.E) ^ k) • (M.map (b.view m))) i j) := by
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← map_natCast (b.view m) p, ← map_pow, ← map_mul]
  exact h i j

omit [Fact p.Prime] in
lemma restrict_i {n m : ℕ} (le : m ≤ n) (x) : b.restrict le (b.i n x) = b.i m x :=
  Subtype.ext rfl

omit [Fact p.Prime] in
lemma restrict_exp {n m : ℕ} (le : m ≤ n) (x) : b.expn m (b.restrict le x) = b.expn n x := rfl

end Bench

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : ℤ} {f : ℤ}
variable {x y : AinfC p →+* A} {b : Bench p A} {m : ℕ}

def Platform (b : Bench p A) (i : ℤ) (x y : AinfC p →+* A) (c : A) (M : Sq ι A) :=
  ∀ m, i < height m → F.Link i (topCut m) (b.pen m x) (b.pen m y) (b.put m c) (M.map (b.put m))

variable {F} {c d : A} {M N : Sq ι A}

variable (D : S.Sees) (run : b.Run i x y)
include D run

lemma Link.page_unique {M N : Sq ι (b.page m)} {c}
    (lt : i < j) (hi : j ≤ height m)
    (h : F.Link i j (b.pen m x) (b.pen m y) c M)
    (g : F.Link i j (b.pen m x) (b.pen m y) c N) : M = N :=
  h.unique (x := b.pen m x) (y := b.pen m y) (i := i) (j := j) (f := i) (b.unit_p _) ((run.pair _ le_rfl).map (b.put m))
    (run.sep (lt.trans_le hi)) (WithBot.coe_lt_coe.mpr lt) D (WithBot.coe_le_coe.mpr lt.le)
    (run.good lt.le hi).regular (run.symm.good lt.le hi).regular g

lemma Link.cohere {n} (le : m ≤ n) {M : Sq ι (b.page m)} {N : Sq ι (b.page n)}
    (lt : i < j) (hi : j ≤ height m)
    (h : F.Link i j (b.pen m x) (b.pen m y) (b.put m c) M)
    (g : F.Link i j (b.pen n x) (b.pen n y) (b.put n c) N) :
    M.map (b.view m) = N.map (b.view n) := by
  let r := b.restrict (rad_mono (p := p) le)
  have t a : r (b.put n a) = b.put m a := Bench.restrict_i _ _
  have p' z : r.comp (b.pen n z) = b.pen m z := RingHom.ext fun _ => t _
  have g' := g.map r
  rw [p', p', t] at g'
  rw [h.page_unique D run lt hi g']
  exact mmap_flat (Bench.restrict_exp _) _

lemma Platform.product (h : F.Platform b i x y c M) (g : F.Platform b i y x d N) :
    M * N = (c * d) • 1 := by
  have lt := page_le.mp (le_refl (startPage i))
  apply mmap_inj (b.i_inj (rad p (startPage i)))
  rw [Matrix.map_mul, mmap_smul, mmap_one, map_mul]
  exact (h _ lt).product (x := b.pen _ x) (y := b.pen _ y) (i := i) (j := topCut (startPage i)) (f := i) (b.unit_p _) ((run.pair _ le_rfl).map (b.put _))
    (run.sep lt) (WithBot.coe_lt_coe.mpr lt) D (WithBot.coe_le_coe.mpr lt.le)
    (run.good lt.le le_rfl).regular (run.symm.good lt.le le_rfl).regular (g _ lt)

lemma Platform.unique (h : F.Platform b i x y c M) (g : F.Platform b i x y c N) : M = N :=
  have lt := page_le.mp (le_refl (startPage i))
  mmap_inj (b.i_inj _) ((h _ lt).page_unique D run lt le_rfl (g _ lt))

lemma Platform.seam (h : F.Platform b i x y c M) : F.Seam i x y c M := by
  intro J _ l f hf P Q hx hy
  have lt := page_le.mp (le_refl (startPage i))
  have pu : IsUnit (p : J) := by simpa using S.punit.map P
  have low : f < height (startPage i) := lt_trans (WithBot.coe_lt_coe.mp hf) lt
  have lift : ∃ q : b.page (startPage i) →+* J, ∀ a, q (b.put _ a) = l a := by
    rcases run.axis with ax|ay
    · exact (Bench.good_ξ ax low).lift_base l pu hx.nil_ξ
    · exact (Bench.good_ξ ay low).lift_base l pu hy.nil_ξ
  obtain ⟨q, e⟩ := lift
  have eq : q.comp (b.put _) = l := RingHom.ext e
  subst l
  exact (h _ lt).seam D (WithBot.coe_le_coe.mpr lt.le) q hf hx hy

lemma TopOffered.down {k} (le : i ≤ j) (hi : j ≤ height m)
    (h : F.TopOffered b m k x y c) :
    ∃ M, F.Link i j (b.pen m x) (b.pen m y) (b.put m c) M ∧
      F.Link i (topCut m) (b.pen m x) (b.pen m y) (b.put m c) M ∧
      b.Bill m (s.w * 2 + (s.w * 2 + k)) M := by
  obtain ⟨N, h, cost⟩ := h
  obtain ⟨P, g, k⟩ := h.lower D (run.mono le) hi le_rfl cost
  have e : F.Link j (topCut m) _ _ _ _ := ⟨_, h, g⟩
  have sj := e.seam D (WithBot.coe_le_coe.mpr hi)
  obtain ⟨M, f, c⟩ := sj.lower D run le hi k
  exact ⟨_, ⟨_, sj, f⟩, ⟨_, h, f.trans D (WithBot.coe_le_coe.mpr le) (WithBot.coe_le_coe.mpr hi) g⟩, c⟩

lemma late {k} (h : ∀ m, i < height m → F.TopOffered b m k x y c) :
    ∃ l M, F.Platform b i x y ((p : A) ^ l * c) M := by
  have hi {m} (hi : i < height m) : i + 1 ≤ height m := by omega
  choose M a g cost using fun m lt => (h m lt).down D run (show i ≤ i + 1 by omega) (hi lt)
  have lt := page_le.mp (le_refl (startPage i))
  let l := s.w * 2 + (s.w * 2 + k)
  let X := (p : b.E) ^ l • ((M _ lt).map (b.view _))
  have eq m lm : X = (p : b.E) ^ l • ((M m lm).map (b.view _)) := by
    unfold X
    rw [(a _ lt).cohere D run (page_le.mpr lm) (by omega) (hi lt) (a m lm)]
  obtain ⟨N, e⟩ := Bench.returned X (n := startPage i) (fun m le => by
    rw [eq m (page_le.mp le)]
    exact (cost m _).bound)
  refine ⟨l, N, fun m lm => ?_⟩
  have n : N.map (b.put m) = (p : b.page m) ^ l • M m lm := by
    apply mmap_inj (b.expn_inj _)
    rw [mmap_smul, map_pow, map_natCast]
    exact e.trans (eq m lm)
  rw [n, map_mul, map_pow, map_natCast]
  exact (g m lm).smul _

omit D run

lemma Platform.smul (h : F.Platform b i x y c M) (a : A) : F.Platform b i x y (a * c) (a • M) :=
  fun m lt => by rw [mmap_smul, map_mul]; exact (h m lt).smul _

lemma Platform.remove {n : ℕ} (h : F.Platform b i x y ((p : A) ^ n * c) ((p : A) ^ n • M)) :
    F.Platform b i x y c M := by
  intro m lt
  obtain ⟨a, e⟩ := ((b.unit_p (rad p m)).pow n).exists_left_inv
  have g := (h m lt).smul a
  rwa [mmap_smul, map_mul, map_pow, map_natCast, ← mul_smul, ← mul_assoc, e, one_smul, one_mul] at g

end Packet.Frame

lemma Test.Sound.run {T : Test p A} (h : T.Sound) {i} (hi : T.Clean i) :
    h.bench.Run i T.x T.y := ⟨hi, .inl rfl⟩

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : ℤ} {f : ℤ}

lemma platforms (D : S.Sees) {T : Test p A} (h : T.Sound) (hi : T.Clean i) {c} (hc : F.kit.Fee T c) :
    (∃ l M, F.Platform h.bench i T.x T.y ((p : A) ^ l * c) M) ∧
    (∃ l M, F.Platform h.bench i T.y T.x ((p : A) ^ l * c) M) := by
  obtain ⟨_, g⟩ := F.high D h hi
  exact ⟨late D (h.run hi) (fun m lt => (g hc m lt.le).1),
    late D (h.run hi).symm (fun m lt => (g hc m lt.le).2)⟩

end Packet.Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
