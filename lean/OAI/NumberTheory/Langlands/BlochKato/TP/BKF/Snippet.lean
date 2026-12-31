module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Flight

/-!
## Truncating crystal columns

Representatives in A[1/p], with growth bound and exact jet readings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open Matrix

namespace Bench
variable {p : ℕ} {R : Type*} [CommRing R]
    {b : Bench p R} {ν κ : Type} [Fintype ν] [Fintype κ] {n c k : ℕ}

lemma good_z (b : Bench p R) (hn : 1 < n) (a : ℕ) :
    b.Good n (b.z ^ a) (1 + a / (n - 1)) := by
  have h : b.Good n (b.z ^ (n - 1)) 1 := b.good (by omega) (u := 1) (v := 0) (by ring)
  have hp := h.pow (1 + a / (n - 1))
  rw [mul_one, ← pow_mul] at hp
  refine hp.of_dvd (pow_dvd_pow _ ?_)
  rw [mul_add, mul_one]
  have := Nat.mod_add_div a (n - 1)
  have := Nat.mod_lt a (show 0 < n - 1 by omega)
  omega

def Paid (b : Bench p R) (n k : ℕ) (M : Matrix ν κ (b.B n)) :=
  Cost (b.ball n) ((p : b.B n) ^ k) M

lemma paid (M : Matrix ν κ (b.B n)) : ∃ k, b.Paid n k M := by
  have aux x : ∃ k, ∀ a : ℕ, k ≤ a → (p : b.B n) ^ a * x ∈ b.ball n := by
    obtain ⟨k, h⟩ := b.clear x
    refine ⟨k, fun a le => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add_comm, pow_add, mul_assoc]
    exact mul_mem (pow_mem (natCast_mem ..) _) h
  obtain ⟨k, h⟩ := common_nat fun i => common_nat fun j => aux (M i j)
  exact ⟨k, h k le_rfl⟩
end Bench

variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma unit_aqp (p) [Fact p.Prime] : IsUnit (p : AQ p) := by
  rw [← map_natCast (incQ p)]
  exact IsLocalization.Away.algebraMap_isUnit _

variable {m c k : ℕ} {d : AinfC p}

def Coin (d : AinfC p) (k : ℕ) (x : (board p).page m) (q : AQ p) : Prop :=
  (∃ r, (p : AQ p) ^ k * q = incQ p r) ∧
    (board p).put m d ∣ putQ p m q - x

lemma coin (gd : (board p).Good (rad p m) d c)
    {x : (board p).page m} (h : (p : (board p).page m) ^ k * x ∈ (board p).skin m) :
    ∃ q, Coin d (c + k) x q := by
  obtain ⟨r, y, _, e⟩ := gd.lift h
  obtain ⟨q, u⟩ : (p : AQ p) ^ (c + k) ∣ incQ p r := ((unit_aqp p).pow _).dvd
  refine ⟨q, ⟨r, u.symm⟩, dvd_sub_comm.mpr ?_⟩
  have t := congrArg (putQ p m) u
  rw [put_inc, map_mul, map_pow, map_natCast] at t
  rw [← mul_assoc, ← pow_add, t, ← sub_eq_iff_eq_add', ← mul_sub] at e
  obtain ⟨w, v⟩ := (((board p).unit_p (rad p m)).pow (c + k)).exists_left_inv
  refine ⟨w * y, ?_⟩
  rw [mul_left_comm, ← e, ← mul_assoc, v, one_mul]

lemma coin_inc (x : AinfC p) :
    Coin d k ((board p).put m x) (incQ p x) :=
  ⟨⟨p ^ k * x, by simp⟩, by rw [put_inc, sub_self]; exact dvd_zero _⟩

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} {F : Frame s} {b : V.Column} (G : Frame (s.over b))

abbrev charge (p m a : ℕ) := a / (rad p m - 1)

variable (D : S.Sees)

/-- Close enough at both the origin (for the expansion modulo z^a)
and lower legs (for de Rham readings). -/
structure Snippet (m k a : ℕ) (M : V.Finny (AQ p)) : Prop where
  bottom : M.submatrix Sum.inr id = 1
  cost : ∃ N : V.Finny (AinfC p), (p : AQ p) ^ (k + charge p m a) • M = N.map (incQ p)
  close : CongMat ((board p).put m (δ p (topCut m) ^ s.w * z p ^ a)) (M.map (putQ p m)) (G.plume D m)

lemma snippets (big : F.Bigger G) (m) :
    ∃ k, ∀ a, ∃ M, G.Snippet D m k a M := by
  obtain ⟨k, pay⟩ := Bench.paid (G.plume D m)
  have bot := (G.plume_spec D m).bottom ((board p).unit_p _) (plume_sep p m) (cut_pos _) big
  refine ⟨s.w * 2 + 1 + k, fun a => ?_⟩
  have gd := ((Bench.good_top (b := board p) (x := .id _) rfl m).pow s.w).mul
    ((board p).good_z (n := rad p m) (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)) a)
  let M : V.Finny (AQ p) := of <| Sum.elim
    (fun i j => (coin gd (pay (.inl i) j)).choose) ((1 : Sq V.Pos (AinfC p)).map (incQ p))
  have entry (i j) : Coin (δ p (topCut m) ^ s.w * z p ^ a) (s.w * 2 + 1 + k + charge p m a)
      (G.plume D m i j) (M i j) := by
    cases i with
    | inl i =>
      rw [add_right_comm, add_assoc (s.w * 2)]
      exact (coin gd (pay (.inl i) j)).choose_spec
    | inr i =>
      rw [← mmap_one ((board p).put m)] at bot
      rw [show G.plume D m (.inr i) j = _ from Matrix.ext_iff.mpr bot i j]
      exact coin_inc _
  choose N h using fun i j => (entry i j).1
  exact ⟨M, mmap_one (ι := V.Pos) (incQ p), ⟨of N, Matrix.ext h⟩, CongMat.of_entry (fun i j => (entry i j).2)⟩

variable {G D} {a : ℕ} {M : V.Finny (AQ p)} (h : G.Snippet D m k a M)
include h

lemma Snippet.strip : CongMat ((board p).Z ^ a) (M.map (stripQ p)) (G.flight D m) := by
  rw [← mmap_flat (view_put p m)]
  apply (h.close.map ((board p).view m)).mono
  change _ ∣ (board p).base (_ * _ ^ a)
  rw [map_mul, map_pow _ (z p)]
  exact dvd_mul_left ..

lemma Snippet.read {f} (lt : f < height m) :
    CongMat (G.kit.leg f) (G.kit.decode f (topCut m) * M) b.tail := by
  have touch := ((Bench.good_ξ (b := board p) (x := .id _) rfl lt).pow s.w).touch' _ (put_inc p m)
  simp only [RingHom.id_apply, map_pow] at touch
  refine CongMat.check fun l z => ?_
  obtain ⟨r, e⟩ := touch.lift l z
  obtain ⟨P, g, de⟩ := G.decode_probe (x := r.comp ((board p).put m)) (l := l)
    (fun x => by rw [← e, put_inc]; rfl) z (topCut m)
  rw [Matrix.map_mul, de, ← mmap_flat e M, b.tail_map]
  have lt' := WithBot.coe_lt_coe.mpr lt
  have lo := h.close.mono (map_dvd _ (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (ξ_dvd_δ p lt') s.w) _))
  rw [lo.spec r (by rw [← put_inc, e, map_pow (incQ p)]; exact z)]
  exact ((G.plume_spec D m).map r).read lt' g

variable {n t j : ℕ} {N : V.Finny (AQ p)}

lemma Snippet.thick (g : G.Snippet D m j t N) (le : t ≤ a) :
    CongMat (incQ p (z p) ^ t) M N := reflect_strip ((h.strip.mono (pow_dvd_pow _ le)).trans g.strip.symm)

lemma Snippet.freq (g : G.Snippet D n j a N) (le : height m ≤ height n) :
    CongMat (incQ p (z p) ^ a) ((G.up (topCut m) (topCut n)).map (incQ p) * M)
      (incQ p (jump p (topCut m) (topCut n)) ^ s.n • N) := by
  apply reflect_strip
  rw [Matrix.map_mul, mmap_smul, map_pow, strip_inc, mmap_flat (strip_inc p)]
  apply (CongMat.refl.mul h.strip).trans
  rw [G.band D le]
  exact g.strip.symm.smul _

lemma Snippet.frob (i) (g : G.Snippet D n j t N) (e : height m + i = height n) (d : z p ^ t ∣ phi p i (z p ^ a)) :
    CongMat (incQ p (z p) ^ t) (M.map (phiQ p i)) N := by
  obtain ⟨l, el, r⟩ := G.frob D i e
  refine reflect_strip (CongMat.trans ?_ g.strip.symm)
  rw [← r]
  rw [map_pow] at d
  exact carry_formal (x := (phi p i).toRingHom) (q := (phiQ p i).toRingHom) (r := stripQ p)
    (fun _ => (congrArg (stripQ p) (phiQ_inc p i _)).trans (strip_inc p _))
    el h.strip d

lemma Snippet.compat {A : Type*} [CommRing A] (g : G.Snippet D m j t N) {T : Test p A} (ht : T.Sound) (hi : T.Clean (height m))
    {Mv} (hm : G.kit.Moves T (height m) Mv) {c} {L : Sq V.Wide A} (e : L.map T.loc = T.loc c • Mv) (d : T.Z ^ a ∣ T.Y ^ t) :
    CongMat (valR p A T.Z ^ a) (L.map (valR p A) * N.map T.yQ)
      (valR p A c • M.map T.xQ) := by
  obtain ⟨l, r, el, er, f⟩ := flight_test D ht hi hm e
  have aux (x : AinfC p →+* A) v :
      ht.bench.rational (extendQ x (incQ p v)) = ht.bench.base (x v) := by rw [transp_extendQ_inc]; rfl
  apply Bench.reflect_formal (C := ht.bench)
  rw [Matrix.map_mul, mmap_smul]
  apply (CongMat.refl.mul (carry_formal (aux T.y) er g.strip d)).trans
  change CongMat _ (L.map ht.bench.base * _) _
  rw [f]
  exact (carry_formal (aux T.x) el h.strip dvd_rfl).symm.smul _

end Packet.Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
