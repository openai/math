module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Meter
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Ratio
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Match

/-!
## High-cut comparison matrices

On legs the drilled periods identify the two branches after
algebraic matching on clopens and taking account of ratio-log
translation. This gives a switch on a punctured disk with uniform
growth control after paying the fee. The spotless case (e.g.
pure Tate) uses no fee.

Matrices may be given separately after multiplying by any fee;
they are characterized by tests on all jets, not by any continuity
or equivariance premises.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u
variable {R : Type*} [CommRing R] {A : Type u} [CommRing A]
variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : Cut} {f : ℤ}

/-- Paid comparison at the indicated cutoff. -/
def Seam (i : Cut) (x y : AinfC p →+* A) (c : A) (M : Sq ι A) :=
  ∀ ⦃J : Type u⦄ [CommRing J] (l : A →+* J) {f : ℤ}, ↑f < i →
    ∀ {P Q}, S.Germ f (l.comp x) P → S.Germ f (l.comp y) Q →
      (F.read f i).map P * M.map l = l c • (F.read f i).map Q

def Offer (D : Subring A) (k : ℕ) (i : Cut) (x y : AinfC p →+* A) (c : A) :=
  ∃ M, F.Seam i x y c M ∧ Cost D ((p : A) ^ k) M

def tile (a : S.shore →+* A) (x : A) (g) (i : Bool) := (F.face i g).map (ev a x)

variable {a b : S.shore →+* A} {x : A}

lemma tile_eq (a : S.shore →+* A) (x g) : F.tile a x g false * F.tile a x g true = 1 := by
  rw [tile, tile, ← Matrix.map_mul, show F.face false g * F.face true g = 1 from mul_back (F.gauge_unit _), mmap_one]

lemma tile_clear (hv : V.Clear) (a : S.shore →+* A) (x g i) : F.tile a x g i = F.tile a 0 1 i := by
  obtain ⟨W, h⟩ := F.gauge_clear hv
  have e y r : (F.gauge r).map (ev a y) = W.map a := by rw [h, mmap_flat (ev_C a y)]
  cases i <;> simp only [tile, face, Bool.false_eq_true, ↓reduceIte, mmap_back _ (F.gauge_unit _), e]

variable {B : Type*} [CommRing B]

lemma tile_map (l : A →+* B) (a : S.shore →+* A) (x g i) : (F.tile a x g i).map l = F.tile (l.comp a) (l x) g i :=
  mmap_flat (poly_single (fun _ => by rw [ev_C, ev_C]; rfl) (by rw [ev_X, ev_X])) _

variable {T : Test p R}

def blend (s : T.S →+* A) (a : S.shore →+* A) (i : Bool) :=
  ∑ w : V.Shade, s (T.mask w.cell) • F.tile a 0 w.pick i

variable {r : R →+* A} {q : T.S →+* A} (h : T.Sound)

include h in
lemma blend_one (l : A →+* B) {g} (hg : T.Color (l.comp q) g) (a : S.shore →+* A) (i) :
    (F.blend q a i).map l = (F.tile a 0 g i).map l := by
  rw [blend, show ∀ A : Sq ι _, A.map l = l.mapMatrix A from fun _ => rfl, map_sum]
  obtain ⟨w, t, u⟩ := V.partition g
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · change (_ • _ : Sq ι A).map l = _
    rw [mmap_smul, ← RingHom.comp_apply, hg _ t, one_smul, tile, tile, F.face_congr i (Shade.match_pick t)]
  intro v _ ne
  change (_ • _ : Sq ι A).map l = _
  rw [mmap_smul, ← RingHom.comp_apply, h.color_zero hg (fun d => ne (u _ d)), zero_smul]

include h in
lemma blend_clear (hv : V.Clear) (q : T.S →+* A) (a : S.shore →+* A) (i) :
    F.blend q a i = F.tile a 0 1 i := h.checkMat q fun l g hg => by rw [F.blend_one h l hg, F.tile_clear hv]

section
variable {D : Subring A} {k : ℕ}
    (qr : ∀ x, q (T.loc x) = r x)
    (bd : ∀ x, r x ∈ D)
    (ca : F.Meter D k a) (cb : F.Meter D k b)
    (gb : ∀ y, T.RatioBound y → Guards D x (r y))
include qr bd ca

lemma blend_cost {z} (hz : T.MaskBound V.palette z) (i) :
    Cost D ((p : A) ^ k * r z) (F.blend q a i) := by
  refine Cost.sum fun w => ?_
  obtain ⟨t, e⟩ := hz.2 _ (V.cell_mem w)
  exact (ca.eval_zero _ _).shift (r t) (by rw [mul_assoc, ← qr z, ← map_mul, ← e, qr, mul_comm]) (bd _)

include h cb gb

lemma fees {c} (hc : F.kit.Fee T c) :
    ∃ C L z : A, z ∈ D ∧ (p : A) ^ (k + k) * r c = z * (C * L) ∧
      ∀ i, Cost D C (F.blend q a i) ∧ Cost D L (F.tile b x 1 i) := by
  rcases hc with clear|⟨y, z, hy, hz, w, rfl⟩
  · refine ⟨p ^ k, p ^ k, _, bd c, by rw [pow_add, mul_comm], fun i => ?_⟩
    rw [F.tile_clear clear, F.blend_clear h clear]
    exact ⟨ca.eval_zero _ _, cb.eval_zero _ _⟩
  · exact ⟨_, _, _, bd w, by rw [map_mul, map_mul, pow_add]; ring,
      fun i => ⟨F.blend_cost qr bd ca hz _, cb.eval _ _ (gb y hy)⟩⟩

end

variable (qr : ∀ x, q (T.loc x) = r x) {m : ℕ} {v : A}
    (vlog : r T.Z ^ rad p m * v = r T.Y ^ rad p m)
    (hlog : BoundedLog p v x)
    (da : S.Drilled m (r.comp T.x) a)
    (db : S.Drilled m (r.comp T.y) b)
include h qr vlog hlog da db

omit qr vlog hlog da db in
lemma blend_eq (q : T.S →+* A) (a : S.shore →+* A) : F.blend q a false * F.blend q a true = 1 :=
  h.checkMat q fun l g hg => by rw [Matrix.map_mul, F.blend_one h l hg, F.blend_one h l hg, ← Matrix.map_mul, F.tile_eq]

lemma meet_color (l : A →+* B) {P Q} (hf : f < height m)
    (hx : S.Germ f (l.comp (r.comp T.x)) P) (hy : S.Germ f (l.comp (r.comp T.y)) Q)
    {g} (hg : T.Color (l.comp q) g) :
    (F.read f (topCut m)).map P * (F.blend q a false).map l =
      (F.read f (topCut m)).map Q * (F.tile b x 1 false).map l := by
  rw [F.blend_one h l hg, tile_map, tile_map, map_zero]
  refine F.joint hf hx hy (da.map l) (db.map l) ?_ (hlog.map l) g ?_
  · change l (r _) ^ _ * _ = l (r _) ^ _
    rw [← map_pow, ← map_mul, vlog, map_pow]
  refine h.algebraic (l := l.comp r) ?_ hx hy
  intro u hu
  rw [RingHom.comp_apply, RingHom.comp_apply, ← qr, ← qr]
  exact hg.token u hu

lemma meet (l : A →+* B) {P Q} (hf : ↑f < topCut m)
    (hx : S.Germ f (l.comp (r.comp T.x)) P) (hy : S.Germ f (l.comp (r.comp T.y)) Q) :
    (F.read f (topCut m)).map P * (F.blend q a false).map l =
      (F.read f (topCut m)).map Q * (F.tile b x 1 false).map l :=
  h.checkMat (l.comp q) fun w g hg => by
    rw [Matrix.map_mul, Matrix.map_mul]
    exact F.meet_color h qr vlog hlog da db (w.comp l) (WithBot.coe_lt_coe.mp hf) (hx.map w) (hy.map w) hg

lemma offers {k} {D : Subring A} (bd : ∀ x, r x ∈ D)
    (ca : F.Meter D k a) (cb : F.Meter D k b)
    (gb : ∀ y, T.RatioBound y → Guards D x (r y))
    {c} (hc : F.kit.Fee T c) :
    F.Offer D (k + k) (topCut m) (r.comp T.x) (r.comp T.y) (r c) ∧
    F.Offer D (k + k) (topCut m) (r.comp T.y) (r.comp T.x) (r c) := by
  obtain ⟨C, L, z, hz, e, t⟩ := F.fees h qr bd ca cb gb hc
  constructor
  · refine ⟨_, ?_, ((t false).1.mul (t true).2).shift _ e hz⟩
    intro J _ l f hf P Q hx hy
    rw [mmap_smul, Matrix.map_mul, Matrix.mul_smul, ← mul_assoc, F.meet h qr vlog hlog da db l hf hx hy, mul_assoc,
      ← Matrix.map_mul, F.tile_eq, mmap_one, mul_one]
  · rw [mul_comm C] at e
    refine ⟨_, ?_, ((t false).2.mul (t true).1).shift _ e hz⟩
    intro J _ l f hf P Q hx hy
    rw [mmap_smul, Matrix.map_mul, Matrix.mul_smul, ← mul_assoc, ← F.meet h qr vlog hlog da db l hf hy hx, mul_assoc,
      ← Matrix.map_mul, F.blend_eq h, mmap_one, mul_one]

end Packet.Frame

namespace Bench
variable (b : Bench p R) (n : ℕ)

omit [Fact p.Prime] in
lemma tiny_lift {x : b.Punct n} {k : ℕ} (h : (p : b.Punct n) ^ k * x ∈ b.tiny n) :
    ∃ y, b.punch n y = x∧ (p : b.B n) ^ k * y ∈ b.ball n := by
  obtain ⟨z, h⟩ := h
  obtain ⟨y, e⟩ : (p : b.B n) ^ k ∣ b.j n z := ((b.unit_p _).pow _).dvd
  rw [RingHom.comp_apply, e, map_mul, map_pow, map_natCast] at h
  exact ⟨y, ((b.db_unit _).pow _).mul_left_cancel h, e ▸ b.j_ball _ _⟩

end Bench

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : Cut} {f : ℤ}

variable {F} {b : Bench p A} {n k : ℕ}

lemma Offer.disk {x y : AinfC p →+* b.B n} {c : b.B n}
    (ax : x (BKF.z p) = b.i n b.z ∨ y (BKF.z p) = b.i n b.z)
    (h : F.Offer (b.tiny n) k i ((b.punch n).comp x) ((b.punch n).comp y) (b.punch n c)) :
    F.Offer (b.ball n) k i x y c := by
  obtain ⟨M, h, t⟩ := h
  choose N e g using fun i j => b.tiny_lift n (t i j)
  refine ⟨Matrix.of N, ?_, g⟩
  have ne : (Matrix.of N).map (b.punch n) = M := Matrix.ext e
  subst M
  intro J _ l f hf P Q hx hy
  have pu : IsUnit (p : J) := by simpa using S.punit.map P
  have u : IsUnit (l (b.i n b.z)) := by
    rcases ax with d|d
    · rw [← d]; exact germ_z pu hx.nil_ξ
    · rw [← d]; exact germ_z pu hy.nil_ξ
  let u' : b.Punct n →+* J := IsLocalization.Away.lift _ u
  have l' : l = u'.comp (b.punch n) := (RingHom.ext fun _ => IsLocalization.Away.lift_eq (hg := u) ..).symm
  rw [l'] at hx hy ⊢
  exact h u' hf hx hy

variable (F)

def TopOffered (b : Bench p A) (m k : ℕ) (x y : AinfC p →+* A) (c : A) :=
  F.Offer (b.skin m) k (topCut m) ((b.put m).comp x) ((b.put m).comp y) (b.put m c)

lemma high (P : S.Sees) {T : Test p A} (h : T.Sound) {i} (hi : T.Clean i) :
    ∃ k, ∀ {c}, F.kit.Fee T c → ∀ m, i ≤ height m →
      F.TopOffered h.bench m k T.x T.y c ∧ F.TopOffered h.bench m k T.y T.x c := by
  obtain ⟨d, yd⟩ := h.ratio_nat
  obtain ⟨k, hk⟩ := F.meter P
  refine ⟨(d + k) + (d + k), fun {c} hc m le => ?_⟩
  have xd : h.bench.NearAxis T.x d := Bench.near_axis rfl _
  obtain ⟨a, da, ca⟩ := hk.drill xd m
  obtain ⟨b, db, cb⟩ := hk.drill (show h.bench.NearAxis T.y d from yd) m
  obtain ⟨v, x, e, log, gb⟩ := h.log_top hi le
  let l := h.bench.punch (rad p m)
  obtain ⟨r, t⟩ := F.offers h (h.through_loc _) e log (da.map l) (db.map l)
    (h.bench.db_tiny _)
    (ca.map l (fun _ => h.bench.tiny_of_ball _))
    (cb.map l (fun _ => h.bench.tiny_of_ball _)) gb hc
  exact ⟨Offer.disk (.inl rfl) r, Offer.disk (.inr rfl) t⟩

end Packet.Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
