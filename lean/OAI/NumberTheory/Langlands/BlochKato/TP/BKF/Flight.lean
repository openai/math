module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Plume
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Transport

/-!
## Crystal columns in the formal ring

Pass to the formal completion; compare between cutoffs, along
Frobenius, and with test moves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u
variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type u} [CommRing A]

lemma ht_pos (m) : 0 < height m := by unfold height; omega
lemma cut_pos (m) : ↑(0 : ℤ) < topCut m := WithBot.coe_lt_coe.mpr (ht_pos m)

lemma plume_sep (p) [Fact p.Prime] (m) : Separated ((board p).put m (ξ p 0)) :=
  Bench.sep_ξ (b := board p) (x := .id _) rfl (ht_pos m)

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} {F : Frame s} {b : V.Column} (G : Frame (s.over b))
variable (D : S.Sees) {m n : ℕ} {C : Bench p A}

def flight (m) := (G.plume D m).map ((board p).view m)

lemma band (le : height m ≤ height n) :
    G.Band (topCut m) (topCut n) (board p).base (G.flight D m) (G.flight D n) := by
  have lm : m ≤ n := by unfold height at le; omega
  let r := (board p).restrict (rad_mono (p := p) lm)
  have h : G.Plume n ((board p).put m) ((G.plume D n).map r) :=
    ((G.plume_spec D n).map r).adjust (fun _ => Bench.restrict_i (rad_mono lm) _)
  have e := ((G.plume_spec D m).band ((board p).unit_p _) (plume_sep p _) (cut_pos _) D
    (WithBot.coe_le_coe.mpr le) h).map ((board p).view m)
  exact e

lemma frob (k : ℤ) (eq : height m + k = height n) :
    ∃ l : (board p).E →+* (board p).E, (∀ a, l ((board p).base a) = (board p).base (phi p k a)) ∧
      (G.flight D m).map l = G.flight D n := by
  unfold height at eq
  let x := (phi p k).toRingHom
  have e a b (h : k + a = b) r : x (phi p a r) = phi p b r := by subst b; exact (phi_add ..).symm
  have t : x (z p) ^ rad p m = z p ^ rad p n := by
    rw [← map_pow, ← phi_nat_z, ← phi_nat_z]
    exact e _ _ (by omega) _
  obtain ⟨l, f⟩ := (board p).extend (board p) x ⟨rad p m, by
    change z p ∣ x (z p) ^ _
    rw [t]; exact dvd_pow_self _ (rad_pos ..).ne'⟩
  obtain ⟨i, g, h, _⟩ := (board p).disk_map (board p) l x f (n := rad p m) (m := rad p n) (d := 0) (fun j => by
    rw [add_zero, pow_mul, pow_mul, show (board p).z = z p from rfl, t])
  have pi : G.Plume n ((board p).put n) ((G.plume D m).map i) :=
    ((G.plume_spec D m).map i).adjust (fun r => (h _).trans (congrArg _ (e _ _ (by omega) r)))
  refine ⟨_, f, ?_⟩
  rw [flight, flight, (G.plume_spec D n).unique ((board p).unit_p _) (plume_sep p _) (cut_pos _) pi, mmap_exchange g]

/-- Transfer to a test branch via formal expansion agrees with
transfer at the corresponding disk at every cutoff. -/
def Soar (C : Bench p A) (x : AinfC p →+* A) (l : (board p).E →+* C.E) :=
  (∀ a, l ((board p).base a) = C.base (x a)) ∧
  ∀ m, ∃ M, G.Plume m (C.pen m x) M ∧ M.map (C.view m) = (G.flight D m).map l

variable {x y : AinfC p →+* A}

lemma soar {d} (h : C.NearAxis x d) : ∃ l, G.Soar D C x l := by
  have t := h 1
  rw [pow_one] at t
  obtain ⟨l, e⟩ := (board p).extend C x ⟨_, t⟩
  refine ⟨l, e, fun m => ?_⟩
  obtain ⟨i, g, f, _⟩ := (board p).disk_map C l x e (n := rad p m) (m := rad p m) (d := d) (fun k =>
    (h _).trans (pow_dvd_pow _ (by rw [mul_add]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (rad_pos ..)) _)))
  exact ⟨_, ((G.plume_spec D m).map i).adjust (fun _ => f _), mmap_exchange g _⟩

variable {G D} {l r : (board p).E →+* C.E}

lemma Soar.band (h : G.Soar D C x l) (le : height m ≤ height n) :
    G.Band (topCut m) (topCut n) (C.base.comp x) ((G.flight D m).map l) ((G.flight D n).map l) := by
  rw [← show l.comp (board p).base = C.base.comp x from RingHom.ext h.1]
  exact (G.band D le).map l

/-- Go one cutoff up to test the column rule (alignment guarantees
matching leg there), then return via Band and Pass. -/
lemma Platform.flight (ax : x (z p) = C.z)
    (hx : G.Soar D C x l) (hy : G.Soar D C y r)
    (pair : Associated (x (ξ p (height m))) (y (ξ p (height m))))
    {M c} (h : G.Platform C (height m) x y c M) :
    M.map C.base * (G.flight D m).map r = C.base c • (G.flight D m).map l := by
  let n := m + 1
  have lt : height m < height n := by unfold height n; omega
  have e : Associated (jump p (topCut m) (topCut n)) (ξ p (height m)) := jump_assoc_succ _ _
  have rx := Bench.ξ_E_unit ax (height m)
  have ry := (pair.map C.base).isUnit_iff.mp rx
  obtain ⟨N, g, w⟩ := h n lt
  refine (w.map (C.view n)).edge D (WithBot.coe_le_coe.mpr lt.le)
    ((e.map (C.base.comp x)).isUnit_iff.mpr rx).isRegular
    ((e.map (C.base.comp y)).isUnit_iff.mpr ry).isRegular
    (hx.band lt.le) (hy.band lt.le) ?_
  obtain ⟨_, pl, el⟩ := hx.2 n
  obtain ⟨_, pr, er⟩ := hy.2 n
  rw [← el, ← er, ← Matrix.map_mul]
  have t := pl.edge (x := C.pen n x) (y := C.pen n y) (C.unit_p _) (Bench.sep_ξ ax lt)
    (WithBot.coe_lt_coe.mpr lt) (pair.map (C.put n)) pr g
  rw [t, mmap_smul]; rfl

variable (D)

lemma flight_test {T : Test p A} (h : T.Sound) (hi : T.Clean (height m)) {Mv}
    (hm : G.kit.Moves T (height m) Mv) {M : Sq V.Wide A} {c} (e : M.map T.loc = T.loc c • Mv) :
    ∃ l r : (board p).E →+* h.bench.E,
      (∀ a, l ((board p).base a) = h.bench.base (T.x a)) ∧
      (∀ a, r ((board p).base a) = h.bench.base (T.y a)) ∧
      M.map h.bench.base * (G.flight D m).map r = h.bench.base c • (G.flight D m).map l := by
  obtain ⟨k, g⟩ := pay_more D h hi hm e
  obtain ⟨l, hx⟩ := G.soar D (show h.bench.NearAxis T.x 0 from Bench.near_axis rfl _)
  obtain ⟨d, hy⟩ := h.ratio_nat
  obtain ⟨r, hy⟩ := G.soar D (show h.bench.NearAxis T.y d from hy)
  have t := g.flight rfl hx hy (hi _ le_rfl)
  rw [mmap_smul, map_mul, map_pow, Matrix.smul_mul, mul_smul] at t
  exact ⟨_, _, hx.1, hy.1, smul_cancel (h.bench.reg.pow k) t⟩

end Packet.Frame

namespace Bench
variable {C : Bench p A} {ν κ : Type}

omit [Fact p.Prime] in
lemma reflect_formal {a : ℕ} {M N : Matrix ν κ C.Coeff}
    (h : CongMat (C.Z ^ a) (M.map C.rational) (N.map C.rational)) :
    CongMat (C.loc C.z ^ a) M N :=
  CongMat.of_entry fun i j => C.dvd_rational.mp (by rw [map_sub]; exact h.entry i j)

end Bench

variable (p)

def clipEquiv := IsLocalization.algEquiv (Submonoid.powers (p : AinfC p)) (AQ p) (board p).Coeff
abbrev clip := (clipEquiv p).toRingEquiv.toRingHom
def stripQ := (board p).rational.comp (clip p)
def putQ (m) := ((board p).iQ (rad p m)).comp (clip p)
lemma clip_inc (x) : clip p (incQ p x) = (board p).loc x := (clipEquiv p).commutes x
lemma strip_inc (x) : stripQ p (incQ p x) = (board p).base x := congrArg (board p).rational (clip_inc p x)
lemma put_inc (m x) : putQ p m (incQ p x) = (board p).put m x := by rw [putQ, RingHom.comp_apply, clip_inc, Bench.iQ_loc]
lemma view_put (m x) : (board p).view m (putQ p m x) = stripQ p x := (board p).expn_iQ ..

variable {p} {ν κ : Type} {M N : Matrix ν κ (AQ p)}

lemma reflect_strip {a : ℕ}
    (h : CongMat ((board p).Z ^ a) (M.map (stripQ p)) (N.map (stripQ p))) :
    CongMat (incQ p (z p) ^ a) M N := by
  apply (Touch.equiv (clipEquiv p).toRingEquiv _).congr
  change CongMat (clip p _) _ _
  rw [map_pow, clip_inc]; exact Bench.reflect_formal h

variable {C : Bench p A} {x : AinfC p →+* A} {l : (board p).E →+* C.E}

lemma carry_formal {Q : Type*} [CommRing Q] {q : AQ p →+* Q} {r : Q →+* C.E}
    {a b : ℕ} {P} (eq : ∀ a, r (q (incQ p a)) = C.base (x a))
    (el : ∀ a, l ((board p).base a) = C.base (x a))
    (h : CongMat ((board p).Z ^ b) (M.map (stripQ p)) P)
    (d : C.z ^ a ∣ x (z p) ^ b) :
    CongMat (C.Z ^ a) ((M.map q).map r) (P.map l) := by
  have e v : r (q v) = l (stripQ p v) :=
    aq_ext (f := r.comp q) (g := l.comp (stripQ p)) (fun t => by rw [RingHom.comp_apply, RingHom.comp_apply, eq, strip_inc, el]) v
  rw [mmap_exchange e]
  exact (h.map l).mono (by
    rw [map_pow, el]
    simpa only [map_pow] using! map_dvd C.base d)

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
