module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Daylight

/-!
# Two gates and a path of clocks

On a region where two gates stay awake, continuity of all clocks along paths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open Gauge

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace Clock

/-- Power-controlled divisibility. -/
def Divides (R : Subring B) (v a b : B) : Prop :=
  ∃ (n : ℕ) (z : B), 0 < n ∧ b^n = a*z ∧ Clears R v (fun k => z^k)

lemma Divides.trans {R : Subring B} {v a b c : B}
    (h : Divides R v a b) (h' : Divides R v b c) : Divides R v a c := by
  obtain ⟨n, z, hn, hz, hc⟩ := h
  obtain ⟨m, t, hm, ht, hd⟩ := h'
  exact ⟨m*n, z*t^n, Nat.mul_pos hm hn,
    by rw [pow_mul, ht, mul_pow, hz, mul_assoc],
    by simpa only [mul_pow, pow_mul] using hc.mul (hd.comp (n * ·))⟩

structure Early (R : Subring B) (v : B) (p q : ℕ) (a b : B) (x : Clock B) : Prop where
  left : Divides R v a (x.r p)
  right : Divides R v b (x.r q)
  detector {s} (hs : Thin s) :
    ∃ w z, Detects x.mask (x.r p) (x.r q) s w z ∧
      Clears R v (fun n => w^n) ∧ Clears R v z

lemma Early.transfer {R : Subring B} {v a b : B} {p q : ℕ}
    {x y : Clock B} (h : Early R v p q a b x) (hpq : p ≠ q) (e : x.Edge y)
    (hc : ∀ z, x.mask.Packable z → Clears R v z) :
    Early R v p q a b y := by
  have hd (i : ℕ) : Divides R v (x.r i) (y.r i) := by
    obtain ⟨n, z, hn, hz, hpack⟩ := e.1.dvd i
    exact ⟨_, _, hn, hz, hc _ hpack⟩
  refine ⟨h.left.trans (hd p), h.right.trans (hd q), fun {s} hs => ?_⟩
  obtain ⟨w, z, hwz, hw, hz⟩ := e.1.detects hpq hs
  exact ⟨w, z, hwz, hc _ hw, hc _ hz⟩

lemma Early.of_ring (R : Subring B) (v : B) {p q : ℕ} (hpq : p ≠ q)
    (f : C →+* B) (hf : ∀ t, f t ∈ R) (x : Clock C) {a b : C}
    (ha : ∃ n : ℕ, a ∣ x.r p ^ n) (hb : ∃ n : ℕ, b ∣ x.r q ^ n) :
    Early R v p q (f a) (f b) (x.map f) := by
  have hd (u : C) (i : ℕ) (hu : ∃ n : ℕ, u ∣ x.r i ^ n) :
      Divides R v (f u) (f (x.r i)) := by
    obtain ⟨n, z, hz⟩ := hu
    refine ⟨n+1, f (z*x.r i), n.succ_pos, ?_, Clears.of_mem (fun _ => R.pow_mem (hf _) _)⟩
    rw [pow_succ, ← map_pow, hz, ← map_mul, mul_assoc, map_mul]
  refine ⟨hd _ _ ha, hd _ _ hb, fun {s} hs => ?_⟩
  obtain ⟨w, z, hwz⟩ := x.detects hpq hs
  exact ⟨_, _, hwz.map f, Clears.of_mem (fun _ => R.pow_mem (hf _) _),
    Clears.of_mem (fun _ => hf _)⟩

lemma Early.split {R : Subring B} {v a b : B} {p q : ℕ}
    {x : Clock B} (h : Early R v p q a b x)
    {s} (hs : Thin s) {r : Gauge B} (hr : ∀ n, r (1 - x.mask (s n)) = 0) :
    ∃ (y : B) (m : ℕ) (c d : ℕ → B), Clears R v c ∧ Clears R v d ∧
      (∀ n, r (y - a^(n+1)*c n) ≤ 0) ∧ ∀ n, (1-y)^(m*(n+1)) = b^(n+1)*d n := by
  obtain ⟨l, e, hl, he, ce⟩ := h.left
  obtain ⟨m, t, _, ht, ct⟩ := h.right
  obtain ⟨w, z, hwz, cw, cz⟩ := h.detector hs
  let i (n : ℕ) := l*(n+1)-1
  refine ⟨1 - x.r q*w, m, _, _, (ce.comp (·+1)).mul (cz.comp i),
    (ct.comp (·+1)).mul (cw.comp (fun n => m*(n+1))), fun n => ?_, fun n => ?_⟩
  · rw [← mul_assoc (a^_), ← mul_pow, ← he, ← pow_mul]
    have hi : i n + 1 = l*(n+1) := Nat.sub_add_cancel (Nat.mul_pos hl (Nat.succ_pos n))
    have heq := hwz (i n)
    rw [hi] at heq
    refine (r.of_dvd ?_).trans (hr (i n)).le
    exact ⟨1 - x.r q*w - _*z (i n), by
      rw [sub_mul, one_mul, mul_sub, heq, sub_self, sub_zero]⟩
  · rw [sub_sub_cancel, mul_pow, pow_mul, ht, mul_pow, mul_assoc]

variable [Algebra A B] {r : Gauge A} {w g a b : A} [IsLocalization.Away w B]
  {S : Submonoid A} {H : Dawn r a} {J : Dawn r b} {p q : ℕ}

lemma Early.ac (hr : r.Strong) (hw : w ∈ S) (ha : H.Awake g S) (hb : J.Awake g S)
    {x : Clock B}
    (h : Early ((r.here B hw).close (pieces B g)) (algebraMap A B w) p q
      (algebraMap A B a) (algebraMap A B b) x) :
    x.mask.AC (r.here B hw) := by
  by_contra hn
  obtain ⟨T, hT, hp, s, hs, he⟩ := Mask.bad_region _ hn
  obtain ⟨y, m, c, d, hc, hd, hy, hm⟩ := h.split hs he
  have hw' := hT hw
  let R := (r.here B hw').close (pieces B g)
  have hle : (r.here B hw).close (pieces B g) ≤ R :=
    close_anti (r.localize_anti B _ S _ hT) _
  have h0 := H.vanishing hr hw' (hc.mono hle) hy
  obtain ⟨η, hη, ηlt⟩ := exists_between (hb T hT hp)
  obtain ⟨k, hk⟩ := (ha.mono hT).tiny hw' h0 hη
  obtain ⟨z, hz, hz'⟩ := Clears.inverse_mod y (piece_clears B (w := w) g y)
    (pieces_mem ..) k
  apply ηlt.not_ge
  rw [← (J.load g).here_one B hw']
  refine J.vanishing hr hw' ((hd.mono hle).mul
    ((hz.mono (Gauge.le_close _ _)).comp (fun n => m*(n+1)))) fun n => ?_
  rw [← mul_assoc, ← hm]
  exact (Gauge.of_dvd _ (hz' _)).trans hk

lemma Early.ac_path (hr : r.Strong) (hw : w ∈ S) (ha : H.Awake g S) (hb : J.Awake g S)
    (hpq : p ≠ q) {x y : Clock B}
    (h : Early ((r.here B hw).close (pieces B g)) (algebraMap A B w) p q
      (algebraMap A B a) (algebraMap A B b) x)
    (e : x.Path y) : y.mask.AC (r.here B hw) := by
  suffices h' : Early ((r.here B hw).close (pieces B g)) (algebraMap A B w) p q
      (algebraMap A B a) (algebraMap A B b) y from h'.ac hr hw ha hb
  induction e with
  | refl => exact h
  | tail _ e ih =>
    exact ih.transfer hpq e (fun _ => Clears.packable (ih.ac hr hw ha hb)
      (piece_clears B g))

lemma ac_path [Algebra A C] [IsLocalization.Away g C]
    (hr : r.Strong) (hw : w ∈ S) (ha : H.Awake g S) (hb : J.Awake g S) (hpq : p ≠ q)
    (f : C →+* B) (hf : ∀ t, f (algebraMap A C t) = algebraMap A B t)
    (x : Clock C) (xa : ∃ n : ℕ, algebraMap A C a ∣ x.r p ^ n)
    (xb : ∃ n : ℕ, algebraMap A C b ∣ x.r q ^ n)
    {y : Clock B} (e : (x.map f).Path y) :
    y.mask.AC (r.here B hw) := by
  refine Early.ac_path hr hw ha hb hpq ?_ e
  rw [← hf a, ← hf b]
  refine Early.of_ring _ _ hpq f (fun t => (r.here B hw).le_close _ ?_) x xa xb
  obtain ⟨⟨u, _, n, rfl⟩, hu⟩ := IsLocalization.surj (Submonoid.powers g) t
  change t * algebraMap A C (g^n) = algebraMap A C u at hu
  exact ⟨u, n, by rw [← hf, mul_comm, ← map_mul, hu, hf]⟩

end Clock

namespace Mask

variable [Algebra A B] {r : Gauge A} {w : A} [IsLocalization.Away w B]
  {S T : Submonoid A}

/-- Continuity on a smaller region contradicts a thin-sequence witness. -/
lemma not_smaller (hw : w ∈ S) {x : Mask B} {s} (hs : Thin s)
    (he : ∀ n, r.here B hw (1 - x (s n)) = 0)
    [Algebra A C] {v : A} [IsLocalization.Away v C]
    (f : B →+* C) (hf : ∀ t, f (algebraMap A B t) = algebraMap A C t)
    (hT : S ≤ T) (hv : v ∈ T) (hp : 0 < r.region T 1) :
    ¬ (x.map f).AC (r.here C hv) := by
  intro h
  obtain ⟨ε, hε, hlt⟩ := exists_between hp
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1/2:ℝ) < 1 by norm_num)
  have hsn : mass (s n) ≤ δ := (hs.2 n).trans ((pow_le_pow_of_le_one
    (by norm_num) (by norm_num) (Nat.le_succ n)).trans hn.le)
  have h0 : r.here C hv (1 - (x.map f) (s n)) ≤ 0 := by
    obtain ⟨⟨a, b⟩, ha⟩ := IsLocalization.surj (Submonoid.powers w) (1 - x (s n))
    have hb : (b : A) ∈ S := Submonoid.powers_le.mpr hw b.prop
    rw [← he n, here, here, r.localize_spec _ _ _ _ hb ha,
      r.localize_spec _ _ _ _ (a := a) (hT hb)]
    · exact r.region_anti hT _
    · rw [map_apply, ← f.map_one, ← map_sub, ← hf, ← map_mul, ha, hf]
  apply hlt.not_ge
  rw [← r.here_one C hv, ← sub_add_cancel 1 ((x.map f) (s n))]
  exact (Gauge.add ..).trans ((add_le_add h0 (hd _ hsn)).trans (zero_add ε).le)

lemma numerator {x : Mask B} (h : x.AC (r.here B (Submonoid.mem_powers w)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, mass s ≤ δ →
      ∃ (a : A) (n : ℕ),
        x s * algebraMap A B (w^n) = algebraMap A B a ∧ r a ≤ ε := by
  obtain ⟨η, hη, hlt⟩ := exists_between hε
  obtain ⟨δ, hδ, hd⟩ := h η hη
  refine ⟨_, hδ, fun s hs => ?_⟩
  obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers w) (x s)
  change x s * algebraMap A B (w^n) = algebraMap A B a at ha
  have hlim := (hd s hs).trans_lt hlt
  rw [here, r.localize_spec _ _ _ _ (show w^n ∈ Submonoid.powers w from ⟨_, rfl⟩) ha] at hlim
  obtain ⟨m, hm⟩ := ((r.tendsto_powers w a).eventually (gt_mem_nhds hlim)).exists
  change r (w^m*a) < ε at hm
  exact ⟨_, n+m, by rw [pow_add, map_mul, ← mul_assoc, ha, mul_comm, ← map_mul], hm.le⟩
