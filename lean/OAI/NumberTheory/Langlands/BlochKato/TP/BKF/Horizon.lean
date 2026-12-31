module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Tail

/-!
## The boundary equation

Switches on aligned tests recover the étale Galois action on the
p-nilpotent boundary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u
variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type u} [CommRing A]

abbrev scal (x : AinfC p →+* A) := x.comp (algebraMap ℤ_[p] _)
abbrev Surface.int (S : Surface p) := S.qp.comp (algebraMap ℤ_[p] ℚ_[p])

lemma Surface.Germ.int_map {x : AinfC p →+* A} {f P} (h : S.Germ f x P) (u) :
    P (S.int u) = scal x u := by
  change P (S.alg _) = _
  rw [← S.leg_scalar f, h.on]
  rfl

namespace Packet.Size
variable {V : Packet S ι} (s : V.Size)

lemma twist_raw (g) :
    S.uniform ^ s.n • s.raw.map (S.twist g) =
      S.twist g S.uniform ^ s.n • (s.raw * (V.ρ g).map S.int) := by
  have e x : S.embed (S.twist g x) = (S.gal g).toRingHom (S.embed x) := rfl
  have z x : S.embed (S.int x) = S.zet x := rfl
  apply mmap_inj S.embed_inj
  rw [mmap_smul, mmap_smul, map_pow, map_pow, e, mmap_exchange e, Matrix.map_mul, mmap_flat z, s.raw_spec, mmap_smul, map_pow, V.gal,
    Matrix.smul_mul, smul_comm]

variable {s}

lemma Echo.spin {P : S.O →+* A} {g σ R} (h : s.Echo P (P.comp (S.twist g)) σ R) :
    P S.uniform ^ (s.n + s.w) • R =
      P S.uniform ^ (s.n + s.w) • σ • (V.ρ g).map (P.comp S.int) := by
  obtain ⟨c, e⟩ : P (S.twist g S.uniform) ^ s.n ∣ P S.uniform ^ s.n :=
    pow_dvd_pow_of_dvd ((S.twist_xi g).map P).dvd _
  obtain ⟨L, t⟩ := s.raw_right
  have t' : L.map P * s.raw.map P = P S.uniform ^ s.w • 1 := by
    rw [← Matrix.map_mul, pair_comm t (S.reg.pow _), mmap_smul, map_pow, mmap_one]
  have u := congrArg (fun X => Matrix.map X P) (s.twist_raw g)
  simp only [mmap_smul, map_pow, Matrix.map_mul, mmap_comp] at u
  rw [Echo, mul_smul, u, smul_comm σ, RingHom.comp_apply] at h
  have a := congrArg (L.map P * ·) h
  simp only [Matrix.mul_smul, ← mul_assoc, t', Matrix.smul_mul, one_mul] at a
  rw [pow_add, e, mul_comm _ c]
  simp only [mul_smul]
  rw [a, smul_comm σ]

lemma Shadow.recover {x y : AinfC p →+* A} {P Q}
    (hx : S.Germ 0 x P) (hy : S.Germ 0 y Q)
    {k t H} (sh : s.Shadow k t H)
    (zx : x (ξ p 0) ^ k = 0) (zy : y (ξ p 0) ^ k = 0)
    {R σ} (eq : y (ξ p 0) ^ s.n • (H.map x * R) = (σ * x (ξ p 0) ^ s.n) • H.map y) :
    s.Echo P Q σ R := by
  have lift (x : AinfC p →+* A) : liftPhi x 0 = x := RingHom.ext fun _ => congrArg x (phi_zero ..)
  have ux := sh.eval hx zx
  have uy := sh.eval hy zy
  rw [lift] at ux uy
  have pu : IsUnit (p : A) := by simpa using S.punit.map P
  rw [ux, uy, Matrix.smul_mul, ← hx.xi, ← hy.xi] at eq
  refine smul_cancel (pu.pow t).isRegular ?_
  rw [smul_comm, eq, smul_comm]

end Packet.Size

variable {T : Test p A} {J : Type u} [CommRing J]

namespace Test.Sound
variable (h : T.Sound) {l : (ℕ → A) →+* J} {g : Gp p} {k}
    (q : ∀ x, l x = 0 ↔ x ∈ h.loss g k)
include q

lemma gust : l.comp (longPhi T.y) = (l.comp (longPhi T.x)).comp (ga p g) := by
  refine RingHom.ext fun a => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, q]
  convert h.loss_error g k a using 1
  funext m
  rw [error, ga_phi]
  rfl

lemma high_z : (l.comp (longPhi T.x)) (ξ p 0) ^ k = 0 := by
  rw [RingHom.comp_apply, ← map_pow, q]
  refine h.loss_tail (l := 0) fun _ _ => ?_
  rw [Pi.pow_apply, long_xi]

abbrev point (A : Type*) [CommRing A] (m : ℕ) : (ℕ → A) →+* A := Pi.evalRingHom _ m

omit [Fintype ι] [DecidableEq ι] in
lemma tail_eq {X Y : Sq ι (ℕ → A)} {n}
    (c : ∀ m, m ≥ n → CongMat (T.spot m ^ k) (X.map (point A m)) (Y.map (point A m))) :
    X.map l = Y.map l := by
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero, ← map_sub, q]
  exact h.loss_tail fun m le => (c m le).entry i j

omit q [Fintype ι] [DecidableEq ι] in
lemma detect_eq (q' : ∀ x, l x = 0 ↔ x ∈ h.loss g (k + 1)) {X Y : Sq ι A}
    {B : Type*} [CommRing B] (hp : IsNilpotent (p : B)) {z : T.S →+* B} (hg : T.Color z g)
    (eq : (l.comp (longPhi T.x)) (ξ p 0) ^ k • X.map (l.comp forever) =
      (l.comp (longPhi T.x)) (ξ p 0) ^ k • Y.map (l.comp forever)) :
    X.map (z.comp T.loc) = Y.map (z.comp T.loc) := by
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero, ← map_sub]
  refine h.loss_detect hp hg (k := k) ?_
  have t : (fun m => T.spot m ^ k * (X i j - Y i j)) = longPhi T.x (ξ p 0) ^ k * forever (X i j - Y i j) := by
    funext; rw [Pi.mul_apply, Pi.pow_apply, long_xi]; rfl
  rw [t, ← q', map_mul, map_pow, map_sub, map_sub, mul_sub, sub_eq_zero]
  exact Matrix.ext_iff.mpr eq i j

omit q in
include h in
lemma scal_long (l : (ℕ → A) →+* J) :
    scal (l.comp (longPhi T.x)) = (l.comp forever).comp (scal T.x) := by
  refine RingHom.ext fun a => congrArg l ?_
  funext m
  exact z_ext h.sep (scal (liftPhi T.x m)) (scal T.x) a

end Test.Sound

namespace Packet.Frame.Platform
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : ℤ} {f : ℤ}
variable {F} {c : A} {M : Sq ι A}
    (D : S.Sees) (h : T.Sound) (hi : T.Clean i)
    (pl : F.Platform h.bench i T.x T.y c M)
include D hi pl

lemma late_echo {l : (ℕ → A) →+* J} {g k}
    (q : ∀ x, l x = 0 ↔ x ∈ h.loss g k)
    {P} (hx : S.Germ 0 (l.comp (longPhi T.x)) P) :
    s.Echo P (P.comp (S.twist g))
      ((l.comp forever) (F.den i T.x T.y c))
      ((F.num i T.x T.y M).map (l.comp forever)) := by
  have hy : S.Germ 0 (l.comp (longPhi T.y)) _ := (h.gust q).symm ▸ hx.spin g
  obtain ⟨t, H, sh⟩ := s.shadow k
  have zx := h.high_z q
  have zy : (l.comp (longPhi T.y)) (ξ p 0) ^ k = 0 := by
    rw [← hy.xi, RingHom.comp_apply, ((S.twist_xi g).map P).pow_pow.eq_zero_iff, hx.xi, zx]
  refine sh.recover hx hy zx zy ?_
  have eq := (h.tail_eq q (n := i.toNat) (X :=
    longPhi T.y (ξ p 0) ^ s.n • (H.map (longPhi T.x) * (F.num i T.x T.y M).map forever))
    (Y := (forever (F.den i T.x T.y c) * longPhi T.x (ξ p 0) ^ s.n) • H.map (longPhi T.y)))
  simp only [mmap_smul, map_pow, map_mul, Matrix.map_mul] at eq
  refine eq (fun m le => ?_)
  have w x : Test.Sound.point A m ((longPhi x) (ξ p 0)) = x (ξ p m) := long_xi x m
  rw [w, w]
  exact pl.shadow D rfl (hi m (Int.toNat_le.mp le)) sh

variable {B : Type*} [CommRing B]

lemma horizon (hp : IsNilpotent (p : B)) {l : T.S →+* B} {g} (hg : T.Color l g) :
    (F.num i T.x T.y M).map (l.comp T.loc) =
      (F.den i T.x T.y c • (V.ρ g).map (scal T.x)).map (l.comp T.loc) := by
  obtain ⟨J, _, pu, w, q⟩ := h.loss_probe g (s.n + s.w + 1)
  obtain ⟨P, hx⟩ := S.germ pu (x := w.comp (longPhi T.x)) ⟨_, h.high_z q⟩
  have e := (pl.late_echo D h hi q hx).spin
  rw [hx.xi, show P.comp S.int = scal (w.comp (longPhi T.x)) from RingHom.ext hx.int_map, h.scal_long] at e
  refine h.detect_eq q hp hg ?_
  rw [mmap_smul]
  exact e

end Packet.Frame.Platform
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
