module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Rhythm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Ricci
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Ricci amplifier

Calculus of estimates for the curvature operator in our waveform ring.
We treat different systems of derivatives, for the physical and boosted
frames respectively; estimates here apply equally well in either frame.

Companion to ADS, “From transverse states to a vacuum metric.”
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band

open ZoomCalc
open scoped Matrix ComplexConjugate
open Filter

variable [Request] [Design] [Block] [Radii.Spec] [Arts]

open R EE

namespace Jazz
scoped notation "Ix" => Fin 4
scoped notation "Mat" => Matrix Ix Ix R
end Jazz
open scoped Jazz

abbrev Link := Ix → Ix → Ix → R
abbrev Kit := CoordD Ix R

/-- Traits we will use of a system of derivatives. -/
structure Sound (D : Kit) : Prop where
  price {p x} (i : Ix) : Price p x → Price p (D i x)
  chord {k x} (i : Ix) : Chord k x → Chord k (D i x)
  echo {v b x} (i : Ix) : Echo v b x → Echo v (b ^^ stripe v i) (D i x)
  thin {x} (i : Ix) : Thin x → Thin (D i x)
  const (i : Ix) (z : KC) : D i (R.c z) = 0

structure Moving (D : K → Kit) : Prop where
  arc {f : K → R} (i : Ix) : Arc f → Arc (fun t => D t i (f t))

attribute [tune_rule] Sound.price Sound.chord Sound.echo Sound.thin Moving.arc

variable {D : Kit} {p q r : ℝ} {x y : R} {v : Bool}
variable {k l : Note}

@[tune_rule +contrast] lemma Sound.contrast (s : Sound D) (i)
    (h : Price p (x-y)) : Price p (D i x - D i y) := by
  rw [← map_sub]; exact s.price i h

lemma Sound.note [FourierTheory] [IntegrationTheory]
    (s : Sound D) (k i x) : note k (D i x) = D i (note k x) :=
  R.commute (map_add _) 0 (fun h => by simpa using s.price i h) (fun h => s.chord i h) k x

lemma ee_half : (EE.half : R) = R.half := by
  have e : (2:R) * EE.half = 1 := by
    rw [EE.half, ← map_ofNat (algebraMap ℚ R), ← map_mul]; norm_num
  linear_combination R.half * e - (EE.half : R) * two_half

namespace Ricci

variable {U G H : Mat} {A B : Link}

@[tune_rule] lemma price_gamma (s : Sound D) (u : Price p U) (g : Price q G) :
    Price (p+q) (gamma D U G) := by
  unfold gamma christ
  simp only [CoordD.dm_apply, ee_half]
  tune_price [s,u,g]
  price []

@[tune_rule] lemma price_drift (s : Sound D) (a : Price p A) :
    Price p (drift D A) := by
  unfold drift; tune_price [s,a]; price []

@[tune_rule] lemma price_double (a : Price p A) (b : Price q B) :
    Price (p+q) (double A B) := by
  unfold double; tune_price [a,b]; price []

@[tune_rule] lemma price_tilt (u : Price p U) (h : Price q H) (a : Price r A) :
    Price (p+q+r) (tilt U H A) := by
  unfold tilt; tune_play [u,h,a]

@[tune_rule] lemma price_lip (s : Sound D) (u : Price p U) (h : Price q H) (a : Price r A) :
    Price (p+q+min 0 r) (lip D U H A) := by
  unfold lip; tune_price [s,u,h,a]; price []

@[tune_rule] lemma price_twist (s : Sound D) (a : Price p A) (b : Price q B) :
    Price (min 0 p + q) (twist D A B) := by
  unfold twist; tune_price [s,a,b]; price []

lemma price_key (s : Sound D) (u : Price 0 U) (g : Price 0 G) (h : Price p H) :
    Price p (key D U G H) := by
  dsimp only [key]; tune_price [s,u,g,h]; price []

lemma price_nix {X : Mat} (s : Sound D) (u : Price 0 U) (g : Price 0 G)
    (h : Price p H) (x : Price q X) :
    Price (p+q) (nix D U G H X) := by
  dsimp only [nix]; tune_price [s,u,g,h,x]; price []

section Comparison

variable {U' G' : Mat} {A' B' : Link}

variable {p' q' : ℝ}

@[tune_rule +contrast] lemma diff_gamma (s : Sound D)
    (u : Band.Plain (Price p U')) (g : Band.Plain (Price q G))
    (du : Price p' (U-U')) (dg : Price q' (G-G')) :
    Price (min (p'+q) (p+q')) (gamma D U G - gamma D U' G') := by
  unfold Band.Plain at u g
  intro i j k
  simp only [Pi.sub_apply, gamma, christ, CoordD.dm_apply, ee_half]
  tune_price +contrast [s,u,g,du,dg]
  price []

@[tune_rule +contrast] lemma diff_drift (s : Sound D) (h : Price p (A-A')) :
    Price p (drift D A - drift D A') := by
  unfold drift
  tune_price +contrast [s,h]
  price []

@[tune_rule +contrast] lemma diff_double
    (a : Band.Plain (Price p A')) (b : Band.Plain (Price q B))
    (da : Price p' (A-A')) (db : Price q' (B-B')) :
    Price (min (p'+q) (p+q')) (double A B - double A' B') := by
  unfold Band.Plain at a b
  unfold double
  tune_price +contrast [a,b,da,db]
  price []

lemma diff_lip (s : Sound D) (u : Price 0 U') (a : Price 0 A) (h : Price p H)
    (du : Price q (U-U')) (da : Price q (A-A')) :
    Price (p+q) (lip D U H A - lip D U' H A') := by
  unfold lip tilt
  tune_price (cap := p+q) +contrast [s,u,a,h,du,da]
  price []

lemma diff_twist (s : Sound D)
    (a : Price 0 A) (a' : Price 0 A') (b : Price p B) (b' : Price p B')
    (da : Price q (A-A')) (db : Price (p+q) (B-B')) :
    Price (p+q) (twist D A B - twist D A' B') := by
  unfold twist
  tune_price +contrast [s,a,a',b,b',da,db]
  price []

lemma diff_key (s : Sound D)
    (u : Price 0 U) (u' : Price 0 U') (g : Price 0 G) (g' : Price 0 G')
    (h : Price p H) (du : Price q (U-U')) (dg : Price q (G-G')) :
    Price (p+q) (key D U G H - key D U' G' H) := by
  have a : Price 0 (gamma D U G) := by simpa using price_gamma s u g
  have a' : Price 0 (gamma D U' G') := by simpa using price_gamma s u' g'
  have da : Price q (gamma D U G - gamma D U' G') := by
    simpa using diff_gamma s u' g du dg
  exact diff_twist s a a' (by simpa using price_lip s u h a)
    (by simpa using price_lip s u' h a') da (diff_lip s u' a h du da)

end Comparison

section Taylor

variable [ArcTheory]

/-- Metric relatively integral/regular. -/
structure Good (G : Mat) : Prop extends R.Poise G where
  symm : G.IsSymm

lemma Good.metric (g : Good G) : IsMetric G :=
  ⟨g.symm,g.unit⟩

omit [ArcTheory] in
lemma Good.add (g : Good G) (h : H.IsSymm) (sm : High 0 H) :
    Good (G+H) :=
  ⟨g.toPoise.perturb (by simpa), g.symm.add h⟩

lemma change_gamma (s : Sound D) (g : Good G) (w : Good (G+H)) (h : Price p H) :
    Price p (gamma D (G+H)⁻¹ (G+H) - gamma D G⁻¹ G) := by
  rw [gamma_change D G H g.metric w.metric]
  tune_price [s,g.inv,w.price,w.inv,h]
  price []

lemma change_gamma_linear (s : Sound D) (g : Good G) (w : Good (G+H)) (h : Price p H) :
    Price (2*p) (gamma D (G+H)⁻¹ (G+H) - gamma D G⁻¹ G -
      lip D G⁻¹ H (gamma D G⁻¹ G)) := by
  rw [gamma_change D G H g.metric w.metric, lip, lip, add_sub_add_left_eq_sub, ← tilt_sub]
  tune_price [g.inv,h,change_gamma s g w h]
  price []

/-- Taylor estimate with cubic remainder (no derivative loss). -/
theorem taylor (s : Sound D) (g : Good G) (w : Good (G+H)) (h : Price p H) :
    Price (3*p) (ric D (G+H)⁻¹ (G+H) - ric D G⁻¹ G -
      key D G⁻¹ G H - nix D G⁻¹ G H H) := by
  rw [expansion D G H g.metric w.metric]
  tune_price [s, g.price, g.inv, h, change_gamma s g w h, change_gamma_linear s g w h]
  price []

end Taylor

/-! ## Frequencies -/

lemma chord_gamma (s : Sound D)
    (u : ∀ i j, Chord 0 (U i j)) (g : ∀ i j, Chord k (G i j)) :
    ∀ i j a, Chord k (gamma D U G i j a) := by
  intro i j a
  simp only [gamma, christ, CoordD.dm_apply, ee_half]
  tune_play [s,u,g]

lemma chord_tilt
    (u : ∀ i j, Chord 0 (U i j)) (h : ∀ i j, Chord k (H i j))
    (a : ∀ i j r, Chord l (A i j r)) :
    ∀ i j r, Chord (k+l) (tilt U H A i j r) := by
  unfold tilt
  tune_play [u,h,a]

lemma chord_lip (s : Sound D)
    (u : ∀ i j, Chord 0 (U i j)) (h : ∀ i j, Chord k (H i j))
    (a : ∀ i j r, Chord 0 (A i j r)) :
    ∀ i j r, Chord k (lip D U H A i j r) := by
  simp only [lip, Pi.add_apply]
  tune_play [chord_gamma s u h, chord_tilt u h a]

lemma chord_double
    (a : ∀ i j r, Chord k (A i j r)) (b : ∀ i j r, Chord l (B i j r)) :
    ∀ i j, Chord (k+l) (double A B i j) := by
  simp only [double, Matrix.of_apply]
  tune_play [a,b]

lemma chord_drift (s : Sound D)
    (a : ∀ i j r, Chord k (A i j r)) :
    ∀ i j, Chord k (drift D A i j) := by
  simp only [drift, Matrix.of_apply]
  tune_play [s,a]

lemma chord_twist (s : Sound D)
    (a : ∀ i j r, Chord 0 (A i j r)) (b : ∀ i j r, Chord k (B i j r)) :
    ∀ i j, Chord k (twist D A B i j) := by
  simp only [twist, Matrix.add_apply]
  tune_play [chord_drift s b, chord_double a b, chord_double b a]

lemma chord_key (s : Sound D) (u : ∀ i j, Chord 0 (U i j))
    (g : ∀ i j, Chord 0 (G i j)) (h : ∀ i j, Chord k (H i j)) :
    ∀ i j, Chord k (key D U G H i j) :=
  chord_twist s (chord_gamma s u g) (chord_lip s u h (chord_gamma s u g))

lemma chord_nix {X : Mat} (s : Sound D) (u : ∀ i j, Chord 0 (U i j))
    (g : ∀ i j, Chord 0 (G i j))
    (h : ∀ i j, Chord k (H i j)) (x : ∀ i j, Chord l (X i j)) :
    ∀ i j, Chord (k+l) (nix D U G H X i j) :=
  have a := chord_gamma s u g
  have b := chord_lip s u x a
  fun _ _ => (chord_twist s a (chord_tilt u h b) _ _).add
    (chord_double (chord_lip s u h a) b _ _)

lemma chord_ric (s : Sound D)
    (u : ∀ i j, Chord 0 (U i j)) (g : ∀ i j, Chord 0 (G i j)) :
    ∀ i j, Chord 0 (ric D U G i j) := by
  simp only [Ricci.ric, Matrix.add_apply]
  have a := chord_gamma s u g
  tune_play [chord_drift s a, chord_double a a]

section Additive

variable (D) (U G H X Y : Mat) (A B C : Link)

lemma gamma_add : gamma D U (H+X) = gamma D U H + gamma D U X := by
  funext i j k
  simp only [gamma, christ, CoordD.dm_apply, Matrix.add_apply, map_add, Pi.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl
  intro a _
  rw [← mul_add]
  congr 1; abel

lemma tilt_add_left : tilt U (H+X) A = tilt U H A + tilt U X A := by
  funext i j k
  simp [tilt, mul_add, add_mul, Finset.sum_add_distrib, add_comm]

lemma tilt_add_right : tilt U H (A+B) = tilt U H A + tilt U H B := by
  rw [← sub_eq_iff_eq_add, ← tilt_sub, add_sub_cancel_right]

lemma lip_add : lip D U (H+X) A = lip D U H A + lip D U X A := by
  simp only [lip, gamma_add, tilt_add_left]
  exact add_add_add_comm ..

lemma double_add_left : double (A+B) C = double A C + double B C := by
  ext1 i j
  simp only [double, Matrix.of_apply, Pi.add_apply, add_mul, Matrix.add_apply]
  simp_rw [add_sub_add_comm, Finset.sum_add_distrib, mul_add]

lemma double_add_right : double A (B+C) = double A B + double A C := by
  ext1 i j
  simp only [double, Matrix.of_apply, Pi.add_apply, mul_add, Matrix.add_apply]
  simp_rw [add_sub_add_comm, Finset.sum_add_distrib, mul_add]

lemma twist_add : twist D A (B+C) = twist D A B + twist D A C := by
  rw [← sub_eq_iff_eq_add, ← twist_sub, add_sub_cancel_right]

lemma key_add : key D U G (H+X) = key D U G H + key D U G X := by
  simp only [key, lip_add, twist_add]

lemma nix_add_left : nix D U G (H+X) Y = nix D U G H Y + nix D U G X Y := by
  simp only [nix, tilt_add_left, lip_add, double_add_left, twist_add]
  exact add_add_add_comm ..

lemma nix_add_right : nix D U G H (X+Y) = nix D U G H X + nix D U G H Y := by
  simp only [nix, lip_add, tilt_add_right, double_add_right, twist_add]
  exact add_add_add_comm ..

end Additive

/-- Good stationary soft metric. -/
structure Slow (G : Mat) : Prop extends Good G where
  fixed (i j) : Chord 0 (G i j)

section

variable [ArcTheory]

lemma Slow.fixed_inv (g : Slow G) : ∀ i j, Chord 0 (G⁻¹ i j) :=
  fun i j => stationary.mpr (Still.inv (fun a b => stationary.mp (g.fixed a b)) g.toPoise i j)

lemma Slow.fixed_vol (g : Slow G) : Chord 0 (vol G) :=
  stationary.mpr (Still.vol (fun a b => stationary.mp (g.fixed a b)) g.toPoise)

variable [FourierTheory] [IntegrationTheory]

lemma band_key (s : Sound D) (g : Slow G) (k) (H : Mat) :
    band k (key D G⁻¹ G H) = key D G⁻¹ G (band k H) := by
  ext1 i j
  rw [band_apply]
  refine commute_band (L := fun X => key D G⁻¹ G X i j) ?_ 0 ?_ ?_ k H
  · intro X Y; simp only [key_add, Matrix.add_apply]
  · intro p X h
    rw [add_zero]
    exact price_key s g.inv g.price h i j
  · exact fun h => chord_key s g.fixed_inv g.fixed h i j

lemma nix_bound (s : Sound D) (g : Slow G) {i j : Ix}
    (pieces : ∀ l m, l+m=k → Price p (nix D G⁻¹ G (band l H) (band m H) i j)) :
    Price p (band k (nix D G⁻¹ G H H) i j) := by
  refine convolution (B := fun X Y => nix D G⁻¹ G X Y i j) ?_ ?_ 0 ?_ ?_ pieces
  · intro X Y Z; rw [nix_add_left]; rfl
  · intro X Y Z; rw [nix_add_right]; rfl
  · intro a b X Y hx hy; rw [add_zero]; exact price_nix s g.inv g.price hx hy i j
  · exact fun hx hy => chord_nix s g.fixed_inv g.fixed hx hy i j

end

/-! ## Clipping to a family of frequencies -/

section Clip

variable {D' : Kit}

/-- Two systems of derivatives that agree on a particular frequency. -/
def Clipped (D D' : Kit) (k : Note) : Prop :=
  ∀ ⦃x : R⦄, Chord k x → ∀ i, D i x = D' i x

namespace Clipped

lemma gamma_eq (e : Clipped D D' k) (g : ∀ i j, Chord k (G i j)) :
    gamma D U G = gamma D' U G := by
  have h : D.dm G = D'.dm G :=
    funext fun i => Matrix.ext fun a b => e (g a b) i
  rw [gamma, gamma, h]

lemma lip_eq (e : Clipped D D' k) (g : ∀ i j, Chord k (G i j)) :
    lip D U G A = lip D' U G A := by
  rw [lip, lip, e.gamma_eq g]

lemma twist_eq (e : Clipped D D' k) (b : ∀ i j t, Chord k (B i j t)) :
    twist D A B = twist D' A B := by
  have h : drift D B = drift D' B := by
    unfold drift
    simp_rw [e (b _ _ _)]
  rw [twist, twist, h]

variable [ArcTheory]

lemma key_eq (e : Clipped D D' k) (e₀ : Clipped D D' 0)
    (s : Sound D) (g : Slow G) (h : ∀ i j, Chord k (H i j)) :
    key D G⁻¹ G H = key D' G⁻¹ G H := by
  dsimp only [key]
  have a := chord_gamma s g.fixed_inv g.fixed
  rw [e.twist_eq (chord_lip s g.fixed_inv h a), e.lip_eq h, e₀.gamma_eq g.fixed]

lemma nix_eq {X : Mat} (e : Clipped D D' (k+l))
    (e₁ : Clipped D D' k) (e₂ : Clipped D D' l) (e₀ : Clipped D D' 0)
    (s : Sound D) (g : Slow G) (h : ∀ i j, Chord k (H i j))
    (x : ∀ i j, Chord l (X i j)) :
    nix D G⁻¹ G H X = nix D' G⁻¹ G H X := by
  dsimp only [nix]
  have a := chord_gamma s g.fixed_inv g.fixed
  rw [e.twist_eq (chord_tilt g.fixed_inv h (chord_lip s g.fixed_inv x a)),
    e₁.lip_eq h, e₂.lip_eq x, e₀.gamma_eq g.fixed]

end Clipped

end Clip

/-! ## Reality and reversal -/

def Paired (v : Bool) (G : Mat) :=
  ∀ i j, Echo v (stripe v i ^^ stripe v j) (G i j)

lemma echo_gamma (s : Sound D) (u : Paired v U) (g : Paired v G) (i j l) :
    Echo v (stripe v i ^^ stripe v j ^^ stripe v l) (gamma D U G i j l) := by
  unfold Paired at u g
  simp only [gamma, christ, CoordD.dm_apply, ee_half]
  tune_play [s,u,g]

lemma Paired.ric (g : Paired v G) (u : Paired v U) (s : Sound D) :
    Paired v (ric D U G) := by
  intro i j
  simp only [Ricci.ric, Matrix.add_apply, drift, double, Matrix.of_apply]
  tune_play [s, echo_gamma s u g]

lemma Paired.inv [ArcTheory] (g : Paired v G) (p : Poise G) : Paired v G⁻¹ :=
  Echo.inv (stripe v) g p

lemma Paired.vol [ArcTheory] (g : Paired v G) (p : Poise G) : Echo v false (vol G) :=
  Echo.vol (stripe v) g p

lemma Paired.band_real [FourierTheory] (g : Paired false G) (k i j) :
    band (-k) G i j = conj (band k G i j) := by
  rw [band_apply, band_apply, cj_note, (g i j).real]

/-! ## Arc families -/

section Arc

variable [ArcTheory]

@[tune_rule] lemma arc_gamma {d : K → Kit} {U G : K → Mat}
    (m : Moving d) (u : Arc U) (g : Arc G) :
    Arc (fun t => gamma (d t) (U t) (G t)) := by
  unfold gamma christ; simp only [CoordD.dm_apply]
  tune_play [m,u,g]

@[tune_rule] lemma arc_ric {d : K → Kit} {U G : K → Mat}
    (m : Moving d) (u : Arc U) (g : Arc G) :
    Arc (fun t => ric (d t) (U t) (G t)) := by
  unfold ric drift double
  tune_play [m,u,g]

end Arc

/-! ## Ric ↔ density -/

section Density

/-- Convert twice-Ricci to density (or vice versa). `G,U` should be mutual inverses. -/
def codec (G U : Mat) (w : R) : Mat →ₗ[R] Mat where
  toFun H := w • raise U (rev G U H)
  map_add' _ _ := by rw [rev_add, raise_add, smul_add]
  map_smul' _ _ := by
    rw [rev_smul, raise_smul, RingHom.id_apply, smul_comm]

lemma codec_apply (G U : Mat) (w : R) (H) :
    codec G U w H = w • raise U (rev G U H) := rfl

def up (G : Mat) := codec G G⁻¹ (vol G)
def down (G : Mat) := codec G⁻¹ G (Ring.inverse (vol G))
def wave (D : Kit) (G : Mat) := ric D G⁻¹ G
def signal (D : Kit) (G : Mat) := up G (wave D G)

lemma codec_cancel (g : IsMetric G) {w t : R} (h : w * t = 1) (H) :
    codec G⁻¹ G w (codec G G⁻¹ t H) = H := by
  rw [codec_apply, codec_apply, rev_smul, raise_smul, g.rev_raise,
      g.lower_raise, g.rev_rev (by simp), smul_smul, h, one_smul]

lemma codec_symm {w : R} (g : G.IsSymm) (u : U.IsSymm) (h : H.IsSymm) :
    (codec G U w H).IsSymm :=
  (raise_isSymm u (rev_isSymm g U h)).smul w

lemma price_codec (g : Price 0 G) (u : Price 0 U) (a : Price 0 x) (h : Price p H) :
    Price p (codec G U x H) := by
  rw [codec_apply]
  unfold raise rev pair; rw [ee_half]
  tune_price [g,u,a,h]
  price []

lemma diff_codec {G' U' : Mat} (g : Price 0 G) (g' : Price 0 G')
    (u : Price 0 U) (u' : Price 0 U')
    (a : Price 0 y)
    (dg : Price p (G-G')) (du : Price p (U-U')) (dx : Price p (x-y))
    (h : Price q H) :
    Price (p+q) (codec G U x H - codec G' U' y H) := by
  rw [codec_apply, codec_apply]
  unfold raise rev pair; rw [ee_half]
  tune_price (cap := p+q) +contrast [dg,du,dx,g,g',u,u',a,h]
  price []

lemma Paired.codec (g : Paired v G) (u : Paired v U) (a : Echo v false x) (h : Paired v H) :
    Paired v (codec G U x H) := by
  unfold Paired at *
  simp only [Ricci.codec_apply, Matrix.smul_apply, raise, rev, pair, Matrix.mul_apply,
    Matrix.sub_apply, smul_eq_mul, ee_half]
  tune_play [g,u,a,h]

lemma chord_codec
    (g : ∀ i j, Chord 0 (G i j)) (u : ∀ i j, Chord 0 (U i j)) (a : Chord 0 x)
    (h : ∀ i j, Chord k (H i j)) : ∀ i j, Chord k (codec G U x H i j) := by
  simp only [codec_apply, Matrix.smul_apply, raise, rev, pair, Matrix.mul_apply,
    Matrix.sub_apply, smul_eq_mul, ee_half]
  tune_play [g,u,a,h]

variable [ArcTheory]

@[tune_rule] lemma arc_codec {G U H : K → Mat} {w : K → R}
    (g : Arc G) (u : Arc U) (a : Arc w) (h : Arc H) :
    Arc (fun t => codec (G t) (U t) (w t) (H t)) := by
  simp only [codec_apply, raise, rev, pair]
  tune_play [g,u,a,h]

namespace Good

lemma down_up (g : Good G) (H) : down G (up G H) = H :=
  codec_cancel g.metric (Ring.inverse_mul_cancel _ g.vol_bright.unit) H

lemma up_down (g : Good G) (H) : up G (down G H) = H := by
  have h := codec_cancel g.metric.inv (Ring.mul_inverse_cancel _ g.vol_bright.unit) H
  rw [g.metric.inv_inv] at h
  exact h

@[tune_rule] lemma price_up (g : Good G) (h : Price p H) : Price p (up G H) :=
  price_codec g.price g.inv g.vol_bright.price h

@[tune_rule] lemma price_down (g : Good G) (h : Price p H) : Price p (down G H) :=
  price_codec g.inv g.price g.vol_bright.inverse.price h

lemma diff_up {G' : Mat} (g : Good G) (g' : Good G') (d : Price p (G-G')) (h : Price q H) :
    Price (p+q) (up G H - up G' H) :=
  diff_codec g.price g'.price g.inv g'.inv g'.vol_bright.price d (g.inv_sub g'.toPoise d)
    (g.vol_sub g'.toPoise d) h

lemma diff_down {G' : Mat} (g : Good G) (g' : Good G') (d : Price p (G-G')) (h : Price q H) :
    Price (p+q) (down G H - down G' H) :=
  diff_codec g.inv g'.inv g.price g'.price g'.vol_bright.inverse.price (g.inv_sub g'.toPoise d)
    d (g.vol_bright.diff g'.vol_bright (g.vol_sub g'.toPoise d)) h

lemma density (g : Good G) (D) : signal D G = D.density 0 (vol G) G := by
  rw [signal, wave, up, codec_apply, ric_eq D G g.metric,
      CoordD.density, EE.density, g.metric.einstein_eq (by simp), zero_smul, sub_zero,
      rev_smul, raise_smul, smul_smul, mul_comm (vol G)]
  rfl

lemma bianchi [EE.Theory] (g : Good G) (D : Kit) : D.divDen G (signal D G) = 0 := by
  rw [g.density]
  exact (D.facts g.metric).divDen_density (fun _ => map_zero _)
    (D.isVolume_of_sq_neg g.metric g.vol_sq)

lemma wave_symm (g : Good G) (D) : (wave D G).IsSymm := by
  rw [wave, ric_eq D G g.metric]
  exact ((D.isSymmJet g.symm).ricci_isSymm g.symm.inv).smul _

omit [ArcTheory] in
lemma up_symm (g : Good G) (h : H.IsSymm) : (up G H).IsSymm :=
  codec_symm g.symm g.symm.inv h

omit [ArcTheory] in
lemma down_symm (g : Good G) (h : H.IsSymm) : (down G H).IsSymm :=
  codec_symm g.symm.inv g.symm h

lemma paired_up (g : Good G) (a : Paired v G) (b : Paired v H) :
    Paired v (up G H) :=
  a.codec (a.inv g.toPoise) (a.vol g.toPoise) b

lemma paired_down (g : Good G) (a : Paired v G) (b : Paired v H) :
    Paired v (down G H) :=
  (a.inv g.toPoise).codec a ((a.vol g.toPoise).inverse g.vol_bright) b

lemma paired_wave (g : Good G) (a : Paired v G) (s : Sound D) : Paired v (wave D G) :=
  a.ric (a.inv g.toPoise) s

end Good

lemma arc_up {G H : K → Mat} (a : Arc G) (g : ∀ t ∈ delta, Good (G t)) (h : Arc H) :
    Arc (fun t => up (G t) (H t)) :=
  have p := fun t ht => (g t ht).toPoise
  arc_codec a (Poise.arc_inv a p) (Poise.arc_vol a p) h

lemma arc_down {G H : K → Mat} (a : Arc G) (g : ∀ t ∈ delta, Good (G t)) (h : Arc H) :
    Arc (fun t => down (G t) (H t)) :=
  have p := fun t ht => (g t ht).toPoise
  arc_codec (Poise.arc_inv a p) a
    (arc_inverse (Poise.arc_vol a p) fun t ht => (p t ht).vol_bright) h

lemma arc_wave {d : K → Kit} {G : K → Mat}
    (m : Moving d) (a : Arc G) (g : ∀ t ∈ delta, Good (G t)) :
    Arc (fun t => wave (d t) (G t)) :=
  arc_ric m (Poise.arc_inv a fun t ht => (g t ht).toPoise) a

namespace Slow

lemma chord_wave (g : Slow G) (s : Sound D) : ∀ i j, Chord 0 (wave D G i j) :=
  chord_ric s g.fixed_inv g.fixed

lemma chord_up (g : Slow G) (h : ∀ i j, Chord k (H i j)) :
    ∀ i j, Chord k (up G H i j) :=
  chord_codec g.fixed g.fixed_inv g.fixed_vol h

lemma chord_down (g : Slow G) (h : ∀ i j, Chord k (H i j)) :
    ∀ i j, Chord k (down G H i j) :=
  chord_codec g.fixed_inv g.fixed
    (stationary.mpr ((stationary.mp g.fixed_vol).inverse g.vol_bright)) h

variable [FourierTheory] [IntegrationTheory]

lemma band_up (g : Slow G) (H k) : band k (up G H) = up G (band k H) := by
  ext1 i j
  rw [band_apply]
  refine commute_band (L := fun X => up G X i j)
    (fun X Y => by rw [map_add]; rfl) 0 ?_
    (fun h => g.chord_up h i j) k H
  intro p X h; rw [add_zero]; exact g.price_up h i j

lemma band_down (g : Slow G) (H k) : band k (down G H) = down G (band k H) := by
  rw [← g.down_up (band _ _), ← g.band_up, g.up_down]

end Slow

end Density

/-! ## Locality off the ring -/

def Same (x y : R) := Thin (x-y)

namespace Same

lemma iff : Same x y ↔ ∀ Z ∈ collar, ¬ Luma.Ring Z → ∀ ψ, x Z ψ = y Z ψ := by
  constructor
  · intro h Z _ n ψ
    exact sub_eq_zero.mp (congrFun (h n) ψ)
  · exact thin_sub x y

@[tune_rule 2000] lemma refl : Same x x := iff.mpr (by intros; rfl)

variable {u w : R}

@[tune_rule] lemma add (h : Same x y) (g : Same u w) : Same (x+u) (y+w) :=
  iff.mpr fun _ hz n ψ => congrArg₂ _ (iff.mp h _ hz n ψ) (iff.mp g _ hz n ψ)

@[tune_rule] lemma sub (h : Same x y) (g : Same u w) : Same (x-u) (y-w) :=
  iff.mpr fun _ hz n ψ => congrArg₂ _ (iff.mp h _ hz n ψ) (iff.mp g _ hz n ψ)

@[tune_rule] lemma mul (h : Same x y) (g : Same u w) : Same (x*u) (y*w) :=
  iff.mpr fun _ hz n ψ => congrArg₂ _ (iff.mp h _ hz n ψ) (iff.mp g _ hz n ψ)

@[tune_rule] lemma d (s : Sound D) (h : Same x y) (i) : Same (D i x) (D i y) := by
  rw [Same, ← map_sub]; exact s.thin i h

@[tune_rule] lemma sum {α : Type} {s : Finset α} {f g : α → R}
    (h : ∀ i ∈ s, Same (f i) (g i)) : Same (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Same, ← Finset.sum_sub_distrib]; exact Thin.sum h

variable {G' U' H' : Mat}

lemma codec (g : ∀ i j, Same (G i j) (G' i j)) (u : ∀ i j, Same (U i j) (U' i j))
    (a : Same x y) (h : ∀ i j, Same (H i j) (H' i j)) :
    ∀ i j, Same (codec G U x H i j) (codec G' U' y H' i j) := by
  simp only [codec_apply, Matrix.smul_apply, raise, rev, pair, Matrix.mul_apply,
    Matrix.sub_apply, smul_eq_mul]
  tune_play [g,u,a,h]

lemma gamma (s : Sound D)
    (g : ∀ i j, Same (G i j) (G' i j)) (u : ∀ i j, Same (U i j) (U' i j)) :
    ∀ i j l, Same (gamma D U G i j l) (gamma D U' G' i j l) := by
  simp only [Ricci.gamma, christ, CoordD.dm_apply]
  tune_play [s,g,u]

variable [ArcTheory] (g : Good G) (g' : Good G') (d : ∀ i j, Same (G i j) (G' i j))

include d

omit [ArcTheory] in
private lemma view {Z} (hz : Z ∈ collar) (n : ¬ Luma.Ring Z) (ψ) :
    G.map (fun x => x Z ψ) = G'.map (fun x => x Z ψ) :=
  Matrix.ext fun i j => iff.mp (d i j) _ hz n ψ

include g g'

lemma inv (i j) : Same (G⁻¹ i j) (G'⁻¹ i j) :=
  iff.mpr fun Z hz n ψ => by rw [g.sample_inv hz, g'.sample_inv hz, view d hz n]

lemma wave (s : Sound D) : ∀ i j, Same (wave D G i j) (wave D G' i j) := by
  simp only [Ricci.wave, ric, Matrix.add_apply, drift, double, Matrix.of_apply]
  tune_play [s, gamma s d (inv g g' d)]

lemma vol : Same (vol G) (vol G') := by
  refine iff.mpr fun Z hz n ψ => g.det.local_root g'.det hz ?_
  rw [neg_apply, neg_apply, sample_det _ hz, sample_det _ hz, view d hz n]

lemma signal (s : Sound D) : ∀ i j, Same (signal D G i j) (signal D G' i j) :=
  codec d (inv g g' d) (vol g g' d) (wave g g' d s)

end Same

lemma thin_codec (G U : Mat) (x) (h : ∀ i j, Thin (H i j)) (i j) :
    Thin (codec G U x H i j) := by
  have e := Same.codec (G := G) (U := U) (x := x) (H := H) (H' := 0)
    (fun _ _ => .refl) (fun _ _ => .refl) .refl
    (fun i j => by simpa [Same] using h i j) i j
  simpa [Same] using e

end Ricci

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
