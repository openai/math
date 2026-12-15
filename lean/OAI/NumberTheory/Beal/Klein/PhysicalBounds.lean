module

public import OAI.NumberTheory.Beal.Klein.Theory
import OAI.NumberTheory.Beal.Klein.PhysicalPackTactic
import Mathlib.Tactic.Linarith

/-!
# Bounds on physical invariants on the sphere

We check all inequalities in homogeneous form. Using cyclic symmetry
and overall sign change, it's enough to check two simplicial cones.
Subdivide recursively until the polynomial has nonnegative coefficients
in cone coordinates (for the disjunction: at least one of the polynomials).

-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Phys

open Pack

/-! ### Target polynomials with denominators cleared -/

private inductive Dir
| kp | kn | hp | hn | tp | tn

-- Check upper bound in given signed direction; check disjunction of lower bounds if none.
private abbrev Task := Option Dir

section
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ] [NatCast R]

private def high (v : Vec R) : Dir → R
  | .kp => 171 * v.sq^2 - 500 * K v
  | .kn => 171 * v.sq^2 + 500 * K v
  | .hp => 27 * v.sq^3 - 100 * h v
  | .hn => 27 * v.sq^3 + 100 * h v
  | .tp => 18 * v.sq^7 - 25 * T v
  | .tn => 6 * v.sq^7 + 5 * T v

private def low (v : Vec R) : Dir → R
  | .kp => 6 * K v - v.sq^2
  | .kn => -(6 * K v) - v.sq^2
  | .hp => 10 * h v - v.sq^3
  | .hn => -(10 * h v) - v.sq^3
  | .tp => 25 * T v - 3 * v.sq^7
  | .tn => -(25 * T v) - 3 * v.sq^7

private def poly (t : Task) (v : Vec R) (d : Dir) : R := t.elim (low v d) (high v)
end

private def Target (t : Task) (v : Vec ℝ) : Prop := ∃ d : Dir, 0 ≤ poly t v d

/-! ### Cone certificate -/

private def rot {R} (v : Vec R) : Vec R := ⟨v.y,v.z,v.x⟩
private def left {R} [Add R] (v : Vec R) : Vec R := ⟨v.x+v.y,v.y,v.z⟩
private def right {R} [Add R] (v : Vec R) : Vec R := ⟨v.x,v.x+v.y,v.z⟩

private inductive Cert
| leaf (d : Dir)
| cycle (c : Cert)
| fork (a b : Cert)

local instance : Add E := ⟨.add⟩
local instance : Sub E := ⟨.sub⟩
local instance : Neg E := ⟨.neg⟩
local instance : Mul E := ⟨.mul⟩
local instance : Pow E ℕ := ⟨.pow⟩
local instance : NatCast E := ⟨.num⟩

private def xyz : Vec E := ⟨.var 0,.var 1,.var 2⟩

private def verify (t : Task) : Cert → (Vec E → Vec E) → Bool
  | .leaf d, f =>
    E.check (ternary 14 128) (some 8) (.num 0) (poly t (f xyz) d)
  | .cycle c, f => verify t c (f ∘ rot)
  | .fork a b, f => verify t a (f ∘ left) && verify t b (f ∘ right)

private theorem eval_poly (t : Task) (v : Vec E) (d : Dir) (env : ℕ → ℝ) :
    (poly t v d).eval env = poly t (v.map (E.eval env)) d := by
  cases t with
  | none => cases d <;> rfl
  | some dir => cases dir <;> rfl

private theorem verify_ok {t : Task} {c : Cert} {f : Vec E → Vec E} (g : Vec ℝ → Vec ℝ)
    (hc : verify t c f = true)
    (hg : ∀ env v, (f v).map (E.eval env) = g (v.map (E.eval env)))
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Target t (g ⟨x,y,z⟩) := by
  induction c generalizing x y z g f with
  | leaf d =>
    let env : ℕ → ℝ
      | 0 => x
      | 1 => y
      | _ => z
    have henv (i) : 0 ≤ env i := by unfold env; split <;> assumption
    rw [verify] at hc
    have h := E.le _ _ env henv _ _ hc
    rw [eval_poly, hg] at h
    exact ⟨d,h⟩
  | cycle _ ih =>
    rw [verify] at hc
    exact ih (g ∘ rot) hc (fun env v => hg env (rot v)) z x y hz hx hy
  | fork _ _ ih₁ ih₂ =>
    simp only [verify, Bool.and_eq_true] at hc
    rcases le_total y x with h|h
    · have := ih₁ (g ∘ left) hc.1 (fun env v => hg env (left v))
        (x-y) y z (sub_nonneg.mpr h) hy hz
      simpa [left] using this
    · have := ih₂ (g ∘ right) hc.2 (fun env v => hg env (right v))
        x (y-x) z hx (sub_nonneg.mpr h) hz
      simpa [right] using this

/-! ### Two fundamental cones -/

private lemma transfer {v w : Vec ℝ} {t : Task}
    (hs : v.sq = w.sq) (hk : K v = K w) (hh : h v = h w) (ht : T v = T w) :
    Target t w → Target t v := by
  have hi : high v = high w := by
    funext d; cases d <;> simp only [high, hs, hk, hh, ht]
  have lo : low v = low w := by
    funext d; cases d <;> simp only [low, hs, hk, hh, ht]
  simp [Target, poly, hi, lo]

private lemma of_rot {v : Vec ℝ} {t : Task} : Target t (rot v) → Target t v := by
  apply transfer <;> quartic_pack (vec v) (ternary 14 32)

private lemma of_neg {v : Vec ℝ} {t : Task} : Target t (-v) → Target t v := by
  apply transfer <;> quartic_pack (vec v) (ternary 14 32)

private def coneP {R} [Add R] (v : Vec R) : Vec R := ⟨v.x+v.z,v.y+v.z,v.z⟩
private def coneN {R} [Neg R] (v : Vec R) : Vec R := ⟨v.x,v.y,-v.z⟩

private def check (t : Task) (c : Cert × Cert) :=
  verify t c.1 coneP && verify t c.2 coneN

private def Sector (v : Vec ℝ) : Prop :=
  0 ≤ v.x ∧ 0 ≤ v.y ∧ v.z ≤ v.x ∧ v.z ≤ v.y

private lemma cover (v : Vec ℝ) :
    Sector v ∨ Sector (rot v) ∨ Sector (rot (rot v)) ∨
    Sector (-v) ∨ Sector (rot (-v)) ∨ Sector (rot (rot (-v))) := by
  simp [Sector, rot, show -v = Vec.mk (-v.x) (-v.y) (-v.z) from rfl]
  grind

private lemma check_ok (t : Task) (c : Cert × Cert) (hc : check t c = true)
    (v : Vec ℝ) : Target t v := by
  simp only [check, Bool.and_eq_true] at hc
  have fundamental (u : Vec ℝ) (hu : Sector u) : Target t u := by
    obtain ⟨hx,hy,hzx,hzy⟩ := hu
    rcases le_total 0 u.z with hz|hz
    · simpa [coneP] using verify_ok coneP hc.1 (fun _ _ => rfl)
        _ _ _ (sub_nonneg.mpr hzx) (sub_nonneg.mpr hzy) hz
    · simpa [coneN] using verify_ok coneN hc.2 (fun _ _ => rfl)
        _ _ _ hx hy (neg_nonneg.mpr hz)
  rcases cover v with h|h|h|h|h|h
  · exact fundamental _ h
  · exact of_rot (fundamental _ h)
  · exact of_rot (of_rot (fundamental _ h))
  · exact of_neg (fundamental _ h)
  · exact of_neg (of_rot (fundamental _ h))
  · exact of_neg (of_rot (of_rot (fundamental _ h)))

/-- Small trees (found by nonnegative-coefficient testing with subdivisions
against the longest spherical edge). A, B, C split, respectively, on xy,
zx, yz; B and C include a cyclic reordering before splitting. -/
private def trees (t : Task) : Cert × Cert :=
  let A := Cert.fork
  let B := fun x y => Cert.cycle (A x y)
  let C := fun x y => Cert.cycle (B x y)
  let Kp := Cert.leaf .kp
  let Kn := Cert.leaf .kn
  let Hp := Cert.leaf .hp
  let Hn := Cert.leaf .hn
  let Tn := Cert.leaf .tn
  let U := Kp -- label doesn't matter
  match t with
  | some .kp =>
    ((A (B (B (B U U) U) (C U (C U U))) U),
     (A (B U (B (B U U) U)) U))
  | some .kn =>
    (U,
     (A (B (B U (A U (C U U))) U) (B (B (B (B (B U U) U) (C U (C U U))) U) U)))
  | some .hp =>
    (U,
     (A (B (B (B (B U (C U U)) U) (A (B U U) U)) (B U (C (B U U) U))) (B (B U (C (B U U) U)) U)))
  | some .hn =>
    ((A U (C (B U U) U)),
     (A U (B U (B (B U U) U))))
  | some .tp =>
    ((A U (C (B U U) U)),
     (A (B (B (B U U) U) (B U U)) (B (B U U) U)))
  | some .tn =>
    ((A U U),
     (A (B (B U (A U U)) U) (B (B U (C U U)) U)))
  | none =>
    ((A (B Kp (C (B Kp (C (B Kp Tn) Kp)) Kp))
        (C (B (B (B Hn Kp) Hn) (C (B Hn (C Tn Hn)) (C Kp Hn))) Kp)),
     (A (B (B (B Hp Tn) (A Hp (C Tn Kn))) (B Tn (C Hp (C (B Hp Tn) Hp))))
        (B (B (B (B Kn Tn) (C (B Kn (C Tn Kn)) Kn)) (C (B Hp Tn) Hp)) (B Tn Tn))))

private theorem checked (t : Task) : check t (trees t) = true := by
  cases t with
  | none => decide +kernel
  | some d => cases d <;> decide +kernel

public theorem upper (v : Vec ℝ) :
    |q v| ≤ 0.114 * v.sq^2 ∧ |h v| ≤ 0.27 * v.sq^3 ∧
      -(0.10 * v.sq^7) ≤ t v ∧ t v ≤ 0.06 * v.sq^7 := by
  have b (d : Dir) : 0 ≤ high v d := by
    obtain ⟨_,h⟩ := check_ok _ _ (checked (some d)) v
    exact h
  simp only [high] at b
  rw [abs_le, abs_le]
  unfold q t
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · linarith only [b .kp]
  · linarith only [b .kn]
  · linarith only [b .hn]
  · linarith only [b .hp]
  · linarith only [b .tn]
  · linarith only [b .tp]

public theorem lower (v : Vec ℝ) :
    v.sq^2 ≤ 18 * |q v| ∨ v.sq^3 ≤ 10 * |h v| ∨ v.sq^7 ≤ 100 * |t v| := by
  obtain ⟨d,hd⟩ := check_ok _ _ (checked none) v
  unfold q t
  change 0 ≤ low v d at hd
  cases d <;> rw [low] at hd
  · left
    linarith only [hd, neg_le_abs (-(K v)/3)]
  · left
    linarith only [hd, le_abs_self (-(K v)/3)]
  · right; left
    linarith only [hd, le_abs_self (h v)]
  · right; left
    linarith only [hd, neg_le_abs (h v)]
  · right; right
    linarith only [hd, le_abs_self (T v / 12)]
  · right; right
    linarith only [hd, neg_le_abs (T v / 12)]

end OAI.NumberTheory.Beal.Klein.Phys
