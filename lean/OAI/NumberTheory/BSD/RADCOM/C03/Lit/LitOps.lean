module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.TwistOps
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Transfer
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Approx

/-! # Literal integrality, rationality, costs -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Lit
open Sheet Budget Mold Mold.Mat OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {g : Ground} (L : W.Lit g)
variable {X Y : Mold} {A : X.Mat Y} {d e : Bill}

lemma d_obj (hx : X.Good g) : W.d (L.obj X) = 0 :=
  (L.neutral hx).eq

lemma integral_zero (ha : A.Good g) (hp : Pays 0 (entries A)) :
    W.Integral (L.obj X) (L.obj Y) (L.map A) := by
  simpa using L.integral ha Bill.over_zero hp

lemma isom_zero (ha : A.Good g) (hp : Pays 0 (entries A)) (i : (L.map A).Iso) :
    W.Isom (L.obj X) (L.obj Y) (L.map A) :=
  (L.integral_zero ha hp).isom i (by rw [L.d_obj ha.src, L.d_obj ha.tgt])

variable [W.Strict]

lemma integral_shift (ha : A.Good g) (hd : d.Over g) (he : e.Over g)
    (hp : Pays (e-d) (entries A)) :
    W.Integral (L.line d * L.obj X) (L.line e * L.obj Y) (L.map A) :=
  (L.integral_move hd he _).mpr (L.integral ha (he.sub hd) hp)

lemma rational (ha : A.Global g) : W.Rational (L.obj X) (L.obj Y) (L.map A) := by
  obtain ⟨d,hd,-,hp⟩ := ha.bounded.exists_over g
  exact (L.integral ha.toGood hd hp).rational.change_right (L.comm_mul hd (L.bundle ha.tgt))

lemma reg_ker (ha : A.Global g) : W.Reg (L.obj X) (L.map A).ker :=
  (L.rational ha).reg_ker

lemma reg_im (ha : A.Global g) : W.Reg (L.obj Y) (L.map A).im :=
  (L.rational ha).reg_im

lemma cost (ha : A.Good g) (hd : d.Over g) (hp : Pays d (entries A)) :
    -W.deg (L.obj X) (L.map A).ker - W.deg (L.obj Y) (L.map A).im ≤ d.deg * len (L.map A) := by
  have i := L.integral ha hd hp
  have h := i.rational.deg_ker_im
  rw [L.d_obj ha.src, (L.isLine hd).deg_mul (L.reg_im (ha.global hp)),
    L.d_line hd, i.pole_zero, Arr.len_im] at h
  linarith only [h]

lemma cost_ker (ha : A.Good g) (hd : d.Over g) (hp : Pays d (entries A)) :
    -W.deg (L.obj X) (L.map A).ker ≤ d.deg * len (L.map A) := by
  linarith only [L.cost ha hd hp,(L.neutral ha.tgt).le (L.reg_im (ha.global hp))]

lemma cost_im (ha : A.Good g) (hd : d.Over g) (hp : Pays d (entries A)) :
    -W.deg (L.obj Y) (L.map A).im ≤ d.deg * len (L.map A) := by
  linarith only [L.cost ha hd hp,(L.neutral ha.src).le (L.reg_ker (ha.global hp))]

include L in
lemma unit_neutral : W.Neutral 1 := by simpa using L.neutral good_one

lemma semi_mul {N : W.C.Ob} {t : ℝ} (hd : d.Over g) (h : W.Semi N t) :
    W.Semi (L.line d * N) (t+d.deg) where
  bundle := (L.isLine hd).bundle_mul.mpr h.bundle
  eq := by rw [(L.isLine hd).d_mul, (L.isLine hd).r_mul, L.d_line hd, add_mul, h.eq]
  le x := by
    have y := (L.comm_mul hd h.bundle).reg_iff.mp x
    rw [(L.isLine hd).deg_mul y, L.d_line hd, add_mul]
    gcongr
    exact h.le y

lemma semi_mul_neutral {N : W.C.Ob} (hd : d.Over g) (h : W.Neutral N) :
    W.Semi (L.line d * N) d.deg := by simpa using L.semi_mul hd h.semi

lemma semi_line (hd : d.Over g) : W.Semi (L.line d) d.deg := by
  simpa using L.semi_mul_neutral hd L.unit_neutral

variable {x : ℕ → KB}

lemma integral_num (hd : d.Over g) (hx : Based g (scalar x)) (hp : Pays d (scalar x)) :
    W.Integral 1 (L.line d) (L.map (num x)) := by
  simpa using L.integral (good_num.mpr hx) hd (by simpa)

lemma num_shift (hd : d.Over g) (he : e.Over g)
    (hx : Based g (scalar x)) (hp : Pays (e-d) (scalar x)) :
    W.Integral (L.line d) (L.line e) (L.map (num x)) := by
  simpa using L.integral_shift (good_num.mpr hx) hd he (by simpa)

lemma realizes_shift (hd : d.Over g) (he : e.Over g) (hx : Realizes g (e-d) x) :
    W.Isom (L.line d) (L.line e) (L.map (num x)) := by
  have i := L.iso_map_num (global_num.mpr ⟨hx.based,hx.pays.paid⟩)
    (Filter.Eventually.of_forall hx.nz)
  apply (L.num_shift hd he hx.based hx.pays).isom i
  rw [L.d_line hd, L.d_line he, ← sub_nonpos, ← Bill.deg_sub, hx.deg]

lemma realizes (hx : Realizes g d x) : W.Isom 1 (L.line d) (L.map (num x)) := by
  simpa using L.realizes_shift Bill.over_zero hx.over (by simpa)

lemma iso_line (hd : d.Over g) (he : e.Over g) (h : d.deg = e.deg) :
    ∃ f, W.Isom (L.line d) (L.line e) f := by
  obtain ⟨x,hx⟩ := exists_realizes (he.sub hd) (by simp [h])
  exact ⟨_,L.realizes_shift hd he hx⟩

lemma all_integral (L : W.Lit ⊤) (ha : A.Global ⊤) (hp : Pays d (entries A)) :
    W.Integral (L.obj X) (L.line d * L.obj Y) (L.map A) :=
  L.integral ha.toGood (by simp) hp

lemma all_shift (L : W.Lit ⊤) (ha : A.Global ⊤) (hp : Pays (e-d) (entries A)) :
    W.Integral (L.line d * L.obj X) (L.line e * L.obj Y) (L.map A) :=
  L.integral_shift ha.toGood (by simp) (by simp) hp

end OAI.NumberTheory.BSD.RADCOM.Coh.Lit
