module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Drive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Flight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Glaze.Glaze

/-! Tower calibration

Actual rectangular inverse with localized entries, by assembling
the cleared columns across the tower. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.North

open _root_.CategoryTheory CategoryTheory Log P2 P4 SharedCat

open P3.Vol Glaze Filter

variable {s : Setting}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable {R : Realization} [R.World] {p : Nat.Primes} {U : Set ℝ} {d : ℕ} {I J : Type}

abbrev Layer (R : Realization) (p : Nat.Primes) (n : ℕ) :=
  End (R.Wmod (p.val ^ n))

def Pale (U : Set ℝ) {n : ℕ} (a : Matrix I J (Layer R p n)) :=
  ∀ i j, a i j ∈ palette R p n U

def Sync (a : (n : ℕ) → Matrix I J (Layer R p n)) :=
  ∀ (m n : ℕ) (h : m ≤ n), (a n).map (R.red (pow_dvd_pow p.val h)) = a m

abbrev tall (R : Realization) (p : Nat.Primes) (a : Matrix I J (R.Fi p)) :=
  a.map (R.fi p).subtype

def Clears (d : ℕ) (a : (n : ℕ) → Matrix I J (Layer R p n)) (x : Matrix I J (R.F p)) :=
  ∃ v : Matrix I J (R.Fi p), d • x = tall R p v ∧
    ∀ n, v.map (R.redF p n) = a n

variable {a : (n : ℕ) → Matrix I J (Layer R p n)} {x : Matrix I J (R.F p)}

omit [R.World] in
lemma Clears.mul {K} [Fintype J] {e : ℕ} {b : (n : ℕ) → Matrix J K (Layer R p n)}
    {y : Matrix J K (R.F p)} (h : Clears d a x) (k : Clears e b y) :
    Clears (d*e) (fun n => a n * b n) (x * y) := by
  obtain ⟨v, r, s⟩ := h
  obtain ⟨w, t, u⟩ := k
  refine ⟨v * w, ?_, fun n => by rw [Matrix.map_mul, s, u]⟩
  rw [mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul, r, t]
  exact (Matrix.map_mul ..).symm

omit [R.World] in
lemma Clears.eq (hd : d ≠ 0) (h : Clears d a x) (v : Matrix I J (R.Fi p))
    (e : ∀ n, a n = d • v.map (R.redF p n)) :
    x = tall R p v := by
  obtain ⟨w, t, u⟩ := h
  have z : w = d • v := by
    ext i j : 1
    refine R.redF_ext p fun n => ?_
    rw [Matrix.smul_apply, map_nsmul]
    exact congrFun (congrFun ((u n).trans (e n)) i) j
  apply smul_right_injective _ (Nat.cast_ne_zero.mpr hd : (d : ℚ) ≠ 0)
  dsimp only
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, t, z]
  ext i j : 1
  exact map_nsmul (R.fi p).subtype _ _

lemma Sync.lift (hd : d ≠ 0) (h : Sync a) (k : ∀ n, Pale U (a n)) :
    ∃ x, Clears d a x ∧ ∀ i j, x i j ∈ (R.paletteFPlus p).live U := by
  let v : Matrix I J (R.Fi p) := Matrix.of fun i j =>
    R.mkFi p (fun n => a n i j) (fun _ _ l => congrFun (congrFun (h _ _ l) i) j)
  refine ⟨(d : ℚ_[p])⁻¹ • tall R p v, ⟨v, ?_, ?_⟩, ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_inv_smul₀ (by exact_mod_cast hd)]
  · intro n; ext; simp [v]
  · intro i j
    rw [Matrix.smul_apply]
    refine (R.FsupportPlus p _).smul_mem ?_ _
    refine R.mem_paletteFPlus_of_int p
      ((R.mem_paletteFiPlus_live p _).mpr (fun n => ?_))
    simpa [v] using k n i j

variable {X : Wallet R.W}

abbrev proj (p : Nat.Primes) (X : Wallet R.W) (n : ℕ) :
    Matrix X.back.shape X.back.shape (Layer R p n) :=
  ((press R p n).obj X.back).proj

lemma needle (c : (n : ℕ) → Matrix X.back.shape ι (Layer R p n))
    (hd : d ≠ 0) (hc : Sync c) (pc : ∀ n, Pale U (c n))
    (inv : ∀ n, ∃ v : Matrix ι X.back.shape (Layer R p n), Pale U v ∧ c n * v = d^2 • proj p X n ∧
        v * c n = d^2 • (1 : Matrix ι ι _) ∧ v * proj p X n = v) :
    ∃ b : Needle p X ι, b.Local U ∧ Clears d c b.col := by
  choose v pv cv vc ve using inv
  let w := fun n => d^2 • v n
  have hw : Sync w := by
    intro m n h
    let ρ := R.red (pow_dvd_pow p.val h)
    have t : v m * (c n * v n).map ρ = w m := by
      have e : (proj p X n).map ρ = proj p X m :=
        Matrix.ext fun i j => R.red_reduce _ _
      rw [cv, Matrix.map_smul ρ _ (fun _ => map_nsmul ..), e, Matrix.mul_smul, ve]
    rw [Matrix.map_mul, hc m n h, ← Matrix.mul_assoc, vc, Matrix.smul_mul, Matrix.one_mul] at t
    exact (Matrix.map_smul ρ _ (fun _ => map_nsmul ..) _).trans t

  obtain ⟨x, hx, px⟩ := hc.lift hd pc
  obtain ⟨y, hy, py⟩ := hw.lift (pow_ne_zero 3 hd) (U := U)
    (fun n i j => nsmul_mem (pv n i j) _)
  refine ⟨⟨x, y, ?_, ?_⟩, ⟨px, py⟩, hx⟩
  · refine (hx.mul hy).eq (by positivity) (X.back.proj.map (R.afi p)) ?_
    intro n
    have t : (X.back.proj.map (R.afi p)).map (R.redF p n) = proj p X n :=
      Matrix.ext fun i j => R.redF_afi ..
    rw [Matrix.mul_smul, cv, ← mul_smul, t, show d^2 * d^2 = d * d^3 by ring]
  · refine ((hy.mul hx).eq (by positivity) 1 ?_).trans (by simp [tall])
    intro n
    rw [Matrix.smul_mul, vc, ← mul_smul, show d^2 * d^2 = d^3 * d by ring]
    simp

omit [R.World] in
lemma coord (n : ℕ) (f : Visa.pulse R p n ⟶ (press R p n).obj X.back)
    (i : X.back.shape) :
    (f ≫ (press R p n).map (Raw.coordProj X.back i)).matrix () () = f.matrix i () := by
  change (f ≫ 𝟙 _).matrix i () = _
  rw [Category.comp_id]

end

/-! ### Assembling finite columns -/

variable {X : Scene s} {i c : ℝ} {d : ℕ}
variable (A : Blank X (.lead i c))
variable {D : Blank X .stripe} (e : Raw.unit s.R.A ≅ D.raw)
variable (he : s.Over X.face e.hom) (hi : s.Over X.face e.inv)

abbrev epsilon (n : ℕ) := (s.chip n).mapIso e

/-- Column after identifying the scalar stripe. -/
abbrev wand (n : ℕ) (v : s.V) :
    Visa.pulse s.R s.p n ⟶ (s.chip n).obj A.raw :=
  (epsilon e n).hom ≫ D.beam A v n

/-- Columns side by side. -/
abbrev board (n : ℕ) (v : ι → s.V) :
    Matrix A.raw.shape ι (Layer s.R s.p n) :=
  Matrix.of (fun i j => (wand A e n (v j)).matrix i ())

omit [Fintype ι] [DecidableEq ι] in
lemma aligned (v : ι → s.V) (h : ∀ j, X.Clear c (v j)) :
    Sync (fun m => board A e m v) := by
  intro m n hm
  have t : ((epsilon e n).hom.matrix.map (s.R.red (pow_dvd_pow _ hm))) =
      (epsilon e m).hom.matrix := Matrix.ext (fun i j => s.R.red_reduce _ _)
  refine Matrix.ext fun i j => ?_
  change ((wand A e n (v j)).matrix.map _) i () = (wand A e m (v j)).matrix i ()
  unfold wand
  rw [Proj.Hom.matrix_comp, Proj.Hom.matrix_comp, Matrix.map_mul]
  exact congrArg₂
    (fun (a : Matrix A.raw.shape D.raw.shape (Layer s.R s.p m))
      (b : Matrix D.raw.shape Unit _) => (a * b) i ())
    (D.beam_sync A (h j) hm).symm t

private abbrev cell {A : Type} [Ring A] {x y : Raw A}
    (i : y.shape) (j : x.shape) : (x ⟶ y) →+ A :=
  AddMonoidHom.mk' (fun f => f.matrix i j) (fun _ _ => rfl)

private lemma turn_back {n : ℕ} {I} {x y z : s.Slip n} {col : ι → (x ⟶ y)}
    (b : s.Backed I n d col) (u : z ≅ x)
    (ou : u.hom.over (s.plate I n)) (ov : u.inv.over (s.plate I n)) :
    s.Backed I n d (fun j => u.hom ≫ col j) := by
  obtain ⟨p, row, o, r, t⟩ := b
  refine ⟨fun j => ou.comp (p j), fun j => row j ≫ u.inv, fun j => (o j).comp ov, ?_, ?_⟩
  · intro i j
    rw [Category.assoc, ← Category.assoc (col _), r]
    split <;> simp
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, t]

include he hi

lemma finds (v : ι → s.V) (h : ∀ j, X.Clear c (v j)) (hd : d ≠ 0)
    (p : ∀ n, s.Backed X.face n (d^2) (fun j => D.beam A (v j) n)) :
    ∃ b : Needle s.p A.obj ι, b.Local (s.B.model.spread X.face) ∧
      Clears d (fun n => board A e n v) b.col := by
  have backed n : s.Backed X.face n (d^2) (fun j => wand A e n (v j)) :=
    turn_back (p n) (epsilon e n) (over_reduce _ _ he) (over_reduce _ _ hi)
  refine needle _ hd (aligned A e v h) (fun n i j => (backed n).1 j i _) ?_
  intro n
  let z := (s.chip n).obj A.raw
  obtain ⟨-, row, w, r, t⟩ := backed n
  refine ⟨Matrix.of (fun i j => (row i).matrix () j), fun i j => w i _ _, ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_
    have jEq := congrArg (cell (x := z) (y := z) i j) t
    rw [map_sum, map_nsmul] at jEq
    refine Eq.trans ?_ jEq
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = ((wand A e n (v k)).matrix * (row k).matrix) i j
    let : Unique ((press s.R s.p n).obj (Raw.unit s.R.A)).shape :=
      inferInstanceAs (Unique Unit)
    rw [Matrix.mul_apply, Fintype.sum_unique]
    rfl
  · refine Matrix.ext fun i j => ?_
    change cell () () (wand A e n (v j) ≫ row i) = _
    rw [r, Matrix.smul_apply, Matrix.one_apply]
    obtain rfl|e := eq_or_ne i j
    · rw [ite_eq_left rfl, ite_eq_left rfl, map_nsmul]
      change _ • (Visa.pulse s.R s.p n).proj () () = _
      rw [Visa.pulse_proj, Matrix.one_apply_eq]
    · rw [ite_eq_right e.symm, ite_eq_right e, map_zero, smul_zero]
  · refine Matrix.ext fun i j => ?_
    exact congrArg (cell (x := z) (y := Visa.pulse s.R s.p n) () j) (Category.id_comp (row i))

lemma final_reads (b : Module.Basis ι ℚ_[s.p] s.V) :
    ∃ n : Needle s.p A.obj ι, n.Local (s.B.model.spread X.face) ∧
      ∀ (t : s.Endo) (f : A.obj ⟶ A.obj), s.H.map f = A.drive A t →
        n.Reads f (LinearMap.toMatrix b b t) := by
  obtain ⟨k, h, p, t⟩ := ((eventually_all.mpr fun j => X.clear c (b j)).and
    ((D.backed A b).and (eventually_all.mpr fun j =>
      s.visa.eventually_col (D.ping A) (b j)))).exists
  obtain ⟨n, l, u, r, a⟩ := finds A e he hi _ h (pow_ne_zero k s.p.prop.ne_zero)
    (fun m => by rw [← pow_mul']; exact p m)
  refine ⟨n, l, fun t' f eq => s.visa.reads_of_cols e.hom (D.post A) b n ?_
    t' f (eq.symm ▸ fun x => A.col_drive A D t' x)⟩
  let v := s.visa
  intro j
  let g := v.gauge A.obj
  refine g.proj_ext fun i => ?_
  change g.col n j ≫ _ = (_ ≫ v.col _ _) ≫ _
  rw [g.col_proj]
  apply v.cancel (pow_ne_zero k s.p.prop.ne_zero)
  have matchEntry : s.p.val^k • g.act (n.col i j) = v.towerAct ((u i j : s.R.F s.p)) :=
    (map_nsmul g.act.additive _ _).symm.trans (congrArg g.act (congrFun (congrFun r i) j))
  rw [matchEntry, v.towerAct_point, ← Preadditive.nsmul_comp, ← Preadditive.comp_nsmul,
    t j, Visa.gauge_proj, v.const, v.const, v.comp, v.comp]
  apply v.congr
  refine Eventually.of_forall fun m => Visa.point_ext ?_
  rw [coord]
  exact congrFun (congrFun (a _) i) j

omit he hi

theorem calibration {U : Chest s} (A : Blank U.scene (.lead i c))
    (face : U.face = {i}) (time : U.time i = s.R.b)
    {phi : A.obj ⟶ A.obj} {g : s.J → (A.obj ⟶ A.obj)}
    (p : s.H.map phi = A.turn A (s.hold 1))
    (q : ∀ a, s.H.map (g a) = A.op a) :
    CompassAt s i A.obj phi g := by
  obtain ⟨u, ou, ov⟩ := U.critical_unit
    (fun j hj => by rw [face, Finset.mem_singleton] at hj; exact hj.symm ▸ time)
    U.scene.stripe
  rw [Blank.turn_hold, s.spin_one] at p
  intro _ _ _ b
  obtain ⟨n, l, w⟩ := final_reads A u ou ov b
  refine ⟨n, ?_, w _ _ p, fun a => w _ _ (q a)⟩
  rw [← Finset.coe_singleton, ← face]
  exact l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.North
