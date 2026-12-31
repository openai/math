module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Duct.Hum

/-!
# Wiring the high gap construction

Two parts:

* Compositional bookkeeping for linear programs producing physical-space
  fields at a high angular label. `Wire` encapsulates the high angular
  frequency property together with linear estimates, parameter stability
  and liftability.
* Elementary gauge operations for such programs. Complete an arbitrary
  tangential forcing by solving the triangular radial system for the
  missing entries (Bianchi), and restore Gaussian gauge on solutions by
  adding Lie derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Duct

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

variable {s : Stage} {d : Dial s}

structure Task (d : Dial s) (A B : Type) where
  ok : Beat → (A → B) → Prop
  lab : Beat → Label
  lifts : Lifts lab
  cheap {i f} : ok i f → Cheap s (lab i)

abbrev Program (A B C : Type) := Rest → Beat → (A → B) → C

section
variable {A B R S : Type} [Reps A R] [Reps B S]
  [Add B] [SMul KC B] [Prices B]

structure Wire (t : Task d A B) (n : ℝ) (x : Program A B Scalar) : Prop where
  ear {G i f} : Calm s G → t.ok i f → Ear d (t.lab i) (x G i f)
  price {G i f p} : Calm s G → t.ok i f → Price p f →
    Price (p - n*bill s) (x G i f)
  lip {G H δ i f p} : Calm s G → Calm s H → Close s G H δ →
    t.ok i f → Price p f →
    Price (δ+(p - n*bill s)) (x G i f - x H i f)
  plus {G i f g} : Calm s G → t.ok i f → t.ok i g →
    x G i (f+g) = x G i f + x G i g
  smul {G i f} (c : KC) : Calm s G → t.ok i f →
    x G i (c • f) = c • x G i f
  rows {G} {D T : Type} [Reps D T] {U : Set D}
      {i : D → Beat} {f : D → A → B} {p : ℝ} :
    Calm s G → LiftsOn i U → Rows f U → (∀ j ∈ U, t.ok (i j) (f j)) →
    (∀ j ∈ U, Price p (f j)) → Rows (fun j => x G (i j) (f j)) U

structure Cable (t : Task d A B) (n : ℝ) (x : Program A B MF) : Prop where
  entry (i j) : Wire t n (fun G k f X => x G k f X i j)

variable {t : Task d A B} {n m : ℝ} {G H : Rest} {i : Beat} {f g : A → B} {p δ : ℝ}

namespace Wire
variable {x y : Program A B Scalar}

lemma mono (h : Wire t n x) (he : n ≤ m) : Wire t m x := by
  have l := mul_le_mul_of_nonneg_right he (bill_pos s).le
  exact { h with
    price := fun a b c => (h.price a b c).mono (by linarith)
    lip := fun a b c u p => (h.lip a b c u p).mono (by linarith) }

lemma congr (h : Wire t n x) (he : ∀ {G}, Calm s G → x G = y G) :
    Wire t n y where
  ear a := by rw [←he a]; exact h.ear a
  price a := by rw [←he a]; exact h.price a
  lip a b := by rw [←he a, ←he b]; exact h.lip a b
  plus a := by rw [←he a]; exact h.plus a
  smul c a := by rw [←he a]; exact h.smul c a
  rows a := by rw [←he a]; exact h.rows a

lemma zero : Wire t n (fun _ _ _ _ => 0) where
  ear _ _ := .zero
  price _ _ _ := .zero
  lip _ _ _ _ _ := by rw [sub_self]; exact .zero
  plus _ _ _ := (add_zero 0).symm
  smul c _ _ := (smul_zero c).symm
  rows _ _ _ _ _ := LiftsOn.const 0

lemma add (h : Wire t n x) (k : Wire t n y) :
    Wire t n (fun G i f => x G i f + y G i f) where
  ear a b := (h.ear a b).add (k.ear a b)
  price a b c := (h.price a b c).add (k.price a b c)
  lip a b c f p := lip_add (h.lip a b c f p) (k.lip a b c f p)
  plus a f g := by rw [h.plus a f g, k.plus a f g, add_add_add_comm]
  smul c a f := by rw [h.smul c a f, k.smul c a f, smul_add]
  rows a i f b p := LiftsOn.add (h.rows a i f b p) (k.rows a i f b p)

lemma sum {ι : Type} {s' : Finset ι} {z : Program A B (K4 → ι → KC)}
    (h : ∀ j, Wire t n (fun G i f X => z G i f X j)) :
    Wire t n (fun G i f X => ∑ j ∈ s', z G i f X j) := by
  classical
  induction s' using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

lemma mul {e : ℕ} {c : Rest → Scalar} (h : Wire t n x) (hc : Quiet s e c) :
    Wire t (n+e) (fun G i f => c G * x G i f) := by
  have l := spend (d := e) le_rfl (geo_pos s).le (d.geo_rad.trans d.upper.le)
  exact {
    ear := fun a b => (h.ear a b).mul (hc.still a) ((hc.uniform a).mono' d.slow)
    price := fun a b p => ((hc.price a).mul (h.price a b p)).mono (by linarith)
    lip := fun a b k f p => (lip_mul ((hc.lip a b k).mono (by linarith))
      (h.lip a b k f p) (hc.price b) (h.price a f p)).mono (by linarith)
    plus := fun a f g => by rw [h.plus a f g, mul_add]
    smul := fun c a f => by rw [h.smul c a f, mul_smul_comm]
    rows := fun a i f b p => LiftsOn.mul (const_rows (hc.uniform a).lifts) (h.rows a i f b p)
  }

lemma mul0 {c : Rest → Scalar} (h : Wire t n x) (hc : Quiet s 0 c) :
    Wire t n (fun G i f => c G * x G i f) := by simpa using h.mul hc

lemma right {c : Rest → Scalar} (h : Wire t n x) (hc : Quiet s 0 c) :
    Wire t n (fun G i f X => x G i f X * c G X) := by
  simp_rw [mul_comm _ (c _ _)]
  exact h.mul0 hc

lemma sub (h : Wire t n x) (k : Wire t n y) :
    Wire t n (fun G i f => x G i f - y G i f) := by
  apply (h.add (k.mul0 (.const (c := -1) Price.one.neg))).congr
  intros; funext; simp [sub_eq_add_neg]

lemma edge {v : K → KC} (h : Wire t n x) (hv : UniformZ d.R v) (hp : Price 0 v) :
    Wire t n (fun G i f => edge s v (x G i f)) where
  ear a b := (h.ear a b).edge hv
  price a b q X := ((hp (lane s X)).mul (h.price a b q X)).mono (by linarith)
  lip a b k f p X := by
    simp only [Pi.sub_apply, Duct.edge, smul_eq_mul, ← mul_sub]
    exact ((hp _).mul (h.lip a b k f p X)).mono (by linarith)
  plus a f g := by rw [h.plus a f g]; funext; exact smul_add ..
  smul c a f := by rw [h.smul c a f]; funext; exact smul_comm _ c _
  rows a i f b p := LiftsOn.mul (const_rows (hv.lifts.comp d.lifts_lane (fun _ _ => trivial))) (h.rows a i f b p)

variable [ArcTheory] [ElemTheory]

lemma uniform (h : Wire t n x) (a : Calm s G) (hf : t.ok i f) :
    UniformZ d.R (x G i f) := (h.ear a hf).uniform (t.cheap hf)

lemma reg (h : Wire t n x) (a : Calm s G) (hf : t.ok i f) :
    Reg (x G i f) := ⟨_,h.uniform a hf⟩

variable [IntegrationTheory]

lemma D [TransferTheory] [FilterTheory] (h : Wire t n x) (j) :
    Wire t (n+1) (fun G i f => Cal.D j (x G i f)) where
  ear a f := (h.ear a f).D (t.cheap f) j
  price a f p := (price_D (h.uniform a f) (h.price a f p) j).mono (by linarith [d.upper])
  lip a b k f p :=
    (lip_D (h.uniform a f) (h.uniform b f) (h.lip a b k f p) j).mono (by linarith [d.upper])
  plus a f g := by rw [h.plus a f g]; funext; exact D_add (h.reg a f) (h.reg a g) j _
  smul c a f := by rw [h.smul c a f]; funext; exact D_smul (h.reg a f) c j _
  rows a i f b p := Bell.rows_D (fun u hu => (h.uniform a (b u hu)).hol) (h.rows a i f b p) j

lemma reel [GenericTheory] (h : Wire t n x) {r} (hr : Price 0 r) :
    Wire t n (fun G i f => reel s r (x G i f)) where
  ear a f := (h.ear a f).reel (t.cheap f) _
  price a f p := price_reel d hr (h.ear a f).lifts (h.price a f p)
  lip a b k f p := by
    have e (u v) : Duct.reel s r u - Duct.reel s r v = Duct.reel s r (u-v) := by
      rw [sub_eq_iff_eq_add, ← reel_add, sub_add_cancel]
    rw [e]
    exact price_reel d hr ((h.ear a f).lifts.sub (h.ear b f).lifts) (h.lip a b k f p)
  plus a f g := by rw [h.plus a f g, reel_add]
  smul c a f := by rw [h.smul c a f, reel_smul]
  rows a i f b p := rows_reel d r (h.rows a i f b p)

end Wire

namespace Cable
variable {x y : Program A B MF}

lemma zero : Cable t n (fun _ _ _ => 0) := ⟨fun _ _ => .zero⟩

lemma sub (h : Cable t n x) (k : Cable t n y) :
    Cable t n (fun G i f => x G i f - y G i f) :=
  ⟨fun i j => (h.entry i j).sub (k.entry i j)⟩

lemma edge {v : K → KC} (h : Cable t n x) (hv : UniformZ d.R v) (hp : Price 0 v) :
    Cable t n (fun G i f => edge s v (x G i f)) :=
  ⟨fun i j => (h.entry i j).edge hv hp⟩

lemma mono (h : Cable t n x) (he : n ≤ m) : Cable t m x :=
  ⟨fun i j => (h.entry i j).mono he⟩

lemma chime (h : Cable t n x) (a : Calm s G) (hf : t.ok i f) :
    Chime d (t.lab i) (x G i f) :=
  ⟨fun i j => (h.entry i j).ear a hf⟩

lemma plain (h : Cable t n x) (a : Calm s G) : Plain t.ok (x G) where
  add f g := by funext X i j; exact congrFun ((h.entry i j).plus a f g) X
  smul c f := by funext X i j; exact congrFun ((h.entry i j).smul c a f) X
  rows i f b p := LiftsOn.matrix fun _ _ => (h.entry ..).rows a i f b p

lemma price (h : Cable t n x) (a : Calm s G) (hf : t.ok i f) (hp : Price p f) :
    Price (p - n*bill s) (x G i f) :=
  fun X i j => (h.entry i j).price a hf hp X

lemma lip (h : Cable t n x) (a : Calm s G) (b : Calm s H) (hc : Close s G H δ)
    (hf : t.ok i f) (hp : Price p f) :
    Price (δ+(p - n*bill s)) (x G i f - x H i f) :=
  fun X i j => (h.entry i j).lip a b hc hf hp X

lemma build
    (ear : ∀ {G i f}, Calm s G → t.ok i f → Chime d (t.lab i) (x G i f))
    (plain : ∀ {G}, Calm s G → Plain t.ok (x G))
    (price : ∀ {G i f p}, Calm s G → t.ok i f → Price p f →
      Price (p - n*bill s) (x G i f))
    (lip : ∀ {G H δ i f p}, Calm s G → Calm s H → Close s G H δ →
      t.ok i f → Price p f → Price (δ+(p - n*bill s)) (x G i f - x H i f)) :
    Cable t n x :=
  ⟨fun i j => {
    ear := fun a f => (ear a f).entry i j
    plus := fun a f g => by rw [(plain a).add f g]; rfl
    smul := fun c a f => by rw [(plain a).smul c f]; rfl
    rows := fun a i f b p => ((plain a).rows i f b p).entry ..
    price := fun a f p X => price a f p X i j
    lip := fun a b k f p X => lip a b k f p X i j
  }⟩

lemma reg [ArcTheory] [ElemTheory] (h : Cable t n x) (a : Calm s G) (hf : t.ok i f) :
    Reg (x G i f) := ⟨_,(h.chime a hf).uniform (t.cheap hf)⟩

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [IntegrationTheory]

lemma pore (h : Cable t n x) {o e} (ho : Pore s e o) :
    Wire t (n+e) (fun G i f => o G (x G i f)) := by
  induction ho with
  | entry i j => simpa using h.entry i j
  | add _ _ ih ik => exact ih.add ik
  | mul _ hb ih => rw [Nat.cast_add, ← add_assoc]; exact ih.mul hb
  | D _ j ih => simpa only [Nat.cast_add,Nat.cast_one, ← add_assoc] using ih.D j
  | congr _ he ih => exact ih.congr fun a => by rw [he a]

lemma dais (h : Cable t n x) {o e} (ho : Dais s e o) :
    Cable t (n+e) (fun G i f => o G (x G i f)) :=
  ⟨fun i j => h.pore (ho.entry i j)⟩

lemma L [ProfileTheory] (h : Cable t n x) :
    Cable t (n+2) (fun G i f => G.L (x G i f)) := by simpa using h.dais dais_L
end

lemma ready (h : Cable t n x) (a : Calm s G) (hf : t.ok i f) (hs : SymF (x G i f)) :
    Ready d (t.lab i) (x G i f) := ⟨t.cheap hf,h.chime a hf,hs⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory] [Cal.ZoomTheory] [EE.Theory]

lemma solve (h : Cable t n x) (m : Motor d)
    (sym : ∀ {G i f}, Calm s G → t.ok i f → SymF (x G i f))
    (small : ∀ {G i f}, Calm s G → t.ok i f → House (rise s) (x G i f)) :
    Cable t (n+10) (fun G i f => m.solve G (t.lab i) (x G i f)) := by
  let r {G i f} a b : Ready d (t.lab i) (x G i f) := h.ready a b (sym a b)
  refine build (fun a f => (m.solve_ready a (r a f)).chime) (fun a => ?_) ?_ ?_
  · refine ⟨fun f g => ?_,fun c f => ?_,fun i f b p => ?_⟩
    · rw [(h.plain a).add f g]; exact m.solve_add a (r a f) (r a g)
    · rw [(h.plain a).smul c f]; exact m.solve_smul a (r a f) c
    · exact m.rows _ a (t.lifts.comp i (fun _ _ => trivial)) ((h.plain a).rows i f b p)
        (fun j hj => r a (b j hj)) (fun j hj => h.price a (b j hj) (p j hj))
  · exact fun a f p => (m.price _ a (r a f) (h.price a f p)).mono (by linarith [bill_pos s])
  · exact fun a b k f p => (m.solve_lip a b k (r a f) (r b f) (small a f) (small b f)
      (h.price b f p) (h.lip a b k f p)).mono (by linarith)

end Cable
end

/-! ## Gauge changes and radial restoration -/

variable {G : Rest} {X : K4} {r o : K} {e : ℝ} {f : MF} {z : VF}

/-- Change gauge. -/
def alter (G : Rest) (f : MF) (z : VF) := f - lie G z

section
variable {A B R S : Type} [Reps A R] [Reps B S]
  [Add B] [SMul KC B] [Prices B]
  {t : Task d A B} {n : ℝ} {x : Program A B MF} {y : Program A B VF}
  {k : Beat} {g : A → B}

structure Cord (t : Task d A B) (n : ℝ) (y : Program A B VF) : Prop where
  coord (i) : Wire t n (fun G k g X => y G k g X i)

lemma Cord.zero : Cord t n (fun _ _ _ => 0) := ⟨fun _ => .zero⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [IntegrationTheory]

lemma Cord.lie (h : Cord t n y) :
    Cable t (n+1) (fun G k g => lie G (y G k g)) := by
  refine ⟨fun i j => ?_⟩
  simp_rw [Duct.lie, EE.Spot.lieCov, EE.lieCov, Matrix.of_apply]
  apply Wire.sum
  intro a
  refine .add (.add ?_ (((h.coord a).D i).right (.gc a j)))
    (((h.coord a).D j).right (.gc i a))
  simp_rw [mul_comm _ (EE.Spot.dm ..)]
  exact ((h.coord a).mul ((Quiet.gc i j).D a)).mono (by norm_num)

lemma Cable.alter {m} (h : Cable t n x) (hc : Cord t m y) (le : n ≤ m+1) :
    Cable t (m+1) (fun G k g => alter G (x G k g) (y G k g)) :=
  (h.mono le).sub hc.lie

variable [ProfileTheory]

lemma Cord.alter_L (h : Cord t n y) (a : Calm s G) (hg : t.ok k g) (hf : Reg f) :
    G.L (alter G f (y G k g)) = G.L f := by
  rw [alter, dais_L.sub a hf (h.lie.reg a hg), sub_eq_self]
  have hr : Reg (y G k g) := .pi fun i => (h.coord i).reg a hg
  funext X
  by_cases hx : X ∈ bank (foot s)
  · exact L_lie_van a bank_wide (fun _ => Motor.vacuum a) hr hx
  · exact (h.lie.L.chime a hg).house hx

end

lemma alter_sym [ProfileTheory] (h : Calm s G) (hf : SymF f) (z : VF) :
    SymF (alter G f z) := hf.sub (h.timber.valid.field.sym_lie z)

section
omit [Request] [Design] [Forecast]
variable {w : VF} {U : Set K4}

lemma alter_van (hu : WideZ U) (hf : Set.EqOn f 0 U) (hz : Set.EqOn z 0 U) :
    Set.EqOn (alter G f z) 0 U := fun _ hx => by
  rw [alter,Pi.sub_apply,hf hx,lie_van hu hz hx, sub_self]; rfl

lemma alter_eqOn (hu : WideZ U) (hz : Set.EqOn z w U) :
    Set.EqOn (alter G f z) (alter G f w) U := by
  intro X hx
  have e : EE.Spot.dv z X = EE.Spot.dv w X := by
    funext i j
    exact D_eqOn (m := fun Y => z Y j) hu (fun _ hy => congrFun (hz hy) j) i hx
  simp only [alter,Pi.sub_apply,lie,EE.Spot.lieCov,e,hz hx]
end

abbrev halfnormal (f : MF) : Scalar := fun X => EE.half * f X 2 2

def spindle (s : Stage) (r : K) (f : MF) := reel s r (halfnormal f)

def torsion (s : Stage) (r : K) (f : MF) : VF :=
  fun X j => f X 2 j - Cal.D j (spindle s r f) X

def twist (s : Stage) (G : Rest) (r : K) (f : MF) (i : Fin 4) : Scalar :=
  fun X => ((G.gc X)⁻¹ *ᵥ torsion s r f X) i

/-- Radial gauge restorer from an outer (or middle) anchor. -/
def anchor (s : Stage) (G : Rest) (r : K) (f : MF) : VF :=
  fun X i => if i = 2 then spindle s r f X else reel s r (twist s G r f i) X

def align (s : Stage) (G : Rest) (r : K) (f : MF) :=
  alter G f (anchor s G r f)

lemma anchor_tail (d : Dial s) (ho : Sign o) (he : 0 < e) (hf : Set.EqOn f 0 (tail o e)) :
    Set.EqOn (anchor s G o f) 0 (tail o e) := by
  have h : Set.EqOn (spindle s o f) 0 (tail o e) :=
    reel_tail d ho he fun _ hx => by simp [halfnormal,hf hx]
  have t : Set.EqOn (torsion s o f) 0 (tail o e) := fun _ hx => funext fun j => by
    simp [torsion,hf hx,D_van (wide_tail ho e) h j hx]
  intro X hx
  funext i
  unfold anchor
  split
  · exact h hx
  · exact reel_tail d ho he (fun _ hy => by simp [twist,t hy]) hx

lemma align_tail (d : Dial s) (ho : Sign o) (he : 0 < e) (hf : Set.EqOn f 0 (tail o e)) :
    Set.EqOn (align s G o f) 0 (tail o e) :=
  alter_van (wide_tail ho e) hf (anchor_tail d ho he hf)

lemma D_row (h : Calm s G) (X i j) : EE.Spot.dm G.gc X i 2 j = 0 := by
  change Cal.D i (fun Y => G.gc Y 2 j) X = 0
  simp_rw [row_gc h]
  exact difZ_const ..

section
variable [ProfileTheory]

lemma D_col (h : Calm s G) (X i j) : EE.Spot.dm G.gc X i j 2 = 0 := by
  change Cal.D i (fun Y => G.gc Y j 2) X = 0
  simp_rw [col_gc h]
  exact difZ_const ..

lemma gc_sym (h : Calm s G) (X) : (G.gc X).IsSymm := (metric h X).isSymm

lemma cancel (h : Calm s G) (X v) : G.gc X *ᵥ (G.gc X)⁻¹ *ᵥ v = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Quiet.unit h X), Matrix.one_mulVec]

lemma inv_row_mulVec (h : Calm s G) (X v) : ((G.gc X)⁻¹ *ᵥ v) 2 = v 2 := by
  simp [Matrix.mulVec,dotProduct,row_inv h]

lemma lie_row (h : Calm s G) (z X j) :
    lie G z X 2 j = (G.gc X *ᵥ EE.Spot.dv z X 2) j + EE.Spot.dv z X j 2 := by
  simp [lie,EE.Spot.lieCov,EE.lieCov,D_row h,row_gc h,Finset.sum_add_distrib]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm,(gc_sym h X).apply j x]

lemma align_zero [IntegrationTheory] (d : Dial s) (h : Calm s G)
    (hl : Lifts (halfnormal f)) (ht : ∀ i, Lifts (twist s G r f i))
    (he : rise s < e) (hx : X ∈ bank e) (j) :
    align s G r f X 2 j = 0 := by
  have hz i : EE.Spot.dv (anchor s G r f) X i 2 = Cal.D i (spindle s r f) X := by
    change Cal.D i (fun Y => anchor s G r f Y 2) X = _
    simp [anchor]
  have hd : EE.Spot.dv (anchor s G r f) X 2 = (G.gc X)⁻¹ *ᵥ torsion s r f X := by
    funext i
    by_cases hi : i = 2
    · rw [hi,hz,inv_row_mulVec h,torsion,spindle,D_reel d hl r he hx, halfnormal]
      rw [eq_sub_iff_add_eq, ← add_mul, EE.half_add_half, one_mul]
    · change Cal.D 2 (fun Y => anchor s G r f Y i) X = _
      simp_rw [anchor, ite_eq_right hi]
      exact D_reel d (ht i) r he hx
  simp [align,alter,lie_row h,hd,hz j,cancel h,torsion]
end

namespace Cable
variable {A B R S : Type} [Reps A R] [Reps B S]
  [Add B] [SMul KC B] [Prices B]
  {t : Task d A B} {n : ℝ} {x : Program A B MF} {y : Program A B VF}
  {k : Beat} {g : A → B}

lemma halfnormal (h : Cable t n x) :
    Wire t n (fun G k g => halfnormal (x G k g)) :=
  (h.entry 2 2).mul0 .half

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]

lemma twist (h : Cable t n x) (hr : Price 0 r) (i) :
    Wire t (n+1) (fun G k g => twist s G r (x G k g) i) := by
  unfold Duct.twist Matrix.mulVec dotProduct
  apply Wire.sum
  intro j
  exact (((h.entry 2 j).mono (by linarith)).sub
    ((h.halfnormal.reel hr).D j)).mul0 (.inv i j)

lemma anchor (h : Cable t n x) (hr : Price 0 r) :
    Cord t (n+1) (fun G k g => anchor s G r (x G k g)) := by
  refine ⟨fun i => ?_⟩
  by_cases hi : i = 2
  · simp only [Duct.anchor,ite_eq_left hi]
    exact ((h.halfnormal).reel hr).mono (by linarith)
  · simp only [Duct.anchor,ite_eq_right hi]
    exact (h.twist hr i).reel hr

lemma align (h : Cable t n x) (hr : Price 0 r) :
    Cable t (n+2) (fun G k g => align s G r (x G k g)) :=
  (h.alter (h.anchor hr) (by linarith)).mono (by linarith)

lemma align_zero (h : Cable t n x) (a : Calm s G) (hg : t.ok k g) (hr : Price 0 r)
    (he : rise s < e) (hx : X ∈ bank e) (j) :
    Duct.align s G r (x G k g) X 2 j = 0 :=
  Duct.align_zero d a (h.halfnormal.ear a hg).lifts
    (fun i => ((h.twist hr i).ear a hg).lifts) he hx j

lemma align_L (h : Cable t n x) (a : Calm s G) (hg : t.ok k g) (hr : Price 0 r) :
    G.L (Duct.align s G r (x G k g)) = G.L (x G k g) :=
  (h.anchor hr).alter_L a hg (h.reg a hg)
end Cable

/-! ## Radial constraint completion

Work directly with the constraint on a symmetric density via pairing
with Lie derivatives. The right side in the equation for the mixed radial
row, tangential column, depends only on tangential entries. Its radial
column depends on tangential and mixed entries, but not on the radial-radial
entry. Hence completion takes just two normal primitives.
-/

abbrev mix (G : Rest) (f : MF) (X : K4) := f X * G.gc X
abbrev mixed (G : Rest) (f : MF) : VF := fun X => mix G f X 2

def target (G : Rest) (f : MF) (j : Fin 4) : Scalar := fun X =>
  EE.half * EE.pair (f X) (EE.Spot.dm G.gc X j) -
    ∑ i ∈ Finset.univ.erase 2, Cal.D i (fun Y => mix G f Y i j) X

def obey (G : Rest) (f : MF) (X : K4) : Prop :=
  ∀ j, Cal.D 2 (fun Y => mixed G f Y j) X = target G f j X

def fit (G : Rest) (f : MF) (q : VF) : MF :=
  fun X =>
    let v := (G.gc X)⁻¹ *ᵥ q X
    Matrix.of fun i j => if i = 2 then v j else if j = 2 then v i else f X i j

def pour (s : Stage) (G : Rest) (r : K) (f : MF) (v : VF) : VF :=
  fun X j => reel s r (target G f j) X + v X j

def baseFit (s : Stage) (G : Rest) (r : K) (f : MF) (v : VF) :=
  fit G f (pour s G r f v)

def finish (s : Stage) (G : Rest) (r : K) (f : MF) (v : VF) :=
  fit G f (pour s G r (baseFit s G r f v) v)

omit [Request] [Design] [Forecast] in
lemma lie_axis (G : Rest) (j : Fin 4) (X : K4) :
    lie G (fun _ => Pi.single j 1) X = EE.Spot.dm G.gc X j := by
  have h i a : EE.Spot.dv (fun _ => Pi.single j (1 : KC)) X i a = 0 := difZ_const ..
  apply Matrix.ext
  simp [lie,EE.Spot.lieCov,EE.lieCov,h,Pi.single_apply]

lemma div_zero [ProfileTheory] [Cal.ZoomTheory] [EE.Theory]
    (h : Calm s G) (hf : Reg f) (hs : SymF f) (ho : obey G f X) :
    div G f X = 0 := by
  have v : div G f X ᵥ* G.gc X = 0 := by
    funext j
    have p := pair_lie h hf hs (Reg.const (Pi.single j 1)) X
    rw [lie_axis,Matrix.dotProduct_mulVec,dotProduct_single,mul_one] at p
    have e : EE.Spot.div (fun y => f y *ᵥ G.gc y *ᵥ Pi.single j 1) X =
        EE.half * EE.pair (f X) (EE.Spot.dm G.gc X j) := by
      simp only [Matrix.mulVec_single,MulOpposite.op_one,one_smul]
      change ∑ i, Cal.D i (fun Y => mix G f Y i j) X = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 2)]
      change Cal.D 2 (fun Y => mixed G f Y j) X + _ = _
      rw [ho, target, sub_add_cancel]
    rw [e,mul_sub,←mul_assoc,EE.two_mul_half,one_mul] at p
    exact (mul_eq_zero.mp (sub_eq_self.mp p.symm)).resolve_left (by norm_num)
  have := congrArg (fun w => w ᵥ* (G.gc X)⁻¹) v
  simpa [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ (Quiet.unit h X)] using this

variable {v : VF}

section
omit [Request] [Design] [Forecast]

lemma fit_sym (hs : SymF f) (v) : SymF (fit G f v) := by
  intro X
  apply Matrix.ext
  intro i j
  simp only [Matrix.transpose_apply,fit,Matrix.of_apply]
  split_ifs with h k k
  · rw [h,k]
  · rfl
  · rfl
  · exact (hs X).apply i j

lemma fit_tangent {i j} (hi : i ≠ 2) (hj : j ≠ 2) :
    fit G f v X i j = f X i j := by simp [fit,hi,hj]

lemma fit_van (hf : f X = 0) (hv : v X = 0) : fit G f v X = 0 := by
  apply Matrix.ext
  simp [fit,hf,hv]

end

lemma finish_sym (hs : SymF f) : SymF (finish s G r f v) := fit_sym hs _

lemma finish_tangent {i j} (hi : i ≠ 2) (hj : j ≠ 2) :
    finish s G r f v X i j = f X i j := fit_tangent hi hj

section
variable [ProfileTheory]

lemma mixed_fit (h : Calm s G) (f v) : mixed G (fit G f v) = v := by
  funext X i
  change ((fit G f v X 2) ᵥ* G.gc X) i = _
  have ef : fit G f v X 2 = (G.gc X)⁻¹ *ᵥ v X := by funext; simp [fit]
  rw [← (gc_sym h X).eq, Matrix.vecMul_transpose,ef,cancel h]

lemma target_eq (h : Calm s G) {g : MF} {j : Fin 4}
    (he : ∀ X i k, i ≠ 2 → (j ≠ 2 → k ≠ 2) → f X i k = g X i k) :
    target G f j = target G g j := by
  funext X
  unfold target
  refine congrArg₂ _ (congrArg _ ?_) (Finset.sum_congr rfl fun i hi => ?_)
  · unfold EE.pair
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases a : i = 2
    · simp [a,D_row h]
    by_cases b : k = 2
    · simp [b,D_col h]
    rw [he _ _ _ a (fun _ => b)]
  · have v (Y) : mix G f Y i j = mix G g Y i j := by
      simp only [mix,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases b : j ≠ 2 → k ≠ 2
      · rw [he _ _ _ (Finset.mem_erase.mp hi).1 b]
      · push Not at b
        simp [b.2,row_gc h,b.1]
    simp_rw [v]

lemma target_base (h : Calm s G) {j} (hj : j ≠ 2) :
    target G (baseFit s G r f v) j = target G f j :=
  target_eq h (fun _ _ _ hi hk => fit_tangent hi (hk hj))

lemma target_finish (h : Calm s G) (j) :
    target G (finish s G r f v) j = target G (baseFit s G r f v) j := by
  apply target_eq h
  intro X i k hi _
  by_cases b : k ≠ 2
  · exact (fit_tangent hi b).trans (fit_tangent hi b).symm
  push Not at b
  rw [b,finish]
  change _ = fit G f (pour s G r f v) X i 2
  simp only [fit,Matrix.of_apply, ite_eq_right hi, ↓reduceIte, Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a = 2
  · simp [ha,col_inv h,hi]
  · rw [pour,pour,target_base h ha]
end

lemma reel_mid (s) (hx : X 2 = 0) (f) : reel s 0 f X = 0 := by
  rw [reel,edge,stitch_eq_zero,smul_zero]; rwa [zero_mul]

lemma finish_mid [ProfileTheory] (h : Calm s G) (hx : X 2 = 0) :
    mixed G (finish s G 0 f v) X = v X := by
  rw [finish,mixed_fit h]
  funext i; rw [pour,reel_mid s hx,zero_add]

omit [Request] [Design] [Forecast] in
lemma target_van {U} (hu : WideZ U) (hf : Set.EqOn f 0 U) (j) :
    Set.EqOn (target G f j) 0 U := by
  intro X hx
  have h (i) : Cal.D i (fun Y => mix G f Y i j) X = 0 :=
    D_van hu (fun _ hy => by simp [mix,hf hy]) i hx
  simp [target,h,hf hx,EE.pair]

lemma pour_tail (d : Dial s) (ho : Sign o) (he : 0 < e)
    (hf : Set.EqOn f 0 (tail o e)) :
    Set.EqOn (pour s G o f 0) 0 (tail o e) := by
  intro X hx
  funext j
  rw [pour,reel_tail d ho he (target_van (wide_tail ho e) hf j) hx]
  exact zero_add _

lemma finish_tail (d : Dial s) (ho : Sign o) (he : 0 < e)
    (hf : Set.EqOn f 0 (tail o e)) :
    Set.EqOn (finish s G o f 0) 0 (tail o e) :=
  let hb : Set.EqOn (baseFit s G o f 0) 0 (tail o e) :=
    fun _ hx => fit_van (hf hx) (pour_tail d ho he hf hx)
  fun _ hx => fit_van (hf hx) (pour_tail d ho he hb hx)

lemma finish_house (d : Dial s) (hf : House (rise s) f) (hv : House (rise s) v) :
    House (rise s) (finish s G r f v) := by
  intro X hx
  refine fit_van (hf hx) ?_
  funext j
  rw [pour, house_reel d _ _ hx,hv hx]
  exact zero_add _

section
variable {A B R S : Type} [Reps A R] [Reps B S]
  [Add B] [SMul KC B] [Prices B]
  {t : Task d A B} {n : ℝ} {x : Program A B MF} {y : Program A B VF}
  {k : Beat} {g : A → B}

lemma Cord.mono {m} (h : Cord t n y) (le : n ≤ m) : Cord t m y :=
  ⟨fun i => (h.coord i).mono le⟩

namespace Cable

lemma fit [ProfileTheory] (h : Cable t n x) (hc : Cord t n y) :
    Cable t n (fun G k g => fit G (x G k g) (y G k g)) := by
  have m (i) : Wire t n (fun G k g X => ((G.gc X)⁻¹ *ᵥ y G k g X) i) := by
    simp only [Matrix.mulVec,dotProduct]
    exact .sum (fun j => (hc.coord j).mul0 (.inv i j))
  refine ⟨fun i j => ?_⟩
  simp only [Duct.fit,Matrix.of_apply]
  by_cases a : i = 2
  · simp only [ite_eq_left a]; exact m j
  simp only [ite_eq_right a]
  by_cases b : j = 2
  · simp only [ite_eq_left b]; exact m i
  simp only [ite_eq_right b]
  exact h.entry i j

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [IntegrationTheory]

lemma target (h : Cable t n x) (j) :
    Wire t (n+1) (fun G k g => target G (x G k g) j) := by
  have m (i) : Wire t n (fun G k g X => mix G (x G k g) X i j) := by
    simp only [mix,Matrix.mul_apply]
    exact .sum (fun a => (h.entry i a).right (.gc a j))
  have p : Wire t (n+1) (fun G k g X => EE.pair (x G k g X) (EE.Spot.dm G.gc X j)) := by
    unfold EE.pair
    refine Wire.sum (fun i => .sum (fun a => ?_))
    simp_rw [mul_comm _ (EE.Spot.dm ..)]
    exact ((h.entry i a).mul ((Quiet.gc i a).D j)).mono (by norm_num)
  exact (p.mul0 .half).sub (.sum (fun i => (m i).D i))

variable [GenericTheory]

lemma pour (h : Cable t n x) (hc : Cord t n y) (hr : Price 0 r) :
    Cord t (n+1) (fun G k g => pour s G r (x G k g) (y G k g)) :=
  ⟨fun i => ((h.target i).reel hr).add ((hc.coord i).mono (by linarith))⟩

variable [ProfileTheory]

lemma baseFit (h : Cable t n x) (hc : Cord t n y) (hr : Price 0 r) :
    Cable t (n+1) (fun G k g => baseFit s G r (x G k g) (y G k g)) :=
  (h.mono (by linarith)).fit (h.pour hc hr)

lemma finish (h : Cable t n x) (hc : Cord t n y) (hr : Price 0 r) :
    Cable t (n+2) (fun G k g => finish s G r (x G k g) (y G k g)) :=
  (h.mono (by linarith)).fit
    (((h.baseFit hc hr).pour (hc.mono (by linarith)) hr).mono (by linarith))

lemma finish_obey (h : Cable t n x) (hc : Cord t n y) (hr : Price 0 r)
    (a : Calm s G) (hg : t.ok k g) (he : rise s < e) (hx : X ∈ bank e)
    (hc₀ : ∀ j, Cal.D 2 (fun Y => y G k g Y j) X = 0) :
    obey G (Duct.finish s G r (x G k g) (y G k g)) X := by
  intro j
  have m := (h.baseFit hc hr).target j
  rw [target_finish a,Duct.finish,mixed_fit a]
  unfold Duct.pour
  rw [D_add ((m.reel hr).reg a hg) ((hc.coord j).reg a hg),hc₀,
    D_reel d (m.ear a hg).lifts r he hx,add_zero]

end Cable
end

/-! ## Physical gap solves -/

def tangent (f g : MF) (X : K4) :=
  ∀ i j, i ≠ 2 → j ≠ 2 → f X i j = g X i j

section
variable {A B R S : Type} [Reps A R] [Reps B S]
  [Add B] [SMul KC B] [Prices B]

/-- Set up a gap solve: tangential datum `x` and initial mixed row `y`,
outer gap width `e`. `r` is a pitch, used as radial anchor for both
constraint completion and gauge. -/
structure Board (t : Task d A B) (e n : ℝ) where
  m : Motor d
  r : K
  x : Program A B MF
  y : Program A B VF
  lo : rise s < e
  hi : e < d.w
  pr : Price 0 r
  cable : Cable t n x
  cord : Cord t n y
  sym {G k g} : Calm s G → t.ok k g → SymF (x G k g)
  outer {G k g} : Calm s G → t.ok k g → House (rise s) (x G k g)
  inside {G k g} : Calm s G → t.ok k g → House (rise s) (y G k g)
  flat {G k g X} : Calm s G → t.ok k g → X ∈ bank e →
    ∀ j, Cal.D 2 (fun Y => y G k g Y j) X = 0

namespace Board
variable {t : Task d A B} {n : ℝ} (b : Board t e n) {k : Beat} {g : A → B} {u : ℝ}

def source : Program A B MF :=
  fun G k g => finish s G b.r (b.x G k g) (b.y G k g)

def middle : Program A B MF :=
  fun G k g => b.m.solve G (t.lab k) (b.source G k g)

def raw : Program A B MF :=
  fun G k g => align s G b.r (b.middle G k g)

/-- Clipped gap solution. -/
def net : Program A B MF :=
  fun G k g => edge s (bump e 0) (b.raw G k g)

include b in
lemma foot_le : foot s ≤ e := (foot_rise s).le.trans b.lo.le

lemma source_sym (a : Calm s G) (hg : t.ok k g) : SymF (b.source G k g) :=
  finish_sym (b.sym a hg)

lemma source_small (a : Calm s G) (hg : t.ok k g) : House (rise s) (b.source G k g) :=
  finish_house d (b.outer a hg) (b.inside a hg)

lemma house : House e (b.net G k g) := house_bump d ..

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]

lemma source_cable : Cable t (n+2) b.source :=
  b.cable.finish b.cord b.pr

lemma loaded (a : Calm s G) (hg : t.ok k g) :
    Ready d (t.lab k) (b.source G k g) :=
  b.source_cable.ready a hg (b.source_sym a hg)

lemma raw_sym (a : Calm s G) (hg : t.ok k g) : SymF (b.raw G k g) :=
  alter_sym a (b.m.solve_ready a (b.loaded a hg)).sym _

variable [Cal.ZoomTheory] [EE.Theory]

lemma source_div (a : Calm s G) (hg : t.ok k g) :
    Set.EqOn (div G (b.source G k g)) 0 (bank e) :=
  fun _ hx => div_zero a (b.source_cable.reg a hg) (b.source_sym a hg)
    (b.cable.finish_obey b.cord b.pr a hg b.lo hx (b.flat a hg hx))

lemma middle_cable : Cable t (n+12) b.middle :=
  (b.source_cable.solve b.m b.source_sym b.source_small).mono (by linarith)

lemma raw_cable : Cable t (n+14) b.raw :=
  (b.middle_cable.align b.pr).mono (by linarith)

lemma net_cable : Cable t (n+14) b.net :=
  b.raw_cable.edge ((uniform_bump ..).mono' (b.hi.le.trans d.rad)) (bump_price _ _)

lemma raw_zero (a : Calm s G) (hg : t.ok k g) (hx : X ∈ bank e) (j) :
    b.raw G k g X 2 j = 0 :=
  b.middle_cable.align_zero a hg b.pr b.lo hx j

lemma normal (a : Calm s G) (hg : t.ok k g) : NormalF (b.net G k g) := by
  refine ⟨fun X => (b.raw_sym a hg X).smul _,?_⟩
  intro X j
  by_cases hx : X ∈ bank e
  · simp [net,edge,b.raw_zero a hg hx]
  · rw [b.house hx]; rfl

lemma raw_L (a : Calm s G) (hg : t.ok k g) :
    Set.EqOn (G.L (b.raw G k g)) (b.source G k g) (bank e) := by
  rw [raw,b.middle_cable.align_L a hg b.pr]
  exact b.m.L_eq a (b.loaded a hg) (b.source_small a hg) b.foot_le b.hi (b.source_div a hg)

lemma net_L (a : Calm s G) (hg : t.ok k g) (hu : e < u) :
    Set.EqOn (G.L (b.net G k g)) (b.source G k g) (bank u) :=
  (dais_L.eqOn a bank_wide (plateau_bump d hu (b.raw G k g))).trans
    ((b.raw_L a hg).mono (bank_anti hu.le))

lemma raw_tangent (a : Calm s G) (hg : t.ok k g) (hx : X ∈ bank e) :
    tangent (G.L (b.raw G k g)) (b.x G k g) X := by
  intro i j hi hj
  rw [b.raw_L a hg hx]
  exact finish_tangent hi hj

lemma net_tangent (a : Calm s G) (hg : t.ok k g) (hu : e < u) (hx : X ∈ bank u) :
    tangent (G.L (b.net G k g)) (b.x G k g) X := by
  intro i j hi hj
  rw [b.net_L a hg hu hx]
  exact finish_tangent hi hj

/-- Initial constraint row for solutions anchored in the middle. -/
lemma mid (a : Calm s G) (hg : t.ok k g) (hr : b.r = 0) (hx : X 2 = 0) :
    mixed G (G.L (b.net G k g)) X = b.y G k g X := by
  have he : X ∈ bank d.w := by change Price d.w (X 2); rw [hx]; exact .zero
  rw [mixed,mix,b.net_L a hg b.hi he,source,hr]
  exact finish_mid a hx

/-- Extended region of correctness on the anchored side for teeth. -/
lemma tail_tangent (a : Calm s G) (hg : t.ok k g)
    (ho : Sign o) (hr : b.r = o) (hy : b.y G k g = 0)
    (he : e ≤ u) (hu : u < d.w)
    (hs : House u (b.x G k g)) (hx : X ∈ tail o u) :
    tangent (G.L (b.net G k g)) (b.x G k g) X := by
  have hv := b.foot_le.trans he
  have hp := (foot_pos s).trans_le hv
  have q : Set.EqOn (b.x G k g) 0 (tail o u) := fun _ h => hs h.1
  have r : Set.EqOn (b.raw G k g) 0 (tail o u) := by
    rw [raw,hr]
    apply align_tail d ho hp
    exact b.m.solve_tail a (b.loaded a hg) ho hv hu (by
      rw [source,hy,hr]; exact finish_tail d ho hp q)
  have v : Set.EqOn (b.net G k g) 0 (tail o u) := fun _ h => by simp [net,edge,r h]
  intro i j _ _
  rw [dais_L.vanish a (wide_tail ho _) v hx, q hx]

end Board
end

/-! ## Splicing a high Jacobi germ

Given an approximate Jacobi field `x` exact in the middle, solve for
`L x` cut to the right. To restore radial gauge, change gauge **once**
using a combination of anchors (not a combination of the resulting
solutions). Thus the equation is untouched and the cost is just a slot
in which radial gauge need not hold. Allowing that slot is harmless for
the script.
-/

structure Shutter (d : Dial s) (e : ℝ) where
  v : K → KC
  left : Set K4
  right : Set K4
  slot : Set K4
  cover (X : K4) : X ∈ left ∨ X ∈ right ∨ X ∈ slot
  left_wide : WideZ left
  right_wide : WideZ right
  slot_wide : WideZ slot
  price : Price 0 v
  uniform : UniformZ d.R v
  zero : ∀ {X}, X ∈ left → v (lane s X) = 0
  one : ∀ {X}, X ∈ right → v (lane s X) = 1
  west : tail (-1) e ⊆ left
  east : tail 1 e ⊆ right

section
variable {A B R S : Type} [Reps A R] [Reps B S]
  [Add B] [SMul KC B] [Prices B]

structure Splice (t : Task d A B) (e n : ℝ) extends Shutter d e where
  m : Motor d
  lo : rise s < e
  hi : e < d.w
  x : Program A B MF
  cable : Cable t n x
  normal {G k g} : Calm s G → t.ok k g → NormalF (x G k g)
  core {G k g} : Calm s G → t.ok k g → House d.R (x G k g)
  germ {G k g} : Calm s G → t.ok k g → Set.EqOn (G.L (x G k g)) 0 slot

end

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]

lemma house_L (h : Calm s G) (hs : House e f) : House e (G.L f) :=
  dais_L.vanish h outside_wide hs

lemma div_agree (h : Calm s G) {U} {g} (hu : WideZ U) (he : Set.EqOn f g U) :
    Set.EqOn (div G f) (div G g) U :=
  fun _ hx => funext fun i => (dais_id.div i).eqOn h hu he hx

lemma div_van (h : Calm s G) {U} (hu : WideZ U) (he : Set.EqOn f 0 U) :
    Set.EqOn (div G f) 0 U := by
  have p := div_add h (f := 0) (g := 0) .zero .zero
  simp at p
  simpa only [p] using div_agree h hu he
end

namespace Splice
variable {A B R S : Type} [Reps A R] [Reps B S]
  [Add B] [SMul KC B] [Prices B]
  {t : Task d A B} {n : ℝ} (b : Splice t e n) {k : Beat} {g : A → B}

def src : Program A B MF :=
  fun G k g => edge s b.v (G.L (b.x G k g))

def middle : Program A B MF :=
  fun G k g => b.m.solve G (t.lab k) (b.src G k g)

def guide : Program A B VF :=
  fun G k g =>
    let z := fun r => anchor s G r (b.middle G k g)
    z (-1) + edge s b.v (z 1 - z (-1))

def beam : Program A B MF :=
  fun G k g => alter G (b.middle G k g) (b.guide G k g)

/-- Two-ended solution. -/
def net (o : K) : Program A B MF :=
  fun G k g => (if o = 1 then b.x G k g else 0) - b.beam G k g

lemma seam : b.net 1 G k g - b.net (-1) G k g = b.x G k g := by
  have h : (-1 : K) ≠ 1 := by norm_num
  simp [net,h]

lemma src_left : Set.EqOn (b.src G k g) 0 b.left :=
  fun _ hx => by simp [src,edge,b.zero hx]

lemma src_right : Set.EqOn (b.src G k g) (G.L (b.x G k g)) b.right :=
  fun _ hx => by simp [src,edge,b.one hx]

lemma src_slot (a : Calm s G) (hg : t.ok k g) :
    Set.EqOn (b.src G k g) 0 b.slot :=
  fun _ hx => by simp [src,edge,b.germ a hg hx]

lemma beam_left :
    Set.EqOn (b.beam G k g) (align s G (-1) (b.middle G k g)) b.left :=
  alter_eqOn b.left_wide (fun _ hx => by simp [guide,edge,b.zero hx])

lemma beam_right :
    Set.EqOn (b.beam G k g) (align s G 1 (b.middle G k g)) b.right :=
  alter_eqOn b.right_wide (fun _ hx => by simp [guide,edge,b.one hx])

include b in
lemma upper : e ≤ d.R := b.hi.le.trans d.rad

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [ProfileTheory] [IntegrationTheory]

lemma src_cable : Cable t (n+2) b.src :=
  b.cable.L.edge b.uniform b.price

lemma loaded (a : Calm s G) (hg : t.ok k g) :
    Ready d (t.lab k) (b.src G k g) :=
  let hs := a.timber.valid.field.sym_L (b.cable.reg a hg) (b.normal a hg).1
  b.src_cable.ready a hg (fun X => (hs X).smul _)

omit [ElemTheory] [IntegrationTheory] in
lemma src_small (a : Calm s G) (hg : t.ok k g) : House e (b.src G k g) :=
  fun _ hx => by simp [src,edge, (house_L a (b.core a hg)).mono b.upper hx]

omit [IntegrationTheory] in
lemma src_div (a : Calm s G) (hg : t.ok k g) :
    Set.EqOn (div G (b.src G k g)) 0 (bank (foot s)) := by
  intro X hx
  rcases b.cover X with v|v|v
  · exact div_van a b.left_wide b.src_left v
  · rw [div_agree a b.right_wide b.src_right v]
    exact a.timber.valid.field.div_L (b.cable.reg a hg) (b.normal a hg).1 (Motor.vacuum a hx)
  · exact div_van a b.slot_wide (b.src_slot a hg) v

lemma beam_sym (a : Calm s G) (hg : t.ok k g) : SymF (b.beam G k g) :=
  alter_sym a (b.m.solve_ready a (b.loaded a hg)).sym _

lemma sym (a : Calm s G) (hg : t.ok k g) (o) : SymF (b.net o G k g) := by
  refine SymF.sub ?_ (b.beam_sym a hg)
  split
  · exact (b.normal a hg).1
  · exact .zero

variable [GenericTheory] [Cal.ZoomTheory] [EE.Theory]

lemma middle_cable : Cable t (n+12) b.middle :=
  (b.src_cable.solve b.m (fun a hg => (b.loaded a hg).sym)
    (fun a hg => (b.src_small a hg).mono b.lo.le)).mono (by linarith)

lemma cord : Cord t (n+12+1) b.guide :=
  let h := b.middle_cable
  let p := h.anchor (r:=1) .one
  let q := h.anchor (r:= -1) Price.one.neg
  ⟨fun i => (q.coord i).add (((p.coord i).sub (q.coord i)).edge b.uniform b.price)⟩

lemma beam_cable : Cable t (n+14) b.beam :=
  (b.middle_cable.alter b.cord (by linarith)).mono (by linarith)

lemma net_cable (o) : Cable t (n+14) (b.net o) := by
  refine Cable.sub ?_ b.beam_cable
  by_cases h : o = 1
  · simp only [ite_eq_left h]
    exact b.cable.mono (by linarith)
  · simp only [ite_eq_right h]
    exact .zero

lemma middle_small (a : Calm s G) (hg : t.ok k g) :
    House e (b.middle G k g) :=
  b.m.house a (b.loaded a hg) ((foot_rise s).le.trans b.lo.le) b.hi (b.src_small a hg)

lemma beam_small (a : Calm s G) (hg : t.ok k g) : House e (b.beam G k g) := by
  have hp := ((foot_pos s).trans (foot_rise s)).trans b.lo
  have h o : Set.EqOn (b.middle G k g) 0 (tail o e) :=
    fun _ hx => b.middle_small a hg hx.1
  intro X hx
  rcases tail_split hx with u|u
  · rw [b.beam_right (b.east u)]
    exact align_tail d (.inl rfl) hp (h _) u
  · rw [b.beam_left (b.west u)]
    exact align_tail d (.inr rfl) hp (h _) u

lemma small (a : Calm s G) (hg : t.ok k g) (o) : House e (b.net o G k g) := by
  intro X hx
  rw [net,Pi.sub_apply,b.beam_small a hg hx]
  split
  · rw [(b.core a hg).mono b.upper hx,sub_self]; rfl
  · simp

lemma normal_net (a : Calm s G) (hg : t.ok k g) (o) (hx : X ∈ b.left ∪ b.right) (j) :
    b.net o G k g X 2 j = 0 := by
  by_cases hv : X ∈ bank e
  · have bm : b.beam G k g X 2 j = 0 := by
      rcases hx with h|h
      · rw [b.beam_left h]
        exact b.middle_cable.align_zero a hg Price.one.neg b.lo hv j
      · rw [b.beam_right h]
        exact b.middle_cable.align_zero a hg .one b.lo hv j
    rw [net,Pi.sub_apply,Matrix.sub_apply,bm,sub_zero]
    split
    · exact (b.normal a hg).2 X j
    · rfl
  · rw [b.small a hg o hv]; rfl

lemma beam_L (a : Calm s G) (hg : t.ok k g) : G.L (b.beam G k g) = b.src G k g := by
  rw [beam,b.cord.alter_L a hg (b.middle_cable.reg a hg)]
  funext X
  by_cases hx : X ∈ bank (foot s)
  · exact b.m.L_eq a (b.loaded a hg) ((b.src_small a hg).mono b.lo.le)
      le_rfl d.bottom (b.src_div a hg) hx
  · exact ((b.middle_cable.L.chime a hg).house hx).trans
      ((b.src_cable.chime a hg).house hx).symm

lemma net_L (a : Calm s G) (hg : t.ok k g) (o) :
    G.L (b.net o G k g) X =
      (if o = 1 then G.L (b.x G k g) X else 0) - b.src G k g X := by
  rw [net]
  have h := b.beam_cable.reg a hg
  split
  · rw [dais_L.sub a (b.cable.reg a hg) h, b.beam_L a hg]; rfl
  · rw [dais_L.sub a .zero h,dais_L.zero a,b.beam_L a hg]; rfl

lemma pos_L (a : Calm s G) (hg : t.ok k g) (hx : X ∈ b.right ∪ b.slot) :
    G.L (b.net 1 G k g) X = 0 := by
  rw [b.net_L a hg,ite_eq_left rfl,sub_eq_zero]
  rcases hx with h|h
  · rw [b.src_right h]
  · rw [b.src_slot a hg h, b.germ a hg h]

lemma neg_L (a : Calm s G) (hg : t.ok k g) (hx : X ∈ b.left) :
    G.L (b.net (-1) G k g) X = 0 := by
  rw [b.net_L a hg,ite_eq_right (by norm_num),b.src_left hx,Pi.zero_apply,sub_self]

lemma house_net_L (a : Calm s G) (hg : t.ok k g) (o) :
    House d.R (G.L (b.net o G k g)) := by
  intro X hx
  simp [b.net_L a hg,src,edge,house_L a (b.core a hg) hx]

end Splice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Duct
