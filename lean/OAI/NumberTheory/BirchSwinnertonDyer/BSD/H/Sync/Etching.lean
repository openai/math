module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Gen

/-!
# Matrix tokens

Integral graph lines providing the FD matrix marking.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync


open H2 Approx Row CAT Mat
open _root_.Filter Filter Topology CategoryTheory MonoidalCategory
open P2 (Level)
open scoped NumberField

set_option maxHeartbeats 40000

variable {F : Level} {D : Stock F}

/-- Select the matrix growth scale, matching geometry units. -/
structure Etching (D : Stock F) where
  b : ℝ
  pos : 0 < b

namespace Etching

variable (p : Etching D)

def scale (i : Tick) := i.t * U D.σ i.toShot * p.b

lemma scale_lim (a : Shot) :
    Tendsto (fun t => p.scale ⟨a,t⟩) uTemp atTop :=
  (uTemp_real.atTop_mul_const (U_pos D.σ a)).atTop_mul_const p.pos

lemma large : Tendsto p.scale (tick D.σ) atTop := by
  intro s h
  exact (eventually_tick_shot (P := fun i => p.scale i ∈ s)).mpr
    (.of_forall fun a => p.scale_lim a h)

def step (i : Tick) := ⌊p.scale i⌋₊ - 1

lemma step_floor {i} (h : 1 ≤ p.scale i) : p.step i + 1 = ⌊p.scale i⌋₊ :=
  Nat.sub_add_cancel (Nat.le_floor (by simpa using h))



lemma step_lim : Tendsto p.step (tick D.σ) atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [(tendsto_nat_floor_atTop.comp p.large).eventually (eventually_ge_atTop (n+1))]
    with i hi
  exact Nat.le_sub_one_of_lt hi

@[instance_reducible]
def speed : Speed :=
  ⟨(tick D.σ).map p.step,p.step_lim⟩

lemma eventually_step {P : ℕ → Prop} (h : ∀ᶠ n in p.speed.u.toFilter, P n) :
    ∀ᶠ i in (tick D.σ).toFilter, P (p.step i) := h

@[instance_reducible]
def size (r : Rate) : Size where
  dim i := r.dim (p.step i)
  pos _ := r.pos _
  small a := by
    obtain ⟨c,k,h⟩ := r.poly
    have cpos : 0 < (c : ℝ) := by
      have := (r.pos 0).trans_le (h 0)
      exact_mod_cast (by simpa using this : 0 < c)
    let l (t : Temp) := p.scale ⟨a,t⟩
    have pos (t) : 0 < l t :=
      mul_pos (mul_pos (by change 0 < (t : ℝ); positivity) (U_pos ..)) p.pos
    have L : Tendsto (fun t => Real.log (l t) / t) uTemp (𝓝 0) := by
      have h' := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (p.scale_lim a)).mul_const (U D.σ a * p.b)
      rw [zero_mul] at h'
      refine h'.congr fun t => ?_
      change Real.log (l t) / l t * _ = _
      field_simp [(pos t).ne']
      simp [l,scale]; ring
    have top := ((tendsto_const_nhds (x:=Real.log c)).div_atTop uTemp_real).add
      (L.const_mul (k:ℝ))
    rw [mul_zero, add_zero] at top
    refine squeeze_zero' (.of_forall fun _ =>
      div_nonneg (Real.log_natCast_nonneg _) (by positivity)) ?_ top
    filter_upwards [(p.scale_lim a).eventually (eventually_ge_atTop 1)] with t ht
    rw [← mul_div_assoc,← add_div,← Real.log_pow, ← Real.log_mul cpos.ne' (pow_ne_zero _ (pos t).ne')]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.log_le_log (Nat.cast_pos.mpr (r.pos _))
    refine (Nat.cast_le (α:=ℝ) |>.mpr (h _)).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow,p.step_floor ht]
    gcongr
    exact Nat.floor_le (pos t).le


-- Register shapes; in particular C is graded (B⊕A),
-- and its ordinary graph frame is reassociated through this grading.
abbrev A (r : Rate) : G F := Reg.atom (.inr (p.size r))

abbrev B (r) := Menu.sum (p.A r) (p.A r) rfl

abbrev C (r) := Menu.sum (p.B r) (p.A r) rfl

abbrev double (r) : SumFrame (p.A r) (p.A r) (p.B r) := Menu.frame rfl

abbrev onto (r) : SumFrame (p.B r) (p.A r) (p.C r) := Menu.frame (X:=p.B r) (Y:=p.A r) rfl

abbrev short (r) := (p.double r).swap

abbrev long (r) := (p.onto r).assoc (p.short r) (p.double r)



@[instance_reducible]
def spine : Spine (G F) where
  A := p.A
  B := p.B
  C := p.C
  bare _ := rfl
  double := p.double
  triple r := (p.long r).swap
  unit := Reg.perm (renum rfl fun _ => Equiv.ofUnique (Fin 1) Unit)

abbrev Q (r) := Menu.sum (p.C r) (p.A r) rfl

abbrev removeOne (r) : SumFrame (p.C r) (p.A r) (p.Q r) :=
  Menu.frame (X:=p.C r) (Y:=p.A r) rfl

abbrev wide (r) := (p.removeOne r).assoc (p.long r) (p.onto r)

open scoped Classical in
def liftInt (x : F) : 𝓞 F :=
  if h : IsIntegral ℤ x then ⟨x,h⟩ else 0

lemma liftInt_eq {x : F} (h : IsIntegral ℤ x) : (liftInt x : F) = x := by
  rw [liftInt,_root_.dite_eq_left h]; rfl

lemma liftInt_zero : liftInt (F:=F) 0 = 0 := Subtype.ext (liftInt_eq isIntegral_zero)

variable {r : Rate}

def castM (M : Family F r) : InkMat (p.A r) (p.A r) :=
  fun i => Matrix.of (fun a b => liftInt (M (p.step i) a b))

def castA (a : ℕ → F) (i : Tick) := liftInt (a (p.step i))

open Line (oneMat)
open Reg (mat)

lemma castM_times (a) :
    p.castM (times r a) = p.castA a • oneMat (p.A r) := by
  classical
  apply Row.Mat.ext
  intro i x y
  simp [castM,Line.oneMat,Matrix.one_apply]
  by_cases h : x = y
  · simp [h,castA]
  · simp [h, liftInt_zero]


lemma castM_eventual {M : Family F r} (h : Eligible p.speed M) :
    ∀ᶠ i in (tick D.σ).toFilter, (p.castM M i).map (algebraMap (𝓞 F) F) = M (p.step i) := by
  obtain ⟨_,h⟩ := h
  filter_upwards [p.eventually_step h] with i hi
  exact Matrix.ext fun x y => liftInt_eq (hi x y).1


def two (M N : Family F r) : InkMat (p.A r) (p.B r) :=
  Row.Mat.rows (p.castM M) (p.castM N)

def three (M N : Family F r) (a : ℕ → F) : InkMat (p.A r) (p.C r) :=
  Row.Mat.rows (p.two M N) (p.castM (times r a))

lemma drop_two (M N : Family F r) :
    mat (p.double r).fst ◆ p.two M N = p.castM M := Row.Mat.fst_rows ..

lemma drop_three (M N : Family F r) (a) :
    mat (p.onto r).fst ◆ p.three M N a = p.two M N := Row.Mat.fst_rows ..

-- The two and three graph points. Keep them as paths until the mixed cone.
def graph (M : Family F r) := Line.path D (p.short r) (p.castM M) p.b

def pair (M N : Family F r) := Line.path D (p.long r) (p.two M N) p.b

def extra (M N : Family F r) (a) := Line.path D (p.wide r) (p.three M N a) p.b

-- Column algebra for a three→two implication.
variable (M N L : Family F r)

lemma fst_col (A B X : G F) (s : SumFrame A B X) (g : InkMat A B) :
    mat s.fst ◆ Line.col s g = 1 := by
  rw [Line.col_eq,Row.Mat.mm_sub,← Row.Mat.mm_assoc]
  simp [← Reg.mat_comp]

lemma snd_col (A B X : G F) (s : SumFrame A B X) (g : InkMat A B) :
    mat s.snd ◆ Line.col s g = -g := by
  rw [Line.col_eq,Row.Mat.mm_sub,← Row.Mat.mm_assoc]
  simp [← Reg.mat_comp]


private def col₂ := Line.col (p.long r) (p.two M N)

/-- Evaluate a stacked row on the two-column graph. -/
private def read : (p.C r ⟶ p.A r) →+ InkMat (p.A r) (p.A r) where
  toFun f := mat f ◆ p.col₂ M N
  map_zero' := by simp
  map_add' x y := Row.Mat.add_mm (mat x) (mat y) _

private lemma read_eq (q : Row3) :
    p.read M N (p.spine.row r q) =
      q.a • (-p.castM M) + q.b • (-p.castM N) +
        q.c • oneMat (p.A r) := by
  change p.read M N (q.a • ((p.long r).snd ≫ (p.double r).fst) +
    q.b • ((p.long r).snd ≫ (p.double r).snd) + q.c • (p.long r).fst) = _
  rw [map_add,map_add,map_zsmul,map_zsmul,map_zsmul]
  simp only [read,AddMonoidHom.coe_mk,ZeroHom.coe_mk,col₂,fst_col]
  rw [Reg.mat_comp (p.long r).snd (p.double r).fst,Reg.mat_comp (p.long r).snd (p.double r).snd,Row.Mat.mm_assoc,Row.Mat.mm_assoc,snd_col,Row.Mat.mm_neg,Row.Mat.mm_neg,p.drop_two]
  rw [show mat (p.double r).snd ◆ p.two M N = p.castM N from Row.Mat.snd_rows ..]


private lemma push_eq (q r' : Row3) :
    Line.test (p.short r) (p.castM L) ◆ mat (p.spine.rows r q r') ◆ p.col₂ M N =
      p.castM L ◆ p.read M N (p.spine.row r r') + p.read M N (p.spine.row r q) := by
  let f := p.spine.rows r q r'
  have e : f ≫ (p.short r).fst = p.spine.row r r' := by
    change _ ≫ (p.spine.double r).snd = _
    simp [f,Spine.rows]
  have d : f ≫ (p.short r).snd = p.spine.row r q := by
    change _ ≫ (p.spine.double r).fst = _
    simp [f,Spine.rows]
  rw [← Row.Mat.mm_assoc,Line.test_eq,Row.Mat.add_mm,Row.Mat.mm_assoc,
    ← Reg.mat_comp,← Reg.mat_comp,e,d,Row.Mat.add_mm,Row.Mat.mm_assoc]
  rfl


private abbrev Window (r : Rate) (i : Tick) := Fin (r.dim (p.step i))

private def write (r) (i) : InkMat (p.A r) (p.A r) →+ Matrix (p.Window r i) (p.Window r i) F where
  toFun x := (algebraMap (𝓞 F) F).mapMatrix (x i)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

private lemma write_mm (i) (x y) :
    p.write r i (x ◆ y) = p.write r i x * p.write r i y :=
  map_mul ((algebraMap (𝓞 F) F).mapMatrix (m:=p.Window r i)) (x i) (y i)

private lemma write_one (i) : p.write r i (oneMat (p.A r)) = 1 := by
  change (algebraMap (𝓞 F) F).mapMatrix (m:=p.Window r i) ((1 : InkMat (p.A r) (p.A r)) i) = _
  refine Eq.trans (congrArg _ ?_) (_root_.map_one _)
  rw [Row.Mat.one_apply]
  congr!

private lemma zero_of_write (i) (x) (h : p.write r i x = 0) : x i = 0 :=
  Matrix.ext fun a b => Subtype.ext (congrArg (fun m => m a b) h)

private lemma write_read (i) (q : Row3)
    (hx : p.write r i (p.castM M) = M (p.step i))
    (hy : p.write r i (p.castM N) = N (p.step i)) :
    p.write r i (p.read M N (p.spine.row r q)) = q.val M N (p.step i) := by
  simp [read_eq,hx,hy,write_one,Row3.val]


variable {M N L}

theorem push (hM : Eligible p.speed M) (hN : Eligible p.speed N) (hL : Eligible p.speed L)
    {q q' : Row3} (h : Entails p.speed M N q q' L) :
    ∀ᶠ i in (tick D.σ).toFilter,
      (Line.test (p.short r) (p.castM L) ◆ mat (p.spine.rows r q q') ◆
        Line.col (p.long r) (p.two M N)) i = 0 := by
  filter_upwards [p.castM_eventual hM,p.castM_eventual hN,p.castM_eventual hL,
    p.eventually_step h] with i hM hN hL e
  change p.write r i (p.castM L) = _ at hL
  apply p.zero_of_write
  rw [← col₂,p.push_eq,map_add,p.write_mm,hL,
    p.write_read M N i q' hM hN,p.write_read M N i q hM hN,e]
  exact add_neg_cancel _


private lemma flip {G : Rig} {A B X Y : G}
    (s : SumFrame A A X) (d : SumFrame B B Y) (e : A ≅ B) :
    s.mapIso d e e = s.swap.mapIso d.swap e e := by
  apply Iso.ext
  apply s.hom_ext'
  · rw [SumFrame.inl_mapIso_hom]
    exact (s.swap.inr_mapIso_hom d.swap e e).symm
  · rw [SumFrame.inr_mapIso_hom]
    exact (s.swap.inl_mapIso_hom d.swap e e).symm

theorem scalar (r : Rate) (a) (v) (z) {t : ℝ} (ht : 0 ≤ t) :
    p.graph (times r a) v z t =
      p.spine.cylinder r ◃ (0 ⊗ₛ p.graph (times 1 a) v z t) := by
  unfold graph Line.path
  rw [castM_times,castM_times,Line.line_left _ _ _ _ _ (mul_nonneg p.pos.le ht)]
  rw [Row.Mat.kron_smul]
  unfold Line.oneMat
  rw [Row.Mat.kron_one]
  have : p.spine.cylinder r =
      ((p.short 1).left (p.A r)).mapIso (p.short r) (p.spine.spacer r) (p.spine.spacer r) := by
    exact flip ((p.spine.double 1).left _) _ (p.spine.spacer r)
  rw [this]
  exact (Line.scalar_iso _ _ _ (mul_nonneg p.pos.le ht) ..).symm



variable {a : ℕ → F} {w : ℝ}

theorem sharp {v : FPlace F} (ha : Tag p.speed a)
    (h : Deep p.speed a v w) {t} (ht : 0 < t) (lt : t < w) :
    ∀ᶠ i in (tick D.σ).toFilter, ∀ x y, ‖coeff v (p.castM (times 1 a) i x y)‖ ≤
      Real.exp (U D.σ i.toShot * i.t * -(p.b*t)) := by
  filter_upwards [p.castM_eventual ha,p.eventually_step h,
    p.large.eventually (eventually_ge_atTop 1),
    p.large.eventually (eventually_ge_atTop (w/(w-t)))]
      with i e hi h1 h2 x y
  rw [coeff,RingHom.comp_apply,CPlus.norm_embed]
  have : algebraMap (𝓞 F) F (p.castM (times 1 a) i x y) = a (p.step i) := by
    have z := congrArg (fun M => M x y) e
    exact z.trans (by rw [times_apply,_root_.ite_eq_left (@Subsingleton.elim (Fin 1) _ _ _)])
  rw [this]
  apply hi.trans
  unfold radial
  rw [p.step_floor h1,Real.exp_le_exp]
  have l := Nat.lt_floor_add_one (p.scale i)
  have g := (div_le_iff₀ (sub_pos.mpr lt)).mp h2
  unfold scale at *
  linarith only [g,mul_le_mul_of_nonneg_right l.le (ht.trans lt).le]



theorem four_lead (hM : Eligible p.speed M) (hN : Eligible p.speed N)
    (hw : 0 < w) (mx : H.Mat.Lead p.speed a M w) (ny : H.Mat.Lead p.speed a N w) :
    ∀ᶠ i in (tick D.σ).toFilter,
      Four.Lead (i.t * U D.σ i.toShot * (p.b*w))
        (D:=(p.A r).shape i) (B:=(p.B r).shape i)
        ((slant (p.three M N a)).dual.mat i) (p.castA a i) := by
  classical
  filter_upwards [p.castM_eventual hM,p.castM_eventual hN,
    p.eventually_step mx,p.eventually_step ny,p.large.eventually (eventually_ge_atTop 1)]
      with i e d m n h1
  have ea : (p.castA a i : F) = a (p.step i) := by
    apply liftInt_eq
    obtain ⟨k,g⟩ := m.1
    rw [g,show (2:F) = 1+1 by norm_num]
    exact (isIntegral_one.add isIntegral_one).pow _
  constructor
  · intro x y
    change oneMat (p.A r) i y x = _
    simp only [Line.oneMat,Row.Mat.one_apply,Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  · rintro x (y|y)
    · exact (_root_.ite_eq_right (by simp)).symm
    · change oneMat (p.C r) i y x = _
      simp only [Line.oneMat,Row.Mat.one_apply,Matrix.one_apply]
      split_ifs with h k k
      · rfl
      · exact (k (congrArg _ h.symm)).elim
      · exact (h (Sum.inr.inj k.symm)).elim
      · rfl
  · intro x y
    change p.castM (times r a) i y x = _
    rw [castM_times]
    simp [Line.oneMat,Matrix.one_apply,eq_comm]
  · intro v
    rw [ea,IPlace.abs_eq]
    exact (m.2 _).1
  · intro v
    rw [ea,IPlace.abs_eq]
    apply (m.2 _).2.1.trans
    rw [← mul_assoc,radial,p.step_floor h1,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans h1)) hw.le
  · rintro v x (y|y) <;> rw [ea,IPlace.abs_eq,IPlace.abs_eq]
    · change v.toInfinite (algebraMap (𝓞 F) F (p.castM M i y x)) ≤ _
      have z : algebraMap (𝓞 F) F (p.castM M i y x) = M (p.step i) y x :=
        congrArg (fun m => m y x) e
      rw [z]
      exact (m.2 _).2.2 ..
    · change v.toInfinite (algebraMap (𝓞 F) F (p.castM N i y x)) ≤ _
      have z : algebraMap (𝓞 F) F (p.castM N i y x) = N (p.step i) y x :=
        congrArg (fun m => m y x) d
      rw [z]
      exact (n.2 _).2.2 ..

/-- The four-column trail has budget controlled by the lead.
For narrower trails this will follow by grading the price. -/
theorem generated (hM : Eligible p.speed M) (hN : Eligible p.speed N)
    (hw : 0 < w) (mx : H.Mat.Lead p.speed a M w) (ny : H.Mat.Lead p.speed a N w) :
    Gen (p.extra M N a) (p.b^2*w/4) := by
  have dim (i) : (p.B r).shape.card i = 2 * (p.A r).shape.card i :=
    (Fintype.card_sum ..).trans (two_mul _).symm
  have h := Gen.four D.σ D.s (p.Q r) (B := (p.B r).shape) (D := (p.A r).shape)
    (.frame (p.wide r)) (slant (p.three M N a)) (mul_pos p.pos hw).le
    (.frame _) dim ((p.four_lead hM hN hw mx ny).mono fun _ h => ⟨_,h⟩)
  rw [show p.b^2*w/4 = p.b*(p.b*w/4) by ring]
  refine (h.dil p.pos).congr (.of_forall fun n v r' t _ => ?_)
  rw [Trail.dil,Trail.basis,← Score.concat_smul,smul_zero]
  have eq : (p.b*t) • Score.const (p.A r).shape 1 = Score.const _ (p.b*t) := by
    ext; simp
  rw [eq]
  rfl

end Etching
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
