module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Compat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology
open BSD.H.Bundles BSD.SharedCat

universe u

namespace BSD.H.Bundles

variable {a : ℝ}

def Tilt.boost {X : Type*} (p : Tilt X) (a : ℝ) : Tilt X :=
  p.map (fun z => (z.1, a.toNNReal*z.2))

lemma Tilt.boost_pair {X Y Z : Type*} (p : Tilt X) (q : Tilt Y)
    (l : X → Z) (r : Y → Z) (a : ℝ) :
    Tilt.boost (p.via l ++ q.via r) a = (p.boost a).via l ++ (q.boost a).via r := by
  simp [boost, via, Function.comp_def]

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X]
  {Y : Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y]
  {Z : Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z]

/-- D is a rescaling of D₀ dividing all degrees by a. -/
structure Degree.Rescale (D D₀ : Degree X) (a : ℝ) : Prop where
  pos : 0 < a
  rat (x) : D.Rat x ↔ D₀.Rat x
  val (x) : D.Rat x → D.val x = D₀.val x / a

variable {D D₀ : Degree X} {E E₀ : Degree Y} {P P₀ : Degree Z}
  [LengthLattice X] [LengthLattice Y] [LengthLattice Z] {l : X → Z} {r : Y → Z}

lemma Tilt.score_boost (p : Tilt X) (ha : 0 ≤ a) (x) :
    (p.boost a).score x = a * p.score x := by
  induction p with
  | nil => simp [boost]
  | cons i p ih =>
    change score ((_,_) :: boost p a) x = _
    rw [score_cons, ih, score_cons]
    rw [NNReal.coe_mul, Real.coe_toNNReal _ ha]
    ring

namespace Degree.Rescale

lemma tilt (h : D.Rescale D₀ a) (p : Tilt X) :
    (D.tilt p).Rescale (D₀.tilt (p.boost a)) a where
  pos := h.pos
  rat x := by simp [h.rat]
  val x hx := by
    rw [tilt_rat] at hx
    rw [tilt_val _ _ hx, tilt_val _ _ ((h.rat x).mp hx), Tilt.score_boost _ h.pos.le,
      h.val _ hx, add_div, mul_div_cancel_left₀ _ h.pos.ne']

lemma call (h : D.Rescale D₀ a) (s) : D.call s = D₀.call (a*s) / a := by
  rw [eq_div_iff h.pos.ne']
  apply le_antisymm
  · rw [← le_div_iff₀ h.pos]
    apply call_le
    intro x hx
    rw [h.val x hx, le_div_iff₀ h.pos, sub_mul, div_mul_cancel₀ _ h.pos.ne']
    rw [mul_comm _ a, ← mul_assoc]
    exact le_call ((h.rat x).mp hx) _
  · apply call_le
    intro x hx
    rw [← div_le_iff₀ h.pos, sub_div, mul_assoc, mul_div_cancel_left₀ _ h.pos.ne']
    rw [← h.val x ((h.rat x).mpr hx)]
    exact le_call ((h.rat x).mpr hx) _

lemma put (h : D.Rescale D₀ a) (s) : D.put s = D₀.put (a*s) / a := by
  rw [Degree.put,Degree.put,h.call,h.val _ D.rat_top]
  have := h.pos.ne'
  field_simp

open MeasureTheory

lemma law [CompleteSpace X] (h : D.Rescale D₀ a) :
    D.law = D₀.law.map (· / a) := by
  apply Degree.law_eq
  · exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr (D₀.integrable.div_const a)
  intro s
  rw [integral_map (by fun_prop) (by fun_prop),h.call, ← D₀.integral_call, ← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  change max (t-a*s) 0 / a = max (t/a-s) 0
  rw [← max_div_div_right h.pos.le,zero_div, sub_div,mul_div_cancel_left₀ _ h.pos.ne']

lemma conv [CompleteSpace Y] (h : D.Rescale D₀ a) (k : E.Rescale E₀ a) (s) :
    D.conv E s = D₀.conv E₀ (a*s) / a := by
  have c := D.call_lipschitz.continuous
  rw [Degree.conv, k.law, integral_map (by fun_prop) (by fun_prop),Degree.conv,← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  rw [h.call,mul_sub,mul_div_cancel₀ _ h.pos.ne']

end Degree.Rescale

lemma Frame.rescale [CompleteSpace Y] (f : Frame D₀ E₀ P₀ l r)
    (h : D.Rescale D₀ a) (k : E.Rescale E₀ a) (m : P.Rescale P₀ a) :
    Frame D E P l r where
  toFrameOps := f.toFrameOps
  lower_l x hx := by
    obtain ⟨hx',lb⟩ := Degree.coe_le_iff.mp (f.lower_l x ((h.rat x).mp hx))
    have hx'' := (m.rat _).mpr hx'
    rw [hx''.le_iff,m.val _ hx'',h.val _ hx,k.val _ E.rat_top,div_mul_eq_mul_div,
      ← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right lb h.pos.le
  lower_r y hy := by
    obtain ⟨hy',lb⟩ := Degree.coe_le_iff.mp (f.lower_r y ((k.rat y).mp hy))
    have hy'' := (m.rat _).mpr hy'
    rw [hy''.le_iff,m.val _ hy'',h.val _ D.rat_top,k.val _ hy,div_mul_eq_mul_div,
      ← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right lb h.pos.le
  upper p q s := by
    rw [(m.tilt _).call,Tilt.boost_pair,(h.tilt p).conv (k.tilt q)]
    exact div_le_div_of_nonneg_right (f.upper ..) h.pos.le

end BSD.H.Bundles

namespace BSD.P2.H

variable {A : Arith.{u}} {a : ℝ} (ha : 0 < a)

lemma rescale_neutral_aux (X : A.C) (ha : 0 < a) :
    ArithAux.neutral A.η (fun Y => A.degFn Y / a) X ↔ ArithAux.neutral A.η A.degFn X := by
  simp [ArithAux.neutral,ha.ne',div_le_iff₀ ha]

/-- Divide degree by a positive real number. -/
def Arith.rescale (A : Arith.{u}) (ha : 0 < a) : Arith.{u} where
  __ := A
  degFn X := A.degFn X / a
  deg_shortExact h := by rw [A.deg_shortExact h,add_div]
  deg_pos_torsion X h k := div_pos (A.deg_pos_torsion X h k) ha
  deg_tensor X Y h := by rw [A.deg_tensor X Y h]; ring
  deg_bounded X h := by
    obtain ⟨r,hr⟩ := A.deg_bounded X h
    exact ⟨r / a, fun S => div_le_div_of_nonneg_right (hr S) ha.le⟩
  degree_usc X h r := by
    simp only [le_div_iff₀ ha]
    exact A.degree_usc X h _
  tensor_neutral X Y h k :=
    (rescale_neutral_aux _ ha).mpr (A.tensor_neutral X Y ((rescale_neutral_aux _ ha).mp h) ((rescale_neutral_aux _ ha).mp k))
  neutral_unit := (rescale_neutral_aux _ ha).mpr A.neutral_unit
  torsionSize X h := by
    have H := A.torsionSize X h
    exact ⟨by rw [H.bot,zero_div],
      fun _ _ h => (div_lt_div_iff_of_pos_right ha).mpr (H.strictMono h),
      fun x y => by rw [← add_div,← add_div,H.modular]⟩

namespace Rescale

def obj (X : A.C) : (A.rescale ha).C := X
def sub {X : A.C} (S : Subobject X) : Subobject (obj ha X) := S
def cut {X : A.C} (U : Cut X) : Cut (obj ha X) := U

variable {X : A.C}

lemma mass : mass (obj ha X) = mass X := rfl
lemma deg : deg (obj ha X) = deg X / a := rfl

lemma bundle : Bundle (obj ha X) ↔ Bundle X := by rw [bundle_iff,bundle_iff]; rfl
lemma neutral : Neutral (obj ha X) ↔ Neutral X := by
  rw [neutral_iff,neutral_iff]; exact rescale_neutral_aux X ha

instance [h : Bundle X] : Bundle (obj ha X) := (bundle ha).mpr h
instance [h : Neutral X] : Neutral (obj ha X) := (neutral ha).mpr h

lemma rational (U : Cut X) : Rational (cut ha U) ↔ Rational U := .rfl

lemma saturated (S : Subobject X) : Saturated (sub ha S) ↔ Saturated S :=
  bundle ha (X := S.quot)

lemma sat (U : Cut X) : sat (cut ha U) = sub ha (sat U) := by
  unfold H.sat
  have eq : @Saturated (A.rescale ha) (obj ha X) = @Saturated A X :=
    funext fun S => propext (saturated (X := X) ha S)
  rw [eq]
  rfl

lemma cutDeg (U : Cut X) : cutDeg (cut ha U) = cutDeg U / a := by
  rw [H.cutDeg,sat]
  rfl

lemma degree (X : A.C) [Bundle X] :
    (cutD (obj ha X)).Rescale (cutD X) a where
  pos := ha
  rat U := (cutD_rat _).trans ((rational (X := X) ha U).trans (cutD_rat _).symm)
  val U h := by
    rw [cutD_rat] at h
    exact (cutD_val h).trans ((cutDeg (X := X) ha U).trans
      (congrArg (· / a) (cutD_val ((rational (X := X) ha U).mp h)).symm))

instance [FrameCompat A] : FrameCompat (A.rescale ha) where
  frame X Y hx hy := by
    let X' : A.C := X
    let Y' : A.C := Y
    have : Bundle X' := (bundle ha).mp hx
    have : Bundle Y' := (bundle ha).mp hy
    exact (FrameCompat.frame X' Y').rescale (degree ha X') (degree ha Y') (degree ha (X' ⊗ Y'))

def depth (d : Depth A) : Depth (A.rescale ha) := ⟨d.sub,d.isEquivalence,d.full⟩

lemma depth_cost (d : Depth A) : (depth ha d).cost = d.cost / a := by
  rw [Depth.cost,Depth.cost,neg_div]; rfl

lemma spec (d : Depth A) (U : Cut X) :
    (depth ha d).spec (cut ha U) = sub ha (d.spec U) := by
  rw [Depth.spec,sat]
  rfl

end Rescale
end BSD.P2.H

namespace BSD.H.Mat

open P2 P2.H

variable {A : Arith.{u}} {F : Level} {p : Pole} {r : Rate} {a : ℝ}

def adj (a : ℝ) (n : ℕ) : ℕ := ⌊a*↑(n+1:ℕ)⌋₊

lemma adj_top (ha : 0 < a) : Tendsto (adj a) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)).const_mul_atTop ha)

lemma adj_ratio (ha : 0 < a) :
    Tendsto (fun n => (↑(adj a n+1:ℕ):ℝ) / ↑(n+1:ℕ)) atTop (𝓝 a) := by
  have T : Tendsto (fun n : ℕ => a + 1 / ↑(n+1:ℕ)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds (x := a) |>.add
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T (fun n => ?_) (fun n => ?_)
  · rw [le_div_iff₀ (by positivity),Nat.cast_add (adj a n),Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  · rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _

def Rate.adjust (r : Rate) (ha : 0 < a) : Rate where
  dim n := r.dim (adj a n)
  pos n := r.pos _
  poly := by
    obtain ⟨C,j,b⟩ := r.poly
    obtain ⟨k,k'⟩ := exists_nat_gt a
    refine ⟨C*(k+1)^j,j, fun n => (b _).trans ?_⟩
    rw [mul_assoc, ← mul_pow]
    gcongr
    rw [add_mul,one_mul]
    gcongr
    · apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_mul]
      exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right k'.le (by positivity))
    · omega

def adjust (ha : 0 < a) (M : Box r) : Box (r.adjust ha) := fun n => M (adj a n)

lemma Budget.adjust {M : Box r} (b : Budget F p M) (ha : 0 < a) :
    Budget F (a • p) (adjust ha M) := by
  intro σ
  let τ : Speed := ⟨σ.u.map (adj a),(adj_top ha).mono_left σ.cofinal⟩
  refine ⟨(b τ).mem, ?_, (b τ).outside⟩
  intro v ε hε
  let t := p (.inl v)
  let δ := ε / 2 / a
  have le : (t+δ)*a < a*t+ε := by
    rw [add_mul, mul_comm t]
    unfold δ
    rw [div_mul_cancel₀ _ ha.ne']
    linarith
  have h₁ : ∀ᶠ n in σ.scale.f, ∀ i j, v.abs ((Mat.adjust ha M) n i j) ≤
      τ.scale.rad (adj a n) (t+δ) := by
    have h : ∀ᶠ m in τ.scale.f, ∀ i j, v.abs (M m i j) ≤ τ.scale.rad m (t+δ) :=
      ((b τ).point v δ (by unfold δ; positivity)).mono fun m hm i j => hm (i,j)
    exact h
  have h₂ := ((adj_ratio ha).const_mul (t+δ)).mono_left σ.cofinal
  filter_upwards [h₁,h₂.eventually (gt_mem_nhds le)] with n hn kn i
  apply (hn _ _).trans
  apply Real.exp_le_exp.mpr
  change (adj a n+1:ℕ) * (t+δ) ≤ (n+1:ℕ) * (a*t+ε)
  rw [mul_comm _ (t+δ),mul_comm _ (a*t+ε),← div_le_iff₀ (by positivity),mul_div_assoc]
  exact kn.le

lemma Allowed.adjust {M : Box r} (b : Allowed F M) (ha : 0 < a) :
    Allowed F (adjust ha M) :=
  let ⟨_,v,c⟩ := b
  ⟨_,v.smul a,c.adjust ha⟩

lemma Data.rescale {d : Pole → Depth A} (h : Data d F) (ha : 0 < a) :
    Data (fun p => Rescale.depth ha (d (a • p))) F where
  zero := by rw [smul_zero,h.zero]; rfl
  add hp hq := by
    rw [smul_add,h.add (hp.smul ha.le) (hq.smul ha.le)]
    rfl
  cost hp := by
    rw [Rescale.depth_cost,h.cost (hp.smul ha.le),Pole.width_smul,
      mul_div_cancel_left₀ _ ha.ne']
  coprm {p q} hp hq e := by
    refine h.coprm (hp.smul ha.le) (hq.smul ha.le) ?_
    ext x
    simpa [mul_min_of_nonneg _ _ ha.le] using congrArg (fun t => a • Pole.toFun t x) e
  action r := by
    obtain ⟨M⟩ := h.action (r.adjust ha)
    exact ⟨{
      obj := Rescale.obj ha M.obj
      rank := M.rank
      act U := M.act (adjust ha U)
      one := M.one
      zero := M.zero
      add i j := M.add (i.adjust ha) (j.adjust ha)
      mul i j := M.mul (i.adjust ha) (j.adjust ha)
      congr i e := M.congr (i.adjust ha) ((adj_top ha).eventually e)
      carries hp hq b := M.carries (hp.smul ha.le) (hq.smul ha.le)
        (by simpa only [smul_sub] using b.adjust ha)
    }⟩

end BSD.H.Mat

namespace BSD.P2.H

variable {A : Arith.{u}} {a : ℝ}

lemma Rescale.clear (ha : 0 < a) {X : A.C} {U : Cut X} (h : Clear U) :
    Clear (cut ha U) :=
  ⟨(rational ha U).mpr h.1, by rw [cutDeg,h.2,zero_div]⟩

def BitRack.rescale (D : BitRack A) (ha : 0 < a) : BitRack (A.rescale ha) where
  __ := D
  obj α := Rescale.obj ha (D.obj α)
  neutral _ := inferInstance

def BitDeck.rescale (D : BitDeck A) (ha : 0 < a) : BitDeck (A.rescale ha) where
  __ := D
  toBitRack := D.toBitRack.rescale ha
  read_hyaline o x := Rescale.clear ha (D.read_hyaline o x)
  minus_hyaline α _ x := Rescale.clear ha (D.minus_hyaline α x)

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
