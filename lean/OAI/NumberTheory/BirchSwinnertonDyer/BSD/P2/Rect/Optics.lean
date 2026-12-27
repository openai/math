module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.WindowBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.MultiExt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Reflect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Flexible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl

/-!
# Controlled pole calibrations

Choices of fresh increments compatible with controls.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {ι : Type} {u : ι → ℝ}

def radius (p : Pole) : ℝ := sInf {x | p.BoundedBy x} + 1

theorem le_bounds (p : Pole) : BddBelow {x | p.BoundedBy x} :=
  ⟨0, fun _ h => h.nonneg⟩

theorem radius_le {p : Pole} {x} (h : p.BoundedBy x) :
    radius p ≤ x+1 :=
  add_le_add_left (csInf_le (le_bounds p) h) _

theorem radius_good (p : Pole) : p.BoundedBy (radius p) := by
  obtain ⟨x,hx,l⟩ := exists_lt_of_csInf_lt
    (show Set.Nonempty {x | p.BoundedBy x} from p.exists_boundedBy)
    (show _ < radius p from lt_add_one _)
  exact hx.mono l.le

theorem radius_expLin {p : ι → Pole} (h : Controlled u p) :
    ExpLin u (fun i => radius (p i)) := by
  obtain ⟨_,hb,g⟩ := h.pole_bound
  apply (hb.add (ExpLin.const _ 1)).of_le'
  intro i
  rw [abs_of_nonneg (radius_good _).nonneg]
  exact radius_le (g i)

/-- Deterministic controlled fresh pole. -/
def optic : Pad Pole where
  fill p w := w • Pole.band (radius p+1) ((radius p+1)+1)
  off {p w} hp hw := by
    apply (Pole.apart_iff hp (smul_nonneg hw (Pole.band_nonneg _ _))).mp
    rintro (x|z)
    · right; simp
    by_cases h : p (Sum.inr z) = 0
    · exact Or.inl h
    · right
      have e : z.t < radius p + 1 := ((le_abs_self _).trans ((radius_good p).size h)).trans_lt (lt_add_one _)
      simp [Pole.band_inr,e.not_ge]
  exact_mass := by simp

theorem optic_controlled {p : ι → Pole} {w : ι → ℝ}
    (h : Controlled u p) (g : Controlled u w) :
    Controlled u (fun i => optic.fill (p i) (w i)) := by
  have ht := (radius_expLin h).add (ExpLin.const _ 1)
  exact (Controlled.pole_band ht (ht.add (ExpLin.const _ 1))).pole_smul g

@[simp] theorem optic_zero (p : Pole) : optic.fill p 0 = 0 := zero_smul ..

def coptic : Pad (Ctrl u Pole) where
  fill p w := ⟨_,optic_controlled p.controlled w.controlled⟩
  off hp hw := Ctrl.ext (funext fun i => optic.off (hp i) (hw i))
  exact_mass hp hw := Ctrl.ext (funext fun i => optic.exact_mass (hp i) (hw i))

instance : Flexible (Ctrl u Pole) where
  fresh _ hp _ hw := ⟨_,(coptic.off hp hw).right,coptic.exact_mass hp hw,coptic.off hp hw⟩

instance : Fine (Ctrl u Pole) where
  cut p hp w hw l := by
    have m (i) : 0 ≤ mass (p i) := (hw i).trans (l i)
    let c i := w i / mass (p i)
    have h (i) : 0 ≤ c i := div_nonneg (hw i) (m i)
    have e (i) : c i ≤ 1 := div_le_one_of_le₀ (l i) (m i)
    have hc : ExpLin u c := (ExpLin.const u 1).of_le' fun i => (abs_of_nonneg (h i)).le.trans (e i)
    refine ⟨⟨_,p.controlled.pole_smul hc⟩, fun i => smul_nonneg (h i) (hp i),
      Ctrl.ext (funext fun i => ?_),fun i => smul_le_of_le_one_left (hp i) (e i)⟩
    change mass (c i • p i) = _
    rw [Pole.mass_eq_width,Pole.width_smul,← Pole.mass_eq_width]
    rcases (m i).eq_or_lt with z | z
    · rw [← z,mul_zero]
      exact le_antisymm (hw i) ((l i).trans z.ge)
    · exact div_mul_cancel₀ _ z.ne'

/-- Pointwise evaluation. -/
def look {X : Type*} [AddCommGroup X] [Controls X] [PartialOrder X]
    (j : ι) : Ctrl u X →+o X := ⟨Ctrl.eval u j, fun _ _ h => h j⟩

section
variable {o : Ctrl u ℝ} {o' : ℝ}

theorem look_align {j : ι} (h : o j = o') : Align o o' ((look (X := Pole) j).toOrderHom) (look j) := by
  subst o'
  exact ⟨fun t => ⟨congrArg (fun f => f.val j) t.inf_eq, congrArg (fun f => f.val j) t.sup_eq⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem look_follows {j : ι} (h : o j = o') :
    (coptic.zoom o).Follows (optic.zoom o') (look j).toOrderHom := by
  subst o'; constructor <;> intros <;> rfl
end

def obsRep (o : ℝ) (a : Pole) : Pole :=
  (optic.zoom o).rep (obs a)

def lensX (w : ℝ) : Pole := optic.fill 0 w

def lensY (w : ℝ) : Pole := optic.fill (lensX w) w

variable {w o : ℝ} {a b c d k : Pole}

theorem lensX_nonneg (h : 0 ≤ w) : 0 ≤ lensX w :=
  (optic.off le_rfl h).right

theorem lens_off (h : 0 ≤ w) : Off (lensX w) (lensY w) :=
  optic.off (lensX_nonneg h) h

theorem mass_lensX (h : 0 ≤ w) : mass (lensX w) = w :=
  optic.exact_mass le_rfl h

theorem mass_lensY (h : 0 ≤ w) : mass (lensY w) = w :=
  optic.exact_mass (lensX_nonneg h) h

/-- The reflecting critical square used to calibrate obstructions.
Its other three vertices are determined from o,a. -/
structure Lens (o : ℝ) (a b c d : Pole) : Prop where
  w : mass a + o ≤ 0
  x : b - a = lensX (mass a + o)⁻
  y : c - a = lensY (mass a + o)⁻
  sum : d = b + (c - a)

namespace Lens

variable (l : Lens o a b c d)
include l

theorem tile : Tile a b c d := by
  have g : Off (b-a) (c-a) := by rw [l.x,l.y]; exact lens_off (negPart_nonneg _)
  simpa only [add_sub_cancel _ _,add_sub_cancel_right,← l.sum] using g.tile_add

theorem z₁ : mass b + o = 0 := by
  have t := congrArg mass l.x
  rw [map_sub,mass_lensX (negPart_nonneg _),negPart_eq_neg.mpr l.w] at t
  linarith

theorem z₂ : mass c + o = 0 := by
  have t := congrArg mass l.y
  rw [map_sub,mass_lensY (negPart_nonneg _),negPart_eq_neg.mpr l.w] at t
  linarith

theorem z : mass d + o = -(mass a + o) := by
  rw [l.sum,map_add,map_sub]; linarith [l.z₁,l.z₂]

theorem reflect (hk : mass k = 0) :
    Lens (-o) (k-d) (k-c) (k-b) (k-a) := by
  have e : mass (k-d) + -o = mass a + o := by rw [map_sub,hk]; linarith [l.z]
  constructor
  · rw [e]; exact l.w
  · rw [e,← l.x,l.sum]; abel
  · rw [e,← l.y,l.sum]; abel
  · rw [l.sum]; abel

theorem et : (optic.zoom o).top a = b := by
  change a + lensX (mass a + o)⁻ = _
  rw [← l.x]; abel

theorem ec : ((optic.zoom o).atSlot l.tile.ab).c = c := by
  change a + optic.fill (b-a) (mass a + o)⁻ = _
  rw [l.x,← lensY,← l.y]; abel

theorem ed : ((optic.zoom o).atSlot l.tile.ab).d = d := by
  change b + optic.fill (b-a) (mass a + o)⁻ = _
  rw [l.x,← lensY,← l.y]
  exact l.sum.symm

theorem es : ((optic.zoom o).atSlot l.tile.ab).s = d := by
  change ((optic.zoom o).atSlot l.tile.ab).d - optic.fill (b-a) (mass a + o)⁺ = _
  rw [l.ed,posPart_eq_zero.mpr l.w,optic_zero,sub_zero]

theorem linked {C : Type*} [Category* C] [Preadditive C] {V : Net (Arc Pole) C}
    (h : Calibrated (optic.zoom o) V) : Linked l.tile V :=
  h.linked _ l.et l.ec l.ed l.es

theorem obs : obsRep o a = d := by
  have e := l.et; subst b
  exact l.es

end Lens

theorem lens_exists (h : mass a + o ≤ 0) : ∃ b c, Lens o a b c (obsRep o a) := by
  let b := a + lensX (mass a + o)⁻
  let c := a + lensY (mass a + o)⁻
  have l : Lens o a b c (b+(c-a)) := ⟨h, by simp only [b,add_sub_cancel_left],
    by simp only [c,add_sub_cancel_left],rfl⟩
  exact ⟨b,c,by rw [l.obs]; exact l⟩

theorem obsRep_high (h : 0 ≤ mass a + o) :
    obsRep o a = a - lensX (mass a + o) := by
  dsimp only [obsRep,Zoom.rep,Pad.zoom,Pad.repSlot]
  rw [negPart_eq_zero.mpr h,posPart_eq_self.mpr h,optic_zero,optic_zero,add_zero,add_zero,sub_self]
  rfl

theorem obsRep_width :
    mass (obsRep o a) + o = (mass a + o)⁻ := by
  rcases le_total (mass a + o) 0 with h|h
  · obtain ⟨_,_,l⟩ := lens_exists h
    rw [l.z,negPart_eq_neg.mpr h]
  · rw [obsRep_high h,map_sub,mass_lensX h,negPart_eq_zero.mpr h]; abel

theorem obsRep_double (hk : mass k = 0) (h : mass a + o ≤ 0) :
    obsRep (-o) (k - obsRep o a) = k - a := by
  obtain ⟨_,_,l⟩ := lens_exists h
  exact (l.reflect hk).obs

theorem le_obsRep_double (hk : mass k = 0) (o a) :
    k - a ≤ obsRep (-o) (k - obsRep o a) := by
  rcases le_total (mass a + o) 0 with h|h
  · exact (obsRep_double hk h).ge
  · have t := obsRep_width (o := o) (a := a)
    rw [negPart_eq_zero.mpr h] at t
    have e : mass (k - obsRep o a) + -o = 0 := by rw [map_sub,hk]; linarith
    rw [obsRep_high e.ge, e,lensX,optic_zero,sub_zero,obsRep_high h]
    exact sub_le_sub_left (sub_le_self _ (lensX_nonneg h)) _

/-- The center for reference pole r. -/
def center (r : Pole) : Pole := r + (r - lensX (mass r) - lensY (mass r))

theorem mass_center {r : Pole} (hr : 0 ≤ mass r) : mass (center r) = 0 := by
  rw [center,map_add,map_sub,map_sub,mass_lensX hr,mass_lensY hr]; abel

theorem obsRep_center {r : Pole} (hr : 0 ≤ mass r) :
    obsRep 0 (center r - r) = r := by
  have e : mass (center r-r) + 0 = -mass r := by rw [map_sub,mass_center hr]; abel
  obtain ⟨b,c,l⟩ := lens_exists (e.le.trans (neg_nonpos.mpr hr))
  rw [l.sum, l.y, (sub_eq_iff_eq_add.mp l.x), e,negPart_neg,posPart_eq_self.mpr hr,center]; abel

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
