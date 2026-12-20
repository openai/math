module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Guard
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Focus

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {h l h' l' : V.Sector}

def mass (h : V.Sector) := (v.pass h).dim / O.dim

theorem mass_nn (h) : 0 ≤ v.mass h :=
  div_nonneg (Sub.dim_nonneg _) O.dim_nonneg

theorem mass_le (h) : v.mass h ≤ 1 := by
  unfold mass
  rcases O.dim_nonneg.eq_or_lt with e | e
  · simp [← e]
  exact (div_le_one e).mpr (Sub.dim_le _)

@[simp] theorem mass_south : v.mass v.south = 0 := by simp [mass]
theorem mass_north (p : 0 < O.dim) : v.mass v.north = 1 := by simp [mass,p.ne']

theorem mass_mono (th : v.Tight h) (tl : v.Tight l) (s : h ≤ l) :
    v.mass h ≤ v.mass l :=
  div_le_div_of_nonneg_right (Sub.dim_mono (v.pass_mono th tl s)) O.dim_nonneg

theorem mass_balance (th : v.Tight h) (tl : v.Tight l) :
    v.mass (h ⊓ l) + v.mass (h ⊔ l) = v.mass h + v.mass l := by
  unfold mass
  rw [v.pass_inf th tl,v.pass_sup th tl,←add_div,Sub.dim_inf_add_sup,add_div]

def raw (h l : V.Sector) := h.lo.leak l.hi / v.unit

theorem raw_eq (h l) :
    v.raw h l = ((h ⊔ l).lo.leak l.hi) / v.unit := by
  rw [raw, Sub.leak_eq, Sub.leak_eq,Sector.lo_sup,sup_assoc,sup_eq_right.mpr l.le]

theorem raw_nn (h l) : 0 ≤ v.raw h l :=
  div_nonneg (Sub.leak_nonneg ..) v.unit_pos.le

theorem raw_mod (bh : v.Bound h) (bl : v.Bound l) :
    G.Mod (v.raw h l).val :=
  (v.width_mod bl.1 bh.2).mono v.coarse

theorem raw_submod (h l h' l') :
    v.raw (h ⊓ h') (l ⊓ l') + v.raw (h ⊔ h') (l ⊔ l') ≤ v.raw h l + v.raw h' l' := by
  unfold raw
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ v.unit_pos.le
  simp only [Sector.lo_inf,Sector.lo_sup,Sector.hi_inf,Sector.hi_sup,Sub.leak_eq]
  rw [sup_sup_sup_comm]
  have b : h.lo ⊓ h'.lo ⊔ (l.hi ⊓ l'.hi) ≤ (h.lo ⊔ l.hi) ⊓ (h'.lo ⊔ l'.hi) :=
    le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
  linarith only [Sub.dim_mono b,l.hi.dim_inf_add_sup l'.hi,
    (h.lo ⊔ l.hi).dim_inf_add_sup (h'.lo ⊔ l'.hi)]

/-- Through-width (unit-normalized at actual, divided by compiled dimension). -/
def flow (h l) := G.res (v.raw h l).val / O.dim

theorem flow_nn (bh : v.Bound h) (bl : v.Bound l) : 0 ≤ v.flow h l :=
  div_nonneg (by rtrop only [v.fine,v.raw_nn h l,v.raw_mod bh bl]) O.dim_nonneg

@[simp] theorem flow_self (h) : v.flow h h = 0 := by
  simp [flow,raw,Sub.leak_eq_zero.mpr h.le]

theorem flow_submod (th : v.Tight h) (tl : v.Tight l)
    (th' : v.Tight h') (tl' : v.Tight l') :
    v.flow (h ⊓ h') (l ⊓ l') + v.flow (h ⊔ h') (l ⊔ l') ≤ v.flow h l + v.flow h' l' := by
  have m {x y} (a : v.Tight x) (b : v.Tight y) := v.raw_mod (bound_tight a) (bound_tight b)
  unfold flow
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ O.dim_nonneg
  rtrop only [v.fine,v.raw_submod h l h' l',m th tl,m th' tl',
    m (v.tight_inf th th') (v.tight_inf tl tl'),
    m (v.tight_sup th th') (v.tight_sup tl tl')]

theorem flow_ge (th : v.Tight h) (tl : v.Tight l) :
    v.mass h - v.mass l ≤ v.flow h l := by
  have tt := v.tight_sup th tl
  refine (sub_le_sub_right (v.mass_mono th tt le_sup_left) _).trans ?_
  rw [mass,mass,← sub_div,flow]
  apply div_le_div_of_nonneg_right _ O.dim_nonneg
  have e := v.width tl tt le_sup_right
  rw [← v.raw_eq] at e
  rtrop only [e,v.raw_mod (bound_tight th) (bound_tight tl)]

theorem flow_leg {I : NSA.Obj.{0}} [Testable I] {x y : I → V.Sector}
    (a : Legal x) (b : Legal y) (c : ∀ i, v.Bound (x i)) (d : ∀ i, v.Bound (y i)) :
    Legal (fun i => v.flow (x i) (y i)) := by
  let z i := G.res (v.raw (x i) (y i)).val
  have lg : Legal z := lowerLeg v.fine (by unfold raw; legal) (fun i => v.raw_mod (c i) (d i))
  change Legal (fun i => z i / O.dim)
  legal

theorem flow_bound (live : ¬ D.Tiny O.dim.val) :
    D.Mod (v.flow v.north v.south).val := by
  unfold flow raw; rtrop only [v.coarse,v.bound,live,O.dim_nonneg]

theorem dim_pos (live : ¬ D.Tiny O.dim.val) : 0 < O.dim :=
  by rtrop only [O.dim_nonneg,live]

end OAI.NumberTheory.RankCircuits.XTR.Vertical
