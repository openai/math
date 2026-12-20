module

public import OAI.NumberTheory.BSD.C05.GeoMark.Spec
public import OAI.NumberTheory.BSD.AG.PMark.Defs
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C05.TensorWall.Realize
public import OAI.NumberTheory.BSD.C05.Env.Exist
import OAI.NumberTheory.BSD.C05.GeoMark.Walls
import OAI.NumberTheory.BSD.C05.GeoMark.Realize
import OAI.NumberTheory.BSD.C05.GeoMark.Semantics

/-!
# Wall sections, triangle and the auxiliary marked wall

A single choice of torsion labels will do for all the systems.
We construct the `WData` wall terms, verify corner triangles, then
combine the resulting vector-space model with realization.
This yields the auxiliary input to the action theorem in
its abstract `Ripe` formulation.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.GeoMark
open RankCircuits.EC (Geo Pt)
open Filter MarkPlace VModel
open scoped ComplexOrder

/-! ### Wall sections -/

def label : ℤ → Pt := exists_pmark_labels.choose

theorem injective : Function.Injective label := exists_pmark_labels.choose_spec.1

theorem label_neg (j : ℤ) : label (-j) = -label j := exists_pmark_labels.choose_spec.2.1 j

theorem label_zero : label 0 = 0 := exists_pmark_labels.choose_spec.2.2.1

theorem tors (j : ℤ) : IsOfFinAddOrder (label j) :=
  exists_pmark_labels.choose_spec.2.2.2 j

theorem divisible (j : ℤ) (s : Thick ℚ) :
    ∀ᶠ n in atTop, pmarkPeriod (label j) ∣ depth n s.val :=
  depth_dvd (pmarkPeriod_pos (tors j)) s.property

variable (E : Geo) (c : Color) {ι κ : Type} [Finite ι] [Finite κ]

def term (n : ℕ) (a : Wall ι) (s : Thick ℚ) : MarkVal :=
  pmark E c (rowCol c a.col) (label a.label) (depth n s.val)

variable [PMarkAPI]

theorem term_wall (v : Col ι) {j : ℤ} {n : ℕ} (s : Thick ℚ)
    (hd : pmarkPeriod (label j) ∣ depth n s.val) :
    term E c n (v.wall j) s = pmark E c (rowCol c v) (label j) (depth n s.val) := by
  unfold term
  rcases Col.wall_eq_wall.mp (Wall.wall_col (v.wall j)) with ⟨e,f⟩|⟨e,f⟩
  · rw [e,f]
  · rw [e,f,rowCol_neg,label_neg,pmark_neg E (rowCol_ag c v).toRatRow hd]

theorem term_add (a : Wall ι) (s t : Thick ℚ) :
    ∀ᶠ n in atTop, term E c n a (s+t) = term E c n a s * term E c n a t := by
  filter_upwards [divisible a.label s,divisible a.label t,
    depth_add s.property t.property] with n hs ht hd
  unfold term
  rw [Nonneg.coe_add,hd,pmark_add E _ _ hs ht]

theorem term_pad (a : Wall ι) (s : Thick ℚ) (e : ι ↪ κ) :
    ∀ᶠ n in atTop, term E c n (a.pad e) s = shift c e (term E c n a s) := by
  cases a with
  | _ v j =>
    filter_upwards [divisible j s] with n hd
    have hr := (uniform_std ι c).ratBlock_placeW ((uniform_std κ c).comp e)
    rw [Wall.pad_wall,term_wall E c _ s hd,term_wall E c _ s hd,
      shift,placeM,pullM_pmark E _ _ (rowCol_ag c v).toRatRow hr,rowCol_pad]

theorem term_mem (a : Wall ι) (s : Thick ℚ) :
    ∀ᶠ n in atTop, term E c n a s ∈ ordSpace E c n (s.val • a.sq ℚ) := by
  filter_upwards [divisible a.label s,ww_sq c a.col s] with n hd hw
  rw [ordSpace, ← Wall.sq_col,hw]
  exact pmark_mem E (rowCol_ag c _) hd

theorem term_cover {a b : Wall ι} (h : a.Alt b) (s t : Thick ℚ) :
    ∀ᶠ n in atTop, NoBase (term E c n a s) (term E c n b t) := by
  cases a with
  | _ v j =>
    obtain ⟨k,rfl⟩ := Wall.exists_wall_eq (h.1.symm.trans (Wall.col_parallel ..))
    have hjk := injective.ne ((Wall.wall_alt_wall ..).mp h)
    filter_upwards [divisible j s,divisible k t] with n hs ht
    rw [term_wall E c _ s hs,term_wall E c _ t ht]
    exact pmark_noBase E c _ hs ht hjk

def data : WData E c where
  term := term E c
  zero := by intros; rw [term,Nonneg.coe_zero,depth_zero,pmark_zero]
  add := term_add E c
  pad := term_pad E c
  mem := term_mem E c
  cover := term_cover E c

/-! ### Triangle -/

variable [PMarkTriangle] [MarkAPI]

theorem tri (A : Herm ι ℚ) (s t : Thick ℚ) {v w u : Col ι} {i j k : ℤ}
    (hd : (A - s.val • v.sq ℚ - t.val • w.sq ℚ).PD)
    (a b : ℤ) (hv : rowCol c u = a • rowCol c v + b • rowCol c w)
    (hl : label k = a • label i + b • label j) :
    ∀ᶠ n in atTop, ((data E c).model n).Tri
      (WallPos.single (v.wall i) s) (WallPos.single (w.wall j) t)
      (WallPos.single (u.wall k) (s+t)) A := by
  filter_upwards [ok c A,
    divisible i s,divisible j t,divisible k (s+t),
    ww_sq c v s,ww_sq c w t,ww_sq c u (s+t),
    depth_add s.property t.property]
    with n hA h₁ h₂ h₃ e₁ e₂ e₃ e
  refine (data E c).tri hd ?_
  simp only [data,term_wall E c _ s h₁,term_wall E c _ t h₂,term_wall E c _ (s+t) h₃]
  simp only [ordSpace,ww_sub,Wall.sq_wall,e₁,e₂,e₃]
  intro z hz
  exact pmark_triangle E (rowCol_ag c v) (rowCol_ag c w) (rowCol_in c v) (rowCol_in c w)
    h₁ h₂ h₃ a b hv hl e.ge (AGWidth.toRawWidth hA)
    (by rwa [← e₁, ← e₂, ← ww_sub, ← ww_sub,ww_pd]) hz

theorem test (j : ℤ) (s t : Thick ℚ) (hs : s.val < 1/100) (ht : t.val < 101/100) :
    ∀ᶠ n in atTop, ((data E c).model n).CornerTest j s t := by
  unfold CornerTest Corner.a Corner.b Corner.c
  have hp := rowCol_pair c (show (0 : Fin 2) ≠ 1 from zero_ne_one)
  refine Eventually.and ?_ ?_
  · refine tri E c _ s t (Corner.pd_ab j hs ht) 1 1 ?_ ?_
    · simp [hp]
    · simp [label_zero,label_neg]
  · refine tri E c _ s t (Corner.pd_ac j hs ht) (-1) 1 ?_ ?_
    · simp [hp]
    · simp [label_zero,label_neg]

/-! ### Realization -/

variable [MarkRR] [GeoMarkAlg] [Env.ExtensionAPI] [TensorWall.RealizeGap]

theorem ripe : Ripe (geoMarkAlg E c) := by
  have hg := (data E c).good fun j s t _ hs _ ht => test E c j s t hs ht
  intro A Y
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨B,⟨e⟩⟩ := A.extend u
  obtain ⟨X,m,hX,ht,hm⟩ := approaching Y A.k hg hu
  exact ⟨B,ℕ,u,e,TensorWall.RealizeGap.realize e hX ht hm⟩

public theorem result : GeoRipe where
  rich := rich
  ripe E c := ripe E c

end OAI.NumberTheory.BSD.C05.GeoMark
