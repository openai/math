module
public import OAI.NumberTheory.EllipticRank.QBar.Base
public import OAI.NumberTheory.RankCircuits.HX.Weight
public import OAI.NumberTheory.RankCircuits.HX.Leak

/-!
# Reduction operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.QBar
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {G P labels D sigX} (q : QBar G P labels D sigX) {A B : sigX.Wire}

@[simp] theorem dim_red_pos {p} (h : p ∈ labels) (U : q.C.Zone A) :
    (q.red p U).dim = D * U.dim :=
  by simpa using (q.free_red h U).dim

variable (p : P)

open Classical in
/-- Effective width, zero at a missing label. -/
def active (_q : QBar G P labels D sigX) (p : P) : G.R := if p ∈ labels then D else 0

@[legal] theorem legal_active : Legal (q.active) := by unfold active; legal

theorem active_nonneg : 0 ≤ q.active p := by unfold active; split; exact q.depth_nonneg; exact le_rfl

theorem dim_red (U : q.C.Zone A) : (q.red p U).dim = q.active p * U.dim := by
  unfold active
  split
  · exact q.dim_red_pos ‹_› _
  rw [q.red_off ‹_›]; simp

@[simp] theorem red_bot : q.red p (⊥ : q.C.Zone A) = ⊥ := by
  rw [← Zone.dim_eq_zero, q.dim_red]; simp

theorem image_red_le (U : q.C.Zone A) (f : sigX.Arr A B) :
    (q.red p U).image f ≤ q.red p (U.image f) :=
  q.red_carries p U f _ le_rfl

theorem red_mono {U V : q.C.Zone A} (h : U ≤ V) : q.red p U ≤ q.red p V := by
  have H := q.red_carries p U (Knobs.id A) V
  rw [Zone.image_le_iff,Zone.image_le_iff] at H
  simp only [HX.act_id] at H
  exact Zone.le_iff.mpr (H fun _ hx => h hx)

theorem red_whereIn_le (U : q.C.Zone A) (f : sigX.Arr A B) (V : q.C.Zone B) :
    q.red p (U.whereIn f V) ≤ (q.red p U).whereIn f (q.red p V) := by
  have h : U.whereIn f V ≤ U := fun _ _ hx => (Zone.mem_whereIn.mp hx).1
  have g : (U.whereIn f V).image f ≤ V :=
    Zone.image_le_iff.mpr (fun _ hx => (Zone.mem_whereIn.mp hx).2)
  intro s x hx
  exact Zone.mem_whereIn.mpr
    ⟨q.red_mono p h hx, q.red_carries _ _ _ _ g (Zone.act_mem_image f hx)⟩

/-- Reduction need not preserve sums or intersections, but contracts
leaks according to depth. -/
theorem leak_red_le (U V : q.C.Zone A) :
    (q.red p U).leak (q.red p V) ≤ q.active p * U.leak V := by
  unfold Zone.leak
  rw [q.dim_red, mul_sub, ← q.dim_red _ (U ⊓ V)]
  gcongr
  exact Zone.dim_mono (le_inf (q.red_mono _ inf_le_left) (q.red_mono _ inf_le_right))

theorem leak_image_red_le (U : q.C.Zone A) (f : sigX.Arr A B) (V : q.C.Zone B) :
    ((q.red p U).image f).leak (q.red p V) ≤ q.active p * (U.image f).leak V := by
  exact (Zone.leak_mono_left (q.image_red_le _ _ _) _).trans (q.leak_red_le ..)

theorem red_prod (U : q.C.Zone A) (V : q.C.Zone B) :
    q.red p (U.prod V) = (q.red p U).prod (q.red p V) := by
  apply Zone.eq_of_le_of_dim_ge
  · intro s x hx
    have h1 := q.image_red_le p (U.prod V) (Knobs.fst A B)
    have h2 := q.image_red_le p (U.prod V) (Knobs.snd A B)
    rw [Zone.prod_image_fst] at h1
    rw [Zone.prod_image_snd] at h2
    exact Zone.mem_prod.mpr ⟨h1 (Zone.act_mem_image _ hx), h2 (Zone.act_mem_image _ hx)⟩
  · simp [dim_red, mul_add]

theorem red_pi {I : NSA.Obj.{0}} [G.Small I] {W : I → sigX.Wire}
    (U : ∀ i, q.C.Zone (W i)) (hW : Legal W := by legal) (hU : Legal U := by legal) :
    q.red p (Zone.pi U) = Zone.pi (fun i => q.red p (U i)) := by
  apply Zone.eq_of_le_of_dim_ge
  · rw [Zone.le_iff]
    intro x hx
    rw [Zone.mem_pi]
    exact fun i => q.red_carries _ _ _ _ (Zone.image_eval_pi_le U i)
      (Zone.act_mem_image _ hx)
  · rw [dim_red, Zone.dim_pi U, Zone.dim_pi (fun i => q.red p (U i))]
    simp only [dim_red]
    rw [Scale.sum_mul (G := G) (I := I)]
    legal

end OAI.NumberTheory.RankCircuits.QBar
