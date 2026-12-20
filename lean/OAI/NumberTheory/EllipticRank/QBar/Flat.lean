module
public import OAI.NumberTheory.EllipticRank.QBar.Rebate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA HX Growth
set_option synthInstance.maxSize 4096

namespace HX.Zone

variable {G : Scale} {kx : Sig G} {C : HX G kx} {A : kx.Wire}

@[simp] theorem whereIn_id (U V : C.Zone A) :
    U.whereIn (Knobs.id A) V = U ⊓ V := by ext; simp

@[simp] theorem image_knob_id (U : C.Zone A) :
    U.image (Knobs.id A) = U := by ext; simp [mem_image]

end HX.Zone

namespace QGauge

variable {G : Scale} {P : NSA.Obj.{0}} {labels : HFinset P} [G.Light labels]
variable {D : G.R} {sigX : Sig G}
variable (q : QGauge G P labels D sigX) {A B : sigX.Wire}

theorem gap_one_nonneg {p} (hp : p ∈ labels) (U : q.C.Zone A) (f : sigX.Arr A B) (V : q.C.Zone B) :
    0 ≤ D * (U.image f).leak V - ((q.red p U).image f).leak (q.red p V) := by
  rw [sub_nonneg]
  simpa only [QBar.active, ite_eq_left hp] using q.leak_image_red_le p U f V

theorem rebate_one {p} (hp : p ∈ labels) (U : q.C.Zone A) (f : sigX.Arr A B) (V : q.C.Zone B) :
    D * (U.image f).leak V - ((q.red p U).image f).leak (q.red p V) ≤
      (1+q.δ) * (q.ht U + q.ht V) := by
  refine le_trans ?_ (q.ht_whereIn U f V)
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (q.ht_nonneg _) (q.ht_nonneg _)))
  exact Scale.single_le_sumOn (G := G) labels (by legal) (fun _ h => q.gap_one_nonneg h U f V) hp

section
variable {U : q.C.Zone A} {V : q.C.Zone B}
variable (hu : q.ht U = 0) (hv : q.ht V = 0) (f : sigX.Arr A B)
include hu hv

theorem ht_zero_whereIn : q.ht (U.whereIn f V) = 0 := by
  linarith only [q.ht_whereIn_plain U f V, hu, hv, q.ht_nonneg (U.whereIn f V),
    q.ht_nonneg (U.image f ⊔ V)]

theorem ht_zero_image_sup : q.ht (U.image f ⊔ V) = 0 := by
  linarith only [q.ht_whereIn_plain U f V, hu, hv, q.ht_nonneg (U.whereIn f V),
    q.ht_nonneg (U.image f ⊔ V)]

variable {p} (hp : p ∈ labels)
include hp

theorem red_leak :
    ((q.red p U).image f).leak (q.red p V) = D * (U.image f).leak V := by
  refine sub_eq_zero.mp (le_antisymm ?_ (q.gap_one_nonneg hp U f V)) |>.symm
  simpa [hu,hv] using q.rebate_one hp U f V

theorem red_whereIn :
    q.red p (U.whereIn f V) = (q.red p U).whereIn f (q.red p V) := by
  refine Zone.eq_of_le_of_dim_ge (q.red_whereIn_le ..) ?_
  rw [Zone.dim_whereIn, q.red_leak hu hv f hp, q.dim_red_pos hp,
      q.dim_red_pos hp, Zone.dim_whereIn, mul_sub]

theorem red_image_sup :
    q.red p (U.image f ⊔ V) = (q.red p U).image f ⊔ q.red p V := by
  refine Eq.symm (Zone.eq_of_le_of_dim_ge (sup_le (q.red_carries p U f _ le_sup_left)
    (q.red_mono p le_sup_right)) ?_)
  rw [q.dim_red_pos hp]
  have h := q.red_leak hu hv f hp
  rw [Zone.leak_eq, q.dim_red_pos hp, Zone.leak_eq,mul_sub] at h
  exact le_of_eq (sub_left_inj.mp h.symm)

end

variable {U V : q.C.Zone A} (hu : q.ht U = 0) (hv : q.ht V = 0)
include hu hv

theorem ht_zero_inf : q.ht (U ⊓ V) = 0 := by simpa using q.ht_zero_whereIn hu hv (Knobs.id A)
theorem ht_zero_sup : q.ht (U ⊔ V) = 0 := by simpa using q.ht_zero_image_sup hu hv (Knobs.id A)

variable {p} (hp : p ∈ labels)
include hp

theorem red_inf : q.red p (U ⊓ V) = q.red p U ⊓ q.red p V := by
  simpa using q.red_whereIn hu hv (Knobs.id A) hp

theorem red_sup : q.red p (U ⊔ V) = q.red p U ⊔ q.red p V := by
  simpa using q.red_image_sup hu hv (Knobs.id A) hp

end QGauge
end OAI.NumberTheory.RankCircuits
