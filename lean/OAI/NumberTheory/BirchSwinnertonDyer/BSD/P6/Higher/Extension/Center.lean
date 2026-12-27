module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Extension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Rational

/-!
# The filtration center and extension periods
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology

open Function

namespace Extension

variable {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V} (u : Extension X)

abbrev i : ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ ⊗[ℚ] u.M.V := u.incl.baseChange ℂ
abbrev p : ℂ ⊗[ℚ] u.M.V →ₗ[ℂ] ℂ := BC.row u.proj

theorem i_injective : Injective u.i := (BC.injective_bc ℂ).mpr u.injective

theorem p_eq (x) : u.p x = aug ℂ (u.proj.baseChange ℂ x) := rfl

theorem exactC (x) : u.p x = 0 ↔ ∃ v, u.i v = x := by
  rw [BC.row_eq_zero,←u.exact,BC.bc_range]; rfl

@[simp] theorem p_i (v) : u.p (u.i v) = 0 := (u.exactC _).mpr ⟨_,rfl⟩

theorem i_rhoC (g v) :
    u.i (X.rhoC g v) = u.M.X.rhoC g (u.i v) :=
  eventually_top.mp u.hom_incl.galC g v

@[simp] theorem p_rhoC (g x) : u.p (u.M.X.rhoC g x) = u.p x := by
  rw [p_eq,p_eq,eventually_top.mp u.hom_proj.galC g]
  simp [rhoC]

theorem left (v) :
    u.incl.leftInverse.baseChange ℂ (u.i v) = v := by
  have e : u.incl.leftInverse ∘ₗ u.incl = LinearMap.id :=
    LinearMap.ext (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr u.injective))
  rw [i,←LinearMap.comp_apply,←LinearMap.baseChange_comp,e]
  simp

include u in
theorem global_left : X.Global :=
  u.isGlobal.of_inj u.hom_incl u.injective

theorem exists_center : ∃ v ∈ u.M.X.D, v ∈ u.M.X.F 0 ∧ u.p v = 1 := by
  obtain ⟨v,hv,hf,he⟩ := u.hom_proj.surj_DF u.surjective u.isGlobal.rationalF
    (unit_mem_D 1) (i := 0) (by simp [unit_F])
  exact ⟨v,hv,hf,by rw [p_eq,he]; simp⟩

/-- A de Rham lift of 1 in filtration step zero, called the center here.
Unique if `X.F 0 = ⊥`. -/
def center : ℂ ⊗[ℚ] u.M.V := u.exists_center.choose

theorem center_mem_D : u.center ∈ u.M.X.D :=
  u.exists_center.choose_spec.1

theorem center_mem_F : u.center ∈ u.M.X.F 0 :=
  u.exists_center.choose_spec.2.1

@[simp] theorem p_center : u.p u.center = 1 :=
  u.exists_center.choose_spec.2.2

theorem eq_center (h : X.F 0 = ⊥) {v} (hf : v ∈ u.M.X.F 0) (hp : u.p v = 1) :
    v = u.center := by
  obtain ⟨x,hx⟩ := (u.exactC (v - u.center)).mp (by simp [hp])
  have hm : u.i x ∈ u.M.X.F 0 := hx.symm ▸ (u.M.X.F 0).sub_mem hf u.center_mem_F
  rw [u.hom_incl.mem_F u.injective,h,Submodule.mem_bot] at hm
  exact sub_eq_zero.mp (by rw [←hx,hm,map_zero])

theorem center_real (h : X.F 0 = ⊥) :
    u.M.X.rhoC qbarConj u.center = changeV (starRingEnd ℂ) u.center := by
  let t := changeV (starRingEnd ℂ) u.center
  have pt : u.p t = 1 := by simp [p,t, show BC.row u.proj u.center = 1 from u.p_center]
  have eq : u.M.X.rhoC qbarConj t = u.center := by
    apply u.eq_center h _ (by simp [pt])
    obtain ⟨c,hc⟩ := u.isGlobal.real
    rw [hc.rhoC]
    exact hc.filtration 0 u.center_mem_F
  change _ = t
  rw [←eq,←End.mul_apply,←u.isGlobal.acts.rhoC_mul trivial trivial,qbarConj_mul_qbarConj]
  simp

theorem period_center (e) : u.M.X.Period (BC.row e u.center) :=
  ⟨e,_,u.center_mem_D,rfl⟩

variable {K B : IntermediateField ℚ ℂ}

theorem over_center (h : ∀ w, u.M.X.Period w → w ∈ K) : Over K u.center :=
  fun r => h _ (u.period_center r)

theorem period_mem (ha : alg ≤ K) (h : ∀ z, X.Period z → z ∈ K) (hc : Over K u.center)
    {w} (hw : u.M.X.Period w) : w ∈ K := by
  obtain ⟨e,y,hy,rfl⟩ := hw
  have hp : u.p y ∈ alg := unit_D.mp (u.hom_proj.d hy)
  obtain ⟨x,hx⟩ := (u.exactC (y - u.p y • u.center)).mp (by simp)
  have hm : u.i x ∈ u.M.X.D := by
    rw [hx]
    exact u.M.X.D.sub_mem hy (u.M.X.D.smul_mem (⟨_,hp⟩ : alg) u.center_mem_D)
  rw [u.hom_incl.mem_D u.injective] at hm
  have hov : Over K x := fun r => h _ ⟨r,x,hm,rfl⟩
  have hs := (hov.map u.incl).add (hc.smul (ha hp))
  change Over K (u.i x + _) at hs
  rw [hx,sub_add_cancel] at hs
  exact hs e

variable {ι : Type}

/-- Rows defined over K restricting to coordinates on V. -/
def Frame (K : IntermediateField ℚ ℂ) (e : ℂ ⊗[ℚ] u.M.V →ₗ[ℂ] (ι → ℂ)) : Prop :=
  (∀ i, OverRow K (LinearMap.proj i ∘ₗ e)) ∧ Bijective (e ∘ₗ u.i)

variable {u} {e : ℂ ⊗[ℚ] u.M.V →ₗ[ℂ] (ι → ℂ)}

namespace Frame

theorem coordinates (h : u.Frame K e) : u.Coordinates K (e u.center) :=
  ⟨_,u.center_mem_F,u.p_center,e,fun x i => h.1 i x,h.2,rfl⟩

theorem mono (h : u.Frame K e) (le : K ≤ B) : u.Frame B e :=
  ⟨fun i => (h.1 i).mono le, h.2⟩

theorem ext (h : u.Frame K e) {x y} (hp : u.p x = u.p y) (he : e x = e y) : x = y := by
  obtain ⟨v,hv⟩ := (u.exactC (x - y)).mp (by simp [hp])
  have eq : v = 0 := h.2.1 (by simp [hv,he])
  exact sub_eq_zero.mp (by rw [←hv,eq,map_zero])

theorem post_eq (h : u.Frame K e) (a : ℂ →ₗ[K] ℂ) (x i) :
    e (post a x) i = a (e x i) := (h.1 i).post_eq a x

theorem over_iff (h : u.Frame K e) {x} (hp : u.p x ∈ K) :
    Over K x ↔ ∀ i, e x i ∈ K := by
  refine ⟨fun hx i => (h.1 i).eval hx, fun hx => ?_⟩
  obtain ⟨a,ha⟩ := exists_retract K
  rw [←post_eq_iff ha]
  apply h.ext
  · rw [p,row_post,ha]; exact hp
  · ext i : 1; rw [h.post_eq,ha]; exact hx i

end Frame

variable {z : ι → ℂ}

namespace Coordinates

theorem frame (hz : u.Coordinates K z) (hf : X.F 0 = ⊥) :
    ∃ e, u.Frame K e ∧ e u.center = z := by
  obtain ⟨x,hx,hp,e,he,he',rfl⟩ := hz
  exact ⟨e,⟨fun i v => he v i,he'⟩,by rw [u.eq_center hf hx hp]⟩

theorem mono (hz : u.Coordinates K z) (le : K ≤ B) : u.Coordinates B z := by
  obtain ⟨x,hx,hp,e,he,he',rfl⟩ := hz
  exact ⟨_,hx,hp,e,fun x i => le (he x i),he',rfl⟩

/-- Coordinates generate the full period field. -/
theorem mem_iff (hz : u.Coordinates K z) (hf : X.F 0 = ⊥) (le : K ≤ B)
    (ha : alg ≤ B) (h : ∀ w, X.Period w → w ∈ B) :
    (∀ i, z i ∈ B) ↔ ∀ w, u.M.X.Period w → w ∈ B := by
  obtain ⟨e,he,rfl⟩ := (hz.mono le).frame hf
  rw [←he.over_iff (by simp)]
  exact ⟨fun hc _ => u.period_mem ha h hc,u.over_center⟩

end Coordinates

variable (u)

/-- For a rational lift b of 1, `column b` is b minus the center, viewed in V. -/
def column (b : u.M.V) : ℂ ⊗[ℚ] V :=
  u.incl.leftInverse.baseChange ℂ (emb ℂ b - u.center)

theorem column_spec {b} (hb : u.proj b = 1) :
    u.i (u.column b) = emb ℂ b - u.center := by
  have hp : u.p (emb ℂ b) = 1 := by simp [p,hb]
  obtain ⟨v,hv⟩ := (u.exactC (emb ℂ b - u.center)).mp (by simp [hp])
  rw [column,←hv,left]

/-- de Rham coordinates of the column are coordinates in our sense.
Works for any complex basis defined over the period field. -/
theorem coordinates_column [Fintype ι] (d : Basis ι ℂ (ℂ ⊗[ℚ] V))
    (hd : ∀ j, Over K (d j)) (b : u.M.V) :
    u.Coordinates K (fun j => d.repr (u.column b) j) := by
  let f : ℂ ⊗[ℚ] u.M.V →ₗ[ℂ] ℂ ⊗[ℚ] V :=
    u.incl.leftInverse.baseChange ℂ ∘ₗ (u.p.smulRight (emb ℂ b) - LinearMap.id)
  have fi (v) : f (u.i v) = -v := by simp [f,left]
  have fo (x : u.M.V) : Over K (f (emb ℂ x)) :=
    (((over_emb K b).smul (over_emb K x u.proj)).sub (over_emb K x)).map u.incl.leftInverse
  have fc : f u.center = u.column b := by simp [f,column]
  let e := d.equivFun.toLinearMap ∘ₗ f
  have h : u.Frame K e := by
    constructor
    · intro j v
      exact (fo v).repr d hd j
    · apply d.equivFun.bijective.comp
      change Bijective (fun v => f (u.i v))
      simp only [fi]
      exact neg_bijective
  convert h.coordinates using 1
  ext j : 1
  change _ = d.equivFun (f u.center) j
  simp [fc]

end Extension

namespace Extension

variable {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V} (u : Extension X)

variable {K : IntermediateField ℚ ℂ} {z : ℂ}

variable {u}

theorem Coordinates.change {ι κ : Type} {x : ι → ℂ} (h : u.Coordinates K x)
    (f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (bij : Bijective f)
    (hf : ∀ v, (∀ i, v i ∈ K) → ∀ j, f v j ∈ K) :
    u.Coordinates K (f x) := by
  obtain ⟨t,ht,hp,e,he,he',rfl⟩ := h
  exact ⟨_,ht,hp,f ∘ₗ e,fun v => hf _ (he v),bij.comp he',rfl⟩

theorem Coordinates.replace {x : Fin 2 → ℂ} (h : u.Coordinates K x)
    {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) (he : z = a * x 0 + b * x 1)
    (i : Fin 2) (hne : if i = 0 then b ≠ 0 else a ≠ 0) :
    u.Coordinates K ![z,x i] := by
  let f : End ℂ (Fin 2 → ℂ) := {
    toFun := fun v => ![a * v 0 + b * v 1, v i]
    map_add' := by intros; ext j : 1; fin_cases j <;> simp; ring
    map_smul' := by intros; ext j : 1; fin_cases j <;> simp; ring
  }
  have inj : Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    have e : a * v 0 + b * v 1 = 0 := congrFun hv 0
    have k : v i = 0 := congrFun hv 1
    fin_cases i
    · change v 0 = _ at k
      simp at hne
      simp [k,hne] at e
      ext j : 1; fin_cases j <;> simp [k,e]
    · change v 1 = _ at k
      simp at hne
      simp [k,hne] at e
      ext j : 1; fin_cases j <;> simp [k,e]
  rw [he]
  apply h.change f ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  intro v hv j; fin_cases j
  · exact K.add_mem (K.mul_mem ha (hv 0)) (K.mul_mem hb (hv 1))
  · exact hv i

variable (d : Basis (Fin 2) ℂ (ℂ ⊗[ℚ] V))

def detD (v w : ℂ ⊗[ℚ] V) : ℂ :=
  d.repr v 0 * d.repr w 1 - d.repr v 1 * d.repr w 0

end Extension

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
