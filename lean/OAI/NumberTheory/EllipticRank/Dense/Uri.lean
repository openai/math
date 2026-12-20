module
public import OAI.NumberTheory.EllipticRank.Dense.Cursor

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

@[internal] def parcelNo (i : ℕˢ) := z.natMat (base z.n ^ i)

lemma parcel_pass {k : ℕˢ} (wk : z.Width k) (i : HFin k) :
    z.Pass 1 k (z.parcelNo (hval i)) := by
  have : (1:ℝˢ) + hval i ≤ k := by
    standardize; rw [add_comm]; exact_mod_cast i.isLt
  exact z.pass_nat (by trop) wk (by trop [z.base_pow_le (hval i)])

end Params
namespace Plates
variable {plain : Bool} (z : Plates plain)

/-- Pack digits into an integer width. -/
def parcel (k : ℕˢ) [z.G.Small (HFin k)] : (z.V 1).pow (HFin k) ⟶ₕ z.V k :=
  Hom.copi fun i => z.vx 1 k (z.parcelNo (hval i))
@[legal] lemma legal_parcel : Legal z.parcel := by unfold parcel; legal

end Plates

namespace Marquee
variable {z : Plates true} (m : Marquee z) {s : Obs z.G} {x y : ℝˢ}
variable (U : (z.V 1).Sub)

/-- Restriction to any width. -/
abbrev reach (x : ℝˢ) := z.restrict (m.spread U).zone x

@[legal] lemma legal_reach : Legal m.reach := by unfold reach; legal

lemma mem_reach (a : (z.V x).El s) : a ∈ₕ m.reach U x ↔ m.enter x a ∈ₕ m.spread U := by
  rw [← El.raw_sub_mem, ← El.raw_sub_mem (x := m.enter x a),raw_enter]
  simp [reach, Sheets.restrict, Obj.hull]
  exact fun _ => a.raw_num

lemma head_width {k : ℕˢ} (wk : z.Width k) : k < m.W := by
  suffices (k : ℝˢ) < m.W by exact_mod_cast this
  trop [m.canopy.large]

lemma big : 1 < m.W := m.head_width (by push_cast; trop)

variable [SectionPage z]

/-- Extract a single digit. -/
lemma ear {i} (hi : i < m.W) :
    ∃ f : m.hub ⟶ₕ z.V 1,
    f.image (m.spread U) ≤ U ∧
    ∀ (j) (a : (z.V 1).El ⊤), f (m.bar j a) = if i = j then a else 0 := by
  obtain ⟨p,rfl⟩ : ∃ p : HFin m.W, hval p = i := by
    standardize with hi; exact ⟨⟨i,hi⟩,rfl⟩
  refine ⟨(Hom.eval _ p).comp (m.digits.inv m.digits_fill), Hom.image_le_iff.mpr ?_,?_⟩
  · intro a ha
    obtain ⟨a,rfl⟩ := m.digits_fill.2 a
    simpa using (m.mem_spread U a).mp ha p
  intro j a
  rcases lt_or_ge j m.W with h | h
  · obtain ⟨q,rfl⟩ : ∃ q : HFin m.W, hval q = j := by
      standardize with h; exact ⟨⟨j,h⟩,rfl⟩
    rw [show m.bar _ a = m.digits (Hom.single _ q a) from
          (Hom.copi_single (f := fun q => m.bar (hval q))).symm]
    classical
    simp
    rw [Hom.eval_single]
    simp only [show hval p = hval q ↔ p = q by standardize; exact Fin.ext_iff.symm]

  · rw [ite_eq_right (hi.trans_le h).ne,m.bar_tail h]; simp

lemma enter_reach (h : z.Pass x y 1) (a : (z.V x).El s) :
    z.vx x y 1 a ∈ₕ m.reach U y ↔ a ∈ₕ m.reach U x := by
  rw [mem_reach,mem_reach,m.enter_inc h]

lemma reach_one : m.reach U 1 = U := by
  obtain ⟨f,hf,e⟩ := m.ear U m.pos
  ext a
  rw [mem_reach,← m.bar_zero]
  constructor
  · intro h; simpa only [e,↓reduceIte] using hf (Hom.mem_image_of_mem _ h)
  · exact fun h => m.bar_into U 0 (Hom.mem_image_of_mem _ h)

variable {k : ℕˢ} [z.G.Small (HFin k)]

lemma parcel_single (wk : z.Width k) (i : HFin k) (a : (z.V 1).El ⊤) :
    m.enter k (z.parcel k (Hom.single _ i a)) = m.bar (hval i) a := by
  rw [Plates.parcel,Hom.copi_single,Params.parcelNo,m.enter_nat (z.parcel_pass wk i)]
  simp [bar,move]

lemma parcel_ear (wk : z.Width k) (i : HFin k) :
    ∃ f : z.V k ⟶ₕ z.V 1, f.image (m.reach U k) ≤ U ∧
      ∀ (a : ((z.V 1).pow (HFin k)).El ⊤), f (z.parcel k a) = a.eval i := by
  obtain ⟨f,hf,e⟩ := m.ear U ((Runner.val_lt i).trans (m.head_width wk))
  refine ⟨f.comp (m.enter k),Hom.image_le_iff.mpr ?_,?_⟩
  · intro a ha
    rw [mem_reach] at ha
    rw [Hom.comp_apply]
    exact hf (Hom.mem_image_of_mem _ ha)
  have eq : (f.comp (m.enter k)).comp (z.parcel k) = Hom.eval _ i := by
    classical
    refine Hom.pi_left_ext ?_
    intro j; ext b
    simp only [Hom.comp_apply,m.parcel_single wk,e,Hom.eval_apply,Hom.eval_single]
    simp only [show hval i = hval j ↔ i = j by standardize; exact Fin.ext_iff.symm]
  intro a
  rw [← Hom.eval_apply,← eq,Hom.comp_apply]; simp

include m in
lemma parcel_fill (wk : z.Width k) : (z.parcel k).Bijective := by
  refine Hom.Injective.bijective ?_ ?_
  · rw [Hom.injective_iff_top]
    intro a b h; ext i
    obtain ⟨f,_,e⟩ := m.parcel_ear ⊥ wk i
    rw [← e,← e,h]

  · rw [Obj.dim_pi (fun _ : HFin k => z.V 1), Scale.sum_const (I := HFin k) (z.V 1).dim,
      hcard_hFin, z.dim_V_mass wk, z.dim_V_mass (by trop), Scale.res_one,mul_one,mul_comm]

/-- Restricted spread cut is digitwise. -/
lemma parcel_image (wk : z.Width k) :
    (z.parcel k).image (U.pow (HFin k)) = m.reach U k := by
  apply le_antisymm
  · rw [Plates.parcel,Hom.image_copi_pi]
    refine Sub.join_le fun i => Hom.image_le_iff.mpr ?_
    intro a ha
    rw [mem_reach,Params.parcelNo,m.enter_nat (z.parcel_pass wk i),
      show m.wheel (base z.n ^ hval i) (m.enter _ a) = m.bar (hval i) a by simp [bar,move]]
    exact m.bar_into _ _ (Hom.mem_image_of_mem _ ha)
  · rw [Sub.le_iff]
    intro a ha
    obtain ⟨b,rfl⟩ := (m.parcel_fill wk).2 a
    apply Hom.mem_image_of_mem
    rw [Sub.mem_pi]
    intro i
    obtain ⟨f,hf,e⟩ := m.parcel_ear U wk i
    rw [← e]
    exact hf (Hom.mem_image_of_mem _ ha)

omit [z.G.Small (HFin k)] in
lemma dim_integer (wk : z.Width k) :
    (m.reach U k).dim = z.G.res k * U.dim := by
  have : z.G.Small (HFin k) := Scale.small_hFin (by trop)
  rw [← m.parcel_image U wk,(m.parcel_fill wk).1.dim_image,
    Sub.dim_pi (fun _ : HFin k => U),Scale.sum_const,hcard_hFin]

end Marquee
end OAI.NumberTheory.RankCircuits.Square
