module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Reindex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic

/-!
# Static arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open SharedCat
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {I : Type*} {W : C} {b : PBase W I}

namespace PMatrix

variable {x y : I → RList}


lemma decay_const_of_band {E : PMatrix (End W) y x}
    (hw : Weight (PCoord.param b.u) (fun _ => 0) E.entry)
    {loss : I → ℝ} (hl : Poly b.u (fun i => loss i / b.rate i))
    {d : PCoord y x → ℝ}
    (ht : ∀ e, E.entry e ≠ 0 → d e ≤ loss e.i) :
    E.const.Decay b 0 d := by
  have h := (PMWeight.const hw).relax (fun _ => le_rfl)
    (fun e => mul_nonneg (zero_le_one' ℝ) (b.roof_pos e.i).le)
  refine ⟨1, le_rfl, zero_le_one, PMWeight.cases (fun e => E.entry e = 0) ?_ ?_⟩
  · refine PMWeight.zero.congr fun e => ?_
    have he := e.property
    unfold entry at he
    rw [entry, const_apply, he, map_zero]
  · refine (h.reindex Subtype.val).of_le_add
      (((hl.comp PCoord.i).mono (PCoord.poly_i b.u)).comp Subtype.val) ?_
    intro e
    rw [one_mul, ← add_div, add_comm, ← sub_eq_add_neg]
    exact div_nonneg (sub_nonneg.mpr (ht _ e.property)) (b.rate_pos _).le


lemma delay_const_of_band {E : PMatrix (End W) y x}
    (hw : Weight (PCoord.param b.u) (fun _ => 0) E.entry)
    {loss : I → ℝ} (hl : Poly b.u (fun i => loss i / b.rate i)) (hn : ∀ i, 0 ≤ loss i)
    {a : ℝ} (ha : a ≤ 0)
    (ht : ∀ i r c, Real.exp (-a) * (y i).d r + loss i < (x i).d c → E i r c = 0) :
    E.const.Delay b a := by
  apply Decay.weaken _ ha (fun _ => le_rfl)
  refine decay_const_of_band hw hl fun e he => max_le ?_ (hn _)
  rw [sub_le_iff_le_add', ← not_lt]
  exact fun h => he (ht _ _ _ h)

end PMatrix

namespace PCat

variable {X Y Z : PCat b}

def Hom.floor (f : X ⟶ Y) : PMatrix (End W) Y.l X.l :=
  PMatrix.of fun i r c => Formal.coeff (f.mat i r c) 0

lemma Hom.floor_apply (f : X ⟶ Y) (i r c) :
    f.floor i r c = Formal.coeff (f.mat i r c) 0 := rfl

lemma Hom.floor_supported (f : X ⟶ Y) (i r c) :
    f.floor i r c ∈ b.S i :=
  f.supported i r c 0


lemma Hom.floor_weight (f : X ⟶ Y) :
    Weight (PCoord.param b.u) (fun _ => 0) f.floor.entry := by
  obtain ⟨a,K,hK,_,h⟩ := f.bounded
  convert! (h.pm.of_le (v := fun _ => 0) fun e => div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (PMatrix.drop_nonneg ..))
      (mul_nonneg (by positivity) (b.rate_pos _).le)).test
      (p := fun _ => Polynomial.X ^ 0) (fun _ _ _ => by simp)
      (Moderate.const ..) using 1
  symm
  apply funext; intro e
  rw [moment_X_pow]
  simp
  rfl

@[simp] lemma floor_id : Hom.floor (𝟙 X) = X.e := rfl

@[simp] lemma floor_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).floor = g.floor * f.floor := by
  apply PMatrix.ext; intro i r c
  rw [Hom.floor_apply, mat_comp, PMatrix.mul_apply, PMatrix.mul_apply,
    Formal.coeff_tsum (g.good.canMul f.good ..)]
  simp [-End.mul_def, Formal.coeff_mul, Hom.floor_apply]

lemma Hom.floor_e (f : X ⟶ Y) : f.floor * X.e = f.floor := by
  rw [← floor_id, ← floor_comp, Category.id_comp]

lemma Hom.e_floor (f : X ⟶ Y) : Y.e * f.floor = f.floor := by
  rw [← floor_id, ← floor_comp, Category.comp_id]


@[simp] lemma floor_add (f g : X ⟶ Y) : (f + g).floor = f.floor + g.floor := rfl

@[simp] lemma floor_sub (f g : X ⟶ Y) : (f - g).floor = f.floor - g.floor := rfl

@[simp] lemma floor_neg (f : X ⟶ Y) : (-f).floor = -f.floor := rfl

@[simp] lemma floor_zero : (0 : X ⟶ Y).floor = 0 := rfl

/-- An arrow is static if it is constant as a power series. -/
def Hom.Static (f : X ⟶ Y) : Prop := f.mat = f.floor.const

@[simp] lemma static_id : Hom.Static (𝟙 X) := rfl

@[simp] lemma static_zero : (0 : X ⟶ Y).Static := by simp [Hom.Static]

namespace Hom.Static
variable {f g : X ⟶ Y}

lemma ext (hf : f.Static) (hg : g.Static) (h : f.floor = g.floor) : f = g :=
  Hom.ext (by rw [hf, hg, h])

lemma add (hf : f.Static) (hg : g.Static) : (f + g).Static := by
  rw [Static, mat_add, floor_add, PMatrix.const_add, hf, hg]

lemma neg (hf : f.Static) : (-f).Static := by
  rw [Static, mat_neg, floor_neg, hf]
  exact PMatrix.ext fun _ _ _ => (map_neg ..).symm

lemma sub (hf : f.Static) (hg : g.Static) : (f - g).Static := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma comp (hf : f.Static) {h : Y ⟶ Z} (hh : h.Static) : (f ≫ h).Static := by
  rw [Static, mat_comp, floor_comp, PMatrix.const_mul, hf, hh]


lemma forward_of_band (hf : f.Static) {loss : I → ℝ}
    (hl : Poly b.u (fun i => loss i / b.rate i)) (hn : ∀ i, 0 ≤ loss i)
    (ht : ∀ i r c, (Y.l i).d r < (X.l i).d c → loss i < (X.l i).d c → f.floor i r c = 0) :
    Forward f := by
  rw [Forward, hf]
  refine PMatrix.decay_const_of_band f.floor_weight hl fun e he => ?_
  unfold PMatrix.dropF; split
  · rename_i h; exact le_of_not_gt (fun hc => he (ht _ _ _ h hc))
  · exact hn _

end Hom.Static

section
variable (E : PMatrix (End W) Y.l X.l) (hs : E * X.e = E) (ht : Y.e * E = E)
  (hu : ∀ i r c, E i r c ∈ b.S i) {a : ℝ} (hd : E.const.Delay b a)

def ofStatic (E : PMatrix (End W) Y.l X.l) (hs : E * X.e = E) (ht : Y.e * E = E)
    (hu : ∀ i r c, E i r c ∈ b.S i) {a : ℝ} (hd : E.const.Delay b a) : X ⟶ Y where
  mat := E.const
  supported _ _ _ := (Formal.const_mem_support _).mpr (hu ..)
  bounded := ⟨_, hd⟩
  mat_e := by rw [← PMatrix.const_mul, hs]
  e_mat := by rw [← PMatrix.const_mul, ht]

@[simp] lemma ofStatic_static : (ofStatic E hs ht hu hd).Static := rfl
@[simp] lemma ofStatic_floor : (ofStatic E hs ht hu hd).floor = E := rfl
lemma ofStatic_del : Del a (ofStatic E hs ht hu hd) := hd

end


variable {J : Type*} {c : PBase W J} {r : J → I}

@[simp] lemma floor_reindex (hr : b.CanReindex c r) (f : X ⟶ Y) :
    ((reindex hr).map f).floor = f.floor.reindex r := rfl

lemma Hom.Static.reindex {f : X ⟶ Y} (hf : f.Static) (hr : b.CanReindex c r) :
    ((reindex hr).map f).Static :=
  congrArg (fun p => PMatrix.reindex p r) hf

end PCat
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
