module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Binary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# The two letters

Tuple representatives of the quadratic and quintic cocycles, and
their linear combinations.

Shift of coefficients by +a sends the e₀ letter R to the tuple with
entries R(i+a). This is action by s⁻ᵃ for the MS's s.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
open Common

abbrev Code := ℤ × Seq5

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
variable {F : EC ℚ}

def slide (a : Five) : Tuple F K →+ Tuple F K where
  toFun x i := x (i+a)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma sum_slide (a : Five) (x : Tuple F K) : ∑ i, slide a x i = ∑ i, x i :=
  Equiv.sum_comp (Equiv.addRight a) x

lemma slide_slide (a b : Five) (x : Tuple F K) : slide a (slide b x) = slide (b+a) x := by
  ext i
  change x _ = x _
  rw [add_assoc,add_comm a]

lemma Chart.act_slide (c : Chart K) (d : Chart L) (f : K →ₐ[ℚ] L)
    (x : Tuple F K) (a) :
    c.act d f (slide a x) = slide a (c.act d f x) := by
  ext i
  simp only [act_apply, slide, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [sub_add_eq_add_sub]

open scoped Classical
variable (c : Chart (Ω K)) (P : F.pts ℚ) (s : Signed F)

def combo : Seq5 →+ (GalAbs K → Tuple F (Ω K)) where
  toFun x g := ∑ i, x i • slide i (quadratic s c g)
  map_zero' := by ext1; simp
  map_add' := by intro _ _; ext1; simp [add_smul,Finset.sum_add_distrib]

lemma combo_one : combo c s Binary.one = quadratic s c := by
  ext1 g
  simp [combo,Binary.one,Pi.single_apply,slide]

lemma combo_shift (x a g) :
    combo c s (Binary.shift a x) g = slide a (combo c s x g) := by
  simp only [combo, AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,map_zsmul,slide_slide]
  exact (Fintype.sum_equiv (Equiv.subRight a) _ _ (by simp [Binary.shift]))

def write : Code →+ (GalAbs K → Tuple F (Ω K)) where
  toFun b := b.1 • quintic P c + combo c s b.2
  map_zero' := by simp
  map_add' := by intros; simp [add_smul]; abel

lemma sum_write (b g) : ∑ i, write c P s b g i = 0 := by
  have ht : ∑ i, quintic P c g i = 0 := by
    simp [quintic,Finset.sum_sub_distrib, c.sum_act,single,GS.mapPts_extend]
  have hq : ∑ i, quadratic s c g i = 0 := by
    unfold quadratic
    split <;> simp [Signed.sum_R]
  simp [write,combo,Finset.sum_add_distrib, Finset.sum_apply, ←Finset.smul_sum, ht]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum,sum_slide,hq]
  simp

lemma map_single (d : Chart K) (e : Chart L) (f : K →ₐ[ℚ] L) (i) :
    d.act e f (single _ P) i =
      if i = d.idx e f then F.extend ℚ _ P else 0 := by
  by_cases h : i = d.idx e f <;>
    simp [Chart.act_apply,single,sub_eq_zero,h,GS.mapPts_extend]

lemma quintic_apply (g i) :
    quintic P c g i =
      (if i = c.idx c (onQ g) then F.extend ℚ _ P else 0) -
      (if i = 0 then F.extend ℚ _ P else 0) := by
  rw [quintic,Pi.sub_apply,map_single,single,Pi.single_apply]

lemma write_apply (b g r) :
    write c P s b g r = b.1 • quintic P c g r +
      if g c.u = c.u then 0 else ∑ j, b.2 j • s.R c (r+j) := by
  by_cases h : g c.u = c.u
  · simp [write,combo,quadratic,h]
  · simp [write,combo,quadratic,h,Finset.sum_apply,slide]

lemma write_mul (b g h) :
    write c P s b (g*h) = write c P s b g + c.act c (onQ g) (write c P s b h) := by
  have ht : quintic P c (g*h) = quintic P c g + c.act c (onQ g) (quintic P c h) := by
    rw [quintic,quintic,quintic,map_sub,Chart.act_act]
    rw [show onQ (g*h) = (onQ g).comp (onQ h) by rfl]
    abel
  have hq : quadratic s c (g*h) = quadratic s c g + c.act c (onQ g) (quadratic s c h) := by
    simp only [quadratic,AlgEquiv.mul_apply]
    by_cases hh : h c.u = c.u
    · simp [hh]
    rw [_root_.ite_eq_right hh,s.act_R,show onQ g c.u = g c.u by rfl]
    have hh' : h c.u = -c.u := (c.sign c (onQ h)).resolve_left hh
    by_cases hg : g c.u = c.u
    · rw [_root_.ite_eq_right (show g (h c.u) ≠ c.u by rw [hh',map_neg,hg]; exact c.u_ne.symm)]
      rw [_root_.ite_eq_left hg,_root_.ite_eq_left hg, zero_add]
    · have hg' : g c.u = -c.u := (c.sign c (onQ g)).resolve_left hg
      rw [_root_.ite_eq_right hg,_root_.ite_eq_right hg,_root_.ite_eq_left (show g (h c.u) = c.u by rw [hh',map_neg,hg',neg_neg])]
      simp
  simp only [write,combo, AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.add_apply,Pi.smul_apply,
    ht,hq,map_add,map_sum,map_zsmul,c.act_slide,smul_add,Finset.sum_add_distrib]
  abel

lemma write_restrict (b) (f : Ω K →ₐ[ℚ] Ω L)
    (g : GalAbs K) (h : GalAbs L) (eqn : ∀ x, f (g x) = h (f x)) :
    c.act (c.map f) f (write c P s b g) = write (c.map f) P s b h := by
  let d := c.map f
  have ht : c.act d f (quintic P c g) = quintic P d h := by
    have hh : c.act d f (single _ P) = single _ P := by
      ext i
      rw [map_single,c.idx_map,single,Pi.single_apply]
    rw [quintic,map_sub,Chart.act_act,
      show f.comp (onQ g) = (onQ h).comp f from AlgHom.ext eqn, ← Chart.act_act c d, hh]
    rfl
  have hq : c.act d f (quadratic s c g) = quadratic s d h := by
    have hh : h d.u = d.u ↔ g c.u = c.u := by
      rw [show d.u = f c.u by rfl, ←eqn]
      exact f.injective.eq_iff
    unfold quadratic
    by_cases hp : g c.u = c.u
    · rw [_root_.ite_eq_left hp, _root_.ite_eq_left (hh.mpr hp), map_zero]
    · rw [_root_.ite_eq_right hp, _root_.ite_eq_right (mt hh.mp hp), s.act_R, _root_.ite_eq_left (show f c.u = d.u by rfl)]
  simp [write,combo,map_sum,c.act_slide,ht,hq,d]

lemma lc_write (b) : IsLocallyConstant (write c P s b) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [gal_eventually_eq g (c.emb (B ℚ 0)), gal_eventually_eq g c.u] with f ht hu
  have i : c.idx c (onQ f) = c.idx c (onQ g) := by
    have e : (onQ f).comp c.emb = (onQ g).comp c.emb := ext_on_B ℚ ht
    rw [Chart.idx,Chart.idx,e]
  funext r
  rw [write_apply,write_apply,quintic_apply,quintic_apply,i,hu]

/-! ### Boundary calculation: formal relations -/

def boundaries : AddSubgroup (GalAbs K → Tuple F (Ω K)) where
  carrier := {z | Solves c z}
  zero_mem' := ⟨0,by simp,by intro; simp⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,h⟩ ⟨y,hy,k⟩
    refine ⟨x+y,by simp [Finset.sum_add_distrib,hx,hy], fun g => ?_⟩
    rw [map_add,Pi.add_apply,← h,← k]; abel
  neg_mem' := by
    rintro _ ⟨x,hx,h⟩
    refine ⟨-x,by simp [hx], fun g => ?_⟩
    rw [map_neg,Pi.neg_apply,← h]; abel

lemma slide_mem {z : GalAbs K → Tuple F (Ω K)}
    (h : z ∈ boundaries c) (a : Five) : (fun g => slide a (z g)) ∈ boundaries c := by
  obtain ⟨x,hx,h⟩ := h
  refine ⟨slide a x,(sum_slide _ _).trans hx, fun g => ?_⟩
  rw [c.act_slide,←map_sub,h]

lemma combo_twice (x) : combo c s (x+x) ∈ boundaries c := by
  have h : quadratic s c + quadratic s c ∈ boundaries c := by
    refine ⟨-s.R c,by simp [Signed.sum_R], fun g => ?_⟩
    rw [Pi.add_apply,quadratic,map_neg,s.act_R,show onQ g c.u = g c.u by rfl]
    split <;> abel
  have eq : combo c s (x+x) =
      ∑ i, x i • (fun g => slide i ((quadratic s c + quadratic s c) g)) := by
    ext1
    simp [combo,add_smul,smul_add, Finset.sum_apply]
  rw [eq]
  exact (boundaries c).sum_mem fun i _ => (boundaries c).zsmul_mem (slide_mem c h i) _

lemma combo_const (n : ℤ) : combo c s (fun _ => n) = 0 := by
  ext g i
  change (∑ a, n • slide a (quadratic s c g)) i = 0
  rw [← Finset.smul_sum,Pi.smul_apply, Finset.sum_apply]
  change n • ∑ a, quadratic s c g (i+a) = 0
  rw [show (∑ a, quadratic s c g (i+a)) = ∑ a, quadratic s c g a from
    Equiv.sum_comp (Equiv.addLeft i) _]
  unfold quadratic
  split <;> simp [Signed.sum_R]

lemma combo_level {x} (h : Binary.level x) : combo c s x ∈ boundaries c := by
  choose y hy using h
  have eq : x = y+y + fun _ => x 0 := by
    ext i
    rw [Pi.add_apply,Pi.add_apply,←two_mul,←hy,sub_add_cancel]
  rw [eq,map_add,combo_const,add_zero]
  exact combo_twice c s y

lemma combo_mem {x} (h : Solves c (quadratic s c)) : combo c s x ∈ boundaries c := by
  have eq : combo c s x = ∑ i, x i • (fun g => slide i (quadratic s c g)) := by
    ext1
    rw [Finset.sum_apply]; rfl
  rw [eq]
  exact (boundaries c).sum_mem fun i _ => (boundaries c).zsmul_mem (slide_mem c h i) _

lemma quintic_five {n : ℤ} (h : 5 ∣ n) : n • quintic P c ∈ boundaries c := by
  obtain ⟨m,rfl⟩ := h
  rw [mul_comm,mul_smul]
  refine (boundaries c).zsmul_mem ?_ _
  let y : Tuple F (Ω K) := fun _ => F.extend ℚ _ P
  refine ⟨(5:ℤ) • single _ P - y, ?_, fun g => ?_⟩
  · simp [Finset.sum_sub_distrib, ←Finset.smul_sum,single,y,
      show Fintype.card Five = 5 from ZMod.card _]
    exact sub_eq_zero.mpr (natCast_zsmul _ 5)
  · have ey : c.act c (onQ g) y = y := funext fun _ => GS.mapPts_extend _ _ _
    rw [map_sub,map_zsmul,ey,Pi.smul_apply,quintic,smul_sub]
    abel

lemma writes (b)
    (h : 5 ∣ b.1 ∨ Solves c (quintic P c))
    (k : Binary.level b.2 ∨ Solves c (quadratic s c)) :
    Solves c (write c P s b) :=
  (boundaries c).add_mem
    (h.elim (quintic_five c P) (fun e => (boundaries c).zsmul_mem e _))
    (k.elim (combo_level c s) (combo_mem c s))

lemma square_split (u : K) (hu : u^2 = 11) :
    Solves c (quadratic s c) := by
  have hh : ∃ u : K, c.u = algebraMap K _ u := by
    have h : c.u ^ 2 = (algebraMap K _ u)^2 := by rw [c.sq, ←map_pow, hu,map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact ⟨_,h⟩
    · exact ⟨-u,by rw [map_neg,h]⟩
  obtain ⟨w,e⟩ := hh
  refine ⟨0,by simp, fun g => ?_⟩
  rw [quadratic,map_zero,sub_zero,_root_.ite_eq_left (show g c.u = c.u by rw [e,g.commutes])]

lemma cycl_split (i : H →ₐ[ℚ] K) : Solves c (quintic P c) := by
  let d := { c with emb := (IsScalarTower.toAlgHom ℚ K (Ω K)).comp i }
  obtain ⟨a,ha⟩ := d.orbitMap.surjective c.emb
  refine ⟨0,by simp, fun g => ?_⟩
  have e : c.idx c (onQ g) = 0 := by
    refine c.idx_eq _ _ fun x => ?_
    rw [rot_zero, ←ha]
    exact (g.commutes (i (rot a x))).symm
  rw [map_zero,sub_zero]
  ext
  rw [quintic_apply,e,sub_self]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
