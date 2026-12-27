module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings

/-!
# Recovering digits

Interpolation degrees strictly less than alphabet size; product
slope budget thus strictly less than one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe

variable {R : Realization} {A : Finset ℝ} {U : R.sat.C}
  {N : Target R U} {b m : ℕ}

theorem pass_prod [R.World] {ι : Type*} {z : ι → L R U}
    (s : Finset ι) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, Pass A N r (cls (z i))) :
    Pass A N (s.card*r) (cls (∏ i ∈ s, z i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : cls (1 : L R U) = 0 := Stone.Privacy.cls_const ..
    rw [Finset.prod_empty,e]
    exact .zero
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul,one_mul,add_comm]
    exact (h i).mul ih hr (by positivity)

namespace Digit

abbrev Word (m b : ℕ) := Fin b → Fin (m+1)

theorem card_word (m b : ℕ) : Fintype.card (Word m b) = (m+1)^b := by simp [Word]

def pack (m : ℕ) {M : Type*} [AddCommMonoid M] (x : Fin b → M) : M :=
  ∑ j, ((m+1)^j.val) • x j

def value (w : Word m b) : ℤ := pack m fun j => (w j).val

theorem value_step (w : Word m (b+1)) :
    value w = (w 0).val + (m+1) * value (fun j : Fin b => w j.succ) := by
  rw [value,pack,Fin.sum_univ_succ,value,pack,Finset.mul_sum]
  simp [pow_succ',mul_assoc]

theorem value_inj : Function.Injective (value (m:=m) (b:=b)) := by
  induction b with
  | zero => exact fun x y _ => funext fun i => i.elim0
  | succ b ih =>
    intro x y h
    rw [value_step,value_step] at h
    have e : x 0 = y 0 := by
      have k := congrArg (· % ((m:ℤ)+1)) h
      rw [Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at k
      omega
    rw [e] at h
    have r := ih (mul_left_cancel₀ (by positivity) (add_left_cancel h))
    exact funext (Fin.cases e (congrFun r))

def mass (v : Word m b) : ℤ := ∏ w ∈ Finset.univ.erase v, (value v - value w)

theorem mass_ne (v : Word m b) : mass v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ h =>
    sub_ne_zero.mpr (value_inj.ne (Finset.mem_erase.mp h).1.symm)

def weight (m b : ℕ) : ℤ := ∏ v : Word m b, mass v

theorem weight_ne : weight m b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => mass_ne v

def coeff (v : Word m b) (j : Fin b) : ℤ :=
  (∏ u ∈ Finset.univ.erase v, mass u) * (v j).val

theorem interpolate (w : Word m b) (j : Fin b) :
    weight m b * (w j).val = ∑ v : Word m b,
      coeff v j * (∏ u ∈ Finset.univ.erase v, (value w - value u)) := by
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · change _ = coeff w j * mass w
    rw [coeff,mul_right_comm,Finset.prod_erase_mul _ _ (Finset.mem_univ w)]
    rfl
  · intro v _ hne
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ w⟩) (sub_self _),
      mul_zero]

def term (v : Word m b) (z : L R U) :=
  ∏ w ∈ Finset.univ.erase v, (z - .const _ (value w))

abbrev readout (r : R.B.up.X U) : L R U →+* ℤ := LocallyConstant.evalRingHom r

theorem readout_term (v : Word m b) (z : L R U) (r : R.B.up.X U) :
    readout r (term v z) = ∏ w ∈ Finset.univ.erase v, (readout r z - value w) := by
  rw [term,map_prod]
  exact Finset.prod_congr rfl fun w _ => by rw [map_sub]; rfl

def Ranged (m : ℕ) (x : L R U) := ∀ r, ∃ i : Fin (m+1), readout r x = (i.val : ℤ)

theorem recovery (x : Fin b → L R U) (h : ∀ j, Ranged m (x j)) (j : Fin b) :
    weight m b • x j = ∑ v : Word m b, coeff v j • term v (pack m x) := by
  ext r
  choose w e using fun j => h j r
  have hx : readout r (pack m x) = value w := by
    simp only [value,pack,map_sum,map_nsmul,e]
  change readout r (weight m b • x j) = readout r (∑ v : Word m b, coeff v j • term v (pack m x))
  simp only [map_sum,map_zsmul,e,readout_term,hx]
  simp only [zsmul_eq_mul,Int.cast_id]
  exact interpolate w j

theorem accept [R.World] (x : Fin b → L R U) (h : ∀ j, Ranged m (x j))
    (p : Pass A N (1/(m+1)^b) (cls (pack m x)))
    (j : Fin b) :
    weight m b • cls (x j) ∈ N.localize (𝟙 U) := by
  rw [← map_zsmul,recovery x h,map_sum]
  let G := N.localize (𝟙 U)
  refine G.sum_mem (fun v _ => ?_)
  rw [map_zsmul]
  have hp : 0 < 1/(m+1 : ℝ)^b := by positivity
  refine G.zsmul_mem (Pass.stop (A:=A) (pass_prod _ hp.le ?_) ?_) _
  · intro w
    rw [map_sub,cls,Stone.Privacy.cls_const,sub_zero]; exact p
  · rw [mul_one_div, div_lt_one (by positivity)]
    have h := Finset.card_erase_lt_of_mem (Finset.mem_univ v)
    rw [Finset.card_univ,card_word] at h
    exact_mod_cast h

open Stone Privacy

abbrev embed (R : Realization) : R.W.disc ⟶ G R := (Z R .base).arrow

theorem digit_lift (x : R.W.disc U) (h : R.W.arch.ball m (R.W.incl x)) :
    Loc fun a => ∃ y, Ranged m y ∧ cls y = embed R (R.W.disc.res a x) := by
  have p := R.V_ibox_preimage .base m
  have k : ((R.field .base).ibox R.q.up ⌊(m:ℝ)⌋₊) (embed R x) :=
    p.le (x:=x) h
  rw [Nat.floor_natCast,ibox,box_apply (Set.nonempty_Icc.mpr (by positivity))] at k
  refine k.mono fun a ⟨y,_,hy,e⟩ => ⟨y,fun u => ?_,e.trans ((embed R).natural a x)⟩
  obtain ⟨l,r⟩ := hy u
  exact ⟨⟨(y u).toNat, by omega⟩,(Int.toNat_of_nonneg l).symm⟩

theorem accepted [R.World] (x : Fin b → R.W.disc U)
    (small : ∀ j, R.W.arch.ball m (R.W.incl (x j)))
    (hp : Pass A N (1/(m+1)^b) (embed R (pack m x)))
    (j : Fin b) :
    embed R (weight m b • x j) ∈ N.localize (𝟙 U) := by
  refine Target.of_loc ((Loc.all fun j => digit_lift _ (small j)).mono fun a h => ?_)
  choose y hy e using h
  rw [(embed R).natural,R.W.disc.res_zsmul,(embed R).app_zsmul,← e]
  have k : cls (pack m y) = (G R).res a (embed R (pack m x)) := by
    rw [(embed R).natural]
    change _ = (embed R).appAdd _ ((R.W.disc.resAdd a) (pack m x))
    simp only [pack,map_sum,map_nsmul,e]
    rfl
  simpa using accept y hy (k.symm ▸ hp.res a : Pass A (N.res a) _ (cls (pack m y))) j

def images (A : Finset ℝ) (δ r : ℝ) (x : R.W.disc U) {V} (a : V ⟶ U) :=
  AddSubgroup.closure
    { y | ∃ t : Test R A V, t.band.Thin δ ∧ r ≤ t.band.slope.lo ∧
      t.nom (𝟙 V) (R.W.disc.res a x) = y }

def target (A : Finset ℝ) (δ r : ℝ) (x : R.W.disc U) : Target R U :=
  ⟨fun a => (images A δ r x a).map ((embed R).appAdd _)⟩

variable {δ r : ℝ} {V : R.sat.C}

theorem mem_target {x} {a : V ⟶ U} {y} :
    embed R y ∈ (target A δ r x).raw a ↔ y ∈ images A δ r x a :=
  ⟨fun ⟨_,h,e⟩ => (RAb.app_eq_iff (embed R) _ _).mp e ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem run_raw (hδ : 0 < δ) (x : R.W.disc U) (a : V ⟶ U) {B}
    {f : Op R (pad A) V .base .base} (g : Good B f) (k : r < B.slope.lo) :
    run f (𝟙 V) ((G R).res a (embed R x)) ∈ (target A δ r x).raw a := by
  have pos := B.slope.pos
  obtain ⟨ι,_,C,F,e,h⟩ := g.step.refine (δ:=min δ (B.slope.lo/200)) (by positivity)
  rw [e,run_sum,(embed R).natural]
  refine AddSubgroup.sum_mem _ (fun i _ => ?_)
  obtain ⟨good,sub,thin⟩ := h i
  have narrow : (C i).Narrow :=
    (C i).narrow_of_short ((thin.1.trans (min_le_right ..)).trans_lt (by linarith [sub.slope.1]))
  let t : Test R A V := ⟨_,narrow,F i,good⟩
  change run t.op _ _ ∈ _
  rw [← t.run_nom _ ((Z R .base).arrow_part _),run_arrow]
  exact mem_target.mpr (AddSubgroup.subset_closure
    ⟨t,thin.mono (min_le_left ..),k.le.trans sub.slope.1,rfl⟩)

theorem target_pass (hδ : 0 < δ) (x : R.W.disc U) :
    Pass (pad A) (target A δ r x) r (embed R x) := by
  have fit : through .base _ := (Z R .base).arrow_part x
  refine ⟨fit,fun a B f g k => Loc.pure (fun b => ?_)⟩
  rw [run_res _ _ _ ((fit.res a).area (.refl _ _)),← Pre.res_comp]
  simpa only [run_overMap,Category.id_comp,Category.comp_id] using! run_raw hδ x (b ≫ a) (g.res b) k

end Digit
open Digit

theorem recover_impl (R : Realization) [R.World] (A : Finset ℝ)
    {δ : ℝ} (hδ : 0 < δ) (m B : ℕ) :
    ∃ d : ℤ, d ≠ 0 ∧
      ∀ ⦃U : R.sat.C⦄ (x : Fin B → R.W.disc U),
        (∀ j, R.W.arch.ball m (R.W.incl (x j))) → ∀ j,
        Loc fun {V} (a : V ⟶ U) =>
          d • R.W.disc.res a (x j) ∈ AddSubgroup.closure
            { y | ∃ t : Test R A V, t.band.Thin δ ∧ 1/(m+1)^B ≤ t.band.slope.lo ∧
              t.nom (𝟙 V) (R.W.disc.res a (∑ k, ((m+1)^k.val) • x k)) = y } := by
  refine ⟨weight m B,weight_ne,fun U x h j => ?_⟩
  have k := accepted x h (target_pass (A:=A) hδ _) j
  refine Loc.mono k (fun a l => ?_)
  rw [Category.comp_id,(embed R).natural,R.W.disc.res_zsmul,mem_target] at l
  exact l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
