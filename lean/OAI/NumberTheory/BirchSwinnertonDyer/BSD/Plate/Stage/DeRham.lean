module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre.Global

/-! # The sheaf of smooth forms -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (M : Stage X) (N : Stage Y) (P : Stage Z)

/-- Presentation of smooth de Rham complex. -/
@[instance_reducible]
def pre : Pre X M.Form where
  Good := M.Good
  Null a x := M.Agree x a 0
  part i := (M.part i).toAddMonoidHom
  d := M.d.toAddMonoidHom
  good_eventually := Good.eventually
  good_add := Good.add
  good_neg := Good.neg
  good_part := Good.part
  good_d := Good.d
  null_zero _ := Agree.refl _
  null_eventually := Agree.eventually
  null_add h k := by simpa using h.add k
  null_neg h := by simpa using h.neg
  null_part h i := by simpa using h.part i
  null_d h := by simpa using h.d
  good_of_null h := M.good_zero.congr h.symm
  part_part i j a := by by_cases e : i = j <;> simpa [e] using M.total.part_part i j a
  d_part := M.d_part
  d_d := Good.agree_d_d
  sum_part {a _} _ := by
    obtain ⟨s,e⟩ := M.total.fin a
    exact ⟨s,Agree.sub_zero_iff.mpr (by simpa [e] using (Agree.refl a))⟩
  bdd := ⟨0,fun _ hi _ => by simp [M.total.nonneg hi, Agree]⟩

lemma pre_good {a x} : M.pre.Good a x ↔ M.Good a x := .rfl
lemma pre_null {a x} : M.pre.Null a x ↔ M.Agree x a 0 := .rfl
lemma pre_rel {x a b} : M.pre.Rel x a b ↔ M.Agree x a b := Agree.sub_zero_iff
lemma pre_part (i a) : M.pre.part i a = M.part i a := rfl
lemma pre_d (a) : M.pre.d a = M.d a := rfl
lemma pre_deg {i a} : M.pre.Deg i a ↔ M.Deg i a := .rfl
lemma pre_small (a) : M.pre.Small a := M.total.fin a

lemma pre_reading : M.pre.Reading id (M := fun x => Blade (M.Tx x)) id :=
  M.pre.reading_pi fun _ _ => .rfl

lemma pre_glues : M.pre.Glues := M.pre_reading.glues

instance : M.pre.Linear ℂ where
  good_smul := Good.smul
  null_smul h z := by rw [pre_null]; simpa using Agree.smul h z
  part_smul z i a := map_smul (M.part i) z a
  d_smul _ z := by rw [pre_d,pre_d,map_smul]

/-- Smooth de Rham sheaf. -/
abbrev deRham := M.pre.sheaf

abbrev germ (x : X) (a : M.Form) : M.deRham.stalk x := M.pre.germ x a

lemma deRham_ge : M.deRham.GE 0 :=
  fun _ _ hi => M.pre.vanishes_stalk.mpr fun _ _ => by
    rw [pre_part,M.total.nonneg hi]
    exact Pre.null_zero ..

lemma deRham_le {i : ℤ} (h : ∀ x, (M.dim x : ℤ) ≤ i) : M.deRham.LE i :=
  fun _ _ hi => M.pre.vanishes_stalk.mpr fun _ _ => by
    rw [pre_part,M.part_eq_zero_of_lt (fun x => (h x).trans_lt hi)]
    exact Pre.null_zero ..

variable {x : X} {i : ℤ} {a b : M.Form}

lemma germ_eq_zero (ha : M.Good a x) : M.germ x a = 0 ↔ M.Agree x a 0 :=
  M.pre.germ_eq_zero ha

lemma germ_eq (ha : M.Good a x) (hb : M.Good b x) :
    M.germ x a = M.germ x b ↔ M.Agree x a b :=
  (M.pre.germ_eq ha hb).trans M.pre_rel

lemma exists_germ (z : M.deRham.stalk x) :
    ∃ a, M.Good a x ∧ M.germ x a = z :=
  M.pre.exists_germ z

lemma exists_germ_deg {z : M.deRham.stalk x} (h : (M.deRham.stalk x).Deg i z) :
    ∃ a, M.Good a x ∧ M.Deg i a ∧ M.germ x a = z :=
  M.pre.exists_germ_deg h

lemma part_germ (ha : M.Good a x) (i) :
    (M.deRham.stalk x).part i (M.germ x a) = M.germ x (M.part i a) :=
  M.pre.part_germ ha i

lemma d_germ (ha : M.Good a x) :
    (M.deRham.stalk x).d (M.germ x a) = M.germ x (M.d a) :=
  M.pre.d_germ ha

section
variable {M}

lemma Agree.germ (e : M.Agree x a b) : M.germ x a = M.germ x b := (M.pre_rel.mpr e).germ

lemma Good.germ (ha : M.Good a x) : M.deRham.Good x (fun y => M.germ y a) :=
  M.pre.good_germ ha

lemma Deg.germ (da : M.Deg i a) (x) : (M.deRham.stalk x).Deg i (M.germ x a) :=
  M.pre.deg_germ da x

end

lemma deg_germ_iff (ha : M.Good a x) :
    (M.deRham.stalk x).Deg i (M.germ x a) ↔ M.Agree x (M.part i a) a :=
  (M.pre.deg_germ_iff ha).trans M.pre_rel

lemma cycle_germ (ha : M.Good a x) :
    (M.deRham.stalk x).Cycle (M.germ x a) ↔ M.Agree x (M.d a) 0 :=
  M.pre.cycle_germ ha

lemma pre_mul : M.pre.IsPair M.pre M.pre (· * ·) where
  good _ _ _ := Good.mul
  add_left _ _ _ _ _ _ _ := by rw [add_mul]
  add_right _ _ _ _ _ _ _ := by rw [mul_add]
  nul_left _ _ _ ha _ := by
    rw [pre_null] at ha ⊢
    simpa using ha.mul (Agree.refl _)
  nul_right _ _ _ _ hb := by
    rw [pre_null] at hb ⊢
    simpa using (Agree.refl _).mul hb
  deg _ _ _ _ _ _ _ da db := by rw [pre_part,M.total.mul_grade da db]
  d _ i a b ha hb da := by
    rw [← M.odd_tw da]
    exact M.pre_rel.mpr (Good.agree_d_mul ha hb)

/-- Cup pairing. -/
def deRhamCup : M.deRham.Pair M.deRham M.deRham :=
  M.pre_mul.pair

lemma deRhamCup_germ (ha : M.Good a x) (hb : M.Good b x) :
    M.deRhamCup x (M.germ x a) (M.germ x b) = M.germ x (a*b) :=
  M.pre_mul.pair_germ ha hb

lemma deRhamCup_bilinear : M.deRhamCup.Bilinear ℂ :=
  M.pre_mul.pair_bilinear (by intros; rw [smul_mul_assoc]) (by intros; rw [mul_smul_comm])

lemma deRhamCup_assoc (x a b c) :
    M.deRhamCup x (M.deRhamCup x a b) c = M.deRhamCup x a (M.deRhamCup x b c) := by
  obtain ⟨u,hu,rfl⟩ := M.exists_germ a
  obtain ⟨v,hv,rfl⟩ := M.exists_germ b
  obtain ⟨w,hw,rfl⟩ := M.exists_germ c
  rw [deRhamCup_germ _ hu hv,deRhamCup_germ _ hv hw,
      deRhamCup_germ _ (hu.mul hv) hw,deRhamCup_germ _ hu (hv.mul hw),mul_assoc]

lemma deRhamCup_one_left (x a) : M.deRhamCup x (M.germ x 1) a = a := by
  obtain ⟨u,hu,rfl⟩ := M.exists_germ a
  rw [deRhamCup_germ _ M.good_one hu, one_mul]

lemma deRhamCup_one_right (x a) : M.deRhamCup x a (M.germ x 1) = a := by
  obtain ⟨u,hu,rfl⟩ := M.exists_germ a
  rw [deRhamCup_germ _ hu M.good_one, mul_one]

lemma deRhamCup_comm {j : ℤ} {a b} (ha : (M.deRham.stalk x).Deg i a)
    (hb : (M.deRham.stalk x).Deg j b) :
    M.deRhamCup x a b = tw (i*j) (M.deRhamCup x b a) := by
  obtain ⟨u,hu,du,rfl⟩ := M.exists_germ_deg ha
  obtain ⟨v,hv,dv,rfl⟩ := M.exists_germ_deg hb
  rw [deRhamCup_germ _ hu hv,deRhamCup_germ _ hv hu,M.mul_tw_comm du dv]
  exact M.pre.germ_tw ..

lemma pre_bar : M.pre.IsMap (.id X) M.pre 0 M.bar :=
  .mk₀ (fun _ _ => Good.bar)
    (fun _ _ ha => M.pre_null.mpr (by simpa using (M.pre_null.mp ha).bar))
    (map_add _) (fun _ _ => M.bar_part ..)
    (by intros; rw [pre_d,M.d_bar,pre_d])

def deRhamBar : M.deRham.Hom M.deRham := M.pre_bar.map

lemma deRhamBar_germ (ha : M.Good a x) :
    M.deRhamBar x (M.germ x a) = M.germ x (M.bar a) :=
  M.pre_bar.map_germ x ha

lemma deRhamBar_semilinear : M.deRhamBar.Semilinear (starRingEnd ℂ) :=
  M.pre_bar.map_semilinear (by intros; rw [M.bar_smul])

lemma deRhamBar_involutive (x a) : M.deRhamBar x (M.deRhamBar x a) = a := by
  obtain ⟨u,hu,rfl⟩ := M.exists_germ a
  rw [deRhamBar_germ _ hu, deRhamBar_germ _ hu.bar, bar_bar]

lemma deRhamBar_cup (x a b) :
    M.deRhamBar x (M.deRhamCup x a b) =
    M.deRhamCup x (M.deRhamBar x a) (M.deRhamBar x b) := by
  obtain ⟨u,hu,rfl⟩ := M.exists_germ a
  obtain ⟨v,hv,rfl⟩ := M.exists_germ b
  rw [deRhamCup_germ _ hu hv, deRhamBar_germ _ (hu.mul hv),
      deRhamBar_germ _ hu, deRhamBar_germ _ hv, deRhamCup_germ _ hu.bar hv.bar, map_mul]

variable {f : X → Y} {p : Y → Z}

variable {M N} in
abbrev Smooth.cmap (hf : M.Smooth N f) : CMap X Y := ⟨f,hf.continuous⟩

lemma pre_pull (hf : M.Smooth N f) : N.pre.IsMap hf.cmap M.pre 0 (M.pull N f) :=
  .mk₀ (fun x _ ha => Good.pull ha (hf x))
    (fun x _ ha => M.pre_null.mpr (by simpa using (N.pre_null.mp ha).pull (hf x)))
    (map_add _) (fun _ _ => M.pull_part ..)
    (fun x _ ha => M.pre_rel.mpr (Good.agree_d_pull ha (hf x)))

def deRhamPull (hf : M.Smooth N f) : N.deRham.Map hf.cmap M.deRham :=
  (M.pre_pull N hf).map

lemma deRhamPull_germ (hf : M.Smooth N f) {a} (ha : N.Good a (f x)) :
    M.deRhamPull N hf x (N.germ (f x) a) = M.germ x (M.pull N f a) :=
  (M.pre_pull N hf).map_germ x ha

lemma deRhamPull_linear (hf : M.Smooth N f) : (M.deRhamPull N hf).Linear ℂ :=
  (M.pre_pull N hf).map_linear (by intros; rw [map_smul])

lemma deRhamPull_id : M.deRhamPull M M.smooth_id = M.deRham.id := by
  refine Pre.map_ext fun x a ha => ?_
  change M.deRhamPull M M.smooth_id x (M.germ x a) = M.germ x a
  rw [M.deRhamPull_germ M M.smooth_id ha,pull_id]

lemma deRhamPull_comp (hf : M.Smooth N f) (hp : N.Smooth P p) :
    M.deRhamPull P (hf.trans hp) = (M.deRhamPull N hf).comp (N.deRhamPull P hp) := by
  ext x a
  obtain ⟨c,hc,rfl⟩ := P.exists_germ a
  change P.Good c (p (f x)) at hc
  change M.deRhamPull P (hf.trans hp) x (P.germ (p (f x)) c) =
    M.deRhamPull N hf x (N.deRhamPull P hp (f x) (P.germ (p (f x)) c))
  rw [M.deRhamPull_germ P (hf.trans hp) hc, N.deRhamPull_germ P hp hc,
      M.deRhamPull_germ N hf (hc.pull (hp _)), hf.pull_pull hp]

section
variable (hf : M.Smooth N f)

lemma deRhamPull_cup (x a b) :
    M.deRhamPull N hf x (N.deRhamCup (f x) a b) =
    M.deRhamCup x (M.deRhamPull N hf x a) (M.deRhamPull N hf x b) := by
  obtain ⟨u,hu,rfl⟩ := N.exists_germ a
  obtain ⟨v,hv,rfl⟩ := N.exists_germ b
  rw [N.deRhamCup_germ hu hv, M.deRhamPull_germ N hf (hu.mul hv),
      M.deRhamPull_germ N hf hu, M.deRhamPull_germ N hf hv,
      M.deRhamCup_germ (hu.pull (hf x)) (hv.pull (hf x)), map_mul]

lemma deRhamPull_bar (x a) :
    M.deRhamPull N hf x (N.deRhamBar (f x) a) =
    M.deRhamBar x (M.deRhamPull N hf x a) := by
  obtain ⟨u,hu,rfl⟩ := N.exists_germ a
  change N.Good u (f x) at hu
  rw [N.deRhamBar_germ hu, M.deRhamPull_germ N hf hu.bar,
      M.deRhamPull_germ N hf hu, M.deRhamBar_germ (hu.pull (hf x)), pull_bar]

lemma deRhamPull_bijective {g} (h : M.LocalIso N f g x) :
    Function.Bijective (M.deRhamPull N hf x) := by
  constructor
  · apply (M.pre_pull N hf).map_injective x
    intro a _ k
    rw [pre_null,h.agree_iff,map_zero]
    exact k
  · apply (M.pre_pull N hf).map_surjective x
    intro a ha
    exact ⟨_,h.good_inv_iff.mpr ha,M.pre_rel.mpr (h.agree_left a)⟩

end

/-- Comparison of smooth forms with global sections of the sheaf. -/
def dRToΓ : M.dR.Hom M.deRham.Γ :=
  Sheaf.Γ.lift (fun x => DG.Hom.mkZero
    (.mk' (fun a => M.germ x a.val) fun a b => M.pre.germ_add (M.dR_good a x) (M.dR_good b x))
    (.of_part fun i a => M.part_germ (M.dR_good a x) i)
    (fun a => M.d_germ (M.dR_good a x)))
  (fun a x => (M.dR_good a x).germ)

@[simp] lemma dRToΓ_apply (a x) : M.dRToΓ a x = M.germ x a.val := rfl

lemma dRToΓ_linear : M.dRToΓ.Linear ℂ :=
  fun z a => Sheaf.Γ.ext fun x => M.pre.germ_smul (M.dR_good a x) z

lemma dRToΓ_bijective : Function.Bijective M.dRToΓ := by
  constructor
  · intro a b e
    refine M.dR_ext (funext fun x => ?_)
    exact ((M.germ_eq (M.dR_good a x) (M.dR_good b x)).mp (DFunLike.congr_fun e x)).eq
  · intro s
    obtain ⟨a,_,h⟩ := M.pre_glues.global s
    exact ⟨⟨a,fun x => (h x).1⟩,Sheaf.Γ.ext fun x => (h x).2⟩

lemma dRToΓ_cup (a b) :
    M.dRToΓ (a*b) = M.deRhamCup.Γ (M.dRToΓ a) (M.dRToΓ b) :=
  Sheaf.Γ.ext fun x => (M.deRhamCup_germ (M.dR_good a x) (M.dR_good b x)).symm

lemma dRToΓ_pull (hf : M.Smooth N f) (a) :
    M.dRToΓ (M.dRPull N hf a) = (M.deRhamPull N hf).Γ (N.dRToΓ a) :=
  Sheaf.Γ.ext fun x => (M.deRhamPull_germ N hf (N.dR_good a (f x))).symm

lemma dRToΓ_bar (a) :
    M.dRToΓ (M.dRBar a) = M.deRhamBar.Γ (M.dRToΓ a) :=
  Sheaf.Γ.ext fun x => (M.deRhamBar_germ (M.dR_good a x)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
