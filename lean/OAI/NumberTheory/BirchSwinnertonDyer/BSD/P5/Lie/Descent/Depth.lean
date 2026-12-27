module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Wires
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.CapacityPi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties

/-!

# Chart reductions, entropy and lattice purity

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat
open scoped ENNReal

variable (r : Realization) (p : Nat.Primes) (i : Type)

abbrev chartObj := (r.W.unit p).vec i
abbrev redObj (n : ℕ) := (Adic.Red (p.val ^ n) r.W.disc).vec i

def chartIn : chartObj r p i ⟶ A r p i := vecMap i (r.W.unitι p)
def put : D r i ⟶ chartObj r p i := vecMap i (Adic.ι p.val r.W.disc)
def red (n : ℕ) : chartObj r p i ⟶ redObj r p i n :=
  vecMap i (Adic.Hat.π p.val r.W.disc n)

instance : Mono (chartIn r p i) := by unfold chartIn; infer_instance
instance [Finite i] (n : ℕ) : Epi (red r p i n) := by unfold red; infer_instance

lemma into_ad : into r i ≫ ad r p i = put r p i ≫ chartIn r p i :=
  congrArg (vecMap i) (r.W.ι_toAdic p)

lemma put_red (n) :
    put r p i ≫ red r p i n = vecMap i (Adic.mk _ _) :=
  congrArg (vecMap i) (Adic.Hat.ι_π ..)

def depth (n : ℕ) := Part.image ⊤ (p.val ^ n • chartIn r p i)

lemma depth_group (n) : (depth r p i n).IsGroup :=
  Part.IsGroup.top.image _

lemma p_inj {U : r.sat.C} (n : ℕ) :
    Function.Injective (fun x : A r p i U => p.val ^ n • x) := by
  have : IsIso (p.val ^ n • 𝟙 (r.W.adic p)) :=
    (Frac.isLocal_obj _ _).isIso_block 0 n
  intro x y h
  exact funext fun a => injective (p.val ^ n • 𝟙 _) (congrFun h a)

variable {r p i} {U : r.sat.C} {x : A r p i U}

lemma depth_iff (n) :
    depth r p i n x ↔ ∃ y, p.val ^ n • chartIn r p i y = x := by
  have : Mono (p.val ^ n • chartIn r p i) :=
    (mono_iff _).mpr (fun _ _ _ h => injective _ (p_inj r p i n h))
  simp [depth, Part.image_apply_of_mono]

lemma depth_chart_iff (n) (y : chartObj r p i U) :
    depth r p i n (chartIn r p i y) ↔ ∃ z, p.val ^ n • z = y := by
  simp_rw [depth_iff, ← PreAb.Hom.app_nsmul]
  exact exists_congr fun _ => (injective _).eq_iff

lemma chart_depth (y : chartObj r p i U) : depth r p i 0 (chartIn r p i y) := by
  simp [depth_chart_iff]

lemma box_depth {y : Q r i U} (h : box r i y) : depth r p i 0 (ad r p i y) := by
  obtain ⟨v,rfl⟩ := (box_iff _).mp h
  rw [← RAb.comp_apply,into_ad,RAb.comp_apply]
  exact chart_depth _

lemma depth_add (m n : ℕ) :
    depth r p i (m+n) (p.val ^ m • x) ↔ depth r p i n x := by
  simp_rw [depth_iff,pow_add,mul_smul]
  exact exists_congr fun _ => (p_inj ..).eq_iff

lemma depth_anti : Antitone (depth r p i) := by
  intro m n mn U x h
  obtain ⟨y,rfl⟩ := (depth_iff _).mp h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le mn
  exact (depth_iff _).mpr ⟨p.val ^ k • y, by rw [pow_add,mul_smul,PreAb.Hom.app_nsmul]⟩


lemma mk_red_iff {X : r.sat.RAb} {n : ℕ} (h : Adic.TF n X) (v : X.vec i U) :
    vecMap i (Adic.mk n X) v = 0 ↔ ∃ z, n • z = v := by
  have := h.mono
  have t (x : X U) : Adic.mk n X x = 0 ↔ ∃ y, n • y = x :=
    exact_mono_eq_zero_iff (ShortComplex.exact_cokernel (n • 𝟙 X)) x
  constructor
  · intro e
    choose z hz using fun a => (t (v a)).mp (congrFun e a)
    exact ⟨z, funext hz⟩
  · rintro ⟨z,rfl⟩
    exact funext fun a => (t _).mpr ⟨z a,rfl⟩

lemma depth_chart_red (n : ℕ) (y : chartObj r p i U) :
    depth r p i n (chartIn r p i y) ↔ red r p i n y = 0 := by
  rw [depth_chart_iff,
    ← mk_red_iff (r.W.tf_unit p _ (pow_pos p.2.pos n)) y]
  rw [red, ← Adic.Hat.mk_redIso,vecMap_comp,RAb.comp_apply]
  rw [← (injective (vecMap i (Adic.Hat.redIso _ _ n).hom)).eq_iff, PreAb.Hom.app_zero]

lemma depth_box {y : Q r i U} {n} (hy : box r i y)
    (hd : depth r p i n (ad r p i y)) :
    ∃ z : Q r i U, box r i z ∧ p.val ^ n • z = y := by
  obtain ⟨v,rfl⟩ := (box_iff _).mp hy
  rw [← RAb.comp_apply,into_ad,RAb.comp_apply,depth_chart_red,← RAb.comp_apply,put_red,
    mk_red_iff (r.W.tf_disc _ (pow_pos p.2.pos n))] at hd
  obtain ⟨z,rfl⟩ := hd
  exact ⟨_,box_into z,(PreAb.Hom.app_nsmul ..).symm⟩

lemma sep (h : ∀ n, depth r p i n x) : x = 0 := by
  obtain ⟨y,e⟩ := (depth_iff _).mp (h 0)
  rw [pow_zero, one_smul] at e
  subst x
  suffices y = 0 by simp [this]
  funext a
  apply RAb.limit_ext (F := Adic.tower p.val r.W.disc)
  intro j
  change _ = Adic.Hat.π p.val r.W.disc j.unop 0
  rw [PreAb.Hom.app_zero]
  exact congrFun ((depth_chart_red j.unop y).mp (h _)) a

lemma depth_zero : depth r p i 0 = Part.image ⊤ (chartIn r p i) := by
  rw [depth,pow_zero, one_smul]

lemma h_depth [Fintype i] (n : ℕ) :
    h (depth r p i 0) (depth r p i n) =
      ENNReal.ofReal (Fintype.card i * (n * Real.log p.val)) := by
  have e : (depth r p i n).preimage (chartIn r p i) = Part.preimage ⊥ (red r p i n) := by
    ext
    exact depth_chart_red ..
  rw [depth_zero,h_image,e,← h_image, Part.image_top]
  change (RAb.pi _).entropy = _
  rw [entropy_pi_finite]
  simp [r.W.entropy_red _ (pow_pos p.2.pos n),r.W_dim,Real.log_pow,
    ENNReal.ofReal_mul (Nat.cast_nonneg _)]

lemma h_depth_slice (m n : ℕ) :
    h (depth r p i m) (depth r p i (m+n)) = h (depth r p i 0) (depth r p i n) := by
  let f := p.val ^ m • 𝟙 (A r p i)
  have e : depth r p i m = (depth r p i 0).image f := by
    rw [depth_zero, ← Part.image_comp]
    simp [f,depth]
  have k : (depth r p i (m+n)).preimage f = depth r p i n := by
    ext
    exact depth_add ..
  rw [e,h_image,k]

lemma vfin_depth {j : Type} [Finite j] {m : Matrix i j (r.F p)}
    (h : ∀ a b, m a b ∈ r.fi p) {n} {y : A r p j U}
    (hy : depth r p j n y) : depth r p i n (vfin m y) := by
  let s : Matrix i j (End (r.W.unit p)) := Matrix.of fun a b => r.fci p ⟨_, h a b⟩
  have sq : vecMat s ≫ chartIn r p i = chartIn r p j ≫ vfin m :=
    vecMat_vecMap _ (fun a b => (r.unitι_fc p ⟨_,h a b⟩).symm)
  obtain ⟨y,rfl⟩ := (depth_iff _).mp hy
  exact (depth_iff _).mpr ⟨vecMat s y,by rw [PreAb.Hom.app_nsmul,← RAb.comp_apply,sq]; rfl⟩

lemma ad_dense [Finite i] (n : ℕ) :
    depth r p i 0 ≤ ((box r i).image (ad r p i)) + depth r p i n := by
  intro U x hx
  rw [Part.add_apply]
  obtain ⟨y,e⟩ := (depth_iff _).mp hx
  rw [pow_zero,one_smul] at e
  subst x
  have hg : Epi (put r p i ≫ red r p i n) := by rw [put_red]; infer_instance
  refine ((epi_iff _).mp hg (red r p i n y)).mono ?_
  rintro V a ⟨v,hv⟩
  rw [RAb.comp_apply,PreAb.Hom.natural] at hv
  refine ⟨_, chartIn r p i ((chartObj r p i).res a y - put r p i v),
    Part.mem_image _ (box_into v), ?_, ?_⟩
  · rw [depth_chart_red,PreAb.Hom.app_sub,hv,sub_self]
  · rw [← RAb.comp_apply,into_ad,RAb.comp_apply,PreAb.Hom.natural,
      ← PreAb.Hom.app_add,add_sub_cancel]

lemma box_of_local [Finite i] {x : Q r i U}
    (h : ∀ p, depth r p i 0 (ad r p i x)) : box r i x := by
  refine (box r i).of_loc ((loc_box x).mono ?_)
  rintro V a ⟨d,hd,m⟩
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases e : d = 1
    · rwa [e,one_nsmul] at m
    obtain ⟨ℓ,hℓ,k,rfl⟩ := Nat.exists_prime_and_dvd e
    let p : Nat.Primes := ⟨ℓ,hℓ⟩
    let z := k • (Q r i).res a x
    suffices g : box r i z from ih k (by nlinarith [hℓ.two_le]) (Nat.pos_of_mul_pos_left hd) g
    have mz : box r i (p.val ^ 1 • z) := by
      rw [mul_smul] at m
      rw [pow_one]
      exact m
    have t : depth r p i 0 (ad r p i z) := by
      unfold z
      rw [PreAb.Hom.app_nsmul,← PreAb.Hom.natural]
      exact ((depth_group ..).subgroup _).nsmul_mem ((depth r p i 0).res a (h p)) k
    have w : depth r p i 1 (ad r p i (p.val ^ 1 • z)) := by
      rw [PreAb.Hom.app_nsmul]
      exact (depth_add 1 0).mpr t
    obtain ⟨b,hb,e⟩ := depth_box mz w
    have bz : b = z := injective (ad r p i)
      (p_inj r p i 1 (by beta_reduce; rw [← PreAb.Hom.app_nsmul,← PreAb.Hom.app_nsmul,e]))
    exact bz ▸ hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
