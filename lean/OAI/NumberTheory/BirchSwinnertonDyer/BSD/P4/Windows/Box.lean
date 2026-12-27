module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windows.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Linear
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.TowerFill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits CochainComplex HomologicalComplex Opposite
open BSD SharedCat
namespace BSD.P4.Windows

variable {P : Probe.{0}}
open FM Adic Subobject

variable {p : ℕ} {U D : CochainComplex P.RAb ℤ} {g : U ⟶ D}

def deep (p n : ℕ) (A : P.RAb) : Subobject A := kernelSubobject (Adic.mk (p^n) A)

variable {A B : P.RAb} {n m : ℕ}

lemma mem_deep (x : El A) :
    x ∈ deep p n A ↔ ∃ y, p^n • y = x := by simp [deep, ap_mk_iff]

lemma smul_deep (x : El A) : p^n • x ∈ deep p n A := (mem_deep _).mpr ⟨_,rfl⟩

lemma ap_deep (f : A ⟶ B) {x : El A} (h : x ∈ deep p n A) :
    ap f x ∈ deep p n B := by
  obtain ⟨y,rfl⟩ := (mem_deep _).mp h
  rw [map_nsmul]; exact smul_deep _

lemma deep_anti (h : m ≤ n) : deep p n A ≤ deep p m A := by
  refine FM.le_iff.mpr ?_
  intro x hx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y,rfl⟩ := (mem_deep _).mp hx
  rw [pow_add, mul_smul]; exact smul_deep _


lemma ascent (x : El A) : x ∈ deep p m A → p^n • x ∈ deep p (n+m) A := by
  rw [mem_deep, mem_deep, pow_add]
  rintro ⟨z,rfl⟩; exact ⟨_, mul_smul ..⟩

lemma descent (t : TF p A) (x : El A) : p^n • x ∈ deep p (n+m) A → x ∈ deep p m A := by
  rw [mem_deep, mem_deep, pow_add]
  rintro ⟨z,h⟩
  rw [mul_smul] at h
  exact ⟨_, (t.pow n).inj h⟩

private lemma compare (p n : ℕ) (A : P.RAb) :
    ∃ f : (deep p n A).quot ⟶ Red (p^n) A,
      (deep p n A).proj ≫ f = Adic.mk (p^n) A ∧ Mono f := by
  let k := Adic.mk (p^n) A
  let f := cokernel.desc (deep p n A).arrow k (by simp [deep,k])
  have e : (deep p n A).proj ≫ f = k := cokernel.π_desc ..
  refine ⟨f,e,?_⟩
  rw [FM.mono_iff_injective, injective_iff_map_eq_zero]
  intro x h
  obtain ⟨y,rfl⟩ := surjective_ap (deep p n A).proj x
  rw [← ap_comp,e] at h
  apply (ap_proj_eq_zero (S := deep p n A)).mpr
  simpa [deep,k] using h


private lemma deep_fill (h : Complete p A) : Fill (fun n ↦ deep p n A) := by
  choose f e mono using fun n ↦ compare p n A
  refine Fill.of_lift (fun _ _ ↦ deep_anti) ?_ ?_
  · intro Y x y w
    refine h.hom_ext fun i ↦ ?_
    rw [← e, ← Category.assoc, w, Category.assoc]
  · intro Y s hs
    have a {m n} (h : m ≤ n) :
        (s n ≫ f n) ≫ Red.restrict (pow_dvd_pow _ h) _ = s m ≫ f m := by
      have : quotStep (deep_anti h) ≫ f m = f n ≫ Red.restrict (pow_dvd_pow _ h) _ := by
        rw [← cancel_epi (deep p n A).proj, proj_quotStep_assoc, ← Category.assoc, e,e,
          Red.mk_restrict]
      rw [Category.assoc, ← this, ← Category.assoc, hs h]
    refine ⟨h.lift _ a, fun i ↦ ?_⟩
    rw [← cancel_mono (f i), Category.assoc, e, Complete.lift_mk]

namespace Rack

variable {G : ℕ → P.RAb} (R : Rack G A) {t s : ℕ}

def box (p n t : ℕ) : Subobject A :=
  (Finset.Iic t).inf fun b ↦ (deep p n _).pull (R.π b)

lemma mem {x : El A} :
    x ∈ R.box p n t ↔ ∀ b ≤ t, ap (R.π b) x ∈ deep p n _ := by
  simp [box, mem_finset_inf]


lemma antitone (h : m ≤ n) (w : s ≤ t) : R.box p n t ≤ R.box p m s := by
  rw [FM.le_iff]
  intro x hx
  exact R.mem.mpr fun b hb ↦ mem_of_le (deep_anti h) (R.mem.mp hx b (hb.trans w))

lemma fill (h : ∀ b, Complete p (G b)) (w : ℕ → ℕ) (hw : Monotone w) (hl : ∀ n, n ≤ w n) :
    Fill (fun n ↦ R.box p n (w n)) := by
  let V (b n) : Subobject (G b) := if b ≤ w n then deep p n _ else ⊤
  have : (fun n ↦ R.box p n (w n)) = (fun n ↦ ⨅ b, (V b n).pull (R.π b)) := by
    funext n
    apply le_antisymm
    · refine le_iInf fun b ↦ ?_
      by_cases u : b ≤ w n
      · rw [show V b n = deep p n _ from _root_.ite_eq_left u]
        exact Finset.inf_le (Finset.mem_Iic.mpr u)
      · simp [V,u]
    · refine Finset.le_inf fun b hb ↦ ?_
      exact iInf_le_of_le b (by rw [show V b n = deep p n _ from _root_.ite_eq_left (Finset.mem_Iic.mp hb)])
  rw [this]
  refine Fill.fan R.lim fun b ↦ (deep_fill (h b)).cofinal ?_ ?_ ?_
  · intro m n e
    unfold V; split_ifs with y z z
    · exact deep_anti e
    · exact le_top
    · exact (y (z.trans (hw e))).elim
    · exact le_rfl
  · intro j
    refine ⟨max b j, ?_⟩
    unfold V
    rw [_root_.ite_eq_left ((le_max_left ..).trans (hl _))]
    exact deep_anti (le_max_right ..)
  · intro i; exact ⟨i, by unfold V; split; exact le_rfl; exact le_top⟩


lemma small (h : ∀ b, elen (Red (p^n) (G b)) ≠ ⊤) :
    elen (R.box p n t).quot ≠ ⊤ := by
  rw [← edefect_top_left, box]
  have := edefect_finset_inf_le (Finset.Iic t) (fun _ ↦ ⊤)
    (fun b ↦ (deep p n _).pull (R.π b))
  rw [Finset.inf_top] at this
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr ?_) this
  intro b _
  rw [edefect_top_left]
  obtain ⟨_, _, _⟩ := compare p n (G b)
  rename_i f _ mf
  have := (MapsTo.pull (R.π b) (deep p n _)).mono_quot_iff.mpr rfl
  exact ne_top_of_le_ne_top (h b)
    (elen_le_of_mono ((MapsTo.pull (R.π b) (deep p n _)).quot ≫ f))

def lift (f : ∀ b, B ⟶ G b) : B ⟶ A := R.lim.lift (Fan.mk B f)

@[reassoc]
lemma lift_π (f : ∀ b, B ⟶ G b) (b) : R.lift f ≫ R.π b = f b :=
  R.lim.fac _ ⟨b⟩

lemma hom_ext {f g : B ⟶ A} (h : ∀ b, f ≫ R.π b = g ≫ R.π b) : f = g :=
  R.lim.hom_ext fun b ↦ h b.as

def one (b) := R.lift fun c ↦ if h : c=b then eqToHom (congrArg G h.symm) else 0


lemma patch (t : ℕ) (y : ∀ b, El (G b)) :
    ∃ x, ∀ b ≤ t, ap (R.π b) x = y b := by
  refine ⟨∑ c ∈ Finset.Iic t, ap (R.one c) (y c), fun b hb ↦ ?_⟩
  rw [map_sum, Finset.sum_eq_single_of_mem b (Finset.mem_Iic.mpr hb)]
  · rw [← ap_comp, one, lift_π]
    simp
  · intro c _ ne
    rw [← ap_comp, one, lift_π, _root_.dite_eq_right (Ne.symm ne), ap_zero]

def Tail (t : ℕ) (x : El A) : Prop := ∀ b ≤ t, ap (R.π b) x = 0

lemma tail_mem {x : El A} (hx : R.Tail t x) : x ∈ R.box p n t :=
  R.mem.mpr fun b hb ↦ by rw [hx b hb]; exact zero_mem _

lemma split {x : El A} (hx : x ∈ R.box p n t) :
    ∃ y z, R.Tail t z ∧ x = p^n • y + z := by
  have : ∀ b, ∃ c, b ≤ t → p^n • c = ap (R.π b) x := by
    intro b
    by_cases e : b ≤ t
    · obtain ⟨c,hc⟩ := (mem_deep _).mp (R.mem.mp hx b e)
      exact ⟨c,fun _ ↦ hc⟩
    · exact ⟨0,fun h ↦ (e h).elim⟩
  choose c hc using this
  obtain ⟨y,hy⟩ := R.patch t c
  refine ⟨y,x-p^n • y,fun b hb ↦ ?_, by abel⟩
  rw [map_sub,map_nsmul,hy b hb,hc b hb,sub_self]


lemma paid (x : El A) : p^n • x ∈ R.box p n t :=
  R.mem.mpr fun _ _ ↦ by rw [map_nsmul]; exact smul_deep _

lemma insert (h : ∀ b, TF p (G b)) (x : El A) :
    p^n • x ∈ R.box p (n+m) t ↔ x ∈ R.box p m t := by
  simp only [R.mem,map_nsmul]
  exact forall_congr' fun b ↦ forall_congr' fun _ ↦ ⟨descent (h b) _, ascent _⟩

end Rack
namespace Frame

variable (F : Frame p g)

abbrev box (n J : ℕ) (i) := (F.wet i).box p n J

abbrev bridge (n : ℕ) (i) := (F.box n (F.width n) i).pull (g.f i)

lemma wet_fill (i) : Fill (fun n ↦ F.box n (F.width n) i) :=
  (F.wet i).fill (F.complete i) F.width F.mono F.wide

lemma heat (i b) (x : El (U.X i)) :
    ap ((F.wet i).π b) (ap (g.f i) x) = p^b • ap ((F.dry i).π b) x := by
  rw [← ap_comp,F.gain,ap_nsmul₀]

lemma bridge_fill (i) : Fill (fun n ↦ F.bridge n i) := by
  refine ((F.dry i).fill (F.complete i) F.width F.mono F.wide).cofinal ?_ ?_ ?_
  · exact fun _ _ h ↦ pull_mono _ ((F.wet_fill i).anti h)
  · intro n
    refine ⟨F.width n + n, FM.le_iff.mpr ?_⟩
    intro x hx
    rw [bridge, mem_pull] at hx
    apply (F.dry i).mem.mpr
    intro b hb
    have := (F.wet i).mem.mp hx b (hb.trans ((Nat.le_add_right ..).trans (F.wide _)))
    rw [F.heat] at this
    exact descent (F.tf i b) _ (mem_of_le (deep_anti (Nat.add_le_add_right hb n)) this)
  · intro n
    refine ⟨n, FM.le_iff.mpr ?_⟩
    intro x hx
    rw [bridge, mem_pull]
    apply (F.wet i).mem.mpr
    intro b hb
    rw [F.heat]
    exact mem_of_le (deep_anti (Nat.le_add_left n b)) (ascent _ ((F.dry i).mem.mp hx b hb))


end Frame
end BSD.P4.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
