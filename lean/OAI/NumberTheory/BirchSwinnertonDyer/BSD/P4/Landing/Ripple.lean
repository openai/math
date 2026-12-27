module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot.SlotLemmas
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Reading on all stages
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat FM Local
open Subobject

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
variable {p : Nat.Primes} {G H H' R R' R'' : C}
variable {A : Slot p H} {A' : Slot p H'} {g : G ⟶ H}

open Filter

/-- A compatible reading on the cutoff stages of a slot. -/
structure Ripple (A : Slot p H) (R : C) where
  app (s : ℝ) : (A.U s 0 : C) ⟶ R
  natural {s t : ℝ} (h : s ≤ t) : ofLE _ _ (A.mono h 0) ≫ app t = app s

namespace Ripple

attribute [reassoc] natural

@[ext] lemma ext {x y : Ripple A R} (h : ∀ s, x.app s = y.app s) : x = y := by
  cases x; cases y; congr; exact funext h

instance : Zero (Ripple A R) :=
  ⟨⟨fun _ => 0, fun _ => comp_zero⟩⟩

variable (x y : Ripple A R)

instance : Add (Ripple A R) where
  add x y := {
    app := fun s => x.app s + y.app s
    natural := by
      intro s t h
      rw [Preadditive.comp_add, natural _ h, natural _ h]
  }

instance : Neg (Ripple A R) where
  neg x := {
    app := fun s => -(x.app s)
    natural := by intro s t h; rw [Preadditive.comp_neg, natural _ h]
  }

@[simp] lemma zero_app (s : ℝ) : (0 : Ripple A R).app s = 0 := rfl
@[simp] lemma add_app (s : ℝ) : (x+y).app s = x.app s + y.app s := rfl
@[simp] lemma neg_app (s : ℝ) : (-x).app s = -(x.app s) := rfl

instance : AddCommGroup (Ripple A R) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := ext fun _ => by simp [add_assoc]
  zero_add x := ext fun _ => by simp
  add_zero x := ext fun _ => by simp
  neg_add_cancel x := ext fun _ => by simp
  add_comm x y := ext fun _ => by simp [add_comm]

def ev (A : Slot p H) (R : C) (s : ℝ) :
    Ripple A R →+ ((A.U s 0 : C) ⟶ R) :=
  ⟨⟨fun x => x.app s, rfl⟩, fun _ _ => rfl⟩

@[simp] lemma sub_app (s : ℝ) : (x-y).app s = x.app s - y.app s :=
  map_sub (ev A R s) _ _

@[simp] lemma sum_app {ι : Type*} (x : ι → Ripple A R) (I : Finset ι) (s : ℝ) :
    (∑ i ∈ I, x i).app s = ∑ i ∈ I, (x i).app s :=
  map_sum (ev A R s) x I

def post (q : R ⟶ R') : Ripple A R' where
  app s := x.app s ≫ q
  natural h := x.natural_assoc h q

@[simp] lemma post_app (q : R ⟶ R') (s : ℝ) :
    (x.post q).app s = x.app s ≫ q := rfl

lemma post_post (q : R ⟶ R') (v : R' ⟶ R'') :
    (x.post q).post v = x.post (q ≫ v) := ext fun _ => assoc ..

def Paths (A : Slot p H) (A' : Slot p H') (f : H ⟶ H') : Prop :=
  ∀ s, ∃ t, MapsTo f (A.U s 0) (A'.U t 0)

lemma paths {f : H ⟶ H'} (h : ∀ s, MapsTo f (A.U s 0) (A'.U s 0)) :
    Paths A A' f :=
  fun s => ⟨_, h s⟩

variable {f : H' ⟶ H}

def pre (p : Paths A' A f) : Ripple A' R where
  app s := ((p s).choose_spec).restrict ≫ x.app _
  natural := by
    intro s t h
    rw [← x.natural (le_max_left (p t).choose (p s).choose),
      ← x.natural (le_max_right (p t).choose (p s).choose)]
    rw [← assoc, ← assoc, ← assoc]
    congr 1
    rw [← cancel_mono (_ : Subobject H).arrow]
    simp

lemma pre_app (p : Paths A' A f) {s t : ℝ}
    (h : MapsTo f (A'.U s 0) (A.U t 0)) :
    (x.pre p).app s = h.restrict ≫ x.app t := by
  change _ ≫ x.app (p s).choose = _
  conv_rhs => rw [← x.natural (le_max_right (p s).choose t)]
  rw [← x.natural (le_max_left _ t), ← assoc, ← assoc]
  congr 1
  rw [← cancel_mono (_ : Subobject H).arrow]
  simp

lemma post_pre (p : Paths A' A f) (q : R ⟶ R') :
    (x.post q).pre p = (x.pre p).post q :=
  ext fun _ => (assoc ..).symm

section

variable (P : Patch A g)

private lemma epi {r s : ℝ} (hr : r ≤ s) :
    Epi (biprod.desc (P.loc s) (ofLE _ _ (A.mono hr 0))) := by
  rw [← image_eq_top_iff, eq_top_iff, ← P.dense_loc s r 0 (A.mono hr 0)]
  apply sup_le
  · conv_lhs => rw [← biprod.inl_desc (P.loc s) (ofLE _ _ (A.mono hr 0)), image_comp]
    exact push_le_image ..
  · have i : (A.U r 0).pull (A.U s 0).arrow =
        imageSubobject (ofLE _ _ (A.mono hr 0)) := by
      apply push_injective (A.U s 0).arrow
      rw [push_pull, imageSubobject_mono, mk_arrow,
        inf_eq_right.mpr (A.mono hr 0), ← image_comp,
        ofLE_arrow, imageSubobject_mono, mk_arrow]
    rw [i]
    conv_lhs => rw [← biprod.inr_desc (P.loc s) (ofLE _ _ (A.mono hr 0)), image_comp]
    exact push_le_image ..

lemma span (s r : ℝ) (hr : r ≤ s) (z) :
    ∃ y w, ap (P.loc s) y + ap (ofLE _ _ (A.mono hr 0)) w = z := by
  obtain ⟨t, ht⟩ := (FM.epi_iff_surjective _).mp (epi P hr) z
  rw [ap_biprod_desc] at ht
  exact ⟨_, _, ht⟩

variable {x}

def Dies (x : Ripple A R) : Prop := ∀ᶠ s in atBot, x.app s = 0

/-- Range via a patch. -/
lemma Dies.range (d : x.Dies) (s : ℝ) :
    imageSubobject (P.loc s ≫ x.app s) = imageSubobject (x.app s) := by
  obtain ⟨r, hr, h⟩ := ((eventually_le_atBot s).and d).exists
  rw [FM.ext_iff]
  intro y
  rw [mem_imageSubobject, mem_imageSubobject]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, (ap_comp ..).symm⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨v,w,rfl⟩ := span P s r hr z
    refine ⟨v, ?_⟩
    rw [map_add,← ap_comp,← ap_comp,x.natural hr,h]
    simp

lemma Dies.app_zero (d : x.Dies) {s : ℝ} (h : P.loc s ≫ x.app s = 0) :
    x.app s = 0 := by rw [← image_eq_bot_iff,← d.range P,image_eq_bot_iff]; exact h

/-- Descent across an increment. -/
lemma exists_app {r s : ℝ} (hr : r ≤ s) (f : P.X s ⟶ R)
    (h : P.inc hr ≫ f = 0) :
    ∃ u, P.loc s ≫ u = f ∧ ofLE _ _ (A.mono hr 0) ≫ u = 0 := by
  let i := ofLE _ _ (A.mono hr 0)
  let d := biprod.desc (P.loc s) i
  have : Epi d := epi P hr
  have k : kernel.ι d ≫ biprod.desc f 0 = 0 := by
    apply ap_ext
    intro z
    let y := ap (kernel.ι d) z
    let v := ap biprod.fst y
    have e : ap d y = 0 := by simp [y,← ap_comp]
    dsimp [d] at e
    rw [ap_biprod_desc, ← eq_neg_iff_add_eq_zero] at e
    have q : ap (P.emb s) v ∈ imageSubobject (P.emb r) := by
      rw [P.range, mem_pull, ← ap_comp, ← P.loc_arrow, ap_comp, e]
      exact ⟨-ap biprod.snd y, by rw [map_neg,map_neg,ap_ofLE]⟩
    obtain ⟨w, hw⟩ := (mem_imageSubobject _ _).mp q
    have vv : ap (P.inc hr) w = v := by
      apply injective_ap (P.emb s)
      rw [← ap_comp,P.inc_emb,hw]
    rw [ap_comp,ap_biprod_desc]
    change ap f v + _ = _
    rw [← vv,← ap_comp,h]
    simp
  let u := Abelian.epiDesc _ _ k
  have e : biprod.desc (P.loc s) i ≫ u = biprod.desc f 0 := Abelian.comp_epiDesc ..
  refine ⟨u, ?_, ?_⟩
  · rw [← biprod.inl_desc_assoc _ i, e,biprod.inl_desc]
  · rw [← biprod.inr_desc_assoc (P.loc s), e,biprod.inr_desc]

structure Valid (f : ∀ s, P.X s ⟶ R) : Prop where
  inc {r s : ℝ} (h : r ≤ s) : P.inc h ≫ f s = f r
  dies : ∃ r, f r = 0

variable {P} {f : ∀ s, P.X s ⟶ R}

lemma Valid.exists_lift (h : Valid P f) :
    ∃ x : Ripple A R, x.Dies ∧ ∀ s, P.loc s ≫ x.app s = f s := by
  obtain ⟨r, hr⟩ := h.dies
  have j (s : ℝ) : ∃ u, P.loc s ≫ u = f s ∧
      ∀ t (ts : t ≤ s), t ≤ r → ofLE _ _ (A.mono ts 0) ≫ u = 0 := by
    rcases le_total r s with g | g
    · obtain ⟨u, l, e⟩ := exists_app P g (f s) ((h.inc g).trans hr)
      refine ⟨u,l,fun t ts tr => ?_⟩
      rw [← ofLE_comp_ofLE _ _ _ (A.mono tr 0) (A.mono g 0), assoc,e,comp_zero]
    · exact ⟨0,by rw [← h.inc g,hr]; simp, fun _ _ _ => comp_zero⟩
  choose a ha ga using j
  refine ⟨⟨a, ?_⟩, ?_,ha⟩
  · intro s t st
    have := epi P (min_le_left s r)
    rw [← cancel_epi (biprod.desc (P.loc s) (ofLE _ _ (A.mono (min_le_left s r) 0)))]
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc,biprod.inl_desc_assoc,
        ← P.inc_loc_assoc st, ha, h.inc, ha]
    · rw [biprod.inr_desc_assoc,biprod.inr_desc_assoc,
        ga _ _ (min_le_left s r) (min_le_right ..), ← assoc, ofLE_comp_ofLE]
      exact ga t (min s r) ((min_le_left ..).trans st) (min_le_right ..)
  · filter_upwards [eventually_le_atBot r] with s sr
    simpa using ga s s le_rfl sr

def lift (h : Valid P f) : Ripple A R := h.exists_lift.choose

@[reassoc] lemma loc_lift (h : Valid P f) (s : ℝ) : P.loc s ≫ (lift h).app s = f s :=
  h.exists_lift.choose_spec.2 s

lemma lift_dies (h : Valid P f) : (lift h).Dies :=
  h.exists_lift.choose_spec.1

end

open Adic

/-- Continuity for the local-depth filtration at every cutoff, using
the p-adic topology of the target lattice. -/
def Wash (x : Ripple A R) (L : Subobject R) : Prop := ∀ (s : ℝ) (n : ℕ), ∀ᶠ t in atTop,
  MapsTo (x.app s) ((A.U s t).pull (A.U s 0).arrow) (scale p n L)

lemma scale_separation (f : G ⟶ R) {L : Subobject R} (s : Separated p (L : C))
    (h : ∀ n : ℕ, imageSubobject f ≤ scale p n L) : f = 0 := by
  have hf : L.Factors f := image_le_iff.mp (by simpa using h 0)
  let g := L.factorThru _ hf
  have ge : g ≫ L.arrow = f := factorThru_arrow ..
  suffices g = 0 by rw [← ge, this, zero_comp]
  apply s.hom_ext
  intro n
  rw [zero_comp, ← image_le_kernel_iff]
  rw [← scale_nat_top, ← push_le_push_iff L.arrow, ← scale_nat_push, push_arrow_top,
    ← image_comp, ge]
  exact h n

variable {x y}
variable {L : Subobject R}

lemma Wash.zero : (0 : Ripple A R).Wash L :=
  fun _ _ => Eventually.of_forall fun _ => MapsTo.zero ..

lemma Wash.add (h : x.Wash L) (g : y.Wash L) : (x+y).Wash L :=
  fun s n => (h s n).mp ((g s n).mono fun _ i j => j.add i)

lemma Wash.sub (h : x.Wash L) (g : y.Wash L) : (x-y).Wash L := by
  intro s n
  filter_upwards [h s n,g s n] with t i j
  rw [sub_app]
  exact i.sub j

lemma Wash.app_zero (P : Patch A g) (h : x.Wash L) (sep : Separated p (L : C))
    {s : ℝ} (e : P.loc s ≫ x.app s = 0) : x.app s = 0 := by
  apply scale_separation _ sep
  intro n
  obtain ⟨t,ht,j⟩ := ((eventually_ge_atTop 0).and (h s n)).exists
  rw [← push_top, ← P.dense_loc s s t (A.anti _ ht), push_sup, ← image_comp, e]
  exact sup_le (by simp) j

lemma Wash.ext (P : Patch A g) (h : x.Wash L) (k : y.Wash L)
    (sep : Separated p (L : C))
    (e : ∀ s, P.loc s ≫ x.app s = P.loc s ≫ y.app s) : x = y := by
  rw [← sub_eq_zero]
  refine Ripple.ext fun s => (h.sub k).app_zero P sep ?_
  rw [sub_app, Preadditive.comp_sub, e, sub_self]

lemma Wash.post {L' : Subobject R'} {q : R ⟶ R'} (h : x.Wash L) (k : ℕ)
    (c : MapsTo q L (scale p (-k) L')) : (x.post q).Wash L' := by
  intro s n
  filter_upwards [h s (n+k)] with t j
  refine j.comp ?_
  unfold MapsTo
  rw [← scale_nat_push]
  exact (scale_mono _ _ c).trans (by simpa using scale_nat_scale_le p (n+k) (-k) L')

/-- Depth continuity from cutoff `s` to `t`. -/
structure Flows (A' : Slot p H') (A : Slot p H) (f : H' ⟶ H) (s t : ℝ) : Prop where
  base : MapsTo f (A'.U s 0) (A.U t 0)
  deep (u : ℝ) : ∃ v, MapsTo f (A'.U s v) (A.U t u)

lemma Wash.pre {p : Paths A' A f} (h : x.Wash L) (c : ∀ s, ∃ t, Flows A' A f s t) :
    (x.pre p).Wash L := by
  intro s n
  obtain ⟨t,q⟩ := c s
  obtain ⟨u,j⟩ := (h t n).exists
  obtain ⟨v,k⟩ := q.deep u
  filter_upwards [eventually_ge_atTop v] with w hw
  rw [pre_app x _ q.base]
  refine MapsTo.comp ?_ j
  rw [MapsTo, ← push_le_iff_le_pull, ← push_comp, MapsTo.restrict_arrow, push_comp]
  exact (push_mono _ ((push_pull_le ..).trans (A'.anti _ hw))).trans k

lemma deep_le (hz : x.app 0 = 0) (s : ℝ) (n : ℕ) :
    ∀ᶠ t in atTop, MapsTo (x.app s) ((A.U s t).pull (A.U s 0).arrow)
      (scale p n (imageSubobject (x.app s))) := by
  rcases le_total s 0 with h | h
  · have : x.app s = 0 := by rw [← x.natural h, hz, comp_zero]
    rw [this]
    exact Eventually.of_forall fun _ => MapsTo.zero ..
  filter_upwards [A.eventually_le_scale (r := 0) le_rfl s 0 n] with t ht
  let i := ofLE _ _ (A.mono h 0)
  have e : (A.U s t).pull (A.U s 0).arrow ≤
      imageSubobject i ⊔ scale p n ⊤ := by
    rw [← push_le_push_iff (A.U s 0).arrow,
      push_sup, ← scale_nat_push, push_arrow_top,
      ← image_comp, ofLE_arrow, imageSubobject_mono, mk_arrow]
    exact (push_pull_le ..).trans ht
  refine (push_mono _ e).trans ?_
  rw [push_sup, ← image_comp, natural _ h, hz, ← scale_nat_push,push_top]
  simp

lemma wash_of_zero (hz : x.app 0 = 0)
    (b : ∀ s, ∃ k : ℕ, imageSubobject (x.app s) ≤ scale p (-k) L) : x.Wash L := by
  intro s n
  obtain ⟨k,h⟩ := b s
  exact (deep_le hz s (n+k)).mono fun _ ht =>
    ht.mono le_rfl ((scale_mono _ _ h).trans
      (by simpa using scale_nat_scale_le p (n+k) (-k) L))

end Ripple
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
