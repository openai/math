module
public import OAI.NumberTheory.BirchSwinnertonDyer.Iter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Ripple
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Annihilator of slot readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat FM Local
open Subobject

variable {C : Type*} [Category* C]

section algebra

variable [Preadditive C] {H H' R : C} (p : ℕ)

open Preadditive

/-- Annihilator through cutoff `grid p b`. `x n` denotes the n-th power. -/
def ann (x : ℕ → (H ⟶ H)) : ℕ → (H ⟶ H)
  | 0 => 𝟙 H
  | b+1 => ann x b ≫ (x (p^(b+1)) - p • 𝟙 H)

@[reassoc] lemma ann_natural {x : ℕ → (H ⟶ H)} {y : ℕ → (H' ⟶ H')}
    (f : H ⟶ H') (h : ∀ i, x i ≫ f = f ≫ y i) (b : ℕ) :
    ann p x b ≫ f = f ≫ ann p y b := by
  induction b with
  | zero => simp [ann]
  | succ b ih =>
    rw [ann,ann, assoc, sub_comp, nsmul_comp, id_comp,h,
      ← assoc f, ← ih, assoc, comp_sub f, comp_nsmul, comp_id]

variable {x : ℕ → (H ⟶ H)}

open Adic

abbrev fugue (x : ℕ → (H ⟶ H)) (b k : ℕ) : H ⟶ H := iter (ann p x b) k

@[reassoc] lemma fugue_natural {x : ℕ → (H ⟶ H)} {y : ℕ → (H' ⟶ H')}
    (f : H ⟶ H') (h : ∀ i, x i ≫ f = f ≫ y i) (b k : ℕ) :
    fugue p x b k ≫ f = f ≫ fugue p y b k :=
  iter_sq (ann_natural p f h _) k

lemma fugue_more {f : H ⟶ R} {b k l : ℕ} (h : fugue p x b k ≫ f = 0) (le : k ≤ l) :
    fugue p x b l ≫ f = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [fugue,Nat.add_comm,iter_add,assoc,h,comp_zero]

end algebra

variable [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
variable {p : Nat.Primes} {G H H' R R' R'' : C}
variable {A : Slot p H} {A' : Slot p H'} {g : G ⟶ H}

/-- Internal power at a depth. -/
def ux (A : Slot p H) (s d : ℝ) (j : ℕ) :=
  (A.maps_x j s d).restrict

@[reassoc (attr := simp)] lemma ux_arrow (A : Slot p H) (s d : ℝ) (j : ℕ) :
    ux A s d j ≫ (A.U s d).arrow = (A.U s d).arrow ≫ A.x j :=
  (A.maps_x j s d).restrict_arrow

lemma ux_add (A : Slot p H) (s d : ℝ) (j k : ℕ) :
    ux A s d (j+k) = ux A s d j ≫ ux A s d k := by
  rw [← cancel_mono (A.U s d).arrow]
  simp [A.x_add]

@[simp] lemma ux_zero (A : Slot p H) (s d : ℝ) :
    ux A s d 0 = 𝟙 _ := by
  rw [← cancel_mono (A.U s d).arrow]
  simp [A.x_zero]

lemma ux_comm {f : H ⟶ H'} (h : ∀ i, A.x i ≫ f = f ≫ A'.x i) {s d s' d' : ℝ}
    (g : MapsTo f (A.U s d) (A'.U s' d')) (j : ℕ) :
    ux A s d j ≫ g.restrict = g.restrict ≫ ux A' s' d' j := by
  rw [← cancel_mono (A'.U s' d').arrow]
  simp [h]

namespace Ripple

open Adic

variable {x y : Ripple A R} {b dly : ℕ}

def KillsAt (x : Ripple A R) (b dly : ℕ) (s : ℝ) : Prop :=
  fugue p (ux A s 0) b dly ≫ x.app s = 0

lemma KillsAt.mono {s t : ℝ} (h : x.KillsAt b dly t) (g : s ≤ t) : x.KillsAt b dly s := by
  rw [KillsAt, ← x.natural g, fugue_natural_assoc _ _ (y := ux A t 0) _, h, comp_zero]
  intro i
  rw [← cancel_mono (A.U t 0).arrow]
  simp

/-- The reading is killed by the through-cutoff annihilator. -/
def Kills (x : Ripple A R) (b dly : ℕ) : Prop := ∀ s, x.KillsAt b dly s

lemma kills_of_eventually (h : ∀ᶠ s in Filter.atTop, x.KillsAt b dly s) : x.Kills b dly := by
  intro s
  obtain ⟨t,h,g⟩ := (h.and (Filter.eventually_ge_atTop s)).exists
  exact h.mono g

lemma Kills.post (h : x.Kills b dly) (q : R ⟶ R') : (x.post q).Kills b dly := by
  intro s
  rw [KillsAt,post_app,← assoc,h,zero_comp]

lemma Kills.zero : (0 : Ripple A R).Kills b dly := fun _ => comp_zero

lemma Kills.add (h : x.Kills b dly) (k : y.Kills b dly) : (x+y).Kills b dly := by
  intro s
  rw [KillsAt,add_app,Preadditive.comp_add,h,k,add_zero]

lemma Kills.pre (h : x.Kills b dly) {f : H' ⟶ H} (g : Paths A' A f)
    (c : ∀ i, A'.x i ≫ f = f ≫ A.x i) : (x.pre g).Kills b dly := by
  intro s
  obtain ⟨t,k⟩ := g s
  rw [KillsAt,pre_app x g k, fugue_natural_assoc _ _ (ux_comm c k), h,comp_zero]

lemma Kills.test {f : H' ⟶ H} {g : Paths A' A f} (h : (x.pre g).Kills b dly)
    (c : ∀ i, A'.x i ≫ f = f ≫ A.x i) {s t : ℝ}
    (q : MapsTo f (A'.U s 0) (A.U t 0)) :
    q.restrict ≫ fugue p (ux A t 0) b dly ≫ x.app t = 0 := by
  rw [← fugue_natural_assoc _ _ (ux_comm c q), ← pre_app x g q]
  exact h _

/-- Image at a power. -/
def surf (x : Ripple A R) (s : ℝ) (j : ℕ) : Subobject R :=
  imageSubobject (ux A s 0 j ≫ x.app s)

@[simp] lemma surf_zero (x : Ripple A R) (s : ℝ) :
    x.surf s 0 = imageSubobject (x.app s) := by
  simp [surf]

lemma surf_post (x : Ripple A R) (q : R ⟶ R') (s : ℝ) (j : ℕ) :
    (x.post q).surf s j = (x.surf s j).push q := by
  simp [surf, ← image_comp]

lemma surf_add_le (x y : Ripple A R) (s : ℝ) (j : ℕ) :
    (x+y).surf s j ≤ x.surf s j ⊔ y.surf s j := by
  rw [FM.le_iff]
  intro z h
  unfold surf at *
  obtain ⟨w,rfl⟩ := (mem_imageSubobject ..).mp h
  rw [add_app,Preadditive.comp_add,ap_add, mem_sup]
  exact ⟨_,(mem_imageSubobject ..).mpr ⟨w,rfl⟩, _, (mem_imageSubobject ..).mpr ⟨w,rfl⟩,rfl⟩

variable {f : H' ⟶ H} (x) (g : Paths A' A f) {s t : ℝ}

lemma surf_pre_comm (q : MapsTo f (A'.U s 0) (A.U t 0))
    (c : ∀ i, A'.x i ≫ f = f ≫ A.x i) (j : ℕ) :
    (x.pre g).surf s j ≤ x.surf t j := by
  rw [surf, ←push_top,pre_app x g q,reassoc_of% (ux_comm c q j),push_comp]
  exact push_le_image ..

lemma surf_pre_zero (q : MapsTo f (A'.U s 0) (A.U t 0)) :
    (x.pre g).surf s 0 ≤ x.surf t 0 := by
  rw [surf_zero, surf_zero, ←push_top, pre_app x g q, push_comp]
  exact push_le_image ..

lemma surf_pre_depth (q : ∀ d : ℝ, 0 ≤ d → MapsTo f (A'.U s d) (A.U t d))
    {j k : ℕ} (h : k*(p : ℕ) ≤ j) :
    (x.pre g).surf s j ≤ x.surf t k := by
  rw [surf, ←push_top,pre_app x g (q 0 le_rfl),← assoc,push_comp,surf]
  conv_rhs => rw [←push_top,push_comp]
  apply push_mono
  rw [← push_le_push_iff (A.U t 0).arrow, ← push_comp, ← push_comp,assoc,
    MapsTo.restrict_arrow, ux_arrow_assoc,ux_arrow,
    push_comp,push_comp,push_comp,push_arrow_top,push_arrow_top]
  have h0 : 0 < ((p:ℕ):ℝ) := by exact_mod_cast p.prop.pos
  have d : 0+(k : ℝ) ≤ 0 + (j : ℝ) / (p : ℕ) :=
    add_le_add le_rfl ((le_div_iff₀ h0).mpr (by exact_mod_cast h))
  exact (push_mono _ ((A'.push_x_le ..).trans (A'.anti _ d))).trans
    ((q _ (by positivity)).mono le_rfl (A.le_push_x ..))

end Ripple

namespace Ripple

/-- Detecting an increment. -/
def Sees (x : Ripple A R) (s t : ℝ) : Prop :=
  ∀ z, ap (x.app t) z = 0 ↔ ap (A.U t 0).arrow z ∈ A.U s 0

lemma Sees.post {x : Ripple A R} {s t : ℝ} (h : x.Sees s t) (q : R ⟶ R') [Mono q] :
    (x.post q).Sees s t :=
  fun z => by rw [post_app,ap_comp, ← h z, (injective_ap q).eq_iff' (map_zero _)]

variable (A A') (b : BinSum H H')

lemma fst_flows (s : ℝ) : Flows (A.sum A' b) A b.fst s s :=
  ⟨b.mapsTo_fst ..,fun _ => ⟨_, b.mapsTo_fst ..⟩⟩

lemma snd_flows (s : ℝ) : Flows (A.sum A' b) A' b.snd s s :=
  ⟨b.mapsTo_snd ..,fun _ => ⟨_, b.mapsTo_snd ..⟩⟩

lemma fst_path : Paths (A.sum A' b) A b.fst := paths fun s => (fst_flows A A' b s).base
lemma snd_path : Paths (A.sum A' b) A' b.snd := paths fun s => (snd_flows A A' b s).base

lemma fst_x (i : ℕ) : (A.sum A' b).x i ≫ b.fst = b.fst ≫ A.x i := b.map_fst ..
lemma snd_x (i : ℕ) : (A.sum A' b).x i ≫ b.snd = b.snd ≫ A'.x i := b.map_snd ..

variable {A A'}

def combine (x : Ripple A R) (y : Ripple A' R) : Ripple (A.sum A' b) R :=
  x.pre (fst_path A A' b) + y.pre (snd_path A A' b)

lemma combine_app (x : Ripple A R) (y : Ripple A' R) (t : ℝ) :
    (combine b x y).app t = (b.subSum (A.U t 0) (A'.U t 0)).desc (x.app t) (y.app t) := by
  rw [combine, add_app, pre_app _ _ (fst_flows _ _ _ t).base,
    pre_app _ _ (snd_flows _ _ _ t).base]
  rfl

variable (s : BinSum R R')

def merge (x : Ripple A R) (y : Ripple A' R') : Ripple (A.sum A' b) s.pt :=
  combine b (x.post s.inl) (y.post s.inr)

lemma merge_app (x : Ripple A R) (y : Ripple A' R') (t : ℝ) :
    (merge b s x y).app t = (b.subSum (A.U t 0) (A'.U t 0)).map s (x.app t) (y.app t) := by
  rw [merge,combine_app,post_app,post_app]
  simpa using! ((b.subSum (A.U t 0) (A'.U t 0)).map_desc s (x.app t) (y.app t) s.inl s.inr).symm

lemma image_merge (x : Ripple A R) (y : Ripple A' R') (t : ℝ) :
    imageSubobject ((merge b s x y).app t) =
      s.subobj (imageSubobject (x.app t)) (imageSubobject (y.app t)) := by
  rw [←push_top,merge_app,push_top]
  exact (b.subSum ..).imageSubobject_map ..

lemma sees_iff {x : Ripple A R} {a t : ℝ} :
    x.Sees a t ↔ pull (x.app t) ⊥ = (A.U a 0).pull (A.U t 0).arrow := by
  simp [FM.ext_iff,Sees]

variable {x : Ripple A R} {y : Ripple A' R'}

lemma Sees.merge {a t : ℝ} (h : x.Sees a t) (g : y.Sees a t) :
    (merge b s x y).Sees a t := by
  rw [sees_iff] at *
  rw [merge_app, ← s.subobj_bot]
  erw [BinSum.pull_map,h,g,b.subSum_arrow (A.U t 0) (A'.U t 0)]
  exact (b.pull_map ..).symm

lemma Kills.merge {k dly : ℕ} (h : x.Kills k dly) (g : y.Kills k dly) :
    (merge b s x y).Kills k dly :=
  Kills.add ((h.post _).pre _ (fst_x _ _ _)) ((g.post _).pre _ (snd_x _ _ _))

end Ripple

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
