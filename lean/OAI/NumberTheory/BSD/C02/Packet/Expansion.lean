module

public import OAI.NumberTheory.BSD.C02.Packet.Library
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Push

/-!
# Expanding capsules to physical configurations

A capsule is a test, with some private labels. On top of the current
alphabet it adds a private alphabet, its valid base configuration, and
extra observations (depending also on the reading). It behaves functorially
for moving, scaling, mixing, port pullbacks, and sums with independent
private alphabets.

We compile configurations ("scores") made with such capsules back to
physical configurations ("plans"). No nesting. The private alphabet in
a sequential expansion (`Stem`) is clearly organized; in an expansion
(`Expand`) we subsequently allow any relabeling. Commutative-monoid
bookkeeping gives uniqueness up to relabeling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Packet

open Mill Mill.Config

variable {K : NF} {α β γ : Type}

structure Capsule (K : NF) where
  X : Slot
  T : Test K X

abbrev capsules (K : NF) : Objects where
  payload := Capsule K
  X a := a.X

abbrev Score (K : NF) (α : Type) := Config (capsules K) scene K α

def Capsule.load (a : Capsule K) (f : α → a.X) (c s : ℝ) :
    Plan K (α × a.T.Y) :=
  pull (Prod.map f id) (Config.shift c (scale s a.T.total))

variable {Y Z : Type}

def merge (u : Plan K (α × Y)) (v : Plan K (α × Z)) : Plan K (α × Y × Z) :=
  pull (Prod.map id Prod.fst) u + pull (Prod.map id Prod.snd) v

/-- Expand a score with a particular choice of private alphabet.
For a sum use independent private alphabets. -/
inductive Stem : Score K α → {Y : Type} → Plan K (α × Y) → Prop
  | nil : Stem 0 (Y := Unit) 0
  | add {x y} {Y Z : Type} {u : Plan K (α × Y)} {v : Plan K (α × Z)} :
      Stem x u → Stem y v → Stem (x+y) (merge u v)
  | recd (p) {B : Type} (f : α → B) :
      Stem (record p f) (Y := Unit) (record p (f ∘ Prod.fst))
  | masked (b f c s) :
      Stem (mask b f c s) (Y := Unit) (mask b (f ∘ Prod.fst) c s)
  | cap (a : Capsule K) (f : α → a.X) (c s) :
      Stem (matrix a f c s) (a.load f c s)

lemma exists_stem (x : Score K α) :
    ∃ (Y : Type) (u : Plan K (α × Y)), Stem x u := by
  induction x using Config.induction_on with
  | zero => exact ⟨_, _, .nil⟩
  | add _ _ ix iy =>
    obtain ⟨_, _, hx⟩ := ix
    obtain ⟨_, _, hy⟩ := iy
    exact ⟨_, _, hx.add hy⟩
  | record => exact ⟨_, _, .recd ..⟩
  | mask => exact ⟨_, _, .masked ..⟩
  | matrix => exact ⟨_, _, .cap ..⟩

variable {x : Score K α} {u : Plan K (α × Y)}

lemma Stem.finite (h : Stem x u) : Finite Y := by
  induction h <;> infer_instance

lemma Stem.nonempty (h : Stem x u) : Nonempty Y := by
  induction h <;> infer_instance

/-- The non-capsule part literally installs as these observations. -/
def surface : Score K α →+ Plan K α where
  toFun x := ⟨x.records, x.sensors, 0⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

lemma surface_good (hx : x.Good) : (surface x).Good :=
  ⟨hx.1, by simp [surface]⟩

lemma surface_valid (hx : x.Valid) : (surface x).Valid :=
  ⟨hx.sep, surface_good hx.good⟩

lemma surface_record (p) (f : α → β) :
    surface (record p f) = (record p f : Plan K α) := rfl

lemma surface_mask (b f c s) :
    surface (mask b f c s) = (mask b f c s : Plan K α) := rfl

lemma surface_matrix (a f c s) :
    surface (matrix a f c s) = (0 : Plan K α) := rfl

lemma merge_good {u : Plan K (α × Y)} {v : Plan K (α × Z)}
    (hu : u.Good) (hv : v.Good) : (merge u v).Good :=
  ((good_pull _).mpr hu).add ((good_pull _).mpr hv)

/-- The private base itself separates all private labels. -/
lemma Stem.split (h : Stem x u) (hx : x.Good) :
    ∃ (b : Plan K Y) (w : Plan K (α × Y)), b.Valid ∧ w.Good ∧
      u = (surface x).prod b + w := by
  induction h with
  | nil => exact ⟨0, 0, valid_zero, good_zero, by simp [Config.prod]⟩
  | recd => exact ⟨0, 0, valid_zero, good_zero, by simp [surface_record, Config.prod]⟩
  | masked => exact ⟨0, 0, valid_zero, good_zero, by simp [surface_mask, Config.prod]⟩
  | cap a f c s =>
    have hs := good_matrix.mp hx
    refine ⟨Config.shift c (scale s a.T.base),
      pull (Prod.map f id) (Config.shift c (scale s a.T.extra)),
      (valid_shift _).mpr (a.T.valid.scale hs),
      (good_pull _).mpr ((good_shift _).mpr (a.T.finalExtra.good.scale hs)), ?_⟩
    simp only [Capsule.load, Test.total, Config.prod, map_add, ← pull_scale, ← pull_shift,
      pull_pull, surface_matrix, map_zero, zero_add]
    rfl
  | add _ _ iu iv =>
    obtain ⟨b, w, hb, hw, rfl⟩ := iu (good_add.mp hx).1
    obtain ⟨b', w', hb', hw', rfl⟩ := iv (good_add.mp hx).2
    refine ⟨b.prod b', merge w w', hb.prod hb', merge_good hw hw', ?_⟩
    simp only [merge, map_add, Config.prod, pull_pull]
    -- Definitional reassociation of projections
    rw [add_add_add_comm, add_add_add_comm (pull _ (surface _)) (pull _ b)]
    rfl

lemma Stem.valid (h : Stem x u) (hx : x.Valid) : u.Valid := by
  obtain ⟨_, _, hb, hw, rfl⟩ := h.split hx.good
  exact ((surface_valid hx).prod hb).add hw


lemma Stem.pre (h : Stem x u) (f : β → α) :
    Stem (pull f x) (pull (Prod.map f id) u) := by
  induction h with
  | nil => simp only [map_zero]; exact .nil
  | recd => simp only [pull_record]; exact .recd ..
  | masked => simp only [pull_mask]; exact .masked ..
  | cap a g c s =>
    simp only [pull_matrix, Capsule.load, pull_pull]
    exact .cap ..
  | add _ _ iu iv =>
    simpa only [merge, map_add, pull_pull] using! iu.add iv

lemma Stem.move (h : Stem x u) (d : ℝ) :
    Stem (Config.shift d x) (Config.shift d u) := by
  induction h with
  | nil => simp only [map_zero]; exact .nil
  | recd => simp only [shift_record]; exact .recd ..
  | masked => simp only [shift_mask]; exact .masked ..
  | cap a g c s =>
    simp only [shift_matrix, Capsule.load, ← pull_shift, Config.shift_shift]
    exact .cap ..
  | add _ _ iu iv =>
    simpa only [merge, map_add, ← pull_shift] using iu.add iv

lemma Stem.dilate (h : Stem x u) (hx : x.Good) {d : ℝ} (hd : 0 ≤ d) :
    Stem (scale d x) (scale d u) := by
  induction h with
  | nil => simp only [map_zero]; exact .nil
  | recd => simp only [scale_record]; exact .recd ..
  | masked => simp only [scale_mask]; exact .masked ..
  | cap a g c s =>
    simp only [scale_matrix, Capsule.load, ← pull_scale,
      scale_shift, scale_scale hd (good_matrix.mp hx)]
    exact .cap ..
  | add _ _ iu iv =>
    rw [good_add] at hx
    simpa only [merge, map_add, ← pull_scale] using (iu hx.1).add (iv hx.2)


lemma exists_mix_stem {x y z : Score K α} {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (m : Mix t x y z) (hx : x.Good) (hy : y.Good) :
    ∃ (Y : Type) (u v w : Plan K (α × Y)),
      Stem x u ∧ Stem y v ∧ Stem z w ∧ Mix t u v w := by
  induction m with
  | refl x =>
    obtain ⟨_, _, h⟩ := exists_stem x
    exact ⟨_, _, _, _, h, h, h, .refl _⟩
  | record _ h => exact ⟨_, _, _, _, .recd .., .recd .., .recd .., .record _ h⟩
  | mask => exact ⟨_, _, _, _, .masked .., .masked .., .masked .., .mask⟩
  | matrix =>
    refine ⟨_, _, _, _, .cap .., .cap .., .cap .., ?_⟩
    apply Mix.pull
    apply BuildDesk.mix_shift
    exact BuildDesk.mix_scale _ ht (good_matrix.mp hx) (good_matrix.mp hy)
  | add _ _ i j =>
    rw [good_add] at hx hy
    obtain ⟨_, _, _, _, hu, hv, hw, m⟩ := i hx.1 hy.1
    obtain ⟨_, _, _, _, hu', hv', hw', m'⟩ := j hx.2 hy.2
    exact ⟨_, _, _, _, hu.add hu', hv.add hv', hw.add hw', (m.pull _).add (m'.pull _)⟩


/-! ## Uniqueness

Map scores to a commutative monoid of expansion classes. -/

namespace Folio

structure Page (K : NF) (α : Type) where
  Y : Type
  u : Plan K (α × Y)

instance : Setoid (Page K α) where
  r x y := ∃ e : x.Y ≃ y.Y, x.u = pull (Prod.map id e) y.u
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · exact fun x => ⟨.refl _, pull_id.symm⟩
    · rintro x y ⟨e, h⟩
      refine ⟨e.symm, ?_⟩
      have g : @Prod.map α _ _ _ id e ∘ Prod.map id e.symm = id := by
        ext <;> simp
      rw [h, pull_pull, g, pull_id]
    · rintro x y z ⟨e, h⟩ ⟨f, g⟩
      exact ⟨e.trans f, by rw [h, g, pull_pull]; rfl⟩

def Classes (K : NF) (α : Type) := Quotient (inferInstance : Setoid (Page K α))

def mk (u : Plan K (α × Y)) : Classes K α :=
  Quotient.mk' ⟨Y, u⟩

lemma eq {v : Plan K (α × Z)} :
    mk u = mk v ↔ ∃ e : Y ≃ Z, u = pull (Prod.map id e) v :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

instance : Zero (Classes K α) := ⟨mk (Y := Unit) 0⟩

instance : Add (Classes K α) :=
  ⟨Quotient.lift₂ (fun a b => mk (merge a.u b.u)) (by
    rintro a b a' b' ⟨e, h⟩ ⟨f, g⟩
    exact eq.mpr ⟨.prodCongr e f, by
      simp only [merge, h, g, map_add, pull_pull]
      rfl⟩)⟩

instance : AddCommMonoid (Classes K α) where
  add_zero := by
    intro x
    refine Quotient.inductionOn x (fun a => ?_)
    change mk (merge a.u (Z := Unit) 0) = mk a.u
    exact eq.mpr ⟨.prodPUnit _, by rw [merge, map_zero, add_zero]; rfl⟩
  zero_add := by
    intro x
    refine Quotient.inductionOn x (fun a => ?_)
    change mk (merge (Y := Unit) 0 a.u) = mk a.u
    exact eq.mpr ⟨.punitProd _, by rw [merge, map_zero, zero_add]; rfl⟩
  add_assoc := by
    intro x y z
    refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
    change mk (merge (merge a.u b.u) c.u) = mk (merge a.u (merge b.u c.u))
    exact eq.mpr ⟨.prodAssoc .., by simp only [merge, map_add, pull_pull, add_assoc]; rfl⟩
  add_comm := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun a b => ?_)
    change mk (merge a.u b.u) = mk (merge b.u a.u)
    exact eq.mpr ⟨.prodComm .., by
      simp only [merge, map_add, pull_pull]; rw [add_comm]; rfl⟩
  nsmul := nsmulRec


def base : Plan K α →+ Classes K α where
  toFun x := mk (Y := Unit) (pull Prod.fst x)
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by
    change mk (pull _ (x + y)) =
      mk (merge (Y := Unit) (Z := Unit) (pull Prod.fst x) (pull Prod.fst y))
    exact eq.mpr ⟨(Equiv.prodPUnit _).symm, by
      simp only [merge, map_add, pull_pull]
      rfl⟩

def page (i : Invoice (capsules K) α) : Classes K α :=
  mk (Capsule.load i.val i.read i.center i.size)

def classify : Score K α →+ Classes K α where
  toFun x := base (surface x) + (x.matrices.map page).sum
  map_zero' := by simp
  map_add' x y := by simp; exact add_add_add_comm ..

lemma classify_eq (h : Stem x u) : classify x = mk u := by
  induction h with
  | nil => rw [map_zero]; rfl
  | add _ _ iu iv => rw [map_add, iu, iv]; rfl
  | recd => simp [classify, base, surface_record]
  | masked =>
    simp only [classify, AddMonoidHom.coe_mk, ZeroHom.coe_mk, surface_mask]
    rw [show (mask _ _ _ _).matrices = _ from matrices_sensor _]
    simp [base]
  | cap =>
    simp only [classify, AddMonoidHom.coe_mk, ZeroHom.coe_mk, surface_matrix]
    simp [matrix, page]

end Folio

lemma Stem.unique {v : Plan K (α × Z)} (h : Stem x u) (g : Stem x v) :
    ∃ e : Y ≃ Z, u = pull (Prod.map id e) v :=
  Folio.eq.mp ((Folio.classify_eq h).symm.trans (Folio.classify_eq g))


/-! ## Expansion with arbitrary resulting alphabet -/

variable {Ω Ω' : Type}

/-- `Expand x f v` means `x` expands to plan `v`, with `f` reading the original
letter. -/
def Expand (x : Score K α) (f : Ω → α) (v : Plan K Ω) : Prop :=
  ∃ (Y : Type) (u : Plan K (α × Y)), Stem x u ∧
    ∃ e : Ω ≃ α × Y, f = Prod.fst ∘ e ∧ v = pull e u

lemma Stem.expands (h : Stem x u) : Expand x Prod.fst u :=
  ⟨_, _, h, .refl _, rfl, pull_id.symm⟩

structure Script (x : Score K α) where
  Ω : Slot
  port : Ω → α
  plan : Plan K Ω
  expands : Expand x port plan

lemma hasScript [Finite α] [Nonempty α] (x : Score K α) :
    Nonempty (Script x) := by
  obtain ⟨Y, u, h⟩ := exists_stem x
  have := h.finite
  have := h.nonempty
  let := Fintype.ofFinite (α × Y)
  exact ⟨Slot.of (α × Y), _, _, h.expands⟩

def script [Finite α] [Nonempty α] (x : Score K α) := (hasScript x).some

namespace Expand

variable {f : Ω → α} {v : Plan K Ω}

lemma surj (h : Expand x f v) : Function.Surjective f := by
  obtain ⟨_, _, h, e, rfl, _⟩ := h
  have := h.nonempty
  exact Prod.fst_surjective.comp e.surjective

lemma valid (h : Expand x f v) (hx : x.Valid) : v.Valid := by
  obtain ⟨_, _, h, e, _, rfl⟩ := h
  exact (h.valid hx).pull e.injective

lemma contains (h : Expand x f v) (hx : x.Good) :
    ∃ z, v = pull f (surface x) + z := by
  obtain ⟨_, _, h, e, rfl, rfl⟩ := h
  obtain ⟨_, _, _, _, rfl⟩ := h.split hx
  rw [Config.prod, add_assoc, map_add, pull_pull]
  exact ⟨_, rfl⟩

lemma holds (h : Expand x f v) (hx : x.Valid)
    {p} {B : Type*} {g : α → B} (hg : x.Holds p g) :
    v.Holds p (g ∘ f) := by
  obtain ⟨_, rfl⟩ := h.contains hx.good
  exact ((show (surface x).Holds p g from hg).pull f).add

lemma sensors (h : Expand x f v) (hx : x.Valid)
    {z} (hz : z ∈ x.sensors) :
    ⟨z.band, z.read ∘ f, z.center, z.size⟩ ∈ v.sensors := by
  obtain ⟨_, rfl⟩ := h.contains hx.good
  rw [sensors_add, Multiset.mem_add]
  left
  exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩

lemma unique (h : Expand x f v)
    {g : Ω' → α} {w} (h' : Expand x g w) :
    ∃ e : Ω ≃ Ω', f = g ∘ e ∧ v = pull e w := by
  obtain ⟨_, _, h, a, rfl, rfl⟩ := h
  obtain ⟨_, _, h', b, rfl, rfl⟩ := h'
  obtain ⟨j, rfl⟩ := h.unique h'
  refine ⟨a.trans ((Equiv.prodCongr (.refl _) j).trans b.symm), ?_, ?_⟩
  · funext; simp
  · rw [pull_pull, pull_pull]
    congr 2
    funext; simp

lemma iso (h : Expand x f v)
    (e : β ≃ α) (r : Ω' ≃ Ω) {g : Ω' → β}
    (eq : e ∘ g = f ∘ r) :
    Expand (pull e x) g (pull r v) := by
  obtain ⟨_, _, h, a, rfl, rfl⟩ := h
  refine ⟨_, _, h.pre e, (r.trans a).trans (Equiv.prodCongr e.symm (.refl _)), ?_, ?_⟩
  · funext t
    apply e.injective
    simpa using congrFun eq t
  · rw [pull_pull, pull_pull]
    congr 2
    ext <;> simp

lemma rebase (h : Expand x f v) (e : β ≃ α) :
    Expand (pull e x) (e.symm ∘ f) v := by
  simpa using! h.iso e (.refl _) (g := e.symm ∘ f) (by funext; simp)

lemma relabel (h : Expand x f v) (e : Ω' ≃ Ω) :
    Expand x (f ∘ e) (pull e v) := by
  obtain ⟨_, _, h, a, rfl, rfl⟩ := h
  exact ⟨_, _, h, e.trans a, rfl, pull_pull ..⟩

lemma move (h : Expand x f v) (d : ℝ) :
    Expand (Config.shift d x) f (Config.shift d v) := by
  obtain ⟨_, _, h, a, rfl, rfl⟩ := h
  exact ⟨_, _, h.move d, a, rfl, (pull_shift ..).symm⟩

lemma dilate (h : Expand x f v) (hx : x.Good) {d : ℝ} (hd : 0 ≤ d) :
    Expand (scale d x) f (scale d v) := by
  obtain ⟨_, _, h, a, rfl, rfl⟩ := h
  exact ⟨_, _, h.dilate hx hd, a, rfl, (pull_scale ..).symm⟩

lemma zero : Expand (0 : Score K α) id 0 :=
  ⟨_, _, .nil, (Equiv.prodPUnit _).symm, rfl, (map_zero _).symm⟩

lemma add_stem (h : Expand x f v) {y : Score K α} {w : Plan K (α × Y)}
    (k : Stem y w) :
    Expand (x + y) (f ∘ Prod.fst)
      (pull Prod.fst v + pull (Prod.map f id) w) := by
  obtain ⟨_, _, h, a, rfl, rfl⟩ := h
  refine ⟨_, _, h.add k, (a.prodCongr (.refl _)).trans (.prodAssoc ..), rfl, ?_⟩
  simp only [merge, map_add, pull_pull]
  rfl

lemma add_record (h : Expand x f v) (p) (g : α → β) :
    Expand (x + record p g) f (v + record p (g ∘ f)) := by
  have t := (h.add_stem (.recd p g)).relabel (Equiv.prodPUnit _).symm
  rw [map_add, pull_pull, pull_pull, pull_record] at t
  rw [show Prod.fst ∘ (Equiv.prodPUnit Ω).symm = id from rfl, pull_id] at t
  exact t

lemma add_records (h : Expand x f v)
    {I : Type*} (s : Finset I) (p : I → scene.Site) (g : α → β) :
    Expand (x + ∑ i ∈ s, record (p i) g) f (v + ∑ i ∈ s, record (p i) (g ∘ f)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (record ..),
      ← add_assoc, add_comm (record _ (g ∘ f)), ← add_assoc]
    exact ih.add_record _ _

lemma add_mask (h : Expand x f v) (b g c s) :
    Expand (x + mask b g c s) f (v + mask b (g ∘ f) c s) := by
  have t := (h.add_stem (.masked b g c s)).relabel (Equiv.prodPUnit _).symm
  rw [map_add, pull_pull, pull_pull, pull_mask] at t
  rw [show Prod.fst ∘ (Equiv.prodPUnit Ω).symm = id from rfl, pull_id] at t
  exact t

lemma add_capsule (h : Expand x f v) (a : Capsule K) (g : α → a.X) (s : ℝ) :
    Expand (x + matrix a g 0 s) (f ∘ Prod.fst) (a.T.install v (g ∘ f) s) := by
  simpa only [Capsule.load, Config.shift_zero, pull_pull] using!
    h.add_stem (.cap a g 0 s)


lemma prod (h : Expand x f v)
    {y : Score K β} {g : Ω' → β} {w} (k : Expand y g w) :
    Expand (x.prod y) (Prod.map f g) (v.prod w) := by
  obtain ⟨_, _, h, a, rfl, rfl⟩ := h
  obtain ⟨_, _, k, b, rfl, rfl⟩ := k
  refine ⟨_, _, (h.pre Prod.fst).add (k.pre Prod.snd),
    (a.prodCongr b).trans (.prodProdProdComm ..), rfl, ?_⟩
  simp only [Config.prod, merge, map_add, pull_pull]
  rfl

lemma pi {I : Type} [Fintype I] {α Ω : I → Type}
    {x : ∀ i, Score K (α i)} {v : ∀ i, Plan K (Ω i)} {f : ∀ i, Ω i → α i}
    (h : ∀ i, Expand (x i) (f i) (v i)) :
    Expand (∑ i, pull (fun a => a i) (x i))
      (fun (a : ∀ i, Ω i) i => f i (a i)) (∑ i, pull (fun a => a i) (v i)) := by
  classical
  induction hc : Fintype.card I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    rcases isEmpty_or_nonempty I with h0 | hne
    · let e (A : I → Type) : (∀ i, A i) ≃ Unit :=
        ⟨fun _ => (), fun _ i => isEmptyElim i, fun _ => funext (fun i => isEmptyElim i), fun _ => rfl⟩
      simpa using (zero (K := K)).iso (e α) (e Ω) (g := fun a i => f i (a i)) rfl
    obtain ⟨i⟩ := hne
    have lt : Fintype.card {j // j ≠ i} < n :=
      hc ▸ Fintype.card_subtype_lt (not_not.mpr (rfl : i = i))
    have t := ih _ lt (fun j : {j // j ≠ i} => h j) rfl
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    conv => arg 3; rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    simpa only [Config.prod, map_add, map_sum, pull_pull] using!
      ((h i).prod t).iso (.piSplitAt i α) (.piSplitAt i Ω)
        (g := fun a i => f i (a i)) rfl

lemma add (h : Expand x f v) {y : Score K α} (hy : y.Good) :
    ∃ (Z : Slot) (b : Plan K Z) (w : Plan K (Ω × Z)),
      b.Valid ∧ w.Good ∧ Expand (x + y) (f ∘ Prod.fst) (v.prod b + w) := by
  obtain ⟨Y, _, k⟩ := exists_stem y
  obtain ⟨b, w, hb, hw, rfl⟩ := k.split hy
  have := k.finite
  have := k.nonempty
  let := Fintype.ofFinite Y
  refine ⟨Slot.of Y, b, pull (f ∘ Prod.fst) (surface y) + pull (Prod.map f id) w, hb,
    ((good_pull _).mpr (surface_good hy)).add ((good_pull _).mpr hw), ?_⟩
  have ep := h.add_stem k
  rw [Config.prod, map_add, map_add, pull_pull, pull_pull,
    add_comm (pull _ (surface y)), add_assoc (pull _ b), ← add_assoc] at ep
  exact ep

end Expand

lemma exists_mix [Finite α] [Nonempty α]
    {x y z : Score K α} {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (m : Mix t x y z) (hx : x.Valid) (hy : y.Valid) :
    ∃ (Ω : Slot) (f : Ω → α) (u v w : Plan K Ω),
      Expand x f u ∧ Expand y f v ∧ Expand z f w ∧ Mix t u v w := by
  obtain ⟨Y, u, v, w, hu, hv, hw, m⟩ := exists_mix_stem ht m hx.good hy.good
  have := hu.finite
  have := hu.nonempty
  let := Fintype.ofFinite (α × Y)
  exact ⟨Slot.of (α × Y), _, _, _, _, hu.expands, hv.expands, hw.expands, m⟩

end OAI.NumberTheory.BSD.C02.Packet
