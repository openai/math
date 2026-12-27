module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre.Pair

/-!
# Sections and multiplication of logarithmic forms

Sections on opens are exactly the valid fields modulo equality in the interior.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace QP

variable (X)

lemma sign_raw (n : ℤ) (α : X.Raw) : (-1 : ℂ)^n • α = tw n α := by
  rw [neg_one_zpow_eq_ite, tw]
  split
  · exact one_smul _ _
  · rw [neg_smul, one_smul]

lemma odd_of_deg_tw {n : ℤ} {α : X.Raw} (h : X.Deg n α) : X.odd α = tw n α := by
  rw [X.odd_of_deg h, X.sign_raw]

end QP

namespace Boundary

variable (D : Boundary X) (v : View R)

lemma germ_tw (x : v.site X) (i : ℤ) (α : X.Raw) :
    D.germ v x (tw i α) = tw i (D.germ v x α) := by
  unfold tw; split
  · rfl
  · exact germ_neg ..

variable {x : v.site X} {α β : X.Raw}

lemma odd_germ (h : D.Valid v α x) :
    ((D.forms v).stalk x).odd (D.germ v x α) = D.germ v x (X.odd α) := by
  apply DG.part_ext
  intro i
  rw [DG.part_odd, h.part_germ, h.odd.part_germ, ← QP.odd_part,
    X.odd_of_deg_tw (X.tint.deg_part _ _), germ_tw]

private lemma paper_tw (i : ℤ) (a : v.Paper X) : (tw i a).un = tw i a.un := by
  unfold tw
  split <;> rfl

lemma isPair_mul :
    (D.pre v).IsPair (D.pre v) (D.pre v) (fun a b => ⟨a.un * b.un⟩) where
  good _ _ _ := Valid.mul
  add_left _ a a' b _ _ _ := (D.pre_rel ..).mpr (.of_eq (add_mul a.un a'.un b.un))
  add_right _ a b b' _ _ _ := (D.pre_rel ..).mpr (.of_eq (mul_add a.un b.un b'.un))
  nul_left _ a b h _ :=
    (QP.Match.mul h (.refl b.un)).trans (.of_eq (zero_mul _))
  nul_right _ a b _ k :=
    (QP.Match.mul (.refl a.un) k).trans (.of_eq (mul_zero _))
  deg _ _ _ _ _ _ _ h k := (D.pre_rel ..).mpr
    (.of_eq (((D.pre_deg ..).mp h).mul ((D.pre_deg ..).mp k)).eq)
  d x i a b h k hi := (D.pre_rel ..).mpr (by
    change X.Match _ _ (X.d a.un * b.un + (tw i a).un * X.d b.un)
    rw [paper_tw, ← X.odd_of_deg_tw ((D.pre_deg ..).mp hi)]
    exact Valid.d_mul h k)

/-- Multiplication pairing. -/
def mul : (D.forms v).Pair (D.forms v) (D.forms v) :=
  (D.isPair_mul v).pair

lemma mul_bilinear : (D.mul v).Bilinear v.K :=
  (D.isPair_mul v).pair_bilinear
    (fun _ c a b _ _ => (D.pre_rel ..).mpr (.of_eq (show (v.val X c • a.un) * b.un = _
      from funext fun _ => smul_mul_assoc _ _ _)))
    (fun _ c a b _ _ => (D.pre_rel ..).mpr (.of_eq (show a.un * (v.val X c • b.un) = _
      from funext fun _ => mul_smul_comm _ _ _)))

variable {D v} in
lemma Valid.mul_germ (h : D.Valid v α x) (k : D.Valid v β x) :
    D.mul v x (D.germ v x α) (D.germ v x β) = D.germ v x (α * β) :=
  (D.isPair_mul v).pair_germ h.pre_good k.pre_good

lemma mul_associative (a b c : (D.forms v).stalk x) :
    D.mul v x (D.mul v x a b) c = D.mul v x a (D.mul v x b c) := by
  obtain ⟨_,ha,rfl⟩ := D.exists_germ v a
  obtain ⟨_,hb,rfl⟩ := D.exists_germ v b
  obtain ⟨_,hc,rfl⟩ := D.exists_germ v c
  rw [ha.mul_germ hb, hb.mul_germ hc, (ha.mul hb).mul_germ hc,
    ha.mul_germ (hb.mul hc), mul_assoc]

lemma mul_graded_comm {i j : ℤ} {a b}
    (h : ((D.forms v).stalk x).Deg i a) (k : ((D.forms v).stalk x).Deg j b) :
    D.mul v x a b = tw (i*j) (D.mul v x b a) := by
  obtain ⟨_,ha,h',rfl⟩ := D.exists_germ_deg v h
  obtain ⟨_,hb,k',rfl⟩ := D.exists_germ_deg v k
  rw [ha.mul_germ hb, hb.mul_germ ha, X.mul_comm_of_deg h' k', X.sign_raw, germ_tw]

lemma reading :
    (D.pre v).Reading
      (fun x : {x : v.site X // v.atPt x ∈ D.Inner} => x.val)
      (fun a i => a.un (v.atPt i.val)) where
  rel x a b := by
    rw [D.pre_rel, QP.Match, D.eventually_punct]
    apply eventually_congr
    exact Eventually.of_forall fun _ =>
      ⟨fun h i e => by subst e; exact h i.property, fun h k => h ⟨_,k⟩ rfl⟩
  surj := by
    let I := {x : v.site X // v.atPt x ∈ D.Inner}
    let z (i : I) := v.atPt i.val
    have hz : Function.Injective z := v.injective_atPt.comp Subtype.val_injective
    intro f
    have h (y : X.space.All) :
        ∃ a : Blade (X.space.Tangent y.pt), ∀ i, z i = y → a ≍ f i := by
      by_cases hy : y ∈ Set.range z
      · obtain ⟨i,rfl⟩ := hy
        exact ⟨f i, fun j hj => by rw [hz hj]⟩
      · exact ⟨0, fun i e => (hy ⟨i,e⟩).elim⟩
    choose a ha using h
    exact ⟨⟨a⟩, funext fun i => eq_of_heq (ha (z i) i rfl)⟩

/-- Evaluate at an interior point. -/
def value (hx : v.atPt x ∈ D.Inner) :
    (D.forms v).stalk x → Blade (X.space.Tangent (v.atPt x).pt) :=
  (D.reading v).value ⟨x,hx⟩

variable {D v} in
lemma Valid.value_germ (h : D.Valid v α x) (hx : v.atPt x ∈ D.Inner) :
    D.value v hx (D.germ v x α) = α (v.atPt x) :=
  (D.reading v).value_germ ⟨x,hx⟩ h.pre_good

section Value

variable (hx : v.atPt x ∈ D.Inner)

lemma value_zero : D.value v hx 0 = 0 := by
  rw [← germ_zero, Valid.zero.value_germ]; rfl

lemma value_add (a b) : D.value v hx (a + b) = D.value v hx a + D.value v hx b := by
  obtain ⟨_,ha,rfl⟩ := D.exists_germ v a
  obtain ⟨_,hb,rfl⟩ := D.exists_germ v b
  rw [← ha.germ_add hb, (ha.add hb).value_germ, ha.value_germ, hb.value_germ]; rfl

def valueHom : (D.forms v).stalk x →+ Blade (X.space.Tangent (v.atPt x).pt) where
  toFun := D.value v hx
  map_zero' := D.value_zero v hx
  map_add' := D.value_add v hx

lemma value_mul (a b) : D.value v hx (D.mul v x a b) = D.value v hx a * D.value v hx b := by
  obtain ⟨_,ha,rfl⟩ := D.exists_germ v a
  obtain ⟨_,hb,rfl⟩ := D.exists_germ v b
  rw [ha.mul_germ hb, (ha.mul hb).value_germ, ha.value_germ, hb.value_germ]; rfl

lemma value_smul (c : v.K) (a) :
    D.value v hx (c • a) = v.val X c (v.atPt x) • D.value v hx a := by
  obtain ⟨_,h,rfl⟩ := D.exists_germ v a
  rw [← h.germ_smul, (h.smul (.val c)).value_germ, h.value_germ]; rfl

lemma value_part (i) (a) :
    D.value v hx (((D.forms v).stalk x).part i a) = Blade.part i (D.value v hx a) := by
  obtain ⟨_,h,rfl⟩ := D.exists_germ v a
  rw [h.part_germ, (h.part i).value_germ, h.value_germ]; rfl

end Value

lemma ext_global {s t : (D.forms v).Γ}
    (h : ∀ (x) (hx : v.atPt x ∈ D.Inner), D.value v hx (s x) = D.value v hx (t x)) :
    s = t :=
  (D.reading v).global_ext (fun i => h i.val i.property)

variable {U : Set (v.site X)}

lemma ext_on (hu : IsOpen U) {s t : (D.forms v).ΓOn U}
    (h : ∀ (x : U) (hx : v.atPt x ∈ D.Inner), D.value v hx (s x) = D.value v hx (t x)) :
    s = t :=
  (D.reading v).on_ext hu (fun i hi => h ⟨i.val,hi⟩ i.property)

/-- Section of a valid field. -/
def sec (α : X.Raw) (h : ∀ x, D.Valid v α x) : (D.forms v).Γ :=
  (D.pre v).sectionOf ⟨α⟩ h (View.Paper.fin _)

def secOn (U : Set (v.site X)) (α : X.Raw) (h : ∀ x ∈ U, D.Valid v α x) :
    (D.forms v).ΓOn U :=
  (D.pre v).sectionOn U ⟨α⟩ h (View.Paper.fin _)

lemma exists_sec (s : (D.forms v).Γ) : ∃ α h, D.sec v α h = s :=
  let ⟨a,h,_,e⟩ := (D.reading v).glues.exists_sectionOf s
  ⟨a.un,h,e⟩

lemma exists_secOn (hu : IsOpen U) (s : (D.forms v).ΓOn U) :
    ∃ α h, D.secOn v U α h = s :=
  let ⟨a,h,_,e⟩ := (D.reading v).glues.exists_sectionOn hu s
  ⟨a.un,h,e⟩

lemma exists_sec_deg {i s} (hs : (D.forms v).Γ.Deg i s) :
    ∃ α h, X.Deg i α ∧ D.sec v α h = s :=
  let ⟨a,h,p⟩ := (D.reading v).glues.global_deg hs
  ⟨a.un,fun x => (p x).1,(D.pre_deg ..).mp h, Sheaf.Γ.ext fun x => (p x).2⟩

lemma exists_secOn_deg (hu : IsOpen U) {i s} (hs : ((D.forms v).ΓOn U).Deg i s) :
    ∃ α h, X.Deg i α ∧ D.secOn v U α h = s :=
  let ⟨a,h,p⟩ := (D.reading v).glues.on_open_deg hu hs
  ⟨a.un,fun x hx => (p x hx).1,(D.pre_deg ..).mp h,
    Sheaf.Γ.ext fun x => (p x x.property).2⟩

lemma sec_zero : D.sec v 0 (fun _ => .zero) = 0 :=
  Sheaf.Γ.ext fun _ => D.germ_zero ..

lemma secOn_zero (U : Set (v.site X)) : D.secOn v U 0 (fun _ _ => .zero) = 0 :=
  Sheaf.Γ.ext fun _ => D.germ_zero ..

section Global

variable (h : ∀ x, D.Valid v α x) (k : ∀ x, D.Valid v β x)

lemma sec_apply (x) : D.sec v α h x = D.germ v x α := rfl

lemma res_sec (U : Set (v.site X)) :
    (D.forms v).res U (D.sec v α h) = D.secOn v U α (fun x _ => h x) := rfl

lemma value_sec (hx : v.atPt x ∈ D.Inner) :
    D.value v hx (D.sec v α h x) = α (v.atPt x) :=
  (h x).value_germ hx

lemma sec_add :
    D.sec v α h + D.sec v β k = D.sec v (α+β) (fun x => (h x).add (k x)) :=
  Sheaf.Γ.ext fun x => ((h x).germ_add (k x)).symm

lemma mul_sec :
    (D.mul v).Γ (D.sec v α h) (D.sec v β k) =
      D.sec v (α*β) (fun x => (h x).mul (k x)) :=
  Sheaf.Γ.ext fun x => (h x).mul_germ (k x)

lemma smul_sec (c : v.K) :
    c • D.sec v α h = D.sec v (v.val X c • α) (fun x => (h x).smul (.val c)) :=
  Sheaf.Γ.ext fun x => ((h x).germ_smul c).symm

lemma part_sec (i : ℤ) :
    (D.forms v).Γ.part i (D.sec v α h) =
      D.sec v (X.part i α) (fun x => (h x).part i) :=
  Sheaf.Γ.ext fun x => (h x).part_germ i

lemma d_sec :
    (D.forms v).Γ.d (D.sec v α h) =
      D.sec v (X.d α) (fun x => (h x).d) :=
  Sheaf.Γ.ext fun x => (h x).d_germ

lemma sec_eq :
    D.sec v α h = D.sec v β k ↔
      ∀ x, v.atPt x ∈ D.Inner → α (v.atPt x) = β (v.atPt x) := by
  refine ⟨fun e x hx => ?_, fun e => D.ext_global v (fun x hx => ?_)⟩
  · rw [← D.value_sec v h hx, ← D.value_sec v k hx, e]
  · rw [value_sec, value_sec, e x hx]

lemma sec_eq_zero :
    D.sec v α h = 0 ↔ ∀ x, v.atPt x ∈ D.Inner → α (v.atPt x) = 0 := by
  rw [← sec_zero, sec_eq]; rfl

lemma deg_sec {i : ℤ} (hd : X.Deg i α) : (D.forms v).Γ.Deg i (D.sec v α h) :=
  (Sheaf.Γ.deg_iff _).mpr (fun x => D.deg_germ v x hd)

lemma cycle_sec :
    (D.forms v).Γ.Cycle (D.sec v α h) ↔
      ∀ x, v.atPt x ∈ D.Inner → X.d α (v.atPt x) = 0 := by
  rw [DG.cycle_iff, d_sec, sec_eq_zero]

end Global

section On

variable (h : ∀ x ∈ U, D.Valid v α x) (k : ∀ x ∈ U, D.Valid v β x)

lemma secOn_apply (x : U) : D.secOn v U α h x = D.germ v x α := rfl

lemma resOn_secOn {V} (he : V ⊆ U) :
    (D.forms v).resOn he (D.secOn v U α h) =
      D.secOn v V α (fun x hx => h x (he hx)) := rfl

lemma value_secOn (x : U) (hx : v.atPt x ∈ D.Inner) :
    D.value v hx (D.secOn v U α h x) = α (v.atPt x) :=
  (h x x.2).value_germ hx

lemma secOn_add :
    D.secOn v U α h + D.secOn v U β k =
      D.secOn v U (α+β) (fun x hx => (h x hx).add (k x hx)) :=
  Sheaf.Γ.ext fun x => ((h x x.2).germ_add (k x x.2)).symm

lemma mul_secOn :
    (D.mul v).on U (D.secOn v U α h) (D.secOn v U β k) =
      D.secOn v U (α*β) (fun x hx => (h x hx).mul (k x hx)) :=
  Sheaf.Γ.ext fun x => (h x x.2).mul_germ (k x x.2)

lemma smul_secOn (c : v.K) :
    c • D.secOn v U α h = D.secOn v U (v.val X c • α) (fun x hx => (h x hx).smul (.val c)) :=
  Sheaf.Γ.ext fun x => ((h x x.2).germ_smul c).symm

lemma part_secOn (i : ℤ) :
    ((D.forms v).ΓOn U).part i (D.secOn v U α h) =
      D.secOn v U (X.part i α) (fun x hx => (h x hx).part i) :=
  Sheaf.Γ.ext fun x => (h x x.2).part_germ i

lemma d_secOn :
    ((D.forms v).ΓOn U).d (D.secOn v U α h) =
      D.secOn v U (X.d α) (fun x hx => (h x hx).d) :=
  Sheaf.Γ.ext fun x => (h x x.2).d_germ

lemma deg_secOn {i : ℤ} (hd : X.Deg i α) : ((D.forms v).ΓOn U).Deg i (D.secOn v U α h) :=
  (Sheaf.Γ.deg_iff _).mpr (fun x => D.deg_germ v x hd)

lemma secOn_eq (hu : IsOpen U) :
    D.secOn v U α h = D.secOn v U β k ↔
      ∀ x ∈ U, v.atPt x ∈ D.Inner → α (v.atPt x) = β (v.atPt x) := by
  refine ⟨fun e x hx hi => ?_, fun e => D.ext_on v hu (fun x hi => ?_)⟩
  · exact (D.value_secOn v h ⟨x,hx⟩ hi).symm.trans (e.symm ▸ D.value_secOn v k ⟨x,hx⟩ hi)
  · rw [value_secOn, value_secOn, e x x.2 hi]

lemma secOn_eq_zero (hu : IsOpen U) :
    D.secOn v U α h = 0 ↔ ∀ x ∈ U, v.atPt x ∈ D.Inner → α (v.atPt x) = 0 := by
  rw [← secOn_zero, secOn_eq _ _ _ _ hu]; rfl

lemma cycle_secOn (hu : IsOpen U) :
    ((D.forms v).ΓOn U).Cycle (D.secOn v U α h) ↔
      ∀ x ∈ U, v.atPt x ∈ D.Inner → X.d α (v.atPt x) = 0 := by
  rw [DG.cycle_iff, d_secOn, secOn_eq_zero _ _ _ hu]

end On

/-- Unit section. -/
def one : (D.forms v).Γ :=
  D.sec v 1 (fun _ => .one)

lemma one_apply (x) : D.one v x = D.germ v x 1 := rfl

lemma deg_one : (D.forms v).Γ.Deg 0 (D.one v) :=
  D.deg_sec v _ X.tint.deg_one

lemma cycle_one : (D.forms v).Γ.Cycle (D.one v) :=
  (D.cycle_sec v _).mpr (fun _ _ => by rw [X.d_one]; rfl)

lemma one_left (a : (D.forms v).stalk x) : D.mul v x (D.one v x) a = a := by
  obtain ⟨_,h,rfl⟩ := D.exists_germ v a
  rw [one_apply, Valid.one.mul_germ h, one_mul]

lemma one_right (a : (D.forms v).stalk x) : D.mul v x a (D.one v x) = a := by
  obtain ⟨_,h,rfl⟩ := D.exists_germ v a
  rw [one_apply, h.mul_germ .one, mul_one]

lemma value_one (hx : v.atPt x ∈ D.Inner) : D.value v hx (D.one v x) = 1 :=
  Valid.one.value_germ hx

end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
