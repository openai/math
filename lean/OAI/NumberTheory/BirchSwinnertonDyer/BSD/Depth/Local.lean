module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Damping
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

namespace BSD.Depth

universe w w'

variable (C : Type*) [Category* C] [Preadditive C] [CostCat C]

namespace Lv

abbrev localSys (r : ℝ) : WSys.{w} (Formal C) Unit where
  Good u _ w F := ∃ b, r < Real.exp b ∧ (Damping.linear b).Test u w F

variable {C} {I : Type*} {X Y : I → C}

/-- Weight with uniform overconvergence. -/
abbrev LWeight (r : ℝ) (u w : I → ℝ) (F : ∀ i, Series (X i) (Y i)) : Prop :=
  (localSys C r).Good u (fun _ => ()) w F

variable {r : ℝ} {u w : I → ℝ} {F : ∀ i, Series (X i) (Y i)}

theorem LWeight.of_entire (h : EWeight u w F) : LWeight r u w F :=
  ⟨r, by linarith [Real.add_one_le_exp r], Damping.Test.of_entire h⟩

/-- Cross-universe reindexing. -/
theorem LWeight.reindex (h : LWeight r u w F) {J : Type*} (e : J → I) :
    LWeight r (fun j => u (e j)) (fun j => w (e j)) (fun j => F (e j)) := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨b,hb,h.pull e⟩

instance (r : ℝ) : (localSys.{w} C r).Reindexes (localSys.{w'} C r) where
  reindex h e := LWeight.reindex h e

private theorem both {b c : ℝ} (hb : r < Real.exp b) (hc : r < Real.exp c) :
    r < Real.exp (min b c) := by
  rcases le_total b c with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

instance (r : ℝ) : (localSys.{w} C r).Law where
  reindex h e := LWeight.reindex h e
  relax h _ := h
  zero := LWeight.of_entire EWeight.zero
  id := LWeight.of_entire EWeight.id
  mono h hu := by
    obtain ⟨b,hb,h⟩ := h
    exact ⟨b,hb,h.mono hu⟩
  of_le_add h _ hp hw := by
    obtain ⟨b,hb,h⟩ := h
    exact ⟨b,hb,h.of_le_add hp hw⟩
  neg h := by
    obtain ⟨b,hb,h⟩ := h
    exact ⟨b,hb,h.neg⟩
  glue p h k := by
    obtain ⟨b,hb,h⟩ := h
    obtain ⟨c,hc,k⟩ := k
    exact ⟨_,both hb hc,WSys.Law.glue p (h.lower (min_le_left b c)) (k.lower (min_le_right b c))⟩
  add h k := by
    obtain ⟨b,hb,h⟩ := h
    obtain ⟨c,hc,k⟩ := k
    exact ⟨_,both hb hc,(h.lower (min_le_left b c)).add (k.lower (min_le_right b c))⟩
  comp h k := by
    obtain ⟨b,hb,h⟩ := h
    obtain ⟨c,hc,k⟩ := k
    exact ⟨_,both hb hc,(h.lower (min_le_left b c)).comp (k.lower (min_le_right b c))⟩
  chain {_ _ _ X r' w F} hn h := by
    obtain ⟨b,hb,h⟩ := h
    exact ⟨b,hb,WSys.Law.chain (X := X) (r := r') (w := w) (F := F) hn h⟩
  series {_ _ _ _ _ w _ F} d fin card h := by
    obtain ⟨b,hb,h⟩ := h
    obtain ⟨hs,hw⟩ := WSys.Law.series (F := F) (w := w) (r := fun _ => ()) d fin card h
    exact ⟨hs,b,hb,hw⟩

instance (r : ℝ) (𝕜 : Type*) [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C] :
    WSys.LawLinear 𝕜 (localSys.{w} C r) where
  smul h _ a ha := by
    obtain ⟨b,hb,h⟩ := h
    exact ⟨b,hb,h.smul a ha⟩

instance (r : ℝ) [HasTower C] [TowerCost C] : (localSys.{w} C r).Towers where
  proj X x u := LWeight.of_entire (WSys.Towers.proj (S := entireSys C) X x u)
  inj X x u := LWeight.of_entire (WSys.Towers.inj (S := entireSys C) X x u)

theorem shrink {b : ℝ} (h : r < Real.exp b) : ∃ c, r < Real.exp c ∧ c < b := by
  obtain ⟨c,hc,hb⟩ := exists_between (max_lt h (Real.exp_pos b))
  obtain ⟨hc,hc'⟩ := max_lt_iff.mp hc
  exact ⟨Real.log c,by rwa [Real.exp_log hc'],
    Real.exp_lt_exp.mp (by rwa [Real.exp_log hc'])⟩

theorem LWeight.thicken (h : LWeight r u w F) : ∃ R, max r 0 < R ∧ LWeight R u w F := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨R,hR,hb⟩ := exists_between (max_lt hb (Real.exp_pos _))
  exact ⟨R,hR,b,hb,h⟩

theorem LWeight.restrict (h : LWeight r u w F) {s : ℝ} (hs : s ≤ r) : LWeight s u w F := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨b,hs.trans_lt hb,h⟩

/-- The degree can be dropped from the parameter. -/
theorem LWeight.coeffs (h : LWeight r u w F) :
    ∃ b, r < Real.exp b ∧ Weight (fun p : I × ℕ => u p.1)
      (fun p => w p.1 - b * p.2) (fun p => F p.1 p.2) := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨c,hc,hbc⟩ := Lv.shrink hb
  refine ⟨c,hc,(Weight.absorb h.weight (sub_pos.mpr hbc)).of_le fun p => ?_⟩
  rw [Nat.abs_cast,Damping.linear_d]
  apply le_of_eq; ring

theorem LWeight.of_coeffs {b : ℝ} (hb : r < Real.exp b)
    (h : Weight (fun p : I × ℕ => u p.1)
      (fun p => w p.1 - b * p.2) (fun p => F p.1 p.2)) :
    LWeight r u w F :=
  ⟨b,hb,h.mono (by growth_bound)⟩

theorem LWeight.of_ocost_le (h : LWeight r u w F)
    {D : Type*} [Category* D] [Preadditive D] [CostCat D] {A B : I → D}
    {G : ∀ i, Series (A i) (B i)} (hg : ∀ i n t, ocost (G i n) t ≤ ocost (F i n) t) :
    LWeight r u w G := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨b,hb,h.weight.of_ocost_le fun _ => hg _ _⟩

theorem LWeight.const {f : ∀ i, X i ⟶ Y i} (h : Weight u w f) :
    LWeight r u w (fun i => Formal.const (f i)) :=
  .of_entire (.const h)

theorem eWeight_iff : EWeight u w F ↔ ∀ r, 0 ≤ r → LWeight r u w F :=
  ⟨fun h _ _ => .of_entire h, fun h c =>
    let ⟨_,hb,h⟩ := h (Real.exp c) (Real.exp_pos c).le
    h.lower (Real.exp_lt_exp.mp hb).le⟩

/-- Overconvergent series. -/
def IsLocal {A B : C} (r : ℝ) (f : Series A B) : Prop :=
  LWeight r (fun _ : Unit => 0) (fun _ => 0) (fun _ => f)

theorem LWeight.isLocal (h : LWeight r u w F) (i : I) : IsLocal r (F i) :=
  ((h.reindex (fun _ : Unit => i)).mono (.const _ (u i))).of_le_add
    (.const _ (w i)) fun _ => (zero_add _).ge

namespace IsLocal

variable {A B D : C} {f g : Series A B}

theorem lweight (h : IsLocal r f) (u : I → ℝ) :
    LWeight r u (fun _ => 0) (fun _ => f) :=
  (LWeight.reindex h (fun _ : I => ())).mono (.const _ 0)

theorem of_entire (h : IsEntire f) : IsLocal r f :=
  LWeight.of_entire (h.eWeight _)

theorem isEntire_iff : IsEntire f ↔ ∀ r, 0 ≤ r → IsLocal r f :=
  ⟨fun h _ _ => of_entire h, fun h => (eWeight_iff.mpr h).isEntire ()⟩

theorem restrict (h : IsLocal r f) {s} (hs : s ≤ r) : IsLocal s f :=
  LWeight.restrict h hs

theorem thicken (h : IsLocal r f) : ∃ R, max r 0 < R ∧ IsLocal R f :=
  LWeight.thicken h

theorem of_ocost_le (h : IsLocal r f)
    {E : Type*} [Category* E] [Preadditive E] [CostCat E] {X Y : E} {g : Series X Y}
    (hg : ∀ n t, ocost (g n) t ≤ ocost (f n) t) :
    IsLocal r g := LWeight.of_ocost_le h (fun _ => hg)

theorem const {f : A ⟶ B} (h : Tame f) : IsLocal r (Formal.const f) :=
  of_entire (.const h)

theorem id : IsLocal r (𝟙 (Formal.of A)) := of_entire (.id _)
theorem zero : IsLocal r (0 : Series A B) := of_entire .zero
theorem add (h : IsLocal r f) (k : IsLocal r g) : IsLocal r (f+g) := WSys.Law.add h k
theorem neg (h : IsLocal r f) : IsLocal r (-f) := WSys.Law.neg h
theorem sub (h : IsLocal r f) (k : IsLocal r g) : IsLocal r (f-g) := WSys.Good.sub h k
theorem smul {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    (h : IsLocal r f) (a : 𝕜) : IsLocal r (a • f) :=
  WSys.Good.smul_const h a

theorem comp {g : Series B D} (h : IsLocal r f) (k : IsLocal r g) : IsLocal r (f ≫ g) :=
  (WSys.Law.comp h k).of_le fun _ => (zero_add _).le

end IsLocal

variable (C) in
/-- Depth category of propagators on a disk. -/
abbrev LCat (r : ℝ) := DCat (localSys.{0} C r)

abbrev LWt {X Y : I → DSeq (Formal C)} (r : ℝ) (u : I → ℝ) (l : I → Label) (w : I → ℝ)
    (F : ∀ i, Mat (X i) (Y i)) :=
  DWt (localSys C r) u l (fun _ => ()) w F

abbrev LBound {X Y : DSeq (Formal C)} (r : ℝ) (l : Label) (f : Mat X Y) :=
  DBound (localSys.{0} C r) l () f

end Lv

open Lv
variable {C} {I : Type*} {r : ℝ} {u w : I → ℝ} {l : I → Label}

theorem WSys.Good.lweight {X Y : I → Formal C} {F : ∀ i, X i ⟶ Y i} {k}
    (h : (localSys C r).Good u k w F) : LWeight r u w F := h

theorem of_lweight {X Y : I → Formal C} {F : ∀ i, X i ⟶ Y i} {k}
    (h : LWeight r u w F) : (localSys C r).Good u k w F := h

variable {X Y : I → DSeq (Formal C)} {F : ∀ i, Mat (X i) (Y i)}

theorem DWt.lbound (h : LWt r u l w F) (i : I) :
    LBound r (l i) (F i) := (h.toBound i).transfer _

theorem DWt.toLocal (h : EWt u l w F) (r : ℝ) : LWt r u l w F :=
  { h with entries := LWeight.of_entire h.entries.eweight }

theorem DWt.lrestrict (h : LWt r u l w F) {s} (hs : s ≤ r) : LWt s u l w F :=
  { h with entries := h.entries.lweight.restrict hs }

theorem MatSystem.Hom.lbound {A B : LCat C r} (f : A ⟶ B) :
    ∃ l, LBound r l f.mat :=
  let ⟨_,_,h⟩ := f.bound; ⟨_,h⟩

theorem Lv.eWt_iff : EWt u l w F ↔ ∀ r, 0 ≤ r → LWt r u l w F :=
  ⟨fun h _ _ => h.toLocal _, fun h =>
    { h 0 le_rfl with entries := eWeight_iff.mpr (fun r hr => (h r hr).entries.lweight) }⟩

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
