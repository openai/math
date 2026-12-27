module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Realm.Stride

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology

universe u

namespace Realm

variable {A : Arith.{u}} {X Y : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

/-- A saturated grade with full-rank opposing incidence. Its modification
is a candidate scalar depth; a separated family provides Cauchy samples. -/
structure Reader (A : Arith.{u}) where
  B : A.C
  bundled : Bundle B
  p : Subobject B
  q : Subobject B
  sat : Saturated p
  full : liftCut (p ⊔ q) = ⊤
  pos : vol p < mass B

namespace Reader

attribute [instance] bundled

variable (r : Reader A)

def volm : ℝ := mass r.B - vol r.p

def price : ℝ := (deg r.B - subdeg (r.p ⊔ r.q)) / r.volm

lemma volm_pos : 0 < r.volm := sub_pos.mpr r.pos

lemma volm_eq : r.volm = mass r.p.quot := by
  exact (mass_quot r.p).symm

abbrev env : Env A := @Env.mk A r.p.quot r.sat (r.volm_pos.trans_eq r.volm_eq)

def sample : Alter r.env := r.q.push r.p.proj

def reading : Cell (𝟙_ A.C) r.env := Cell.front r.sample

lemma push_top : Subobject.push r.p.proj ⊤ = ⊤ := by
  rw [Subobject.push_top, Subobject.image_eq_top_iff]
  infer_instance

lemma own : r.p.push r.p.proj = ⊥ := by
  rw [← le_bot_iff, Subobject.push_le_iff_le_pull, Subobject.pull_proj_bot]

lemma push_pq : (r.p ⊔ r.q).push r.p.proj = r.sample := by
  rw [Subobject.push_sup, r.own, bot_sup_eq]; rfl

lemma sample_full : vol r.sample = mass r.env.obj := by
  rw [vol, ← size_liftCut, ← r.push_pq, liftCut_push, r.full, pushCut_top_of_epi, size_top]
  rfl

lemma μ_reading : Cell.μ r.reading = 1 := (Cell.μ_front_one _).mpr r.sample_full

lemma δ_reading : Cell.δ r.reading = - r.price := by
  have e := dgap_proj_sup ⊤ r.q r.p
  rw [r.push_top, sup_comm, dgap, dgap, top_sup_eq, top_sup_eq, subdeg_top, subdeg_top] at e
  rw [reading, Cell.δ_front _ r.μ_reading, price, ← e, ← neg_div, neg_sub, r.volm_eq]
  rfl

/-- Comparison inequality for a shallower test with prior. -/
def Deep (a p q : Subobject X) : Prop :=
  a ⊗ₛ r.q ≤ (p ⊗ₛ ⊤) ⊔ (q ⊗ₛ ⊤) ⊔ (a ⊗ₛ r.p)

/-- Comparison inequality for a deeper test. -/
def Shallow (p q : Subobject X) : Prop :=
  (⊤ : Subobject r.B) ⊗ₛ q ≤ (r.p ⊗ₛ ⊤) ⊔ (r.q ⊗ₛ ⊤) ⊔ (⊤ ⊗ₛ p)

variable {r} {a p q : Subobject X}

lemma Deep.sample (h : r.Deep a p q) :
    a ⊗ₛ r.sample ≤ (p ⊗ₛ ⊤) ⊔ (q ⊗ₛ ⊤) := by
  have e := Subobject.push_mono (X ◁ r.p.proj) h
  simp only [Subobject.push_sup, Subobject.push_tensor_whiskerLeft, r.push_top,
    r.own, Subobject.tensor_bot, sup_bot_eq] at e
  exact e

lemma Shallow.sample (h : r.Shallow p q) :
    q ⊗ₛ (⊤ : Alter r.env) ≤ (p ⊗ₛ ⊤) ⊔ (⊤ ⊗ₛ r.sample) := by
  have e := Subobject.push_mono (r.p.proj ▷ X) h
  simp only [Subobject.push_sup, Subobject.push_tensor_whiskerRight, r.push_top,
    r.own, Subobject.bot_tensor, bot_sup_eq] at e
  have e' := Subobject.push_mono (β_ _ _).hom e
  simp only [Subobject.push_sup, Subobject.push_tensor_braiding] at e'
  rw [sup_comm]
  exact e'

lemma Deep.xle {s : Reader A} (h : r.Deep ⊤ s.p s.q) :
    XLE r.reading s.reading 0 := by
  have e := Subobject.push_mono (s.p.proj ▷ r.env.obj) h.sample
  simp only [Subobject.push_sup, Subobject.push_tensor_whiskerRight, s.push_top,
    s.own, Subobject.bot_tensor, bot_sup_eq] at e
  have e' := Subobject.push_mono (β_ _ _).hom e
  simp only [Subobject.push_tensor_braiding] at e'
  rw [reading, reading, xle_front, zero_mul, gapLE_zero_iff]
  exact e'

lemma Deep.xle_rev {s : Reader A} (h : r.Deep ⊤ s.p s.q) :
    XLE s.reading r.reading (r.price - s.price) := by
  have e := h.xle
  rw [XLE, ILE, zero_mul, gapLE_zero_iff] at e
  rw [Realm.xle_rev, ile_iff, sup_eq_left.mpr e]
  simp [Cell.μ_upR, Cell.μ_upL, Cell.δ_upR, Cell.δ_upL, μ_reading, δ_reading]

/-- The canonical depth of a reading protocol. -/
def Follows (u : ℕ → Reader A) (s : Stride A) : Prop :=
  SRep s (fun i => (u i).sample)

variable {u : ℕ → Reader A} {s : Stride A}

theorem Follows.charge (hf : Follows u s) {c : ℝ}
    (hp : Tendsto (fun i => (u i).price) atTop (𝓝 c)) : s.charge = c := by
  have e : Rep s.sub (fun i => (u i).reading) := hf
  apply tendsto_nhds_unique _ hp
  simpa [δ_reading, Stride.charge] using e.tendsto_valn.neg

theorem Follows.upper [Bundle X] (hf : Follows u s)
    (h : ∀ᶠ i in atTop, (u i).Deep a p q) :
    act s (orig a) ≤ orig p ⊔ orig q := by
  rw [(SRep.act_orig hf a).le_iff_internal
    ((rep_orig p _).sup (rep_orig q _))]
  intro ε he
  exact h.mono fun _ hi => (ILE.of_le hi.sample).weaken he.le

theorem Follows.lower [Bundle X] (hf : Follows u s)
    (h : ∀ᶠ i in atTop, (u i).Shallow p q) :
    orig q ≤ orig p ⊔ act s ⊤ := by
  rw [← orig_top, (rep_orig q _).le_iff_internal
    ((rep_orig p _).sup (SRep.act_orig hf ⊤))]
  intro ε he
  exact h.mono fun _ hi => (ILE.of_le hi.sample).weaken he.le

end Reader

/-! ### Changing width, tensoring with a spectator -/

variable [Bundle X] [Bundle Y] {p q : Subobject X} {s : Stride A}

open Cell

lemma push_act_le (f : X ⟶ Y) (h : act s (orig p) ≤ orig q) :
    act s (orig (p.push f)) ≤ orig (q.push f) := by
  obtain ⟨E,_,he⟩ := s.exists_srep
  rw [(he.act_orig _).le_iff_internal (rep_orig ..)] at h ⊢
  intro ε he
  filter_upwards [h ε he] with i hi
  have m := hi.gapLE.push (f ▷ (E i).obj)
  simpa only [ILE, base, box, Subobject.push_tensor_whiskerRight] using m

private lemma smallerGap (Y : A.C) {ε : ℝ} (he : 0 < ε) : ∃ η > 0, mass Y * η ≤ ε := by
  have h : 0 < mass Y + 1 := by linarith [mass_nonneg Y]
  refine ⟨ε / (mass Y + 1), div_pos he h, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ h]
  linarith

lemma prepend_act_le (Y : A.C) [Bundle Y] (h : act s (orig p) ≤ orig q) :
    act s (orig ((⊤ : Subobject Y) ⊗ₛ p)) ≤ orig (⊤ ⊗ₛ q) := by
  obtain ⟨E,_,he⟩ := s.exists_srep
  rw [(he.act_orig _).le_iff_internal (rep_orig ..)] at h ⊢
  intro ε he
  obtain ⟨η,hη,hle⟩ := smallerGap Y he
  filter_upwards [h η hη] with i hi
  rw [ILE, ← gapLE_push_mono_iff (α_ _ _ _).hom]
  simp only [base, box, Subobject.push_tensor_associator]
  refine (hi.gapLE.top_tensor Y).weaken ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (mass_nonneg _)

lemma append_act_le (Y : A.C) [Bundle Y] (h : act s (orig p) ≤ orig q) :
    act s (orig (p ⊗ₛ (⊤ : Subobject Y))) ≤ orig (q ⊗ₛ ⊤) := by
  simpa only [Subobject.push_tensor_braiding] using
    push_act_le (β_ Y X).hom (prepend_act_le Y h)

lemma prepend_le_act (Y : A.C) [Bundle Y] (h : orig q ≤ orig p ⊔ act s ⊤) :
    orig ((⊤ : Subobject Y) ⊗ₛ q) ≤ orig (⊤ ⊗ₛ p) ⊔ act s ⊤ := by
  obtain ⟨E,_,he⟩ := s.exists_srep
  rw [← orig_top,
    (rep_orig ..).le_iff_internal ((rep_orig ..).sup (he.act_orig _))] at h
  rw [← orig_top, ← Subobject.tensor_top_top,
    (rep_orig ..).le_iff_internal ((rep_orig ..).sup (he.act_orig _))]
  intro ε he
  obtain ⟨η,hη,hle⟩ := smallerGap Y he
  filter_upwards [h η hη] with i hi
  rw [ILE, ← gapLE_push_mono_iff (α_ _ _ _).hom, Subobject.push_sup]
  simp only [base, box, Subobject.push_tensor_associator, ← Subobject.tensor_sup]
  refine (hi.gapLE.top_tensor Y).weaken ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (mass_nonneg _)

namespace Reader

private lemma cross_of_deep (r : Reader A) {E : ℕ → Env A} {d : ∀ i, Alter (E i)}
    (hs : SRep s d) (h : act s ⊤ ≤ orig r.p ⊔ orig r.q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, XLE (front (d i)) r.reading ε := by
  rw [← orig_top, ← orig_sup] at h
  have : Bundle r.env.obj := r.sat
  have k : act s (orig ⊤) ≤ orig r.sample := by
    rw [← r.push_top, ← r.push_pq]
    exact push_act_le _ h
  rw [(hs.act_orig ⊤).le_iff_internal (rep_orig ..)] at k
  filter_upwards [k _ (mul_pos he r.env.pos)] with i hi
  have p := hi.gapLE.push (β_ _ _).hom
  simp only [base, box, Subobject.push_tensor_braiding] at p
  rw [reading, xle_front, mul_comm (mass (E i).obj), ← mul_assoc]
  exact p

/-- Eventual coverage of all the samples bounds the limit. -/
lemma Follows.detect {t : Stride A} {r : ℕ → Reader A}
    (h : Follows r t) (cov : ∀ᶠ i in atTop, act s ⊤ ≤ orig (r i).p ⊔ orig (r i).q) :
    t ≤ s := by
  have rep : Rep t.sub (fun i => (r i).reading) := h
  obtain ⟨E,d,hs⟩ := s.exists_srep
  rw [Stride.le_def, hs.rep.le_iff rep]
  intro ε he
  obtain ⟨n,hn⟩ := stable_iff.mp hs.rep.stable _ (half_pos he)
  filter_upwards [eventually_ge_atTop n,cov] with i hi ci
  obtain ⟨j,hj,le⟩ := ((eventually_ge_atTop n).and
    ((r i).cross_of_deep hs ci (half_pos he))).exists
  simpa using (hn i hi j hj).trans le

end Reader

end Realm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
