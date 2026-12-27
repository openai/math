module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Lattice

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

open Cell

/-- A nonnegative scalar depth. These absorb the environment needed to
model modifications that are only formally scalar. -/
structure Stride (A : Arith.{u}) where
  sub : Realm (𝟙_ A.C)
  full : wt sub = 1

namespace Stride

variable {s t : Stride A}

theorem sub_inj : Function.Injective (sub (A := A)) := by
  rintro ⟨s,_⟩ ⟨t,_⟩ h
  cases h; rfl

theorem full_sup (s t : Stride A) : wt (s.sub ⊔ t.sub) = 1 :=
  le_antisymm ((wt_le _).trans_eq mass_unit) (s.full ▸ wt_mono le_sup_left)

theorem full_inf (s t : Stride A) : wt (s.sub ⊓ t.sub) = 1 := by
  have e := wt_modular s.sub t.sub
  rw [full_sup, s.full, t.full] at e
  exact add_left_cancel e

instance : PartialOrder (Stride A) := PartialOrder.lift (fun s => OrderDual.toDual s.sub) sub_inj

instance : Max (Stride A) := ⟨fun s t => ⟨_, full_inf s t⟩⟩

instance : Min (Stride A) := ⟨fun s t => ⟨_, full_sup s t⟩⟩

instance : Lattice (Stride A) :=
  Function.Injective.lattice (fun s => OrderDual.toDual s.sub) sub_inj .rfl .rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma le_def : s ≤ t ↔ t.sub ≤ s.sub := .rfl

lemma sub_sup (s t : Stride A) : (s ⊔ t).sub = s.sub ⊓ t.sub := rfl

lemma sub_inf (s t : Stride A) : (s ⊓ t).sub = s.sub ⊔ t.sub := rfl

instance : Zero (Stride A) := ⟨⟨⊤, by simp⟩⟩

lemma sub_zero : (0 : Stride A).sub = ⊤ := rfl

lemma nonneg (s : Stride A) : 0 ≤ s := by rw [le_def, sub_zero]; exact le_top

def charge (s : Stride A) := -valn s.sub

@[simp] lemma charge_zero : charge (0 : Stride A) = 0 := by
  rw [charge, sub_zero, valn_top, Neutral.deg_zero, neg_zero]

lemma charge_mono : Monotone (charge (A := A)) :=
  fun s t h => neg_le_neg (valn_mono (le_def.mp h) (t.full.trans s.full.symm))

lemma charge_nonneg (s : Stride A) : 0 ≤ charge s := charge_zero ▸ charge_mono s.nonneg

lemma eq_of_charge (h : s ≤ t) (k : charge t ≤ charge s) : s = t :=
  sub_inj (eq_of_valn (le_def.mp h) (t.full.trans s.full.symm) (neg_le_neg_iff.mp k)).symm

lemma charge_modular (s t : Stride A) :
    charge (s ⊔ t) + charge (s ⊓ t) = charge s + charge t := by
  rw [add_comm]
  simp only [charge, sub_sup, sub_inf, ← neg_add, valn_modular]

end Stride

variable {s t : Stride A}
variable {E F : ℕ → Env A} {d : ∀ i, Alter (E i)} {c : ∀ i, Alter (F i)}

def SRep (s : Stride A) (d : ∀ i, Alter (E i)) := Rep s.sub (fun i => front (d i))

lemma SRep.rep (h : SRep s d) : Rep s.sub (fun i => front (d i)) := h

lemma SRep.unique (h : SRep s d) (k : SRep t d) : s = t :=
  Stride.sub_inj (h.rep.unique k.rep)

lemma SRep.eventually_μ (h : SRep s d) : ∀ᶠ i in atTop, μ (front (d i)) = 1 :=
  h.rep.eventually_wt.mono fun _ hi => hi.trans s.full

lemma SRep.eventually_vol (h : SRep s d) : ∀ᶠ i in atTop, vol (d i) = mass (E i).obj :=
  h.eventually_μ.mono fun _ hi => (μ_front_one _).mp hi

lemma SRep.subseq (h : SRep s d) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    SRep s (fun i => d (u i)) := h.rep.subseq hu

lemma SRep.congr {d' : ∀ i, Alter (E i)} (h : SRep s d) (he : ∀ i, d i = d' i) :
    SRep s d' := (funext he : d = d') ▸ h

lemma SRep.reroute (h : SRep s d) (f : ∀ i, Rewire (E i) (F i)) :
    SRep s (fun i => reroute (d i) (f i)) :=
  (h.rep.turn f).congr fun _ => turn_front ..

lemma srep_back {x : Series (𝟙_ A.C) E} (hx : Rep s.sub x) :
    SRep s (fun i => back (x i)) := hx.congr fun _ => (front_back _).symm

lemma Stride.pair_srep (s t : Stride A) :
    ∃ E : ℕ → Env A, ∃ d c : ∀ i, Alter (E i), SRep s d ∧ SRep t c := by
  obtain ⟨_, _, _, hs, ht⟩ := pair_rep s.sub t.sub
  exact ⟨_, _, _, srep_back hs, srep_back ht⟩

lemma Stride.exists_srep (s : Stride A) : ∃ E : ℕ → Env A, ∃ d : ∀ i, Alter (E i), SRep s d := by
  obtain ⟨_, _, _, hs, _⟩ := s.pair_srep s
  exact ⟨_, _, hs⟩

lemma exists_srep_of_stable (h : Stable (fun i => front (d i)))
    (hd : ∀ i, vol (d i) = mass (E i).obj) : ∃ s : Stride A, SRep s d := by
  obtain ⟨i, hi⟩ := h.rep.eventually_wt.exists
  exact ⟨⟨h.cls, hi.symm.trans ((μ_front_one _).mpr (hd i))⟩, h.rep⟩

lemma srep_zero (E : ℕ → Env A) : SRep (0 : Stride A) (fun i => (⊤ : Alter (E i))) :=
  rep_orig ⊤ E

lemma SRep.sup {d' : ∀ i, Alter (E i)} (h : SRep s d) (k : SRep t d') :
    SRep (s ⊔ t) (fun i => d i ⊓ d' i) :=
  (h.rep.inf k.rep).congr fun _ => (front_inf ..).symm

lemma SRep.inf {d' : ∀ i, Alter (E i)} (h : SRep s d) (k : SRep t d') :
    SRep (s ⊓ t) (fun i => d i ⊔ d' i) :=
  (h.rep.sup k.rep).congr fun _ => (front_sup ..).symm

section Action

variable [Bundle X] {a b : Realm X} {x : Series X E}

lemma exists_act (s : Stride A) (a : Realm X) :
    ∃ b : Realm X, ∀ {E F : ℕ → Env A} {x : Series X E} {d : ∀ i, Alter (F i)}, Rep a x → SRep s d →
      Rep b (fun i => plug (x i) (d i)) := by
  obtain ⟨_, _, hy⟩ := a.exists_rep
  obtain ⟨_, _, hc⟩ := s.exists_srep
  refine ⟨_, fun hx hd => (hy.stable.plug hc.rep.stable).rep.transfer ?_ ?_⟩
  · exact ((hy.le_iff hx).mp le_rfl).plug ((hc.rep.le_iff hd.rep).mp le_rfl)
  · exact ((hx.le_iff hy).mp le_rfl).plug ((hd.rep.le_iff hc.rep).mp le_rfl)

/-- Modify by a scalar depth. -/
def act (s : Stride A) (a : Realm X) := (exists_act s a).choose

lemma Rep.act (hx : Rep a x) (hc : SRep s c) :
    Rep (act s a) (fun i => plug (x i) (c i)) := (exists_act s a).choose_spec hx hc

lemma SRep.act_orig (h : SRep s d) (p : Subobject X) :
    Rep (act s (orig p)) (fun i => box p (d i)) :=
  (rep_upR (fun _ => Env.unit A)).mp (((rep_orig p _).act h).congr fun _ => plug_base ..)

@[simp] lemma wt_act (s : Stride A) (a : Realm X) : wt (act s a) = wt a := by
  obtain ⟨_, _, hx⟩ := a.exists_rep
  obtain ⟨_, _, hd⟩ := s.exists_srep
  obtain ⟨_, hi, hj, hk⟩ := ((hx.act hd).eventually_wt.and
    (hd.eventually_μ.and hx.eventually_wt)).exists
  rw [← hi, μ_plug _ _ hj, hk]

lemma valn_act (s : Stride A) (a : Realm X) :
    valn (act s a) = valn a - wt a * s.charge := by
  obtain ⟨_, _, hx⟩ := a.exists_rep
  obtain ⟨_, _, hd⟩ := s.exists_srep
  rw [Stride.charge, mul_neg, sub_neg_eq_add]
  apply tendsto_nhds_unique (hx.act hd).tendsto_valn
  apply (hx.tendsto_valn.add (hd.rep.tendsto_valn.const_mul (wt a))).congr'
  filter_upwards [hd.eventually_μ, hx.eventually_wt] with i hi hj
  rw [δ_plug _ _ hi, hj]

lemma act_zero (a : Realm X) : act 0 a = a := by
  obtain ⟨_, _, hx⟩ := a.exists_rep
  exact (hx.act (srep_zero (fun _ => Env.unit A))).unique (hx.upL _)

lemma act_sup (s : Stride A) (a b : Realm X) :
    act s (a ⊔ b) = act s a ⊔ act s b := by
  obtain ⟨_, _, _, ha, hb⟩ := pair_rep a b
  obtain ⟨_, _, hd⟩ := s.exists_srep
  exact (((ha.sup hb).act hd).congr (fun _ => sup_plug ..)).unique
    ((ha.act hd).sup (hb.act hd))

lemma act_inf (s : Stride A) (a b : Realm X) :
    act s (a ⊓ b) = act s a ⊓ act s b := by
  obtain ⟨_, _, _, ha, hb⟩ := pair_rep a b
  obtain ⟨_, _, hd⟩ := s.exists_srep
  exact (((ha.inf hb).act hd).congr (fun _ => inf_plug ..)).unique
    ((ha.act hd).inf (hb.act hd))

lemma sup_act (s t : Stride A) (a : Realm X) :
    act (s ⊔ t) a = act s a ⊓ act t a := by
  obtain ⟨_, _, hx⟩ := a.exists_rep
  obtain ⟨_, _, _, hs, ht⟩ := s.pair_srep t
  exact ((hx.act (hs.sup ht)).congr (fun _ => plug_inf ..)).unique
    ((hx.act hs).inf (hx.act ht))

lemma inf_act (s t : Stride A) (a : Realm X) :
    act (s ⊓ t) a = act s a ⊔ act t a := by
  obtain ⟨_, _, hx⟩ := a.exists_rep
  obtain ⟨_, _, _, hs, ht⟩ := s.pair_srep t
  exact ((hx.act (hs.inf ht)).congr (fun _ => plug_sup ..)).unique
    ((hx.act hs).sup (hx.act ht))

lemma act_mono (s : Stride A) : Monotone (act (X := X) s) := by
  intro a b h
  rw [← sup_eq_right, ← act_sup, sup_eq_right.mpr h]

lemma act_anti (a : Realm X) (h : s ≤ t) : act t a ≤ act s a := by
  rw [← inf_eq_right, ← sup_act, sup_eq_right.mpr h]

lemma act_le (s : Stride A) (a : Realm X) : act s a ≤ a :=
  (act_anti a s.nonneg).trans_eq (act_zero a)

lemma gle_act (s : Stride A) {r : ℝ} : GLE (act s a) (act s b) r ↔ GLE a b r := by
  rw [gle_def, gle_def, gap, ← act_sup, wt_act, wt_act, and_congr_right_iff]
  intro he
  rw [valn_act, valn_act, he, sub_sub_sub_cancel_right]
  rfl

@[simp] lemma act_le_act (s : Stride A) : act s a ≤ act s b ↔ a ≤ b := by
  rw [← gle_zero, gle_act, gle_zero]

lemma act_sat {p : Subobject X} (hp : Saturated p) (s : Stride A) :
    act s (orig p) = orig p ⊓ act s ⊤ := by
  obtain ⟨E, _, hd⟩ := s.exists_srep
  exact ((hd.act_orig p).congr (fun _ => hp.tensor_eq_inf _)).unique
    ((rep_orig p E).inf (hd.act_orig ⊤))

lemma act_le_act_iff (ha : 0 < wt a) : act s a ≤ act t a ↔ t ≤ s := by
  refine ⟨fun h => ?_, act_anti _⟩
  have e := congrArg valn (show act (s ⊔ t) a = act s a by rw [sup_act, inf_eq_left.mpr h])
  rw [valn_act, valn_act, sub_right_inj] at e
  exact sup_eq_left.mp (Stride.eq_of_charge le_sup_left (mul_left_cancel₀ ha.ne' e).le).symm

end Action

instance : Add (Stride A) where
  add s t := ⟨act t s.sub, by rw [wt_act, s.full]⟩

lemma Stride.sub_add (s t : Stride A) : (s + t).sub = act t s.sub := rfl

lemma SRep.add (h : SRep s d) (k : SRep t c) :
    SRep (s+t) (fun i => cross (d i) (c i)) :=
  (h.rep.act k).congr fun _ => plug_front ..

protected lemma Stride.comm (s t : Stride A) : s+t = t+s := by
  obtain ⟨_, _, hs⟩ := s.exists_srep
  obtain ⟨_, _, ht⟩ := t.exists_srep
  exact (((hs.add ht).reroute (fun _ => Rewire.braid ..)).congr (fun _ => reroute_braid ..)).unique
    (ht.add hs)

lemma add_act [Bundle X] (s t : Stride A) (a : Realm X) :
    act (s+t) a = act t (act s a) := by
  obtain ⟨_, _, hx⟩ := a.exists_rep
  obtain ⟨_, _, hs⟩ := s.exists_srep
  obtain ⟨_, _, ht⟩ := t.exists_srep
  exact (hx.act (hs.add ht)).unique
    ((((hx.act hs).act ht).turn (fun _ => Rewire.associ ..)).congr (fun _ => plug_associ ..))

namespace Stride

instance : AddCommMonoid (Stride A) where
  add_assoc s t r := sub_inj (add_act t r s.sub).symm
  add_zero s := sub_inj (act_zero s.sub)
  zero_add s := (Stride.comm ..).trans (sub_inj (act_zero s.sub))
  add_comm := Stride.comm
  nsmul := nsmulRec

instance : IsOrderedCancelAddMonoid (Stride A) where
  add_le_add_left s t h r := act_mono r (le_def.mp h)
  le_of_add_le_add_left r s t := by
    rw [add_comm r, add_comm r, le_def, sub_add, sub_add, act_le_act]
    exact le_def.mpr

@[simp] lemma charge_add (s t : Stride A) : charge (s+t) = charge s + charge t := by
  rw [charge, sub_add, valn_act, s.full, one_mul, neg_sub, sub_eq_add_neg, add_comm]
  rfl

lemma sup_add (s t r : Stride A) : (s ⊔ t) + r = (s+r) ⊔ (t+r) :=
  sub_inj (act_inf ..)

lemma inf_add (s t r : Stride A) : (s ⊓ t) + r = (s+r) ⊓ (t+r) :=
  sub_inj (act_sup ..)

end Stride

lemma SRep.le_iff {d' : ∀ i, Alter (E i)} (h : SRep s d) (k : SRep t d') :
    s ≤ t ↔ ∀ ε > 0, ∀ᶠ i in atTop, GapLE (d' i) (d i) (ε * mass (E i).obj) := by
  simp only [Stride.le_def, k.rep.le_iff_internal h.rep, ile_front]

lemma SRep.le_push {d' : ∀ i, Alter (E i)} {c' : ∀ i, Alter (F i)} {s₂ t₂ : Stride A}
    (h : SRep s d) (k : SRep t d') (h₂ : SRep s₂ c) (k₂ : SRep t₂ c')
    (f : ∀ i, (E i).obj ⟶ (F i).obj) [∀ i, Mono (f i)]
    (hm : ∀ i, mass (E i).obj = mass (F i).obj)
    (hpush : ∀ i, (d i).push (f i) = c i) (hpush' : ∀ i, (d' i).push (f i) = c' i) :
    s ≤ t ↔ s₂ ≤ t₂ := by
  simp only [h.le_iff k, h₂.le_iff k₂, ← hpush, ← hpush', gapLE_push_mono_iff, hm]

private lemma rel_stable {q : ∀ i, Alter (E i)} (h : SRep s d) (k : SRep t q)
    (f : ∀ i, (F i).obj ⟶ (E i).obj) [∀ i, Mono (f i)]
    (hm : ∀ i, mass (F i).obj = mass (E i).obj)
    (hi : ∀ i, Subobject.push (f i) ⊤ = d i)
    (hj : ∀ i, (c i).push (f i) = q i) :
    Stable (fun i => front (c i)) := by
  intro a b ha hb ε he
  have g := (((h.subseq ha).add (k.subseq hb)).le_iff ((k.subseq ha).add (h.subseq hb))).mp
    (add_comm s t).le ε he
  filter_upwards [g] with i hi'
  rw [xle_front, ← gapLE_push_mono_iff (f (a i) ⊗ₘ f (b i)), Subobject.push_tensor,
    Subobject.push_tensor, hi, hi, hj, hj, hm, hm, ← mass_tensor]
  exact hi'

private lemma add_rel {q : ∀ i, Alter (E i)} (h : SRep s d) (k : SRep t q)
    {r : Stride A} (hc : SRep r c)
    (f : ∀ i, (F i).obj ⟶ (E i).obj) [∀ i, Mono (f i)]
    (hm : ∀ i, mass (F i).obj = mass (E i).obj)
    (hi : ∀ i, Subobject.push (f i) ⊤ = d i)
    (hj : ∀ i, (c i).push (f i) = q i) :
    s + r = t := by
  have hm' (i) : mass (E i ⊗ᵣ F i).obj = mass (E i ⊗ᵣ E i).obj := by
    simp only [mass_tensor, hm]
  let g (i) : (E i ⊗ᵣ F i).obj ⟶ (E i ⊗ᵣ E i).obj := (E i).obj ◁ f i
  have mg (i) : Mono (g i) := by unfold g; infer_instance
  have u (i) : (cross (d i) (c i)).push (g i) = cross (d i) (q i) := by
    simp only [g, cross, Subobject.push_tensor_whiskerLeft, hj]
  have v (i) : (cross (q i) (⊤ : Alter (F i))).push (g i) = cross (q i) (d i) := by
    simp only [g, cross, Subobject.push_tensor_whiskerLeft, hi]
  have k' := k.add (srep_zero F)
  rw [add_zero] at k'
  exact le_antisymm
    (((h.add hc).le_push k' (h.add k) (k.add h) g hm' u v).mpr (add_comm ..).le)
    ((k'.le_push (h.add hc) (k.add h) (h.add k) g hm' v u).mpr (add_comm ..).le)

lemma Stride.nested_srep (h : s ≤ t) :
    ∃ E : ℕ → Env A, ∃ d q : ∀ i, Alter (E i), SRep s d ∧ SRep t q ∧ (∀ i, q i ≤ d i) ∧
      (∀ i, vol (d i) = mass (E i).obj) ∧ (∀ i, vol (q i) = mass (E i).obj) := by
  obtain ⟨E, d, c, hd, hc⟩ := s.pair_srep t
  have hq := hd.sup hc
  rw [sup_eq_right.mpr h] at hq
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hd.eventually_vol.and hq.eventually_vol)
  have hu : Tendsto (fun i => max i n) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_id
  exact ⟨_, _, _, hd.subseq hu, hq.subseq hu, fun _ => inf_le_left,
    fun _ => (hn _ (le_max_right ..)).1, fun _ => (hn _ (le_max_right ..)).2⟩

instance : ExistsAddOfLE (Stride A) where
  exists_add_of_le {s t} h := by
    obtain ⟨E, d, q, hd, hq, hle, hdm, hqm⟩ := Stride.nested_srep h
    let F (i : ℕ) : Env A := ⟨d i, (E i).pos.trans_eq (hdm i).symm⟩
    let f (i : ℕ) : (F i).obj ⟶ (E i).obj := (d i).arrow
    have mf (i) : Mono (f i) := by unfold f; infer_instance
    let c (i : ℕ) : Alter (F i) := (q i).pull (f i)
    have hi (i) : Subobject.push (f i) ⊤ = d i := Subobject.push_arrow_top _
    have hj (i) : (c i).push (f i) = q i := by
      unfold c
      rw [Subobject.push_pull, ← Subobject.push_top, hi,
        inf_eq_right.mpr (hle i)]
    have hv (i) : vol (c i) = mass (F i).obj := by
      rw [← vol_push (f i), hj, hqm]; exact (hdm i).symm
    obtain ⟨r, hc⟩ := exists_srep_of_stable (rel_stable hd hq f hdm hi hj) hv
    exact ⟨r, (add_rel hd hq hc f hdm hi hj).symm⟩

instance : CanonicallyOrderedAdd (Stride A) where
  le_add_self _ t := le_add_of_nonneg_left t.nonneg
  le_self_add _ t := le_add_of_nonneg_right t.nonneg

end Realm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
