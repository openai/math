module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Realm.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Wild

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology

universe u

namespace Realm

variable {A : Arith.{u}} {X Y : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

open Cell

structure StableSeries (X : A.C) where
  E : ℕ → Env A
  x : Series X E
  stable : Stable x

instance : Preorder (StableSeries X) where
  le p q := Almost p.x q.x
  le_refl p := p.stable.self
  le_trans _ _ _ := Almost.trans

end Realm

open Realm

variable {A : Arith.{u}} {X Y : A.C}

/-- The lattice extending subobjects to allow completed scalar operations.
A representative lives over a varying auxiliary environment; representatives
must stabilize even when compared in *external* product. -/
def Realm (X : A.C) : Type u := Antisymmetrization (StableSeries X) (· ≤ ·)

namespace Realm

instance : PartialOrder (Realm X) :=
  inferInstanceAs (PartialOrder (Antisymmetrization ..))

open Cell

variable {E F G : ℕ → Env A} {x x' : Series X E} {y : Series X F} {z : Series X G}
variable {a b : Realm X}

def Stable.cls (h : Stable x) : Realm X :=
  toAntisymmetrization (α := StableSeries X) (· ≤ ·) ⟨E, x, h⟩

def Rep (a : Realm X) (x : Series X E) := ∃ h : Stable x, h.cls = a

theorem Stable.rep (h : Stable x) : Rep h.cls x := ⟨h, rfl⟩

theorem exists_rep (a : Realm X) : ∃ E x, @Rep _ _ E a x := by
  induction a using Quotient.inductionOn with
  | _ s => exact ⟨s.E, s.x, s.stable.rep⟩

namespace Rep

theorem unique (hx : Rep a x) (hx' : Rep b x) : a = b := by
  rcases hx with ⟨_, rfl⟩
  rcases hx' with ⟨_, rfl⟩
  rfl

theorem stable (hx : Rep a x) : Stable x := hx.choose

theorem self (hx : Rep a x) : Almost x x := hx.stable.self

theorem le_iff (hx : Rep a x) (hy : Rep b y) : a ≤ b ↔ Almost x y := by
  rcases hx with ⟨_, rfl⟩
  rcases hy with ⟨_, rfl⟩
  rfl

theorem le_iff_internal (hx : Rep a x) (hx' : Rep b x') :
    a ≤ b ↔ ∀ ε > 0, ∀ᶠ i in atTop, ILE (x i) (x' i) ε :=
  (hx.le_iff hx').trans (almost_internal hx'.self)

theorem le (hx : Rep a x) (hx' : Rep b x') (h : ∀ i, x i ≤ x' i) : a ≤ b :=
  (hx.le_iff_internal hx').mpr fun _ he => Eventually.of_forall fun i =>
    (ILE.of_le (h i)).weaken he.le

theorem transfer (hx : Rep a x) (h : Almost x y) (k : Almost y x) : Rep a y :=
  let sy := hx.stable.transfer h k
  ⟨sy, le_antisymm ((sy.rep.le_iff hx).mpr k) ((hx.le_iff sy.rep).mpr h)⟩

theorem subseq (hx : Rep a x) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    Rep a (fun i => x (u i)) :=
  hx.transfer (hx.stable tendsto_id hu) (hx.stable hu tendsto_id)

theorem congr (hx : Rep a x) (h : ∀ i, x i = x' i) : Rep a x' := (funext h : x = x') ▸ hx

theorem turn (hx : Rep a x) (f : ∀ i, Rewire (E i) (F i)) :
    Rep a (fun i => turn (x i) (f i)) := by
  apply hx.transfer
  · simpa only [Almost, xle_turn_right] using hx.self
  · simpa only [Almost, xle_turn_left] using hx.self

theorem upL (hx : Rep a x) (F : ℕ → Env A) : Rep a (fun i => upL (x i) (F i)) := by
  apply hx.transfer
  · simpa only [Almost, xle_upL_right] using hx.self
  · simpa only [Almost, xle_upL_left] using hx.self

theorem upR (hy : Rep b y) (E : ℕ → Env A) : Rep b (fun i => upR (E i) (y i)) :=
  (hy.upL E).turn _

end Rep

theorem rep_upR (E : ℕ → Env A) : Rep b (fun i => upR (E i) (y i)) ↔ Rep b y := by
  refine ⟨fun h => h.transfer ?_ ?_, (·.upR E)⟩
  · simpa only [Almost, xle_upR_right] using h.self
  · simpa only [Almost, xle_upR_left] using h.self

theorem pair_rep (a b : Realm X) :
    ∃ E, ∃ x y : Series X E, Rep a x ∧ Rep b y := by
  obtain ⟨E, x, hx⟩ := a.exists_rep
  obtain ⟨F, y, hy⟩ := b.exists_rep
  exact ⟨_, _, _, hx.upL F, hy.upR E⟩

private theorem exists_sup_rep (hx : Rep a x) (hx' : Rep b x') :
    ∃ c, IsLUB {a,b} c ∧ Rep c (fun i => x i ⊔ x' i) := by
  have h : Stable (fun i => x i ⊔ x' i) :=
    fun _ _ hu hv => (hx.stable hu hv).sup (hx'.stable hu hv)
  refine ⟨_, ?_, h.rep⟩
  rw [IsLUB, upperBounds_insert, upperBounds_singleton]
  refine ⟨⟨hx.le h.rep (fun _ => le_sup_left), hx'.le h.rep (fun _ => le_sup_right)⟩, ?_⟩
  rintro d ⟨ha,hb⟩
  obtain ⟨_, y, hy⟩ := d.exists_rep
  apply (h.rep.le_iff hy).mpr
  simpa only [sup_idem] using ((hx.le_iff hy).mp ha).sup ((hx'.le_iff hy).mp hb)

private theorem exists_inf_rep (hx : Rep a x) (hx' : Rep b x') :
    ∃ c, IsGLB {a,b} c ∧ Rep c (fun i => x i ⊓ x' i) := by
  have h : Stable (fun i => x i ⊓ x' i) :=
    fun _ _ hu hv => (hx.stable hu hv).inf (hx'.stable hu hv)
  refine ⟨_, ?_, h.rep⟩
  rw [IsGLB, lowerBounds_insert, lowerBounds_singleton]
  refine ⟨⟨h.rep.le hx (fun _ => inf_le_left), h.rep.le hx' (fun _ => inf_le_right)⟩, ?_⟩
  rintro d ⟨ha,hb⟩
  obtain ⟨_, y, hy⟩ := d.exists_rep
  apply (hy.le_iff h.rep).mpr
  simpa only [inf_idem] using ((hy.le_iff hx).mp ha).inf ((hy.le_iff hx').mp hb)

theorem has_sup (a b : Realm X) : ∃ c, IsLUB {a,b} c := by
  obtain ⟨_, _, _, hx, hx'⟩ := pair_rep a b
  exact (exists_sup_rep hx hx').imp fun _ => And.left

theorem has_inf (a b : Realm X) : ∃ c, IsGLB {a,b} c := by
  obtain ⟨_, _, _, hx, hx'⟩ := pair_rep a b
  exact (exists_inf_rep hx hx').imp fun _ => And.left

instance : Lattice (Realm X) := Lattice.ofIsLUBofIsGLB _ _
  (fun a b => (has_sup a b).choose_spec) (fun a b => (has_inf a b).choose_spec)

theorem Rep.sup (hx : Rep a x) (hx' : Rep b x') : Rep (a ⊔ b) (fun i => x i ⊔ x' i) := by
  obtain ⟨_, hc, hr⟩ := exists_sup_rep hx hx'
  rwa [← hc.unique isLUB_pair]

theorem Rep.inf (hx : Rep a x) (hx' : Rep b x') : Rep (a ⊓ b) (fun i => x i ⊓ x' i) := by
  obtain ⟨_, hc, hr⟩ := exists_inf_rep hx hx'
  rwa [← hc.unique isGLB_pair]

theorem nested_rep (h : a ≤ b) :
    ∃ E, ∃ x y : Series X E, Rep a x ∧ Rep b y ∧ ∀ i, x i ≤ y i := by
  obtain ⟨E, x, y, hx, hy⟩ := pair_rep a b
  exact ⟨E, _, _, inf_eq_left.mpr h ▸ hx.inf hy, hy, fun _ => inf_le_right⟩

instance : IsModularLattice (Realm X) := by
  refine ⟨fun {a} b {c} h => ?_⟩
  obtain ⟨E, x, z, hx, hz, hle⟩ := nested_rep h
  obtain ⟨F, y, hy⟩ := b.exists_rep
  have f := hx.upL F
  have g := hy.upR E
  have k := hz.upL F
  apply ((f.sup g).inf k).le (f.sup (g.inf k))
  intro i
  apply (sup_inf_assoc_of_le _ _).le
  rw [← sup_eq_right, ← upL_sup, sup_eq_right.mpr (hle _)]

theorem stable_base (p : Subobject X) (E : ℕ → Env A) :
    Stable (fun i => base p (E i)) :=
  fun _ _ _ _ => (almost_base ..).mpr le_rfl

/-- Embedding of integral subobjects. -/
def orig (p : Subobject X) : Realm X := (stable_base p (fun _ => Env.unit A)).cls

theorem rep_orig (p : Subobject X) (E : ℕ → Env A) :
    Rep (orig p) (fun i => base p (E i)) :=
  (stable_base p _).rep.transfer ((almost_base ..).mpr le_rfl) ((almost_base ..).mpr le_rfl)

@[simp] theorem orig_le {p q : Subobject X} : orig p ≤ orig q ↔ p ≤ q :=
  ((stable_base p _).rep.le_iff (stable_base q _).rep).trans (almost_base ..)

theorem orig_mono : Monotone (orig (X := X)) := fun _ _ h => orig_le.mpr h

@[simp] theorem orig_sup (p q : Subobject X) : orig (p ⊔ q) = orig p ⊔ orig q :=
  Rep.unique ((rep_orig _ (fun _ => Env.unit A)).congr (fun _ => base_sup ..))
    ((rep_orig p _).sup (rep_orig q _))

@[simp] theorem orig_inf (p q : Subobject X) : orig (p ⊓ q) = orig p ⊓ orig q :=
  Rep.unique ((rep_orig _ (fun _ => Env.unit A)).congr (fun _ => base_inf ..))
    ((rep_orig p _).inf (rep_orig q _))

instance : BoundedOrder (Realm X) where
  top := orig ⊤
  bot := orig ⊥
  le_top a := by
    obtain ⟨E, x, hx⟩ := a.exists_rep
    exact hx.le (rep_orig _ E) (fun _ => (base_top ..).ge.trans' le_top)
  bot_le a := by
    obtain ⟨E, x, hx⟩ := a.exists_rep
    exact (rep_orig _ E).le hx (fun _ => (base_bot ..).le.trans bot_le)

@[simp] theorem orig_top : orig (⊤ : Subobject X) = ⊤ := rfl
@[simp] theorem orig_bot : orig (⊥ : Subobject X) = ⊥ := rfl

def origHom (X : A.C) : BoundedLatticeHom (Subobject X) (Realm X) where
  toFun := orig
  map_sup' := orig_sup
  map_inf' := orig_inf
  map_top' := rfl
  map_bot' := rfl

end Realm

end BSD.P2.Wild

namespace BSD.P2.Wild

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology

universe u

namespace Realm

variable {A : Arith.{u}} {X Y : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

open Cell

variable {E F : ℕ → Env A} {x x' : Series X E} {y : Series X F}
variable {a b c : Realm X} {r s : ℝ}

lemma exists_wt (a : Realm X) : ∃ r, ∀ {E} {x : Series X E}, Rep a x →
    ∀ᶠ i in atTop, μ (x i) = r := by
  obtain ⟨F, y, hy⟩ := a.exists_rep
  obtain ⟨n, hn⟩ := stable_iff.mp hy.stable 1 one_pos
  refine ⟨μ (y n), fun {E} {x} hx => ?_⟩
  filter_upwards [eventually_ge_atTop n, (hx.le_iff hy).mp le_rfl 1 one_pos,
    (hy.le_iff hx).mp le_rfl 1 one_pos] with i hi hxy hyx
  exact le_antisymm (hxy.trans (hn i hi n le_rfl)).μ_le ((hn n le_rfl i hi).trans hyx).μ_le

lemma XLE.dist_le {E F : Env A} {x : Cell X E} {y : Cell X F}
    (h : XLE x y r) (k : XLE y x r) : dist (δ x) (δ y) ≤ r := by
  have e := le_antisymm h.μ_le k.μ_le
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨h.δ_le e, k.δ_le e.symm⟩

lemma Stable.δ_cauchy (hx : Stable x) : CauchySeq (fun i => δ (x i)) := by
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨n, hn⟩ := stable_iff.mp hx _ (half_pos he)
  exact ⟨n, fun i hi j hj => ((hn i hi j hj).dist_le (hn j hj i hi)).trans_lt (half_lt_self he)⟩

lemma exists_valn (a : Realm X) : ∃ r, ∀ {E} {x : Series X E}, Rep a x →
    Tendsto (fun i => δ (x i)) atTop (𝓝 r) := by
  obtain ⟨F, y, hy⟩ := a.exists_rep
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hy.stable.δ_cauchy
  refine ⟨r, fun {E} {x} hx => Metric.tendsto_nhds.mpr (fun ε he => ?_)⟩
  filter_upwards [(hx.le_iff hy).mp le_rfl _ (half_pos he),
    (hy.le_iff hx).mp le_rfl _ (half_pos he), Metric.tendsto_nhds.mp hr _ (half_pos he)]
    with i hxy hyx hir
  exact (dist_triangle _ _ _).trans_lt <|
    (add_lt_add_of_le_of_lt (hxy.dist_le hyx) hir).trans_eq (add_halves _)

/-- Rank. -/
def wt (a : Realm X) := (exists_wt a).choose

/-- Degree. -/
def valn (a : Realm X) := (exists_valn a).choose

lemma Rep.eventually_wt (hx : Rep a x) : ∀ᶠ i in atTop, μ (x i) = wt a :=
  (exists_wt a).choose_spec hx

lemma Rep.tendsto_valn (hx : Rep a x) : Tendsto (fun i => δ (x i)) atTop (𝓝 (valn a)) :=
  (exists_valn a).choose_spec hx

lemma wt_modular (a b : Realm X) : wt (a ⊔ b) + wt (a ⊓ b) = wt a + wt b := by
  obtain ⟨_, _, _, ha, hb⟩ := pair_rep a b
  obtain ⟨_, hu, hi, hm, hn⟩ := ((ha.sup hb).eventually_wt.and ((ha.inf hb).eventually_wt.and
    (ha.eventually_wt.and hb.eventually_wt))).exists
  rw [← hu, ← hi, μ_modular, hm, hn]

lemma valn_modular (a b : Realm X) :
    valn (a ⊔ b) + valn (a ⊓ b) = valn a + valn b := by
  obtain ⟨_, _, _, ha, hb⟩ := pair_rep a b
  have h := (ha.sup hb).tendsto_valn.add (ha.inf hb).tendsto_valn
  simp only [δ_modular] at h
  exact tendsto_nhds_unique h (ha.tendsto_valn.add hb.tendsto_valn)

@[simp] lemma wt_orig (p : Subobject X) : wt (orig p) = vol p := by
  obtain ⟨_, h⟩ := (rep_orig p (fun _ => Env.unit A)).eventually_wt.exists
  rw [← h, μ_base]

@[simp] lemma valn_orig (p : Subobject X) : valn (orig p) = subdeg p := by
  have h := (rep_orig p (fun _ => Env.unit A)).tendsto_valn
  simp only [δ_base] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

@[simp] lemma wt_top : wt (⊤ : Realm X) = mass X := by rw [← orig_top, wt_orig, vol_top]
@[simp] lemma valn_top : valn (⊤ : Realm X) = deg X := by rw [← orig_top, valn_orig, subdeg_top]
@[simp] lemma wt_bot : wt (⊥ : Realm X) = 0 := by rw [← orig_bot, wt_orig, vol, mass_bot]
@[simp] lemma valn_bot : valn (⊥ : Realm X) = 0 := by rw [← orig_bot, valn_orig, subdeg_bot]

lemma wt_mono : Monotone (wt (X := X)) := by
  intro a b h
  obtain ⟨_, _, _, ha, hb, hab⟩ := nested_rep h
  obtain ⟨_, hx, hy⟩ := (ha.eventually_wt.and hb.eventually_wt).exists
  rw [← hx, ← hy]
  exact μ_mono (hab _)

lemma wt_nonneg (a : Realm X) : 0 ≤ wt a := wt_bot (X := X) ▸ wt_mono bot_le
lemma wt_le (a : Realm X) : wt a ≤ mass X := wt_top ▸ wt_mono le_top

def gap (a b : Realm X) := valn (a ⊔ b) - valn b

/-- Directed gap bound (including generic containment). -/
structure GLE (a b : Realm X) (r : ℝ) : Prop where
  fin : wt (a ⊔ b) = wt b
  le : gap a b ≤ r

lemma gle_def : GLE a b r ↔ wt (a ⊔ b) = wt b ∧ gap a b ≤ r :=
  ⟨fun h => ⟨h.fin, h.le⟩, fun h => ⟨h.1,h.2⟩⟩

lemma gap_orig (p q : Subobject X) : gap (orig p) (orig q) = dgap p q := by
  rw [gap, ← orig_sup, valn_orig, valn_orig]; rfl

lemma gle_orig (p q : Subobject X) : GLE (orig p) (orig q) r ↔ GapLE p q r := by
  rw [gle_def, gap_orig, ← orig_sup, wt_orig, wt_orig, vol_sup_iff, gapLE_def]

lemma Rep.gle_internal (hx : Rep a x) (hy : Rep b x') :
    GLE a b r ↔ ∀ s > r, ∀ᶠ i in atTop, ILE (x i) (x' i) s := by
  have t : Tendsto (fun i => δ (x i ⊔ x' i) - δ (x' i)) atTop (𝓝 (gap a b)) :=
    (hx.sup hy).tendsto_valn.sub hy.tendsto_valn
  simp only [ile_iff]
  constructor
  · intro h s hs
    filter_upwards [(hx.sup hy).eventually_wt, hy.eventually_wt,
      t.eventually (gt_mem_nhds (h.le.trans_lt hs))] with i h1 h2 h3
    exact ⟨h1.trans (h.fin.trans h2.symm), h3.le⟩
  · intro h
    constructor
    · obtain ⟨_, hm, hn, he, _⟩ := ((hx.sup hy).eventually_wt.and <|
        hy.eventually_wt.and (h _ (lt_add_one r))).exists
      exact hm.symm.trans (he.trans hn)
    · exact le_of_forall_gt_imp_ge_of_dense fun s hs =>
        le_of_tendsto t ((h s hs).mono fun _ hi => hi.2)

lemma Rep.gle (hx : Rep a x) (hy : Rep b y) :
    GLE a b r ↔ ∀ s > r, ∀ᶠ i in atTop, XLE (x i) (y i) s :=
  (hx.upL _).gle_internal (hy.upR _)

@[simp] lemma gle_zero : GLE a b 0 ↔ a ≤ b := by
  obtain ⟨_, _, _, ha, hb⟩ := pair_rep a b
  exact (ha.gle hb).trans (ha.le_iff hb).symm

lemma gle_of_forall (h : ∀ s > r, GLE a b s) : GLE a b r :=
  ⟨(h _ (lt_add_one _)).fin, le_of_forall_gt_imp_ge_of_dense fun _ hs => (h _ hs).le⟩

lemma le_of_gle (h : ∀ s > 0, GLE a b s) : a ≤ b := gle_zero.mp (gle_of_forall h)

namespace GLE

lemma of_le (h : a ≤ b) : GLE a b 0 := gle_zero.mpr h

lemma nonneg (h : GLE a b r) : 0 ≤ r := by
  obtain ⟨_, _, _, ha, hb⟩ := pair_rep a b
  exact le_of_forall_gt_imp_ge_of_dense fun _ hs =>
    ((ha.gle hb).mp h _ hs).exists.choose_spec.nonneg

lemma weaken (h : GLE a b r) (h' : r ≤ s) : GLE a b s := ⟨h.fin,h.le.trans h'⟩

lemma trans (h : GLE a b r) (k : GLE b c s) : GLE a c (r+s) := by
  obtain ⟨_, _, ha⟩ := a.exists_rep
  obtain ⟨_, _, hb⟩ := b.exists_rep
  obtain ⟨_, _, hc⟩ := c.exists_rep
  rw [ha.gle hc]
  intro t ht
  obtain ⟨r', hr, hr'⟩ := exists_between (lt_sub_iff_add_lt.mpr ht)
  filter_upwards [(ha.gle hb).mp h _ hr, (hb.gle hc).mp k _ (lt_sub_comm.mp hr')]
    with i hi ki
  exact (hi.trans ki).weaken (add_sub_cancel _ _).le

variable {a' b' : Realm X}

lemma mono (h : GLE a b r) (ha : a' ≤ a) (hb : b ≤ b') : GLE a' b' r := by
  simpa using ((of_le ha).trans h).trans (of_le hb)

lemma sup (h : GLE a b r) (k : GLE a' b' s) : GLE (a ⊔ a') (b ⊔ b') (r+s) := by
  obtain ⟨_, _, _, ha, ha'⟩ := pair_rep a a'
  obtain ⟨_, _, _, hb, hb'⟩ := pair_rep b b'
  rw [(ha.sup ha').gle (hb.sup hb')]
  intro t ht
  obtain ⟨r', hr, hr'⟩ := exists_between (lt_sub_iff_add_lt.mpr ht)
  filter_upwards [(ha.gle hb).mp h _ hr, (ha'.gle hb').mp k _ (lt_sub_comm.mp hr')]
    with i hi ki
  exact (hi.sup ki).weaken (add_sub_cancel _ _).le

lemma sup_right (h : GLE a b r) (c : Realm X) : GLE (a ⊔ c) (b ⊔ c) r := by
  simpa using h.sup (of_le (le_refl c))

lemma sup_left (h : GLE a b r) (c : Realm X) : GLE (c ⊔ a) (c ⊔ b) r := by
  simpa using (of_le (le_refl c)).sup h

lemma inf (h : GLE a b r) (k : GLE a' b' s) : GLE (a ⊓ a') (b ⊓ b') (r+s) := by
  obtain ⟨_, _, _, ha, ha'⟩ := pair_rep a a'
  obtain ⟨_, _, _, hb, hb'⟩ := pair_rep b b'
  rw [(ha.inf ha').gle (hb.inf hb')]
  intro t ht
  obtain ⟨r', hr, hr'⟩ := exists_between (lt_sub_iff_add_lt.mpr ht)
  filter_upwards [(ha.gle hb).mp h _ hr, (ha'.gle hb').mp k _ (lt_sub_comm.mp hr')]
    with i hi ki
  exact (hi.inf ki).weaken (add_sub_cancel _ _).le

lemma inf_right (h : GLE a b r) (c : Realm X) : GLE (a ⊓ c) (b ⊓ c) r := by
  simpa using h.inf (of_le (le_refl c))

lemma inf_left (h : GLE a b r) (c : Realm X) : GLE (c ⊓ a) (c ⊓ b) r := by
  simpa using (of_le (le_refl c)).inf h

end GLE

lemma gle_nested (h : a ≤ b) : GLE b a r ↔ wt a = wt b ∧ valn b - valn a ≤ r := by
  rw [gle_def, gap, sup_eq_left.mpr h, eq_comm (a := wt b)]

lemma valn_mono (h : a ≤ b) (he : wt a = wt b) : valn a ≤ valn b :=
  sub_nonneg.mp ((gle_nested h).mpr ⟨he, le_rfl⟩).nonneg

lemma eq_of_valn (h : a ≤ b) (he : wt a = wt b) (hd : valn b ≤ valn a) : a = b :=
  le_antisymm h (gle_zero.mp ((gle_nested h).mpr ⟨he, sub_nonpos.mpr hd⟩))

/-- Sequential completeness for the directed gaps. -/
theorem complete (f : ℕ → Realm X)
    (h : ∀ ε > 0, ∃ n, ∀ i ≥ n, ∀ j ≥ n, GLE (f i) (f j) ε) :
    ∃ a, ∀ ε > 0, ∀ᶠ i in atTop, GLE (f i) a ε ∧ GLE a (f i) ε := by
  obtain ⟨u, _, up, ut⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose F x hx using (fun i => (f i).exists_rep)
  choose k hk using (fun i => stable_iff.mp (hx i).stable (u i) (up i))
  let y : Series X (fun i => F i (k i)) := fun i => x i (k i)
  have sy : Stable y := by
    rw [stable_iff]
    intro ε he
    obtain ⟨n, hn⟩ := h (ε/4) (by positivity)
    obtain ⟨m, hm⟩ := eventually_atTop.mp
      (ut.eventually (ge_mem_nhds (show 0 < ε/4 by positivity)))
    refine ⟨max n m, fun i hi j hj => ?_⟩
    rw [ge_iff_le, max_le_iff] at hi hj
    have gp := ((hx i).gle (hx j)).mp (hn i hi.1 j hj.1) (ε/2) (by linarith)
    obtain ⟨l, h₁, h₂, h₃⟩ := (gp.and ((eventually_ge_atTop (k i)).and
      (eventually_ge_atTop (k j)))).exists
    apply ((hk i _ le_rfl l h₂).trans (h₁.trans (hk j l h₃ _ le_rfl))).weaken
    linarith [hm i hi.2, hm j hj.2]
  refine ⟨sy.cls, fun ε he => ?_⟩
  obtain ⟨n, hn⟩ := stable_iff.mp sy _ (half_pos he)
  filter_upwards [eventually_ge_atTop n, ut.eventually (ge_mem_nhds (half_pos he))]
    with i hi hu
  rw [(hx i).gle sy.rep, sy.rep.gle (hx i)]
  constructor
  · intro s hs
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (k i)] with j hj hj'
    apply ((hk i j hj' _ le_rfl).trans (hn i hi j hj)).weaken
    linarith
  · intro s hs
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (k i)] with j hj hj'
    apply ((hn j hj i hi).trans (hk i _ le_rfl j hj')).weaken
    linarith

end Realm

end BSD.P2.Wild

end OAI.NumberTheory.BirchSwinnertonDyer
