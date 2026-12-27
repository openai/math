module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeIntervals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Collision.Collision
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Primary

open SharedCat

section

variable {X Y : Type*} [CompleteLattice X] [CompleteLattice Y]
  [MetricSpace X] [MetricSpace Y] [LengthLattice X] [LengthLattice Y]

structure Compares (s : Set (X × Y)) : Prop where
  bot : ⊥ ∈ s
  top : ⊤ ∈ s
  inf {x y} : x ∈ s → y ∈ s → x ⊓ y ∈ s
  sup {x y} : x ∈ s → y ∈ s → x ⊔ y ∈ s
  eq {x} : x ∈ s → size x.1 = size x.2

namespace Compares

variable {s : Set (X × Y)} (c : Compares s)
include c

lemma extend : Compares (closure s) where
  bot := subset_closure c.bot
  top := subset_closure c.top
  inf hx hy := by
    apply map_mem_closure (f := fun z : (X × Y) × (X × Y) ↦ z.1 ⊓ z.2) (s := s ×ˢ s) (x := (_, _))
      ((continuous_fst.fst.inf continuous_snd.fst).prodMk
        (continuous_fst.snd.inf continuous_snd.snd))
    · rw [closure_prod_eq]; exact ⟨hx,hy⟩
    · exact fun _ h ↦ c.inf h.1 h.2
  sup hx hy := by
    apply map_mem_closure (f := fun z : (X × Y) × (X × Y) ↦ z.1 ⊔ z.2) (s := s ×ˢ s) (x := (_, _))
      ((continuous_fst.fst.sup continuous_snd.fst).prodMk
        (continuous_fst.snd.sup continuous_snd.snd))
    · rw [closure_prod_eq]; exact ⟨hx,hy⟩
    · exact fun _ h ↦ c.sup h.1 h.2
  eq hx := (isClosed_eq (continuous_size.comp continuous_fst)
    (continuous_size.comp continuous_snd)).closure_subset
      (closure_mono (fun _ h ↦ c.eq h) hx)

lemma isometry :
    Isometry (fun z : s ↦ z.1.1) ∧ Isometry (fun z : s ↦ z.1.2) := by
  have e (z w : s) : dist z.1.1 w.1.1 = dist z.1.2 w.1.2 := by
    rw [LengthLattice.dist_eq, LengthLattice.dist_eq]
    exact congrArg₂ _ (c.eq (c.sup z.2 w.2)) (c.eq (c.inf z.2 w.2))
  constructor <;> apply Isometry.of_dist_eq <;>
    intro z w <;> rw [Subtype.dist_eq, Prod.dist_eq, e z w, max_self]

variable [CompleteSpace X] [CompleteSpace Y]

/-- Given the collision property on the right, every related pair in
the closure has a pair of complements in the closure as well. -/
lemma finish
    (hit : ∀ v : Y, ∃ z ∈ s,
      v ⊓ z.2 = ⊥ ∧ size z.2 = (size (⊤ : Y) - size v)/4)
    {z} (hz : z ∈ closure s) :
    ∃ w ∈ closure s, z ⊓ w = ⊥ ∧ z ⊔ w = ⊤ := by
  choose g gm ga gb using hit
  let f : ℕ → X × Y := Nat.rec ⊥ (fun _ u ↦ u ⊔ g (z.2 ⊔ u.2))
  have hf : Monotone f := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  have fm (n) : f n ∈ s := by
    induction n with
    | zero => exact c.bot
    | succ _ ih => exact c.sup ih (gm _)
  have dis (n) : z.2 ⊓ (f n).2 = ⊥ := by
    induction n with
    | zero => change z.2 ⊓ ⊥ = ⊥; rw [inf_bot_eq]
    | succ n ih =>
      let v := z.2 ⊔ (f n).2
      have i : v ⊓ ((f n).2 ⊔ (g v).2) = (f n).2 := by
        rw [inf_comm, sup_inf_assoc_of_le _ (show (f n).2 ≤ v from le_sup_right),
          inf_comm, ga, sup_bot_eq]
      change z.2 ⊓ ((f n).2 ⊔ (g v).2) = _
      have e : z.2 ⊓ v = z.2 := inf_eq_left.mpr le_sup_left
      rw [← e, inf_assoc, i]
      exact ih
  obtain ⟨x,_,hx⟩ := LengthLattice.exists_limit_of_monotone
    (f := fun n ↦ (f n).1) (fun _ _ h ↦ (hf h).1)
  obtain ⟨y,_,hy⟩ := LengthLattice.exists_limit_of_monotone
    (f := fun n ↦ (f n).2) (fun _ _ h ↦ (hf h).2)
  have hy₁ : z.2 ⊓ y = ⊥ :=
    tendsto_nhds_unique (((continuous_const.inf continuous_id).tendsto _).comp hy)
      (tendsto_const_nhds.congr fun n ↦ (dis n).symm)
  have hy₂ : z.2 ⊔ y = ⊤ := by
    have t : Tendsto (fun n ↦ size (z.2 ⊔ (f n).2)) atTop (𝓝 (size (z.2 ⊔ y))) :=
      ((continuous_size.comp (continuous_const.sup continuous_id)).tendsto _).comp hy
    have e : size (z.2 ⊔ y) = size (z.2 ⊔ y) + (size (⊤ : Y) - size (z.2 ⊔ y))/4 := by
      refine tendsto_nhds_unique (t.comp (tendsto_add_atTop_nat 1))
        ((t.add ((t.const_sub _).div_const 4)).congr fun n ↦ ?_)
      change _ = size (z.2 ⊔ ((f n).2 ⊔ _))
      rw [← sup_assoc, ← gb, ← size_inf_add_size_sup, ga, size_bot, zero_add]
    exact eq_of_le_of_size_eq le_top (by linarith only [e])
  have mem : (x,y) ∈ closure s :=
    isClosed_closure.mem_of_tendsto (hx.prodMk_nhds hy) (.of_forall fun n ↦ subset_closure (fm n))
  have eq {a b : X × Y} (ha : a ∈ closure s) (hb : b ∈ closure s)
      (h : a.2 = b.2) : a = b :=
    congrArg Subtype.val (c.extend.isometry.2.injective (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) h)
  exact ⟨_, mem, eq (c.extend.inf hz mem) c.extend.bot hy₁,
    eq (c.extend.sup hz mem) c.extend.top hy₂⟩

end Compares
end

open _root_.CategoryTheory CategoryTheory Limits Subobject _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count

variable {σ : Scale} {F : Level} {a : Coords σ}

namespace Formula

/-- The interpretation on the literal wire with no prior. -/
def literal (φ : Formula F a) (v : ℝ) : Subobject (wire F a v) :=
  (φ.test.wireK v).push (feed F v v φ.f)

lemma fmap_literal (φ : Formula F a) (w : World σ F) (v : ℝ) :
    (φ.literal v).fmap w.inc = φ.read w v 0 := by
  rw [literal, fmap_push, read, base, World.anchor_zero, inf_top_eq]
  rfl

end Formula

namespace World

/-- Corresponding interpretations of formulas. Left: in width u
at prior p (inside the anchor; optionally embedded via a mono f,
writing b for the embedded anchor). Right: literally in width
u − mass(p). -/
def pp (w : World σ F) (p : Pole) {u : ℝ} {Z : w.C} (f : w.tape a u ⟶ Z) (b : Subobject Z) :
    Set (Set.Iic b × Subobject (wire F a (u-p.width))) :=
  {z | ∃ φ : Formula F a, z.1.val = (φ.read w u p).push f ∧ z.2 = φ.literal _}

variable {w : World σ F} {Z : w.C} {b : Subobject Z}
  {p : Pole} {u : ℝ} {f : w.tape a u ⟶ Z}

lemma mem_pp {z} (φ : Formula F a)
    (hl : z.1.val = (φ.read w u p).push f)
    (hr : z.2.fmap w.inc = φ.read w (u-p.width) 0) :
    z ∈ w.pp p f b := by
  refine ⟨φ,hl,?_⟩
  exact w.lenPres.isometry_fmap.injective (hr.trans (φ.fmap_literal _ _).symm)

variable [w.Good] [Mono f] (hp : Mark F p) (hu : p.width ≤ u)
  (hb : (w.anchor a u p).push f = b)
include hp hu hb

theorem compares_pp : Compares (w.pp p f b) := by
  have h₁ := (Pole.width_nonneg hp.nn).trans hu
  have h₂ := sub_nonneg.mpr hu
  constructor
  · refine mem_pp (Formula.zero ..) ?_ ?_
    · rw [Formula.read_zero, push_bot]; rfl
    · rw [Formula.read_zero]; exact fmap_bot _
  · refine mem_pp (Formula.all ..) ?_ ?_
    · rw [Formula.read_all,hb]; rfl
    · rw [Formula.read_all, anchor_zero]; exact fmap_top _
  · rintro ⟨x,_⟩ ⟨y,_⟩ ⟨φ,hx,rfl⟩ ⟨ψ,hy,rfl⟩
    refine mem_pp (φ.meet ψ) ?_ ?_
    · change x.val ⊓ y.val = _
      rw [Formula.read_meet _ _ _ h₁, push_inf]
      exact congrArg₂ _ hx hy
    · rw [Prod.snd_inf, fmap_inf, Formula.read_meet _ _ _ h₂]
      simp [Formula.fmap_literal]
  · rintro ⟨x,_⟩ ⟨y,_⟩ ⟨φ,hx,rfl⟩ ⟨ψ,hy,rfl⟩
    refine mem_pp (φ.join ψ) ?_ ?_
    · change x.val ⊔ y.val = _
      rw [Formula.read_join _ _ _ h₁, push_sup]
      exact congrArg₂ _ hx hy
    · rw [Prod.snd_sup, fmap_sup, Formula.read_join _ _ _ h₂]
      simp [Formula.fmap_literal]
  · rintro z ⟨φ,hx,hy⟩
    change size z.1.val = _
    rw [hx, size_push_of_mono, φ.size_eq _ hp hu]
    rw [hy, ← Formula.fmap_literal, w.lenPres.size_fmap]

omit [Mono f] in
lemma represents (φ : Formula F a) :
    ∃ x : Set.Iic b, x.val = (φ.read w u p).push f ∧
      (x, φ.literal _) ∈ w.pp p f b := by
  have h₁ := (Pole.width_nonneg hp.nn).trans hu
  have le : (φ.read w u p).push f ≤ b := hb ▸ push_mono _ (φ.read_le w h₁)
  exact ⟨⟨_,le⟩,rfl,φ,rfl,rfl⟩

theorem complements_pp {z} (hz : z ∈ closure (w.pp p f b)) :
    ∃ t ∈ closure (w.pp p f b), z ⊓ t = ⊥ ∧ z ⊔ t = ⊤ := by
  refine (compares_pp hp hu hb).finish ?_ hz
  let v := u-p.width
  have hv : 0 ≤ v := sub_nonneg.mpr hu
  intro U
  rw [size_top]
  change ∃ z ∈ w.pp p f b, U ⊓ z.2 = ⊥ ∧ size z.2 = (len (wire F a v) - size U) / 4
  rcases (size_le_len U).eq_or_lt with e | lt
  · refine ⟨_, (compares_pp hp hu hb).bot, ?_, ?_⟩ <;> simp [e,v]
  rw [len_wire, posPart_of_nonneg hv]
  have small : size U < cap F a * v :=
    lt.trans_eq ((len_wire ..).trans (by rw [posPart_of_nonneg hv]))
  have nonneg := size_nonneg U
  have pos : 0 < cap F a := pos_of_mul_pos_left (nonneg.trans_lt small) hv
  let s := ((cap F a * v - size U)/4) / cap F a
  have hs : 0 ≤ s := div_nonneg (by linarith) pos.le
  have es : cap F a * s = (cap F a * v - size U)/4 := mul_div_cancel₀ _ pos.ne'
  have hd : 0 ≤ v-s := by
    refine nonneg_of_mul_nonneg_right ?_ pos
    linarith
  have gap : 2 * len (wire F a s) + size U < len (wire F a (v-s)) := by
    rw [len_wire, len_wire, posPart_of_nonneg hd, posPart_of_nonneg hs]
    linarith
  obtain ⟨M,hM,he,hdis⟩ := Collision.evade gap
  obtain ⟨φ,hφ⟩ := Formula.exists_image w hd hM
  obtain ⟨x,_,hx⟩ := represents hp hu hb φ
  have lit : φ.literal v = imageSubobject (feed F s v M) := by
    apply w.lenPres.isometry_fmap.injective
    rw [φ.fmap_literal, hφ s v rfl hv, anchor_zero, push_top, fmap_image]
    rfl
  rw [lit] at hx
  rw [len_wire, posPart_of_nonneg hs, es] at he
  exact ⟨_,hx,(inf_comm ..).trans hdis,he⟩

end BSD.P2.Primary.World

end OAI.NumberTheory.BirchSwinnertonDyer
