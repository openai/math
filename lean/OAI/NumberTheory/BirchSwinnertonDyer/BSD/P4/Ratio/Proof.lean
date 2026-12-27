module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.FiniteDeck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BoardAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Away

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section
namespace BSD.P4.Ratio
open P2 SharedCat

open P3

/-!
## Lack of contact gives a p-free guard

Our orientation: seam in y units (first label), guard at x (second),
times y minus x.
-/

def Cold (p : Nat.Primes) (A B : Cut Seam) : Prop :=
  ∀ ⦃u v : TimeAxis⦄, 0 < A.val u → 0 < B.val v → ∀ q : Phase p, u • q ≠ v • q

variable {p : Nat.Primes} {A B : Cut Seam}

lemma Cold.symm (h : Cold p A B) : Cold p B A :=
  fun _ _ hu hv q ↦ (h hv hu q).symm

lemma Cold.apart (h : Cold p A B) : P2.apart A.val B.val := by
  intro z
  by_contra! hn
  exact h (lt_of_le_of_ne' (A.2 z) hn.1) (lt_of_le_of_ne' (B.2 z) hn.2) (Phase.of p 1) rfl

lemma Cold.guard (h : Cold p A B) (ha : A.val.Compact) (hb : B.val.Compact) :
    ∃ U : Cut Pole, Guards (Rx.ofSeam A.val) (Rx.ofSeam B.val) U.val ∧
      ∀ z : AbsPlace, z.base = .finite (ratPlace p) → U.val (.inl z) = 0 := by
  obtain ⟨i, hi⟩ := A.val.toProfile.level
  obtain ⟨j, hj⟩ := B.val.toProfile.level
  let F := i ⊔ j
  have ai : A.val.AtLevel F := hi.mono le_sup_left
  have bj : B.val.AtLevel F := hj.mono le_sup_right
  have hfin := finiteCosts_apart (F := F) A.2 B.2 h.apart ha hb
  refine ⟨⟨_, leastGuard_nonneg F _ _⟩, hfin.guards ((Rx.atLevel_ofSeam ..).mpr ai)
    ((Rx.atLevel_ofSeam ..).mpr bj), ?_⟩
  intro z hz
  obtain ⟨q, hq⟩ := Phase.place_surjective (⟨z, hz⟩ : PhasePlace p)
  change (leastGuard F _ _) (.inl z) = _
  rw [← (leastGuard_level ..).down_res z]
  cases hv : z.res F with
  | infinite v =>
      have := (z.below F).trans hz
      rw [hv] at this
      cases this
  | finite v =>
      apply leastGuard_zero
      apply cost_fin_zero
      have hc := Phase.covers (q:=q) (v:=v) (by rw [hq]; exact hv)
      intro x y hx hy hxy
      obtain ⟨u,rfl⟩ := F.surjective_resTime x
      obtain ⟨v,rfl,e⟩ := (hc.lift_iff _ _).mp hxy
      rw [ai.down_resTime] at hx
      rw [bj.down_resTime] at hy
      exact h hx hy q e.symm

open Common WeilGroup

variable (ℓ : Nat.Primes) (n : ℕ)

def χ (g : GQ) : ZMod (ℓ.val ^ n) :=
  (cycMod ℚ (ℓ.val ^ n) g).val

lemma χ_mul (g h : GQ) : χ ℓ n (g*h) = χ ℓ n g * χ ℓ n h := by simp [χ]
lemma χ_inv (g : GQ) : χ ℓ n g * χ ℓ n g⁻¹ = 1 := by rw [← χ_mul]; simp [χ]

lemma χ_deck (hp : p ≠ ℓ) (w : WeilGroup p) (d : ℕ) (hw : w.deg = d) :
    χ ℓ n (deck w).g = (p.val ^ d : ℕ) := by
  have hi : (deck ((frob p ^ d)⁻¹ * w)).g ∈ (ratPlace p).inertia :=
    ⟨_, gal_mem _ (by simp [hw]), rfl⟩
  have hp' : (ratPlace p).p ≠ ℓ := hp
  have h := cyc_inertia _ hp' hi
  have hh : (deck (frob p)).g = (ratPlace p).arithFrob := rfl
  rw [map_mul, map_inv, map_pow, TimeType.mul_g, TimeType.inv_g, TimeType.pow_g, hh,
    map_mul, map_inv, map_pow, inv_mul_eq_one] at h
  rw [χ, ← cyc_toZModPow, ← h, Units.val_pow_eq_pow_val, cyc_arithFrob _ hp']
  simp
  rfl

lemma χ_level :
    ∃ F : Level, Function.FactorsThrough (χ ℓ n) F.res := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (ℓ.val ^ n)
  obtain ⟨F, hF⟩ := Level.exists_mem ζ
  refine ⟨F, fun a b e ↦ ?_⟩
  rw [χ, cycMod_unique _ h, χ, ← cycMod_spec _ h.pow_eq_one]
  change a (⟨ζ,hF⟩ : F) = b (⟨ζ,hF⟩ : F)
  rw [← Level.coe_res, ← Level.coe_res, e]

lemma deck_contact {u v : TimeAxis} (d : ℕ)
    (h : |u.t - v.t - d * Phase.period p| < Phase.period p)
    (q : Phase p) (e : u • q = v • q) :
    ∃ z : TimeAxis, ∃ w : WeilGroup p, u * z = (v * z) * deck w ∧ w.deg = d := by
  obtain ⟨z,rfl⟩ := Phase.of_surjective q
  obtain ⟨w,hw⟩ := (Phase.of_eq (p:=p) (x:=v*z) (y:=u*z)).mp e.symm
  have ht := congrArg TimeType.t hw
  simp at ht
  have he : u.t - v.t - d * Phase.period p = (w.deg - d : ℝ) * Phase.period p := by
    linarith
  rw [he, abs_mul, abs_of_pos (Phase.period_pos p), mul_lt_iff_lt_one_left (Phase.period_pos p)] at h
  have hh : |w.deg - d| < 1 := by exact_mod_cast h
  rw [Int.abs_lt_one_iff, sub_eq_zero] at hh
  exact ⟨z,w,hw,hh⟩

lemma χ_winding (hp : p ≠ ℓ) {u v : TimeAxis} (d : ℕ)
    (h : |u.t - v.t - d * Phase.period p| < Phase.period p)
    (q : Phase p) (e : u • q = v • q) :
    χ ℓ n u.g = (p.val ^ d : ℕ) * χ ℓ n v.g := by
  obtain ⟨z,w,hw,hh⟩ := deck_contact d h q e
  have hc := congrArg (fun a : TimeAxis ↦ χ ℓ n a.g) hw
  simp only [TimeType.mul_g, χ_mul, χ_deck ℓ n hp w d hh] at hc
  rw [← mul_one (χ ℓ n u.g), ← χ_inv ℓ n z.g, ← mul_assoc, hc]
  rw [mul_comm (χ ℓ n v.g * _), mul_assoc, mul_assoc, χ_inv, mul_one]

open Classical in
private lemma sum_color (F : Level) (M : Finset F.G) (S : Seam) (z : TimeAxis) :
    (∑ g ∈ M, S.color F g) z = if F.res z.g ∈ M then S z else 0 := by
  let f : Seam →+ ℝ := ⟨⟨fun s ↦ s z, rfl⟩, fun _ _ ↦ rfl⟩
  change f (∑ g ∈ M, S.color F g) = _
  rw [map_sum]
  change ∑ g ∈ M, S.color F g z = _
  simp

lemma compact_smaller (ha : A.val.Compact) (h : B ≤ A) : B.val.Compact := by
  obtain ⟨b,hb⟩ := ha
  exact ⟨b, fun z hz ↦ hb z ((lt_of_le_of_ne' (B.2 z) hz).trans_le (h z)).ne'⟩

open scoped SharedCat.Cut

namespace Palette

variable {T : Type*} {c : GQ → T} (lvl : ∃ F : Level, Function.FactorsThrough c F.res)
include lvl

lemma shutter (S : Cut Seam) (P : T → Prop) [DecidablePred P] :
    ∃ A : Cut Seam, ∀ z : TimeAxis,
      A.val z = if P (c z.g) then S.val z else 0 := by
  classical
  obtain ⟨F,hF⟩ := lvl
  let := Fintype.ofFinite F.G
  let M : Finset F.G := {g | ∃ a, F.res a = g ∧ P (c a)}
  have hm (a) : F.res a ∈ M ↔ P (c a) := by
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_,e,h⟩ ↦ hF e ▸ h, fun h ↦ ⟨a,rfl,h⟩⟩
  refine ⟨⟨∑ g ∈ M, S.val.color F g, Finset.sum_nonneg fun _ _ ↦ Seam.color_nonneg S.2 _ _⟩, ?_⟩
  intro z
  simp only [sum_color, hm]

lemma dye (S : Cut Seam) (P : T → Prop) :
    ∃ A B : Cut Seam, S = A + B ∧
      (∀ z, 0 < A.val z → P (c z.g)) ∧
      (∀ z, 0 < B.val z → ¬ P (c z.g)) := by
  classical
  obtain ⟨A,hA⟩ := shutter lvl S P
  obtain ⟨B,hB⟩ := shutter lvl S fun a ↦ ¬ P a
  refine ⟨A,B,Subtype.ext (Seam.ext fun z ↦ ?_),fun z ↦ ?_,fun z ↦ ?_⟩
  · change S.val z = A.val z + B.val z
    by_cases h : P (c z.g) <;> simp [hA,hB,h]
  · contrapose!
    intro h
    simp [hA,h]
  · contrapose!
    intro h
    simp [hB,h]

lemma split [Finite T] {E : Cut Seam}
    (agr : ∀ u v, 0 < E.val u → 0 < E.val v → ∀ q : Phase p, u • q = v • q → c u.g = c v.g)
    {P : Cut Seam → Prop}
    (color : ∀ e ≤ E, ∀ r, (∀ u, 0 < e.val u → c u.g = r) → P e)
    (join : ∀ a b, a+b ≤ E → Cold p a b → P a → P b → P (a+b)) : P E := by
  classical
  let := Fintype.ofFinite T
  suffices ∀ t : Finset (T), ∀ e ≤ E,
      (∀ u, 0 < e.val u → c u.g ∈ t) → P e from
    this Finset.univ E le_rfl fun _ _ ↦ Finset.mem_univ _
  intro t
  induction t using Finset.induction with
  | empty =>
    intro e he h
    exact color e he (c 1) fun u hu ↦ (Finset.notMem_empty _ (h u hu)).elim
  | insert r t _ ih =>
    intro e he h
    obtain ⟨a,b,rfl,ha,hb⟩ := dye lvl e (· = r)
    have ea : a ≤ a+b := le_self_add
    have eb : b ≤ a+b := le_add_self
    refine join a b he ?_ (color a (ea.trans he) r ha) (ih b (eb.trans he) ?_)
    · intro u v hu hv q w
      have hs := agr v u (hv.trans_le ((eb.trans he) v)) (hu.trans_le ((ea.trans he) u))
      exact hb v hv ((hs q w.symm).trans (ha u hu))
    · intro u hu
      exact (Finset.mem_insert.mp (h u (hu.trans_le (eb u)))).resolve_left (hb u hu)

end Palette

lemma dye (S : Cut Seam) (P : ZMod (ℓ.val ^ n) → Prop) :
    ∃ A B : Cut Seam, S = A + B ∧
      (∀ z, 0 < A.val z → P (χ ℓ n z.g)) ∧
      (∀ z, 0 < B.val z → ¬ P (χ ℓ n z.g)) := by
  exact Palette.dye (χ_level ℓ n) S P

lemma split (hp : p ≠ ℓ) {E : Cut Seam}
    (span : ∀ u v, 0 < E.val u → 0 < E.val v → |u.t - v.t| < Real.log p.val)
    {P : Cut Seam → Prop}
    (color : ∀ e ≤ E, ∀ r, (∀ u, 0 < e.val u → χ ℓ n u.g = r) → P e)
    (join : ∀ a b, a+b ≤ E → Cold p a b → P a → P b → P (a+b)) : P E := by
  apply Palette.split (χ_level ℓ n) _ color join
  intro u v hu hv q eq
  simpa using χ_winding ℓ n hp 0 (by simpa [Phase.period] using span u v hu hv) q eq

lemma match_color (hp : p ≠ ℓ) {e H : Cut Seam} (d : ℕ)
    (near : ∀ u v, 0 < e.val u → 0 < H.val v →
      |u.t - v.t - d * Real.log p.val| < Real.log p.val)
    (r) (he : ∀ u, 0 < e.val u → χ ℓ n u.g = r) :
    ∃ a b : Cut Seam, H = a + b ∧ Cold p e b ∧
      ∀ v, 0 < a.val v → (p.val ^ d : ℕ) * χ ℓ n v.g = r := by
  obtain ⟨a,b,rfl,ha,hb⟩ := dye ℓ n H fun c ↦ (p.val ^ d : ℕ) * c = r
  refine ⟨a,b,rfl,?_,ha⟩
  intro u v hu hv q w
  have eb : b ≤ a+b := le_add_self
  have := χ_winding ℓ n hp d (near u v hu (hv.trans_le (eb v))) q w
  exact hb v hv (this.symm.trans (he u hu))

end BSD.P4.Ratio
end

noncomputable section
namespace BSD.P4.Ratio
open P2 SharedCat

open QSlot _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

/-!
## Splitting principle for Ratio
-/

section

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C]
variable {F G : T ⥤ C} {ps qs : List (Cut T)} {a b : Cut T}

lemma consMore (ps : List (Cut T)) (a : Cut T) :
    Restr F ps (a :: ps) :=
  killed_of_subset _ (fun _ h ↦ List.mem_cons.mpr (.inr h))

lemma detect {d} (f g : Sat (QSlot F ps) (QSlot G ps) d)
    (kill : Killed (QSlot G ps) (a+b)) (reg : Reg (QSlot G (a :: ps)) b)
    (ha : f.descend (consMore ps a) (consMore ps a) =
          g.descend (consMore ps a) (consMore ps a))
    (hb : f.descend (consMore ps b) (consMore ps b) =
          g.descend (consMore ps b) (consMore ps b)) :
    f = g := by
  rw [Sat.descend_eq_descend_iff, res_cons_pi] at ha hb
  let H := QSlot G ps
  have hp := isPullback_shrink H (p := a) (q := b) reg
  ext x y e
  have hm : Mono ((π H [a+b]).app y) := by
    obtain ⟨t,ht⟩ := (π_isProjection H [a+b] y).factors (𝟙 _) (by
      intro c hc; obtain rfl := List.mem_singleton.mp hc; exact (Category.comp_id _).trans (kill y))
    have : Mono ((π H [a+b]).app y ≫ t) := by rw [ht]; infer_instance
    exact mono_of_mono _ t
  rw [← cancel_mono ((π H [a+b]).app y)]
  apply (hp.map ((evaluation T C).obj y)).hom_ext <;>
    simp only [evaluation_obj_map, shrink] <;>
    erw [Category.assoc (f.app ..),Category.assoc (g.app ..),π_res_app]
  · exact ha ..
  · exact hb ..

private lemma killed_split (h : Killed F (a+b)) (r : Reg F b) : Killed F a := by
  intro x
  let y := x + b
  let i : x ⟶ y := homOfLE (le_add_of_nonneg_right b.2)
  have : Mono (F.map i) := r.mono_map _ le_rfl
  rw [← cancel_mono (F.map i), zero_comp]
  dsimp [inc]
  rw [← Functor.map_comp]
  exact h.eq_zero _ (by change x - a + ((a : T) + b) ≤ x + b; rw [← add_assoc,sub_add_cancel])
end

open P3 LegTwist
variable {R : Realization} [R.World] {p ℓ : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R ℓ I} {ps qs : List (Cut (STw ℓ I))}
variable {x y : I} {s : Cut ℝ}

abbrev pp (p : Nat.Primes) (s : Cut ℝ) : Cut Pole :=
  WKey.duration (.finite (ratPlace p)) s

private lemma apart_pp {U : Cut Pole}
    (off : ∀ z : AbsPlace, z.base = .finite (ratPlace p) → U.val (.inl z) = 0) :
    apart U.val (pp p s).val := by
  intro z
  cases z with
  | inl z =>
    by_cases h : z.base = .finite (ratPlace p)
    · exact .inl (off z h)
    · right; simp [pp,Pole.atBase_inl,h]
  | inr z => right; simp [pp]

lemma unit_pin {V U : Cut Pole} (ap : apart U.val V.val)
    (pin : S.Killed ps (STw.ordPin ℓ x V)) (z : Wrd I) :
    UnitCut (S.slot z ps) (STw.ordPin ℓ x U) := by
  have hr : S.Restr [STw.ordPin ℓ x V] ps := by simp [pin]
  refine UnitCut.res ?_ (hr z)
  rw [UnitCut.iff_inc]
  apply ((S.isPMat z).toIsSheaf.iso_qslot_iff
    (regular_singleton.mpr (S.reg _ _))).mpr
  rw [STw.ordPin_apply,STw.ordPin_apply]
  apply (S.sliceFrame z).sliced.cr
  exact RefinesPole.apart_ordinary ap

variable {A B : Cut Seam}

lemma Cold.unit (h : Cold p A B) (ha : A.val.Compact) (hb : B.val.Compact)
    (ne : x ≠ y) (pin : S.Killed ps (STw.ordPin ℓ x (pp p s)))
    (ea : S.Killed ps (edgeCut y x A)) (z : Wrd I) :
    UnitCut (S.slot z ps) (edgeCut y x B) := by
  obtain ⟨U,g,off⟩ := h.symm.guard hb ha
  let Ur := (TMap.ofHom (ordinary (RefinedPole ℓ))).cut U
  have rule : FrameRule (seamCut y x B) (seamCut y x A) (unaryCut x Ur) :=
    .costEdges ne.symm hb ha h.symm.apart ⟨U.val,rfl,g⟩
  have f := (S.sliceFrame z).sliced
  have m := (S.isPMat z).toIsSheaf
  -- Regular pair and guard, as also Crown.killed_frameRule.
  have r : Regular (S.X z) [edgeCut y x B,edgeCut y x A] :=
    m.regular (f.clean_guard rule)
  have k : Killed (S.slot z [edgeCut y x B,edgeCut y x A]) (STw.ordPin ℓ x U) :=
    m.killed_qslot r (f.guarded rule).2
  have hr : S.Restr [edgeCut y x A] ps := by simp [ea]
  exact (unit_pin (apart_pp off) pin z).of_slides
    ((Sat.Slides.of_killed r.head (q:=STw.ordPin ℓ x U) k).descend (hr z))

omit [Finite I] [LinearOrder I] in
lemma edge_add (a b : Cut Seam) :
    (edgeCut y x (a+b) : Cut (STw ℓ I)) = edgeCut y x a + edgeCut y x b :=
  Subtype.ext (map_add (pair y x) a.val b.val)

variable {u v : Wrd I} {d : STw ℓ I}

/-- Reduce an equation to slots hearing an appropriately matched pair of colors.
The later seam E is split first; on each part H is already confined to the matching part.
-/
lemma reduce (prime : p ≠ ℓ) (ne : x ≠ y) (pin : S.Killed ps (STw.ordPin ℓ x (pp p s)))
    {E H : Cut Seam} (k : ℕ)
    (ek : S.Killed ps (edgeCut y x E)) (hk : S.Killed ps (edgeCut y x H))
    (ec : E.val.Compact) (hc : H.val.Compact)
    (span : ∀ z z', 0 < E.val z → 0 < E.val z' → |z.t - z'.t| < Real.log p.val)
    (near : ∀ z z', 0 < E.val z → 0 < H.val z' →
      |z.t - z'.t - k * Real.log p.val| < Real.log p.val)
    (f g : Sat (S.slot u ps) (S.slot v ps) d)
    (test : ∀ qs (hq : S.Restr ps qs), ∀ e ≤ E, ∀ h ≤ H, ∀ r,
      (∀ z, 0 < e.val z → χ ℓ S.n z.g = r) →
      (∀ z, 0 < h.val z → (p.val ^ k : ℕ) * χ ℓ S.n z.g = r) →
      S.Killed qs (edgeCut y x e) → S.Killed qs (edgeCut y x h) →
      f.descend (hq u) (hq v) = g.descend (hq u) (hq v)) :
    f = g := by
  let P (e : Cut Seam) := ∀ qs (hq : S.Restr ps qs), S.Killed qs (edgeCut y x e) →
    f.descend (hq u) (hq v) = g.descend (hq u) (hq v)
  suffices P E from by simpa only [Sat.descend_self] using this ps (S.restr_self _) ek
  apply split ℓ S.n prime span
  · intro e ee r color qs hq eh
    obtain ⟨a,b,sum,cold,matchA⟩ := match_color ℓ S.n prime k (e:=e) (H:=H)
      (fun z z' hz ↦ near z z' (hz.trans_le (ee z))) r color
    have ha : a ≤ H := sum.symm ▸ le_self_add
    have hb : b ≤ H := sum.symm ▸ le_add_self
    refine test qs hq e ee a ha r color matchA eh ?_
    intro w
    have t := hk.res hq w
    rw [sum, edge_add] at t
    exact killed_split t (cold.unit (compact_smaller ec ee)
      (compact_smaller hc hb) ne (pin.res hq) eh w).reg
  · intro a b le cold pa pb qs hq eh
    rw [edge_add] at eh
    have step {e : Cut Seam} : S.Restr ps (edgeCut y x e :: qs) :=
      hq.trans (fun _ ↦ consMore qs _)
    have hk' {e : Cut Seam} :
        S.Killed (edgeCut y x e :: qs) (edgeCut y x e) := S.killed (by simp)
    have ha : a ≤ E := le_self_add.trans le
    have hb : b ≤ E := le_add_self.trans le
    apply detect _ _ (eh v)
    · exact (cold.unit (compact_smaller ec ha) (compact_smaller ec hb) ne
        (pin.res step) hk' v).reg
    · rw [Sat.descend_descend,Sat.descend_descend]
      exact pa _ step hk'
    · rw [Sat.descend_descend,Sat.descend_descend]
      exact pb _ step hk'

end BSD.P4.Ratio
end

noncomputable section
namespace BSD.P4.Ratio
open P2 SharedCat

open P3 LegTwist
variable {R : Realization} [R.World] {p ℓ : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R ℓ I} {ps qs : List (Cut (STw ℓ I))}
variable {x y : I} {s : Cut ℝ}
open scoped Kronecker

abbrev board (x y : I) (p : Nat.Primes) (s : Cut ℝ) (e : Cut Seam) : WBoard I :=
  ⟨[(x, .finite (ratPlace p), pp p s)], [(y,x,e)]⟩

structure Lit (S : Sense R ℓ I) (ps : List (Cut (STw ℓ I))) (x y : I) (p : Nat.Primes)
    (s : Cut ℝ) (e : Cut Seam) : Prop where
  ne : x ≠ y
  prime : p ≠ ℓ
  compact : e.val.Compact
  edge : S.Killed ps (edgeCut y x e)
  pin : S.Killed ps (STw.ordPin ℓ x (pp p s))

lemma away (hp : p ≠ ℓ) :
    Place.finite (ratPlace p) ≠ .finite (ratPlace ℓ) :=
  fun e ↦ hp (congrArg FPlace.p (Place.finite.inj e))

variable {e h E H : Cut Seam}

lemma Lit.wf (l : Lit S ps x y p s e) :
    (board x y p s e).WFAt ℓ where
  pin := by
    intro r v q hp
    simp at hp
    rcases hp with ⟨rfl,rfl,rfl⟩
    exact ⟨away l.prime,s,le_rfl⟩
  edge := by
    intro i r E he
    simp at he
    exact he.2.2.symm ▸ l.compact
  nodup := by simp [l.ne]
  levels := by
    refine .star ?_
    intro i r E he
    simp at he
    simp [he.2.1, l.ne]

lemma Lit.restr (l : Lit S ps x y p s e) :
    S.Restr ((board x y p s e).scuts ℓ) ps := by
  simp [WBoard.scuts,l.pin,l.edge]

lemma Lit.acc (l : Lit S ps x y p s e) :
    S.Accurate (board x y p s e).Fits ps (board x y p s e).Labels :=
  S.accurate_board l.wf l.restr

abbrev X (i : I) (a : ℝ) := Wrd.ins (.plus .tate) i a

def hide (p : Nat.Primes) (x : I) (a : ℝ) : WAtom (X x a) 1 where
  key := .pin x (.finite (ratPlace p)) 0
  fee := []
  mat _ _ := 1

def seek (p : Nat.Primes) (y : I) (b : ℝ) : WAtom 1 (X y b) where
  key := .pin y (.finite (ratPlace p)) 0
  fee := []
  mat _ _ := 1

def bridge (p : Nat.Primes) (x y : I) (a b : ℝ) (w : Wrd I) :
    WOp (X x a * w) (X y b * w) :=
  ((WOp.atom (hide p x a)).comp (.atom (seek p y b))).right w

variable {a b c : ℝ} {w : Wrd I}

omit [Finite I] [LinearOrder I] in
lemma bridge_avail (hp : p ≠ ℓ) : (bridge p x y a b w).AvailAt ℓ := by
  apply WOp.AvailAt.right
  apply WOp.AvailAt.comp
  · refine WOp.pin_availAt ⟨?_, ?_, fun _ ↦ continuous_const, by intros; rfl⟩ rfl
      le_rfl (by simp [X]) (by simp)
    · simp [WAtom.WF,hide]
    · simpa [hide] using away hp
  · refine WOp.pin_availAt ⟨?_, ?_, fun _ ↦ continuous_const, by intros; rfl⟩ rfl
      le_rfl (by simp) (by simp [X])
    · simp [WAtom.WF,seek]
    · simpa [seek] using away hp

omit [Finite I] [LinearOrder I] in
lemma bridge_fits : ∀ k ∈ (bridge p x y a b w).keys, (board x y p s e).Fits k := by
  simp only [bridge, WOp.keys_right, WOp.keys_comp, WOp.keys_atom]
  rintro k hk
  simp at hk
  rcases hk with rfl|rfl
  · exact WBoard.Fits.pin (q:=pp p s) (by simp)
  · exact WBoard.Fits.leaf (r:=x) (e:=e) (q:=pp p s) (by simp) (by simp)

lemma Lit.heard (l : Lit S ps x y p s e) :
    (bridge p x y a b w).Heard S ps where
  ready := (bridge_avail l.prime).ready S
  listens k hk := S.listens_board l.wf l.restr (bridge_fits k hk)

omit [Finite I] [LinearOrder I] in
lemma test_bridge (m : ℕ) (g) :
    (bridge p x y a b w).testMat ℓ m g = 1 := by
  rw [WOp.testMat, bridge, WOp.mat_right, WOp.mat_comp]
  rw [WOp.mat_atom,WOp.mat_atom]
  unfold seek hide
  rw [one_mul,Matrix.one_kronecker_one]
  apply Matrix.map_one <;> simp

variable {t u : Bool} {U V : Pole}

omit [Finite I] [LinearOrder I] in
lemma test_hop (m : ℕ) (g) :
    (hop w y x b a E t U).testMat ℓ m g = χ ℓ m (g y / g x) • 1 := by
  rw [WOp.testMat, hop, WOp.mat_right, WOp.mat_tranSign]
  change ((Coeff.tate.act ℓ _ ⊗ₖ (1 : Matrix w.ι w.ι _)).map (PadicInt.toZModPow m)) = _
  rw [Coeff.tate_act, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, map_mul, smul_eq_mul,
    Common.cyc_toZModPow]
  simp [χ,Matrix.one_apply]

omit [Finite I] [LinearOrder I] in
lemma test_rise (m : ℕ) (g) :
    (rise w x c a).testMat ℓ m g = 1 := by
  rw [WOp.testMat,rise,WOp.mat_right,WOp.mat_cutoff,Matrix.one_kronecker_one]
  apply Matrix.map_one <;> simp

omit [Finite I] [LinearOrder I] in
lemma labels {g} (hg : (board x y p s e).Labels g) :
    ∃ t, 0 < e.val ⟨t,g y / g x⟩ :=
  hg.2 (i:=y) (r:=x) (e:=e) (by simp)

omit [Finite I] [LinearOrder I] in
lemma fitsHop (he : e ≤ E) :
    ∀ k ∈ (hop w y x b a E t U).keys, (board x y p s e).Fits k := by
  simp only [hop, WOp.keys_right, WOp.keys_tranSign_plus,List.mem_singleton, forall_eq]
  exact .spoke (by simp) he

lemma hop_props (he : (hop w y x b a E t U).Admits S ps) :
    y ≠ x ∧ E.val.Compact ∧ S.Killed ps (edgeCut y x E) ∧
      0 ≤ STw.ofTT ℓ (hop w y x b a E t U).cost := by
  have hw := he.ready.wf
  simp only [hop, WOp.wf_right, WOp.tranSign_plus, WAtom.op,
    WOp.wf_atom, WAtom.wf_tran] at hw
  obtain ⟨⟨ne,hc⟩,hU,-⟩ := hw
  refine ⟨ne,hc,he.restr.killed (List.mem_singleton_self _), ?_⟩
  rw [hop,WOp.cost_right,WOp.cost_tranSign]
  exact map_nonneg _ (map_nonneg _ hU)

lemma bridge_shows (l : Lit S ps x y p s e) (r : ZMod (ℓ.val ^ S.n)) :
    S.Shows (board x y p s e).Fits
      (r.val • ((bridge p x y a b w).eval S ps)) (fun _ ↦ r • 1) := by
  have hl : (bridge p x y a b w).Heard S ps := l.heard
  have eq : r.val • ((bridge p x y a b w).testMat ℓ S.n) = fun _ ↦ r • 1 := by
    funext g
    rw [Pi.smul_apply,test_bridge]
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [← eq]
  exact (hl.shows bridge_fits).nsmul _

/-- Move the E transport into H's matrix test. On a χ-constant piece,
it agrees with the constant-in-ordinary-coordinates bridge times that χ.
The latter can be tested using the pins again, without reference to E. -/
lemma relight
    (he : (hop w y x b a E t U).Admits S ps)
    (ee : e ≤ E)
    (le_ : Lit S ps x y p s e) (lh : Lit S ps x y p s h)
    {r} (color : ∀ z, 0 < e.val z → χ ℓ S.n z.g = r) :
    S.Shows (board x y p s h).Fits ((hop w y x b a E t U).eval S ps)
      (fun _ ↦ r • 1) := by
  have cost : STw.ofTT ℓ (bridge p x y a b w).cost ≤ STw.ofTT ℓ (hop w y x b a E t U).cost := by
    simpa [bridge, WAtom.cost, hide, seek] using (hop_props he).2.2.2
  have eq := le_.acc.eq (he.shows (fitsHop ee)) ((bridge_shows (w:=w) (a:=a) (b:=b) le_ r).relax cost) (by
    intro g hg
    obtain ⟨t',ht⟩ := labels hg
    rw [test_hop]
    have ec := color ⟨t', g y / g x⟩ ht
    change χ ℓ S.n (g y / g x) = r at ec
    rw [ec])
  rw [eq]
  exact (bridge_shows (w:=w) (a:=a) (b:=b) lh r).relax cost

lemma formulas_impl
    (prime : p ≠ ℓ)
    (pin : S.Killed ps (STw.ordPin ℓ x (WKey.duration (.finite (ratPlace p)) s)))
    {k : ℕ}
    (span : ∀ z z', 0 < E.val z → 0 < E.val z' → |z.t - z'.t| < Real.log p.val)
    (near : ∀ z z', 0 < E.val z → 0 < H.val z' →
      |z.t - z'.t - k * Real.log p.val| < Real.log p.val) :
    Formulas S ps p x E H k where
  ratio := by
    intro w y b a t u U V D he hh de dh
    obtain ⟨ne,ec,ek,-⟩ := hop_props he
    obtain ⟨-,hc,hk,-⟩ := hop_props hh
    apply reduce prime ne.symm pin k ek hk ec hc span near
    intro qs hq e ee h he' r color color' e' h'
    have le_ : Lit S qs x y p s e :=
      ⟨ne.symm,prime,compact_smaller ec ee,e',pin.res hq⟩
    have lh : Lit S qs x y p s h :=
      ⟨ne.symm,prime,compact_smaller hc he',h',pin.res hq⟩
    rw [Sat.descend_nsmul,Sat.descend_relax,Sat.descend_relax,he.descend hq,hh.descend hq]
    apply lh.acc.eq ((relight (he.res hq) ee le_ lh color).relax de)
      ((((hh.res hq).shows (fitsHop he')).relax dh).nsmul _)
    intro g hg
    obtain ⟨t',ht⟩ := labels hg
    have hr : (p.val ^ k : ℕ) * χ ℓ S.n (g y / g x) = r :=
      color' ⟨_,_⟩ ht
    rw [Pi.smul_apply,test_hop,← hr,mul_smul,Nat.cast_smul_eq_nsmul]
  trip := by
    intro w y b a c t u U V hrise he hh cost
    obtain ⟨ne,ec,ek,-⟩ := hop_props he
    obtain ⟨-,hc',hk,-⟩ := hop_props hh
    rw [edgeCut_rev] at hk
    have hc : H.val.Compact := by
      rw [← revCut_revCut H]
      exact hc'.transpose
    apply reduce prime ne.symm pin k ek hk ec hc span near
    intro qs hq e ee h he' r color color' e' h'
    have le_ : Lit S qs x y p s e :=
      ⟨ne.symm,prime,compact_smaller ec ee,e',pin.res hq⟩
    have lh : Lit S qs x y p s h :=
      ⟨ne.symm,prime,compact_smaller hc he',h',pin.res hq⟩
    rw [Sat.descend_nsmul,Sat.descend_relax,Sat.descend_id, Sat.descend_comp _ _ _ (hq _),
      Sat.descend_comp _ _ _ (hq _),hrise.descend hq,he.descend hq,hh.descend hq]
    have fitR : ∀ z ∈ (rise w x c a).keys, (board x y p s h).Fits z := by
      simp only [rise, WOp.keys_right, WOp.keys_cutoff,List.mem_singleton,forall_eq]
      exact .glob
    have fitH : ∀ z ∈ (hop w x y c b (revCut H) u V).keys, (board x y p s h).Fits z := by
      simp only [hop, WOp.keys_right, WOp.keys_tranSign_plus,List.mem_singleton,forall_eq]
      exact .spoke_rev (by simp) (WZone.revCut_mono he')
    apply lh.acc.eq ((((hrise.res hq).shows fitR).comp
        (relight (he.res hq) ee le_ lh color)).comp ((hh.res hq).shows fitH))
      ((Sense.Shows.id.relax cost).nsmul _)
    intro g hg
    obtain ⟨t',ht⟩ := labels hg
    have hr : (p.val ^ k : ℕ) * χ ℓ S.n (g y / g x) = r :=
      color' ⟨_,_⟩ ht
    rw [Pi.smul_apply,test_hop,test_rise]
    rw [mul_one, Matrix.mul_smul, mul_one, smul_smul, ← hr, mul_assoc,
      ← inv_div (g y) (g x), χ_inv,mul_one,Nat.cast_smul_eq_nsmul]
    rfl

end BSD.P4.Ratio
end

end OAI.NumberTheory.BirchSwinnertonDyer
