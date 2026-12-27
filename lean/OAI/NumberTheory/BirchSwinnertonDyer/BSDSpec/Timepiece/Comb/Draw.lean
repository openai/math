module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Reversal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Recombine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Upper

/-!
# Primitive widths and masks; getting filtered mask basis from Verdict
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical
open Fur

variable {p : Nat.Primes} {E : Enamel p}

/-! ## From base transitivity to transitivity on H -/

namespace Twist

variable {A : Type*} [Ring A] [Calculus A] {G : Grid A} (T : Twist E G)

/-- Lift out of the split slot (the factor on H). -/
private lemma peel (P : G.Pair) {H : Set E.J} (h : IsClopen H) (u v : Fur E)
    (le : ∀ τ, u τ ≤ v τ) :
    ∃ q, (T.slot P (v.cut h)).rep * q = (T.slot P (v.cut h)).rep ∧
      (T.slot P u).rep * q * (T.slot P (u.cut h)).rep = (T.slot P u).rep * q := by
  let b (m : Fur E) (i : Bool) := if i then m.cut h else m.cut h.compl
  have branches (m : Fur E) : m.Branches (b m) := by
    apply of_fibers (fun τ => decide (τ ∈ H))
    intro i τ
    cases i <;> simp [b, cut_apply]
  obtain ⟨S⟩ := T.split P v _ (branches v)
  obtain ⟨D⟩ := T.split P u _ (branches u)
  have f (i) : (T.slot P (b u i)).rep * S.put true =
      if i then (T.slot P (b u i)).rep else 0 := by
    have e := T.shrink P (b u i) (b v i) (by
      intro τ
      cases i <;> simp only [b, ↓reduceIte, cut_apply, Bool.false_eq_true] <;>
        split <;> first | exact le τ | exact le_rfl)
    rw [← e, mul_assoc, S.read]
    cases i <;> simp
  refine ⟨S.put true, by simpa [b] using S.read true true, ?_⟩
  rw [mul_assoc]
  apply D.eq_of_branch
  intro i
  rw [← mul_assoc, f]
  cases i
  · simp
  · rw [_root_.ite_eq_left rfl]; exact (T.slot P _).rep_mul

private lemma path_shrink (F : G.Frame Tri) {u v : Fur E} (le : ∀ τ, u τ ≤ v τ) :
    let R m := path (T.slot (F.along xy) m) (T.slot (F.along yz) m)
    R u * R v = R u := by
  intro R
  exact absorb_mul
    (absorb ((T.leaf_same F u u).path_xy false 0) (map_absorb _ ((T.shrink _ _ _ le).write ..)))
    (absorb (Leaf.path_yz _ _ true 0) (map_absorb _ ((T.shrink _ _ _ le).write ..)))

private lemma tri_cut (F : G.Frame Tri) {H : Set E.J} (h : IsClopen H)
    (u v : Fur E) (le : ∀ τ, u τ ≤ v τ)
    (covers : (v.cut h).Covers (u.cut h) (u.cut h)) :
    let R m := path (T.slot (F.along xy) m) (T.slot (F.along yz) m)
    let V m := (T.slot (F.along xz) m).rep
    R u * onAxes xz (V u) = R u →
      R (u.cut h) * onAxes xz (V (u.cut h)) = R (u.cut h) := by
  intro R V hu
  have r : R (u.cut h) * R u = R (u.cut h) := T.path_shrink F (by
    intro τ; rw [cut_apply]; split
    · exact le_rfl
    · exact u.zero_le _)
  have a : R (u.cut h) * onAxes xz (V u) = R (u.cut h) := by rw [← r, mul_assoc, hu]
  have b : R (u.cut h) * onAxes xz (V (v.cut h)) = R (u.cut h) := T.triangle F _ _ _ covers
  obtain ⟨q, f, g⟩ : ∃ q, V (v.cut h) * q = V (v.cut h) ∧
      V u * q * V (u.cut h) = V u * q := T.peel _ h u v le
  have c : R (u.cut h) * onAxes xz q = R (u.cut h) := by rw [← b, mul_assoc, ← map_mul, f]
  rw [← c, ← a, mul_assoc (R _), mul_assoc, ← map_mul, ← map_mul, g]

lemma turns_of_base (H : E.Level) (F : G.Frame Tri) {r : ℝ} (hr : 0 ≤ r)
    (h : T.base.Turns F (r * H.toSubgroup.index)) : (T.weft H).Turns F r := by
  let m (s : ℝ) : Fur E := coupon ⊤ (s * H.toSubgroup.index)
  have e (s) : (m s).cut H.isClopen = coupon H s :=
    Fur.ext fun τ => by
      simp [cut_apply, m, coupon_apply, max_mul_of_nonneg _ _ (index_pos H).le]
  have g := T.tri_cut F H.isClopen (m r) (m (r + r))
    (coupon_mono ⊤ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) (index_pos H).le))
    (by rw [e, e]; exact coupon_covers H r r) h
  rw [e] at g
  exact g

end Twist

/-! ## Detecting equality after a path -/
section

variable {A : Type*} [Ring A] {G : Grid A}
  {P Q R : G.Pair} {r s t : ℝ} {U : Slot P r} {V : Slot Q s} {W : Slot R t}

lemma Paint.sees (d : Paint p U) (e : Bool ↪ Tri) (a) {x y : LM Tri A}
    (h : ∀ i, onAxes e ((d.slot i).write a 0) * x = onAxes e ((d.slot i).write a 0) * y) :
    onAxes e (U.write a 0) * x = onAxes e (U.write a 0) * y := by
  rw [← U.write_rep, map_mul, mul_assoc, mul_assoc]
  congr 1
  apply d.split.eq_of_branch_map
  intro i
  rw [← (d.slot i).rep_write a 0, map_mul, mul_assoc, mul_assoc, h]

-- Eq on a path may be checked after restricting each edge.
lemma dye_detect (d : Paint p U) (e : Paint p V)
    (uv : Leaf U V) (uj : ∀ j, Leaf U (e.slot j)) {x y : LM Tri A}
    (h : ∀ i j, path (d.slot i) (e.slot j) * x = path (d.slot i) (e.slot j) * y) :
    path U V * x = path U V * y := by
  rw [path, (uv ..).eq, mul_assoc, mul_assoc]
  apply e.sees
  intro j
  rw [← mul_assoc, ← mul_assoc, ← (uj j ..).eq, mul_assoc, mul_assoc]
  apply d.sees
  intro i
  rw [← mul_assoc, ← mul_assoc]
  exact h i j

lemma read_after (d : Paint p U) (z : LM Tri A) (a : Bool ↪ Tri) (i : ZMod p)
    (h : z * onAxes a (d.slot i).rep = z) :
    z * onAxes a d.mask = i.val • z := by
  rw [← h, mul_assoc, ← map_mul, d.read_mask, map_nsmul, mul_smul_comm]

def zxy : Tri ↪ Tri := ⟨fun i => i + 2, by decide +revert⟩

lemma via_flip {V : Slot (P.along yx) r}
    (f : U.Flip V) (k : Leaf V W) (a b) :
    Commute (onAxes xz (U.write true a)) (onAxes xy (W.write true b)) := by
  have h := (k a b).map (onAxes zxy)
  rw [← LM.onAxes_trans, ← LM.onAxes_trans] at h
  rw [show U.write true a = _ from f.write_eq false a, ← LM.onAxes_trans]
  have e : yx.trans xz = xy.trans zxy := by ext i : 1; cases i <;> rfl
  have d : yz.trans zxy = xy := by ext i : 1; cases i <;> rfl
  rwa [← e, d] at h

end

open CategoryTheory Limits BSD.SharedCat
variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {G : Grid (End X)}
variable {H K K' : E.Level} {ψ ψ' : E.J → ZMod p} {B B' : ℕ}

omit [Length C] in
lemma val_smul_add (hk : ((p : ℕ) : End X) = 0) (i j : ZMod p)
    {I : Type} (x : LM I (End X)) :
    (i + j).val • x = i.val • x + j.val • x := by
  let f : ZMod p →+* LM I (End X) :=
    (diagonal.comp (Pi.constRingHom ..)).comp (ZMod.castHom (ringChar.dvd hk) _)
  have e (i : ZMod p) : f i = ↑i.val := by rw [← map_natCast f, ZMod.natCast_zmod_val]
  simp only [nsmul_eq_mul, ← e, map_add, add_mul]

namespace Tick

variable (T : Tick E len G)

/-! ## Mask identities -/

lemma path_add (hk : ((p : ℕ) : End X) = 0) (w : E.Wild H K ψ B)
    (F : G.Frame Tri) (r s : ℝ) :
    let R := path ((T.weft H).slot (F.along xy) r) ((T.weft H).slot (F.along yz) s)
    R * onAxes xz (T.paint w (F.along xz) (r + s)).mask =
      R * (onAxes xy (T.paint w (F.along xy) r).mask +
        onAxes yz (T.paint w (F.along yz) s).mask) := by
  refine dye_detect (T.paint w _ _) (T.paint w _ _) ((T.weft H).leaf F r s) ?_ ?_
  · intro j a b
    rw [T.paint_write, T.weft_write]
    exact T.leaf_same F _ _ a b
  intro i j
  rw [mul_add, read_after _ _ xz (i + j), read_after _ _ xy i,
    read_after _ _ yz j (Leaf.path_yz ..), val_smul_add hk]
  · apply Leaf.path_xy
    intro a b
    rw [T.paint_write, T.paint_write]
    exact T.leaf_same F _ _ a b
  · rw [path, T.paint_write, T.paint_write, T.paint_rep]
    exact T.triangle F _ _ _ (dye_covers w r s i j)

lemma additive (hk : ((p : ℕ) : End X) = 0) (w : E.Wild H K ψ B) {I : Type} (F : G.Frame I) :
    AddMask (T.weft H) F (fun e r => (T.paint w (F.along e) r).mask) :=
  fun t => T.path_add hk w (F.along t)

lemma dye_read (w : E.Wild H K ψ B) (P : G.Pair) (r : ℝ) (i : ZMod p) :
    (T.slot P (dye w r i)).rep * (T.paint w P r).mask = i.val • (T.slot P (dye w r i)).rep := by
  rw [← T.paint_rep]; exact Paint.read_mask ..

lemma dye_read_small (w : E.Wild H K ψ B) (P : G.Pair) {r i} {m : Fur E}
    (h : ∀ τ, m τ ≤ dye w r i τ) :
    (T.slot P m).rep * (T.paint w P r).mask = i.val • (T.slot P m).rep := by
  rw [← T.shrink P _ _ h, mul_assoc, T.dye_read, mul_smul_comm]

lemma turn_dye (w : E.Wild H K ψ B) {g : E.J} (hg : g ∈ H)
    (r) (i) (σ) : dye w r i (g * σ) = dye w r (i - ψ g) σ := by
  have e : g * σ ∈ H ↔ σ ∈ H := H.toSubgroup.mul_mem_cancel_left hg
  rw [dye_apply, dye_apply, coupon_apply, coupon_apply]
  by_cases hs : σ ∈ H
  · rw [_root_.ite_eq_left hs, _root_.ite_eq_left (e.mpr hs), w.mul hg hs, add_comm]
    simp only [eq_sub_iff_add_eq]
  · simp [hs, mt e.mp hs]

lemma spin_read (w : E.Wild H K ψ B) (P : G.Pair) {g : E.J} (hg : g ∈ H)
    (r) (i) :
    let U := ((T.paint w P r).slot i).rep
    U * (T.paint w (T.turnLeft P g) r).mask = (i - ψ g).val • U := by
  rw [T.paint_rep]; dsimp only
  rw [← (T.slot_turnLeft P g (turn_dye w hg r i)).1,
    mul_assoc, T.dye_read, mul_smul_comm]

lemma dye_neg (w : E.Wild H K ψ B) (r) (i) (τ : E.J) :
    dye w r (-i) τ = dye w r i τ⁻¹ := by
  by_cases h : τ ∈ H
  · have g := w.mul h (H.toSubgroup.inv_mem h)
    rw [mul_inv_cancel, ((w.kernel _).mp (one_mem _)).2] at g
    have e : ψ τ⁻¹ = -ψ τ := eq_neg_of_add_eq_zero_right g.symm
    simp [dye_apply, coupon_apply, e, neg_eq_iff_eq_neg]
  · simp [dye_apply, coupon_apply, h]

lemma flip_paint (w : E.Wild H K ψ B) (P : G.Pair) (r : ℝ) (i) :
    ((T.paint w P r).slot i).Flip ((T.paint w (P.along yx) r).slot (-i)) := by
  rw [Slot.Flip, T.paint_rep, T.paint_rep]
  exact T.reverse P _ _ (dye_neg w r i)

/-! ## Calibration -/

lemma branch (w : E.Wild ⊤ K ψ B) (w' : E.Wild ⊤ K' ψ' B') (P : G.Pair)
    {h r : ℝ} (hh : h ≤ r / ((K ⊓ K').toSubgroup.index : ℝ))
    {i j : ZMod p} (hw : ∃ τ, ψ τ = i ∧ ψ' τ = j) :
    OnBranch (T.base.slot P r) (T.paint w P r).mask (T.paint w' P r).mask h i.val j.val := by
  obtain ⟨τ, rfl, rfl⟩ := hw
  let L := K ⊓ K'
  let c : IsClopen {σ : E.J | τ⁻¹ * σ ∈ L} := L.isClopen.preimage
      (show Continuous (fun σ => τ⁻¹ * σ) by fun_prop)
  let m := (coupon (E := E) ⊤ r).cut c
  have he {K ψ B} (w : E.Wild ⊤ K ψ B) (h : L ≤ K) :=
    T.dye_read_small w P (m := m) (i := ψ τ) (r := r) (fun σ => by
      rw [cut_apply]
      split
      · rename_i hk
        have e := (fiber_coset w (τ := τ) trivial σ).mpr (h hk)
        rw [dye_apply, _root_.ite_eq_left e.2]
      · exact (dye ..).zero_le _)
  refine ⟨T.width m, ?_, T.slot P m, ?_, he w inf_le_left, he w' inf_le_right⟩
  · rw [T.coset m L τ (max 0 r) (fun σ => by simp [m, cut_apply, coupon_top])]
    exact hh.trans (div_le_div_of_nonneg_right (le_max_right ..) (index_pos L).le)
  · exact T.shrink P m (coupon _ _) (fun σ => by
      rw [cut_apply]; split
      · exact le_rfl
      · exact (coupon _ _).zero_le _)

lemma calibrated (hk : ((p : ℕ) : End X) = 0) (w : E.Wild ⊤ K ψ B)
    (w' : E.Wild ⊤ K' ψ' B') (indep : E.Surj K' ψ) {I : Type} (F : G.Frame I) :
    Calibrated T.base F := by
  refine ⟨_, _, T.additive hk w F, T.additive hk w' F, fun e => ⟨fun r =>
    ⟨Paint.mask_supported _, Paint.mask_supported _⟩, ?_⟩⟩
  intro h
  let k : ℝ := (K ⊓ K').toSubgroup.index
  have hk : 0 < k := index_pos _
  have hh : h ≤ max h (h * k) / k := (le_div_iff₀ hk).mpr (le_max_right ..)
  have pick (i j : ZMod p) : ∃ τ, ψ τ = i ∧ ψ' τ = j := by
    obtain ⟨g, _, hg⟩ := w'.onto j
    obtain ⟨s, hs, he⟩ := indep (i - ψ g)
    exact ⟨s * g, by rw [w.mul trivial trivial, he, sub_add_cancel],
      by rw [w'.mul trivial trivial, ((w'.kernel _).mp hs).2, zero_add, hg]⟩
  have v (i j) := T.branch w w' (F.along e) hh (pick i j)
  refine ⟨_, le_max_left h (h * k), ?_⟩
  simpa only [ZMod.val_zero, ZMod.val_one] using And.intro (v 0 0) (And.intro (v 1 0) (v 0 1))

lemma getTune (hk : ((p : ℕ) : End X) = 0) (w : E.Wild ⊤ K ψ B)
    (w' : E.Wild ⊤ K' ψ' B') (indep : E.Surj K' ψ) (surj : Function.Surjective E.k) :
    Nonempty (Tuning p T.base) := by
  obtain ⟨k⟩ := T.inhabited
  have ex (j : ℤ) : ∃ g : E.W, E.k g = j ∧ (j = 0 → g = 1) := by
    by_cases h : j = 0
    · exact ⟨1, by simp [Enamel.k, h], fun _ => rfl⟩
    obtain ⟨g, rfl⟩ := surj j
    exact ⟨g, rfl, fun e => (h e).elim⟩
  choose g hg hz using ex
  have g0 : T.move k (g 0) = k := by rw [hz _ rfl, T.move_one]
  refine ⟨⟨fun j => T.move k (g j), fun j => by rw [T.size, hg, g0], ?_, ?_,
    fun _ => T.calibrated hk w w' indep _⟩⟩
  · intro j i m a
    rw [g0]
    simpa only [hg] using T.cells k (g j) i m a
  · intro j e r
    rw [g0]
    refine T.relabel (uniform e k) (uniform e (T.move k (g j)))
      (coupon ⊤ r) (coupon ⊤ ((p : ℝ) ^ j * r)) (g j) (g j) rfl rfl rfl ?_ ?_
    · simp
    · intro τ σ _
      rw [hg, coupon_top, coupon_top, mul_max_of_nonneg _ _ (by positivity), mul_zero]

/-! ## Applying energy -/

include T in
lemma enlarge {I : Type} (F : G.Frame I) (n : ℕ) :
    ∃ (F' : G.Frame G.Axis) (e : I ↪ G.Axis) (_ : Fin n ↪ G.Axis), F'.along e = F := by
  obtain ⟨k⟩ := T.inhabited
  let := G.infinite
  rcases F with ⟨a, f⟩
  refine ⟨⟨.refl _, Function.extend a f (fun _ => k)⟩, a,
    (Fin.valEmbedding).trans (Infinite.natEmbedding _), ?_⟩
  simp [Grid.Frame.along, Function.comp_def, a.injective.extend_apply]

def colors (hk : ((p : ℕ) : End X) = 0) (w : E.Wild H K ψ B) (hp : 0 < (B : ℝ))
    {I : Type} (F : G.Frame I) : Colors p (T.weft H) F B where
  pos := hp
  paint e := T.paint w (F.along e)
  cost e := T.paint_cost w (F.along e)
  add := T.additive hk w F
  shrink _ := T.paint_shrink w _

end Tick

open BSD BSD.P3 P3.Timepiece

lemma high_wild (p : Nat.Primes) (n : ℕ) :
    ∃ K ψ b, (enamel p).Wild ⊤ K ψ b ∧ n < b := by
  obtain ⟨K, ψ, w⟩ := Hub.wild_exists (⊤ : Hub.Level p) ((p : ℕ) * n + 1) (by
    rw [Nat.dvd_add_right (dvd_mul_right ..)]
    exact p.prop.not_dvd_one)
  exact ⟨K, ψ, _, w, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ p.prop.pos)⟩

/-- The base seams meet calibration and rescaling hypotheses. -/
public lemma Tick.hasTuning (T : Tick (enamel p) len G)
    (hk : ((p : ℕ) : End X) = 0) : Nonempty (Tuning p T.base) := by
  obtain ⟨K, ψ, b, w, _⟩ := high_wild p 0
  obtain ⟨K', ψ', b', w', hb⟩ := high_wild p b
  exact T.getTune hk w w' (Hub.Wild.restrict w w' hb).onto WeilGroup.deg_surjective

namespace Polished
variable (T : Polished p G)

lemma plentiful (F : G.Frame Tri) {r : ℝ} (hr : 0 < r) :
    Abundant len p T.base F r := by
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  obtain ⟨K, ψ, b, w, hb⟩ := high_wild p n
  obtain ⟨F', g, e, rfl⟩ := T.enlarge F ((p : ℕ) + 1)
  exact ⟨_, e, F', g, b, T.colors T.killed w (Nat.cast_pos.mpr (Hub.Wild.pos w)) F',
    hn.le.trans (Nat.cast_le.mpr hb.le), rfl, T.paint_strong w _ hr⟩

lemma phase_transitive (H : Hub.Level p) :
    (T.weft H).TransitiveAt p (phase p ((enamel p).h H)) := by
  intro r hr e F
  apply T.turns_of_base H F hr.le
  have hi := index_pos (E := enamel p) H
  have ed : (enamel p).h H * H.toSubgroup.index = depth p :=
    div_mul_cancel₀ _ hi.ne'
  have h := mul_pos hr hi
  apply T.verdict.turns _ _ _ h
  · have hh : 0 < (enamel p).h H := div_pos (ratchet_depth_pos p) hi
    rw [phase_mul _ hr hi, e, ← phase_mul _ hh hi, ed]
    intro I
    exact T.concentrated
  · exact T.plentiful F (mul_pos (Nat.cast_pos.mpr p.prop.pos) h)

variable {H K : Hub.Level p} {ψ : Cyc.J p → ZMod p} {B : ℕ}
  (w : (enamel p).Wild H K ψ B)

/-- Sharp loss and filtered presentation for every Wild character at primitive thickness. -/
public lemma ink_primitive (P : G.Pair) : (T.ink w P).Primitive len B := by
  have hh : 0 < (enamel p).h H := div_pos (ratchet_depth_pos p) (index_pos (E := enamel p) H)
  obtain ⟨F, g, e, rfl⟩ := T.enlarge P ((p : ℕ) + 1)
  have h := T.verdict.pure_transitive _ _ (T.phase_transitive H) e F _
    (T.colors T.killed w (Nat.cast_pos.mpr (Hub.Wild.pos w)) F) g _ hh rfl
  exact h

/-- Zero on further restriction to the character kernel. -/
public lemma ink_kernel (P : G.Pair) : (T.prim K P).rep * (T.ink w P).mask = 0 := by
  let m := coupon (E := enamel p) K ((enamel p).h K)
  have e (τ) : m τ ≤ dye w ((enamel p).h H) 0 τ := by
    rw [coupon_prim (E := enamel p) K τ]
    split
    · rename_i hk
      have h := (w.kernel _).mp hk
      rw [dye_apply, _root_.ite_eq_left h.2, coupon_prim (E := enamel p) H τ, _root_.ite_eq_left h.1]
    · exact (dye ..).zero_le _
  have h := T.dye_read_small w P e
  rw [ZMod.val_zero, zero_smul] at h
  exact h

/-- Chart change by g in H shifts the mask by a scalar. -/
public lemma ink_spin (P : G.Pair) {g : Cyc.J p} (hg : g ∈ H) :
    (T.prim H P).rep * (T.ink w (T.turnLeft P g)).mask =
      (T.ink w P).mask - (ψ g).val • (T.prim H P).rep := by
  let d := T.ink w P
  let U := T.prim H P
  let y := (T.ink w (T.turnLeft P g)).mask
  have h : U.rep * (y + (ψ g).val • 1) = U.rep * d.mask := by
    apply d.split.eq_of_branch
    intro i
    have e : (d.slot i).rep * y = (i-ψ g).val • (d.slot i).rep :=
      T.spin_read w P hg _ _
    rw [mul_add, e, mul_smul_comm, mul_one, d.read_mask, ← val_smul_add T.killed, sub_add_cancel]
  rw [mul_add, mul_smul_comm, mul_one, d.rep_mask] at h
  exact eq_sub_of_add_eq h

lemma reverse_via (P : G.Pair) (e : Bool ↪ Tri) {z}
    (h : z * onAxes e (T.prim H P).rep = z) :
    z * onAxes e (T.reverseInk w P) = z * onAxes e (T.ink w P).mask := by
  rw [← h, mul_assoc, ← map_mul, Tick.reverseInk, ← mul_assoc,
    Slot.rep_write, map_mul, mul_assoc]

/-- Addition identity on the path, at primitive thickness on all three edges. -/
public lemma reverseInk_add (F : G.Frame Tri) :
    let R := path (T.prim H (F.along xy)) (T.prim H (F.along yz))
    R * onAxes xz (T.reverseInk w (F.along xz)) =
      R * (onAxes xy (T.ink w (F.along xy)).mask + onAxes yz (T.reverseInk w (F.along yz))) := by
  intro R
  let r := (enamel p).h H
  have hr : 0 < r := div_pos (ratchet_depth_pos p) (index_pos (E := enamel p) H)
  have ht : R * onAxes xz (T.prim H (F.along xz)).rep = R :=
    T.phase_transitive H _ hr rfl F
  rw [T.reverse_via w _ _ ht, mul_add, T.reverse_via w _ _ (Leaf.path_yz ..), ← mul_add]
  refine Eq.trans ?_ (T.path_add T.killed w F r r)
  change _ = R * _
  have h : r ≤ r + r := le_add_of_nonneg_right hr.le
  conv => rhs; rw [← ht, mul_assoc, ← map_mul]
  exact congrArg (fun z => R * onAxes xz z)
    ((T.paint w _ r).restrict_mask (T.paint w _ (r + r)) (T.paint_shrink w _ h)).symm

/-- Mask read on one outer leaf commutes with rewriting on the other outer leaf. -/
public lemma reverseInk_commute (P Q : G.Pair) (m) (g : WeilGroup p) (c)
    (hx : P.axis false = Q.axis false)
    (hk : P.kind false = T.move (Q.kind false) g)
    (hd : P.axis true ≠ Q.axis true) :
    Commute (onAxes xz (T.reverseInk w P)) (onAxes xy ((T.slot Q m).write true c)) := by
  let d := T.ink w P
  have l (n) : Leaf (T.slot (P.along yx) n) (T.slot Q m) :=
    T.leaf _ _ _ _ g⁻¹ hx.symm
      (show Q.kind false = T.move (P.kind false) g⁻¹ by rw [hk, ← T.move_mul]; simp [T.move_one])
      hd
  unfold Tick.reverseInk Paint.mask
  rw [Finset.mul_sum, map_sum]
  refine Commute.sum_left _ _ _ (fun i _ => ?_)
  rw [mul_smul_comm, map_nsmul]
  apply Commute.smul_left
  refine (d.split.commute_recombine (onAxes xz) _ _ _ ?_ ?_ i).symm
  · exact (via_flip ((T.weft H).reverse ..) (l _) _ _).symm
  · intro j
    refine (via_flip (T.flip_paint w P _ j) ?_ _ _).symm
    intro a b
    rw [T.paint_write]
    exact l _ _ _

end Polished
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
