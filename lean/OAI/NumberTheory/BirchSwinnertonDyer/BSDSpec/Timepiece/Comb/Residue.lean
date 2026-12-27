module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Fam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Total

/-!
# Working at one spectator cell

Support tests for padding an array at one more axis; compression and shift
bounds at such a spectator cell; exact unary detection on a slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM BSD.P3.Radial Filter
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {X : C} {G : Grid (End X)}

abbrev ValveCalc.pad := Series.insert (X := X) (side false) 0

abbrev ValveCalc.slice := Series.slice (X := X) (side false) 0

lemma Grid.shift_of_lt {i : G.Chart} {M b} (h : ∀ a < b, G.Shift i M a) :
    G.Shift i M b := by
  simp only [shift_iff_raises] at h ⊢
  exact Geometry.raises_of_lt h

namespace ValveCalc

variable (F : G.Pair)

omit [Length.Complete C] in
private lemma depth_crop {I : Type} [Fintype I] {D : Geometry I X} {x t}
    (h : D.Depth x t) (s) : D.Depth ((LM.crop s).act x) t := by
  rw [D.depth_iff] at h ⊢
  ext i
  rw [D.act_cut, LM.act_crop]
  split
  · rw [← D.act_cut, h]
  · exact map_zero _

omit [Length.Complete C] in
lemma insert_cell {I J : Type} [Fintype J] (D : Geometry J X)
    (e : I ↪ J) {j} (hj : j ∉ Set.range e) (x) :
    ∀ᶠ z in D.supp (Series.insert e 0 x), z j ∈ Set.Ico 0 (D.c j) := by
  suffices ∀ᶠ z in D.supp (Series.insert e 0 x), z ∈ slab (ax j) 0 (D.c j) by simpa
  refine D.zone_of_cell ?_
  intro m hm z hz
  rw [Series.insert_apply] at hm
  split at hm
  · rename_i h
    have e : m j = 0 := (h j hj).symm
    apply mem_slab.mpr
    simpa [e] using mem_cell.mp hz j
  · exact (hm rfl).elim

lemma pad_cell (x) :
    ∀ᶠ z in F.geo.supp (pad x), z true ∈ Set.Ico 0 (G.size (F.kind true)) :=
  insert_cell F.geo _ (by rintro ⟨_, h⟩; contradiction) x

lemma pad_high (x t) :
    (∀ᶠ z in F.geo.supp (pad x), t ≤ z false) ↔
      (G.line (F.atChart false)).geo.Depth x t := by
  rw [Geometry.Depth, Grid.total_unit]
  exact F.insert_zone (side false) (s := high (ax ()) t)

lemma pad_depth {x t} (h : (G.line (F.atChart false)).geo.Depth x t) :
    F.geo.Depth (pad x) t := by
  rw [Geometry.Depth]
  filter_upwards [(pad_high F x t).mpr h, pad_cell F x] with z hz k
  rw [total_bool]
  exact hz.trans (le_add_of_nonneg_right k.1)

lemma slice_depth {x t} (h : F.geo.Depth x t) :
    (G.line (F.atChart false)).geo.Depth (slice x) (t - G.size (F.kind true)) := by
  have hp : F.geo.Depth (pad (slice x)) t := by
    rw [pad, slice, Series.insert_slice]
    exact depth_crop h _
  rw [← pad_high]
  filter_upwards [hp.eventually, pad_cell F (slice x)] with z hz k
  rw [total_bool] at hz
  linarith [k.2]

lemma block_shift {M b} (h : Loss F M b) :
    G.Shift (F.atChart false) (M.block (side false) 0 0) (-b - G.size (F.kind true)) := by
  rw [Grid.shift_iff]
  intro x t hx
  rw [LM.act_block, ← add_sub_assoc, ← sub_eq_add_neg]
  exact slice_depth F (h.depth (pad_depth F hx))

lemma strip_fix {I : Type} [Fintype I] (F : G.Frame I) (i) {x a b}
    (h : ∀ᶠ z in F.geo.supp x, z i ∈ Set.Ico a b) : (F.strip i a b).act x = x := by
  rw [F.strip_eq]
  exact F.geo.slab_iff.mp h

lemma read_fix {r} (U : Slot F r) (i) {x a}
    (h : ∀ᶠ z in F.geo.supp x, z i ∈ Set.Ico a (a + r)) : (U.write i a).act x = x := by
  rw [← strip_fix F i h, ← LM.act_mul, U.fix]

/-- If the spectator cell fits in the slot width, we can detect equality of unary
matrices on the slot: just pad at that cell. -/
lemma detect_unary {r} (U : Slot F r) (small : G.size (F.kind true) ≤ r)
    {M N} (eq : U.rep * onAxes (side false) M = U.rep * onAxes (side false) N) :
    M = N := by
  let i := side false
  have e : U.write true 0 * onAxes i M = U.write true 0 * onAxes i N := by
    have h : U.write true 0 * U.rep = U.write true 0 := U.common ..
    unfold i
    rw [← h, mul_assoc, eq, mul_assoc]
  have f (x) : (U.write true 0).act (pad x) = pad x :=
    read_fix _ U _ ((pad_cell F x).mono fun _ h => ⟨h.1, by linarith [h.2]⟩)
  refine LM.act_ext fun x => ?_
  have e' := LM.act_congr e (Series.insert i 0 x)
  rw [LM.act_mul, LM.act_mul, LM.act_onAxes_insert, LM.act_onAxes_insert, f, f] at e'
  simpa only [pad, i, Series.slice_insert_same] using congrArg (Series.slice i 0) e'

end ValveCalc
end BSDSpec.Timepiece.Comb

/-!
# Weil action on horizontals; invariants

Shrinking the subgroup enlarges the ring; the original ring is recovered
as the invariants, using clopen splitting.
-/

namespace BSDSpec.Timepiece.Comb.Twist

open scoped Classical

open BSD BSD.P3 P3.Timepiece ValveCalc

variable {p : Nat.Primes}

section
variable {A : Type*} [Ring A] {G : Grid A} {T : Twist (enamel p) G}
  {P : Finset G.Axis} {H K : Hub.Level p} {x : T.Fam P}

lemma Flat.turn (h : Flat H x) (g : WeilGroup p) (hg : g.deg ≤ 0) :
    Flat (Hub.turn g H) (rotate g x) := by
  intro F l
  exact (T.prim_turnBoth F g hg H).eqn (h (F := T.turnBoth F g) l)

lemma Flat.transfer (h : Flat H x) (g : WeilGroup p) (hg : g.deg ≤ 0)
    (k : ∀ τ : Cyc.J p, τ ∈ K → ∃ σ : Cyc.J p, σ ∈ H ∧ g⁻¹ * τ.val * g = σ.val) :
    Flat K (rotate g x) := by
  refine (h.turn g hg).mono fun τ ht => Hub.mem_turn.mpr ?_
  obtain ⟨σ, hs, e⟩ := k τ ht
  have he : Hub.adj g⁻¹ τ = σ := Subtype.ext (by rw [Hub.adj_val, inv_inv, e])
  rwa [he]

lemma Flat.of_invariant (h : Flat K x)
    (inv : ∀ σ : Cyc.J p, σ ∈ H → rotate σ.val x = x) : Flat H x := by
  intro F l
  apply T.joint H K F
  intro σ hs
  have e := h (F := T.turnLeft F σ) l
  change _ * arm l false (rotate σ.val x) = _ at e
  rw [inv σ hs] at e
  exact e

/-! ### Testing against a tiny spectator -/

def couple (i j : G.Chart) (h : i.1 ≠ j.1) : G.Pair where
  axis :=
    ⟨fun u => if u then j.1 else i.1, by
      intro u v
      cases u <;> cases v <;> simp [h, h.symm]⟩
  kind u := if u then j.2 else i.2

lemma couple_avoids {i j : G.Chart} (h : i.1 ≠ j.1) (hi : i.1 ∉ P) (hj : j.1 ∉ P) :
    (couple i j h).Avoids P := by
  rintro (_|_)
  · exact hi
  · exact hj

variable (T)

include T in
lemma fresh_tiny (P : Finset G.Axis) {ε : ℝ} (hp : 0 < ε) :
    ∃ i : G.Chart, i.1 ∉ P ∧ G.size i.2 < ε := by
  obtain ⟨k, hk⟩ := T.tiny hp
  let := G.infinite
  obtain ⟨j, hj⟩ := P.exists_notMem
  exact ⟨(j,k), hj, hk⟩

include T in
lemma tiny_pair {i : G.Chart} (hi : i.1 ∉ P) {ε : ℝ} (hp : 0 < ε) :
    ∃ F : G.Pair, F.Avoids P ∧ G.size (F.kind true) < ε ∧ F.atChart false = i := by
  obtain ⟨j, hj, hj'⟩ := T.fresh_tiny (insert i.1 P) hp
  simp only [Finset.mem_insert, not_or] at hj
  exact ⟨_, couple_avoids (i := i) (j := j) (Ne.symm hj.1) hi hj.2, hj', rfl⟩

lemma const_detect {b c} (h : Fil b (T.const P c)) (hb : 0 < b) : c = 0 := by
  obtain ⟨i, hi, small⟩ := T.fresh_tiny P hb
  have e := (h i hi).corner_zero small.le
  change (leg i hi _).entry 0 0 = 0 at e
  rw [leg_const, LM.entry_diagonal_same] at e
  exact Subtype.ext e

end

open _root_.CategoryTheory CategoryTheory BSD.SharedCat
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {X : C} {G : Grid (End X)} {T : Twist (enamel p) G} {P : Finset G.Axis}

/-- Equality of families can be tested on the slots at any one level. -/
lemma detect_fam (H : Hub.Level p) {x y : T.Fam P}
    (eq : ∀ (F : G.Pair) (l : F.Avoids P),
      (T.prim H F).rep * arm l false x = (T.prim H F).rep * arm l false y) : x = y := by
  apply Fam.ext
  intro i hi
  obtain ⟨F, l, small, rfl⟩ := T.tiny_pair hi (Hub.pitch_pos H)
  exact detect_unary F (T.prim H F) small.le (eq F l)

lemma Flat.invariant {H : Hub.Level p} {x : T.Fam P}
    (h : Flat H x) (σ : Cyc.J p) (hs : σ ∈ H) : rotate σ.val x = x := by
  refine detect_fam H fun F l => ?_
  rw [h l]
  exact (T.prim_turnLeft F hs).1.eqn (h (F := T.turnLeft F σ) l)

end BSDSpec.Timepiece.Comb.Twist

/-!
# Gap and residue

Compare two unary matrices at opposite ends of a primitive slot.
Though only agreement on that slot is given, on short rectangles they
must actually agree on arrays below a suitable cut: there, rewriting
on a suitable band would simply fix their outputs.

As spectator rectangles we can use **whole cells**, taking charts
with tiny cell width.
-/

namespace BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM BSD.P3.Radial Filter
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {X : C} {G : Grid (End X)}

open BSD BSD.P3 P3.Timepiece ValveCalc

variable {p : Nat.Primes}

namespace Twist

variable {T : Twist (enamel p) G} {P : Finset G.Axis} {F : G.Pair}

lemma fil_of_lt {x : T.Fam P} {b} (h : ∀ a < b, Fil a x) : Fil b x :=
  fun i hi => Grid.shift_of_lt (fun a ha => h a ha i hi)

lemma arm_raises {x : T.Fam P} {b} (hb : Fil b x) (l : F.Avoids P) (j) :
    F.geo.Raises (arm l j x) (ax j) b := by
  have e := Grid.shift_iff_raises.mp (hb (F.atChart j) (l j))
  rw [Grid.total_unit] at e
  exact (F.raises_onAxes_iff (side j) (f := ax ())).mpr e

lemma arm_level (x : T.Fam P) (l : F.Avoids P) {j k} (ne : j ≠ k) :
    F.geo.Level (arm l j x) (ax k) := by
  refine F.level_onAxes_of_commute (side j) (by rintro ⟨_, h⟩; exact ne h) ?_
  have hd : Disjoint (insert (F.axis j) P) {F.axis k} := by simpa [ne.symm] using l k
  exact fun u v _ _ => Grid.bank_commute hd (x.sound.support (F.atChart j) (l j) u v)
    (G.reg_le_bank _ (F.track_mem ..))

private lemma depth_on_band {r} (U : Slot F r) (j) (a t : ℝ) (y)
    (zero : U.rep.act y = 0)
    (band : ∀ᶠ z in F.geo.supp y, total z < t → z j ∈ Set.Ico a (a + r)) :
    F.geo.Depth y t := by
  -- The slot reads zero. The part below t is fixed; the rest contributes only to high output.
  let M := U.write j a
  let s : Zone Bool := high total t
  let hi := (F.geo.cut s).act y
  let lo := (F.geo.cut sᶜ).act y
  have h₁ : F.geo.Depth hi t := F.geo.depth_cut ..
  have h₂ : F.geo.Depth (M.act hi) t := by
    simpa using (U.filtered j a).depth h₁
  have h₃ : M.act lo = lo := by
    refine read_fix F U j (F.geo.cut_iff.mpr ?_)
    simpa [s] using band
  have eq : M.act hi + lo = 0 := by
    rw [← h₃, ← map_add, show hi + lo = y from F.geo.split s y]
    rw [← show M * U.rep = M from U.common .., LM.act_mul, zero, map_zero]
  have hs : y = hi - M.act hi := by
    rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right eq]
    exact (F.geo.split ..).symm
  rw [hs]
  exact h₁.sub h₂

variable {H : Hub.Level p} {x : T.Fam P} {b : ℝ}

lemma Flat.rectangle (hx : Flat H x) (hb : Fil b x) (hn : b ≤ 0) (l : F.Avoids P)
    (s t : ℝ) (u)
    (i : ∀ᶠ z in F.geo.supp u, s ≤ z false)
    (j : ∀ᶠ z in F.geo.supp u, z true ∈ Set.Ico t (t + b + Hub.pitch H)) :
    F.geo.Depth ((arm l false x).act u - (arm l true x).act u)
      (s + (t + b + Hub.pitch H)) := by
  -- Below the cut both outputs fit in one band on the second axis.
  apply depth_on_band (r := Hub.pitch H) (T.prim H F) true (t + b)
  · rw [map_sub, ← LM.act_mul, ← LM.act_mul, hx l, sub_self]
  apply F.geo.ev_sub
  · exact ((arm_level x l (by decide : false ≠ true)).slab j).mono
      (fun z hz _ => ⟨(add_le_of_nonpos_right hn).trans hz.1, hz.2⟩)
  · have hx' : ∀ᶠ z in F.geo.supp ((arm l true x).act u), s ≤ z false :=
      (arm_level x l (by decide : true ≠ false)).high i
    have hy : ∀ᶠ z in F.geo.supp ((arm l true x).act u), t + b ≤ z true :=
      (arm_raises hb l true).high (j.mono fun _ => And.left)
    filter_upwards [hx', hy] with z zx zy zz
    rw [total_bool] at zz
    exact ⟨zy, by linarith⟩

/-! ### Gap -/

lemma Flat.vanish (hx : Flat H x) (hb : Fil b x) (hn : b ≤ 0) (hp : -Hub.pitch H < b)
    (l : F.Avoids P) (s t : ℝ) (u)
    (i : ∀ᶠ z in F.geo.supp u, s ≤ z false)
    (j : ∀ᶠ z in F.geo.supp u, z true ∈ Set.Ico t (t + b + Hub.pitch H)) :
    F.geo.Depth ((arm l false x).act u) (s + t) := by
  let v := (arm l false x).act u
  let w := (arm l true x).act u
  -- Below s+t the two outputs agree, but in that region they have disjoint supports.
  have vi : ∀ᶠ z in F.geo.supp v, total z < s + t → s ≤ z false := by
    rw [← sub_add_cancel v w]
    refine F.geo.ev_add ?_ ?_
    · filter_upwards [(hx.rectangle hb hn l s t u i j).eventually] with z hz h
      linarith
    · exact ((arm_level x l (by decide : true ≠ false)).high i).mono fun _ hz _ => hz
  have vj : ∀ᶠ z in F.geo.supp v, t ≤ z true :=
    (arm_level x l (by decide : false ≠ true)).high (j.mono fun _ => And.left)
  rw [Geometry.Depth]
  filter_upwards [vi, vj] with z zi zj
  by_contra! h
  specialize zi h
  rw [total_bool] at h
  linarith

lemma Flat.gap (hx : Flat H x) (hb : Fil b x) (hp : -Hub.pitch H < b) : Fil 0 x := by
  rcases le_total 0 b with hn | hn
  · exact hb.mono hn
  refine fil_of_lt fun a ha i hi => ?_
  obtain ⟨F, l, tiny, rfl⟩ :=
    T.tiny_pair hi (lt_min (by linarith : 0 < b + Hub.pitch H) (neg_pos.mpr ha))
  rw [lt_min_iff] at tiny
  refine Grid.shift_iff.mpr fun u s hu => ?_
  have h := hx.vanish hb hn hp l s 0 (pad u) ((pad_high F u s).mpr hu)
    ((pad_cell F u).mono fun _ hz => ⟨hz.1, by rw [zero_add]; exact hz.2.trans tiny.1⟩)
  rw [add_zero, arm_eq, pad, LM.act_onAxes_insert] at h
  have h' := slice_depth F h
  rw [slice, Series.slice_insert_same] at h'
  exact h'.mono (by linarith)

/-! ### Residue -/

/-- Cell diagonal entry used to compute residue (when the cell is small). -/
def corner (x : T.Fam P) (i : G.Chart) (hi : i.1 ∉ P) : End X :=
  (leg i hi x).entry 0 0

omit [Length C] [Length.Complete C] in
private lemma corner_pair (l : F.Avoids P) :
    (arm l true x).block (side false) 0 0 =
      diagonal (fun _ => corner x (F.atChart true) (l true)) := by
  have hd : Disjoint (Set.range (side false)) (Set.range (side true)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    contradiction
  rw [arm_eq, LM.block_disjoint hd]
  simp only [implies_true, ↓reduceIte]
  rfl

lemma Flat.near (hx : Flat H x) (hb : Fil 0 x) (l : F.Avoids P)
    (small : G.size (F.kind true) ≤ Hub.pitch H) :
    G.Shift (F.atChart false)
      (leg (F.atChart false) (l false) x - diagonal (fun _ => corner x (F.atChart true) (l true)))
      (Hub.pitch H - G.size (F.kind true)) := by
  rw [Grid.shift_iff]
  intro u s hu
  have rect := hx.rectangle hb le_rfl l s 0 (pad u) ((pad_high F u s).mpr hu)
    ((pad_cell F u).mono (fun z hz => ⟨hz.1, by rw [zero_add, zero_add]; exact hz.2.trans_le small⟩))
  rw [zero_add, zero_add] at rect
  let M := arm l false x - arm l true x
  have e : M.block (side false) 0 0 =
      leg (F.atChart false) (l false) x -
      diagonal (fun _ => corner x (F.atChart true) (l true)) := by
    rw [LM.block_sub, corner_pair, arm_eq, LM.block_onAxes_same]
  rw [← e, LM.act_block, ← add_sub_assoc, LM.act_sub]
  exact slice_depth F rect

lemma Flat.corner_pair_eq (hx : Flat H x) (hb : Fil 0 x)
    {i j : G.Chart} (hi : i.1 ∉ P) (hj : j.1 ∉ P) (hd : i.1 ≠ j.1)
    (small : G.size i.2 + G.size j.2 ≤ Hub.pitch H) :
    corner x i hi = corner x j hj := by
  have pos := G.size_pos i.2
  have tiny : G.size ((couple i j hd).kind true) ≤ Hub.pitch H := by
    change G.size j.2 ≤ _
    linarith
  have e := (hx.near hb (couple_avoids hd hi hj) tiny).corner_zero (by
    change G.size i.2 ≤ Hub.pitch H - G.size j.2
    linarith)
  rw [LM.entry_sub, LM.entry_diagonal_same, sub_eq_zero] at e
  exact e

lemma Flat.corner_eq (hx : Flat H x) (hb : Fil 0 x)
    {i j : G.Chart} (hi : i.1 ∉ P) (hj : j.1 ∉ P)
    (si : G.size i.2 < Hub.pitch H) (sj : G.size j.2 < Hub.pitch H) :
    corner x i hi = corner x j hj := by
  obtain ⟨k, hk, small⟩ := T.fresh_tiny (insert i.1 (insert j.1 P))
    (lt_min (sub_pos.mpr si) (sub_pos.mpr sj))
  simp only [Finset.mem_insert, not_or] at hk
  obtain ⟨ik, jk, hk⟩ := hk
  rw [lt_min_iff] at small
  exact (hx.corner_pair_eq hb hi hk (Ne.symm ik) (by linarith)).trans
    (hx.corner_pair_eq hb hk hj jk (by linarith))

lemma Flat.residue (hx : Flat H x) (hb : Fil 0 x) :
    ∃ c, Fil (Hub.pitch H) (x - T.const P c) := by
  obtain ⟨i, hi, si⟩ := T.fresh_tiny P (Hub.pitch_pos H)
  have hc : corner x i hi ∈ G.bank P := by
    apply Grid.mem_bank_of_fresh
    intro j hj
    rw [hx.corner_eq hb (j := (j,i.2)) hi hj si si]
    exact x.sound.support (j,i.2) hj 0 0
  refine ⟨⟨_, hc⟩, fil_of_lt fun a ha j hj => ?_⟩
  obtain ⟨F, l, small, rfl⟩ := T.tiny_pair hj (lt_min (Hub.pitch_pos H) (sub_pos.mpr ha))
  rw [lt_min_iff] at small
  change G.Shift _ (leg (F.atChart false) hj x - diagonal (fun _ => corner x i hi)) a
  rw [hx.corner_eq hb hi (j := F.atChart true) (l true) si small.1]
  exact (hx.near hb l (by linarith)).mono (by linarith)

end Twist
end BSDSpec.Timepiece.Comb

end OAI.NumberTheory.BirchSwinnertonDyer
