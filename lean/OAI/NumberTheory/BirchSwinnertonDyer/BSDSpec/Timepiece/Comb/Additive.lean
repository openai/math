module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Residue
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Draw
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Total
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Unary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Upper

/-!
# Additive coordinates

For a wild character, solve the equation prescribing differences between
unary operators, on the primitive seams. Using an auxiliary axis, and up
to ε in the shift bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM BSD.P3.Radial Filter
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {X : C} {G : Grid (End X)}

open BSD BSD.P3 P3.Timepiece ValveCalc

variable {p : Nat.Primes}

namespace Polished
open Twist

variable {H K : Hub.Level p} {ψ : Cyc.J p → ZMod p} {B : ℕ} {P : Finset G.Axis}
  {T : Polished p G} {w : (enamel p).Wild H K ψ B}

/-- On each pair, on the slot, difference equals the character mask. -/
def Solves (T : Polished p G) (w : (enamel p).Wild H K ψ B) (x : T.Fam P) : Prop :=
  ∀ ⦃F : G.Pair⦄ (l : F.Avoids P),
    (T.prim H F).rep * (arm l false x - arm l true x) = (T.ink w F).mask

variable {x y : T.Fam P}

omit [Length.Complete C] in
lemma Solves.sub (hx : T.Solves w x) (hy : T.Solves w y) : Flat H (x - y) := by
  intro F l
  have e := (hx l).trans (hy l).symm
  rw [mul_sub, mul_sub] at e
  rw [map_sub, map_sub, mul_sub, mul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mpr e

omit [Length.Complete C] in
lemma Solves.horizontal (hx : T.Solves w x) : Flat K x := by
  intro F l
  have le : K ≤ H := fun σ h => ((w.kernel σ).mp h).1
  rw [← sub_eq_zero, ← mul_sub, ← T.prim_mono le F, mul_assoc, hx l, T.ink_kernel]

lemma Solves.translate (hx : T.Solves w x) (σ : Cyc.J p) (hs : σ ∈ H) :
    rotate σ.val x = x - (ψ σ).val := by
  refine detect_fam H fun F l => ?_
  have e :
      (T.prim H F).rep * (arm l false (rotate σ.val x) - arm l true x) =
      (T.ink w F).mask - (ψ σ).val • (T.prim H F).rep := by
    rw [← T.ink_spin w F hs]
    have h' := hx (F := T.turnLeft F σ) l
    change _ * (arm l false (rotate σ.val x) - arm l true x) = _ at h'
    rw [← h', ← mul_assoc, (T.prim_turnLeft F hs).1]
  rw [← hx l, mul_sub, mul_sub] at e
  rw [map_sub, map_natCast, mul_sub, ← nsmul_eq_mul']
  exact sub_left_inj.mp (e.trans (sub_right_comm ..))

/-! ### Two corners on a triple -/

section

private lemma plug_last (u : Cell Bool) : plug xy 0 u 2 = 0 :=
  off_plug xy 0 u 2 (by rintro ⟨(_|_), h⟩ <;> revert h <;> decide)

private lemma corner_on {A : Type*} [Ring A] (N : LM Bool A)
    (j) (e : Bool ↪ Tri) (h : e false = xy j) (k : e true = 2) :
    (onAxes e N).block xy 0 0 = onAxes (side j) (N.block (side false) 0 0) := by
  have comp (u : Cell Bool) :
      plug xy 0 u ∘ e = plug (side false) 0 (u ∘ side j) := by
    funext b
    cases b
    · rw [Function.comp_apply, h, plug_apply]
      exact (plug_apply (side false) 0 (u ∘ side j) ()).symm
    · rw [Function.comp_apply, k, plug_last]
      exact (off_plug (side false) 0 (u ∘ side j) true (by rintro ⟨_, h⟩; contradiction)).symm
  have axis (b) : xy b ∈ Set.range e ↔ b ∈ Set.range (side j) := by
    constructor
    · rintro ⟨(_|_), r⟩
      · exact ⟨(), xy.injective (h.symm.trans r)⟩
      · rw [k] at r
        cases b <;> contradiction
    · rintro ⟨_, rfl⟩
      exact ⟨false, h⟩
  ext u v
  have iff' : Off e (plug xy 0 u) (plug xy 0 v) ↔ Off (side j) u v := by
    constructor
    · intro hv b hb
      simpa using hv _ (mt (axis b).mp hb)
    · intro hv a ha
      by_cases ha' : a ∈ Set.range xy
      · obtain ⟨b, rfl⟩ := ha'
        rw [plug_apply, plug_apply, hv _ (mt (axis b).mpr ha)]
      · rw [off_plug _ _ _ a ha', off_plug _ _ _ a ha']
  rw [LM.entry_block, LM.entry_onAxes, LM.entry_onAxes]
  simp only [iff', comp, LM.entry_block]

end

variable (T w)

omit [Length C] [Length.Complete C] in
private lemma strip_lift (F : G.Frame Tri) (e : Bool ↪ Tri) (s t) :
    onAxes e ((F.along e).strip true s t) = F.strip (e true) s t := by
  unfold Grid.Frame.strip
  rw [LM.onAxes_diagonal]
  rfl

private lemma read_triple (F : G.Frame Tri) (small : G.size (F.kind 2) ≤ Hub.pitch H) :
    let N₁ := (T.reverseInk w (F.along xz)).block (side false) 0 0
    let N₂ := (T.reverseInk w (F.along yz)).block (side false) 0 0
    (T.prim H (F.along xy)).rep * (onAxes (side false) N₁ - onAxes (side true) N₂) =
      (T.ink w (F.along xy)).mask := by
  intro N₁ N₂
  let L := onAxes xz (T.reverseInk w (F.along xz))
  let Y := onAxes yz (T.reverseInk w (F.along yz))
  let U := (T.prim H (F.along xy)).rep
  let M := (T.ink w (F.along xy)).mask
  let V := onAxes yz ((T.prim H (F.along yz)).write true 0)
  let D := F.strip 2 0 (0 + Hub.pitch H)
  have read : V * D = D := by
    change onAxes yz _ * F.strip (yz true) _ _ = F.strip (yz true) _ _
    rw [← strip_lift, ← map_mul]
    exact congrArg (onAxes yz) ((T.prim H _).fix true 0)
  have fix (e : Bool ↪ Tri) (he : e true = 2) :
      V * onAxes e (T.reverseInk w (F.along e)) = onAxes e (T.reverseInk w (F.along e)) := by
    have rng : D * onAxes e (T.reverseInk w (F.along e)) =
        onAxes e (T.reverseInk w (F.along e)) := by
      unfold D
      rw [← he, ← strip_lift, ← map_mul]
      apply congrArg
      unfold Tick.reverseInk
      rw [← mul_assoc, (T.prim H _).range]
    rw [← rng, ← mul_assoc, read]
  have fixL : V * L = L := fix xz rfl
  have fixY : V * Y = Y := fix yz rfl
  have path : (onAxes xy U * V) * L = (onAxes xy U * V) * (onAxes xy M + Y) :=
    T.reverseInk_add w F
  have eq : onAxes xy U * (L - Y) = onAxes xy U * (V * onAxes xy M) := by
    rw [mul_assoc, fixL, mul_assoc, mul_add, fixY, mul_add] at path
    rw [mul_sub, path, add_sub_cancel_right]
  have block : V.block xy 0 0 = 1 := by
    refine LM.act_ext fun u => ?_
    have h : D.act (Series.insert xy 0 u) = Series.insert xy 0 u := by
      refine strip_fix F _ ?_
      rw [zero_add]
      have hcell := insert_cell F.geo xy (j := 2) (by rintro ⟨(_|_), h⟩ <;> contradiction) u
      exact hcell.mono fun _ hz => ⟨hz.1, hz.2.trans_le small⟩
    rw [LM.act_block, ← h, ← LM.act_mul, read, h, Series.slice_insert_same, LM.act_one]
  have e₁ : L.block xy 0 0 = onAxes (side false) N₁ := corner_on _ _ xz rfl rfl
  have e₂ : Y.block xy 0 0 = onAxes (side true) N₂ := corner_on _ _ yz rfl rfl
  rw [← e₁, ← e₂, ← LM.block_sub, ← LM.block_onAxes_mul, eq, LM.block_onAxes_mul,
    LM.block_mul_onAxes, block, one_mul]
  exact Paint.rep_mask _

omit [Length C] [Length.Complete C] in
private lemma triple (F : G.Pair) (a : G.Chart) (h : ∀ j, F.axis j ≠ a.1) :
    ∃ W : G.Frame Tri, W.along xy = F ∧
      W.along xz = couple (F.atChart false) a (h false) ∧
      W.along yz = couple (F.atChart true) a (h true) ∧ W.kind 2 = a.2 := by
  let p := ![F.axis false, F.axis true, a.1]
  have hp : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p, h, (h _).symm]
  refine ⟨⟨⟨p, hp⟩, ![F.kind false, F.kind true, a.2]⟩, ?_, ?_, ?_, rfl⟩
  all_goals
    apply Grid.Frame.ext
    · ext b; cases b <;> rfl
    · funext b; cases b <;> rfl

/-! ### Solution up to ε in the shift -/

lemma solves_approx (hp : P.Nonempty) {ε : ℝ} (pos : 0 < ε) :
    ∃ x : T.Fam P, T.Solves w x ∧ Fil (-(B * (Hub.pitch H / (p : ℝ))) - ε) x := by
  obtain ⟨a, ha, small, tiny⟩ :
      ∃ a : G.Chart, a.1 ∈ P ∧ G.size a.2 < Hub.pitch H ∧ G.size a.2 < ε := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨k, hk⟩ := T.tiny (lt_min (Hub.pitch_pos H) pos)
    exact ⟨(a,k), ha, lt_min_iff.mp hk⟩
  have hd {j} (h : j ∉ P) : j ≠ a.1 := fun e => h (e ▸ ha)
  let pair i hi := couple i a (hd hi)
  -- Read mask between axis i and auxiliary a, on the latter leaf;
  -- compress at cell zero.
  let y : Raw P := fun i hi => (T.reverseInk w (pair i hi)).block (side false) 0 0
  have bound : Bound (-(B * (Hub.pitch H / (p : ℝ))) - ε) y := by
    intro i hi
    have loss := (T.prim H (pair i hi)).filtered true 0
    exact (block_shift (pair i hi) (loss.zero_mul (T.ink_primitive w _).1)).mono
      (sub_le_sub_left tiny.le _)
  have hy : T.Sound y := by
    refine ⟨?_, ?_, _, bound⟩
    · intro i hi
      have sup := ((T.prim H (pair i hi)).supported true 0).mul (T.ink w _).mask_supported
      refine (sup.entries.block _ _ _).mono ((G.reg_le_bank _).trans (G.bank_mono ?_))
      intro _ hj
      obtain ⟨(_|_), _, rfl⟩ := Finset.mem_map.mp hj
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem ha
    · intro F l m g b
      -- Mask commutes with the write, even with the moved chart.
      let J := pair (T.turn (F.atChart false) g) (l false)
      have e := congrArg (fun M => M.block xy 0 0)
        (T.reverseInk_commute w J F m g b rfl rfl (hd (l true)).symm).eq
      rw [LM.block_mul_onAxes, LM.block_onAxes_mul, corner_on _ false xz rfl rfl] at e
      exact e
  refine ⟨Fam.mk y hy, ?_, bound⟩
  intro F l
  obtain ⟨W, e, f, g, k⟩ := triple F a (fun j => hd (l j))
  have h := read_triple T w W (by rw [k]; exact small.le)
  rw [e, f, g] at h
  exact h

end Polished
end BSDSpec.Timepiece.Comb

/-!
# The sharp bound is strong
-/

namespace BSDSpec.Timepiece.Comb
open scoped Classical
open _root_.CategoryTheory CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] {X : C} {p : Nat.Primes}

private lemma extraction {l : C → ℝ} {G : Grid (End X)}
    {P : G.Pair} {r B : ℝ} {U : Slot P r} {D : Paint p U}
    (hp : D.Primitive l B) (hs : D.Strong l B) (a : ℝ) :
    let S := P.strip false a (a + r / (p : ℝ))
    ∃ L : LM Bool (End X), Loss P L (-(B * (r / (p : ℝ)))) ∧
      L * U.rep = L ∧ L * S = 0 ∧ L * D.mask * S = S := by
  intro S
  obtain ⟨c, -, range, read, -, cost⟩ := (hp.2 hs).2 false a
  let i : Fin (p : ℕ) := ⟨1, p.prop.one_lt⟩
  have fix : c i * U.rep = c i := by
    have idem : U.rep * U.rep = U.rep := U.common _ _ _ _
    rw [← range, mul_assoc, idem]
  refine ⟨_, ?_, fix, ?_, ?_⟩
  · simpa only [i, Nat.cast_one, one_mul] using cost i
  · have ne : i ≠ 0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
    simpa only [Fin.val_zero, pow_zero, one_mul, ← mul_assoc, fix, _root_.ite_eq_right ne] using read i 0
  · rw [mul_assoc]
    simpa only [show i.val = 1 from rfl, pow_one, D.mask_rep, ↓reduceIte] using read i i

open BSD BSD.P3 P3.Timepiece BSD.SharedCat FM Filter Radial ValveCalc
namespace Polished
open Twist

variable [Length C] [Length.Complete C] {G : Grid (End X)}
  {H K : Hub.Level p} {ψ : Cyc.J p → ZMod p} {B : ℕ} {P : Finset G.Axis}
  {T : Polished p G} {w : (enamel p).Wild H K ψ B} {x : T.Fam P}

lemma Solves.coefficient_bound (hx : T.Solves w x)
    {F : G.Pair} (l : F.Avoids P) (s u)
    (band : ∀ᶠ z in F.geo.supp u, z false ∈ Set.Ico s (s + Hub.pitch H / (p : ℝ)))
    (t) (ht : F.geo.Depth ((arm l false x).act u) t) :
    F.geo.Depth u (t + B * (Hub.pitch H / (p : ℝ))) := by
  -- On the slot the output is the sum of the other output and Mask applied to u.
  have eq : (T.prim H F).rep * arm l false x =
      (T.prim H F).rep * arm l true x + (T.ink w F).mask := by
    rw [← hx l, mul_sub, add_sub_cancel]
  -- The other output is on the leaf band. So reading off the degree-one
  -- coefficient in the filtered basis must give u.
  obtain ⟨L, loss, fix, degree_zero, degree_one⟩ :=
    extraction (T.ink_primitive w F) (T.ink_strong w F) s
  have h₀ : L.act ((arm l true x).act u) = 0 := by
    have h := (arm_level x l (by decide : true ≠ false)).slab band
    rw [← strip_fix F false h, ← LM.act_mul, degree_zero, LM.act_zero]
  have h₁ : (L * (T.ink w F).mask).act u = u := by
    rw [← strip_fix F false band, ← LM.act_mul, degree_one]
  have read : L.act ((arm l false x).act u) = u := by
    rw [← LM.act_mul, ← fix, mul_assoc, eq, mul_add, ← mul_assoc, fix, LM.act_add,
      LM.act_mul, h₀, h₁, zero_add]
  have h := loss.depth ht
  rwa [read, sub_neg_eq_add] at h

lemma Solves.strong (hx : T.Solves w x) (h : Fil (-(B * (Hub.pitch H / (p : ℝ)))) x) :
    Strong (-(B * (Hub.pitch H / (p : ℝ)))) x := by
  apply strong_of_inverse h
  intro i hi
  refine Grid.exists_inverse (Finset.mem_insert_self ..) (x.sound.support i hi) ?_
  have pos : 0 < Hub.pitch H / (p : ℝ) :=
    div_pos (Hub.pitch_pos H) (by exact_mod_cast p.prop.pos)
  refine Grid.strict_of_short (h i hi) pos ?_
  intro s t _ short u band deep ε ep
  -- Pad at a small spectator cell. The input and output are still padded,
  -- and the coefficient bound on this pair gives total depth t on input.
  obtain ⟨F, l, tiny, rfl⟩ := T.tiny_pair hi ep
  have rect : ∀ᶠ z in F.geo.supp (pad u), z false ∈ Set.Ico s t := by
    have band' : ∀ᶠ z in (F.along (side false)).geo.supp u, z ∈ slab (ax ()) s t :=
      band.mono fun _ hz => mem_slab.mpr hz
    exact ((F.insert_zone (side false) (m := 0)).mpr band').mono fun _ hz => mem_slab.mp hz
  have depth : F.geo.Depth (pad u) t := by
    have hp := pad_depth F deep
    rw [pad, ← LM.act_onAxes_insert] at hp
    have e := hx.coefficient_bound l s (pad u)
      (rect.mono fun _ hz => ⟨hz.1, hz.2.trans_le short⟩) _ hp
    rwa [neg_add_cancel_right] at e
  -- This confines any unary kernel to the last ε of the interval.
  have h' := slice_depth F depth
  rw [slice, pad, Series.slice_insert_same] at h'
  exact h'.mono (by linarith)

end Polished
end BSDSpec.Timepiece.Comb

/-!
# Removing ε

First at break one, using the gap above -h. This gives a parameter in the presence
of auxiliary axes. Its powers give the translated gaps needed for arbitrary breaks.
-/

namespace BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM BSD.P3.Radial Filter
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {X : C} {G : Grid (End X)}

open BSD BSD.P3 P3.Timepiece ValveCalc

variable {p : Nat.Primes}

namespace Polished
open Twist

variable {H K : Hub.Level p} {ψ : Cyc.J p → ZMod p} {B : ℕ} {P : Finset G.Axis}
  {T : Polished p G} {w : (enamel p).Wild H K ψ B}

open scoped Ring

variable {x : T.Fam P}

/-- Sharpen a shift bound on the solution. Here s positions the gap:
`s ≤ z < s+h`; for break one we use s=0 and unit 1, later powers of the
parameter. -/
lemma Solves.sharpen (hx : T.Solves w x) (hp : P.Nonempty)
    {z} (e : z = B * (Hub.pitch H / (p : ℝ))) {s} {u : T.Fam P} (hz : s ≤ z)
    (lt : z < s + Hub.pitch H) (hu : Flat H u) (st : Strong s u)
    {b} (hb : Fil b x) (lo : -(s + Hub.pitch H) < b) : Strong (-z) x := by
  have improve {a} (ha : a < -z) : Fil a x := by
    obtain ⟨c, hc, hc'⟩ := exists_between
      (max_lt_iff.mpr ⟨ha, show -(s + Hub.pitch H) < -z by linarith⟩)
    obtain ⟨y, hy, high⟩ := T.solves_approx w hp (sub_pos.mpr hc')
    rw [← e, sub_sub_cancel] at high
    obtain ⟨ac, deep⟩ := max_lt_iff.mp hc
    have flat : Flat H ((x - y) * u) :=
      (T.horizontal P H).mul_mem (hx.sub hy) hu
    have gap := flat.gap
      (((hb.mono (min_le_left b c)).sub (high.mono (min_le_right b c))).mul st.fil)
      (by rw [← sub_lt_iff_lt_add]; exact lt_min (by linarith) (by linarith))
    have k := gap.mul st.inverse.fil
    rw [mul_assoc, st.mul_inverse, mul_one] at k
    exact (k.mono (by linarith)).of_sub (high.mono ac.le)
  rw [e]
  exact hx.strong (fil_of_lt (fun _ ha => improve (by rwa [e])))

variable (T w)

private lemma solves_gap (hp : P.Nonempty) {z} (e : z = B * (Hub.pitch H / (p : ℝ)))
    {s} {u : T.Fam P} (hz : s ≤ z) (lt : z < s + Hub.pitch H)
    (hu : Flat H u) (st : Strong s u) :
    ∃ x : T.Fam P, T.Solves w x ∧ Strong (-z) x := by
  obtain ⟨a, ha, ha'⟩ := exists_between lt
  obtain ⟨x, hx, hb⟩ := T.solves_approx w hp (sub_pos.mpr ha)
  rw [← e] at hb
  exact ⟨x, hx, hx.sharpen hp e hz lt hu st hb (by linarith)⟩

variable [CharP (End X) p]

lemma Solves.flat_polynomial {T : Polished p G} {w : (enamel p).Wild H K ψ B} {x : T.Fam P}
    (hx : T.Solves w x) : Flat H (x ^ (p : ℕ) - x) := by
  have hk : Flat K (x ^ (p : ℕ) - x) :=
    (T.horizontal P K).sub_mem ((T.horizontal P K).pow_mem hx.horizontal _) hx.horizontal
  apply hk.of_invariant
  intro σ h
  have : CharP (T.Fam P) p := T.toTwist.char
  have eq (n : ℕ) : (n : T.Fam P) ^ (p : ℕ) = n := by
    let f : ZMod p →+* T.Fam P := ZMod.castHom (dvd_refl _) _
    simpa only [map_pow, map_natCast] using congrArg f (ZMod.pow_card (n : ZMod p))
  rw [map_sub, map_pow, hx.translate σ h, sub_pow_char_of_commute, eq, sub_sub_sub_cancel_right]
  exact (Nat.cast_commute _ x).symm

lemma parameter (hp : P.Nonempty) (H : Hub.Level p) :
    ∃ x : T.Fam P, Flat H x ∧ Strong (Hub.pitch H) x := by
  obtain ⟨K, ψ, w⟩ := Hub.wild_exists H 1 p.prop.not_dvd_one
  have pos := Hub.pitch_pos H
  have h₁ : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
  have h₀ : (0 : ℝ) < p := by linarith
  let z := Hub.pitch H / (p : ℝ)
  have hz : 0 ≤ z := (div_pos pos h₀).le
  have lt : z < Hub.pitch H := (div_lt_self pos h₁)
  obtain ⟨x, hx, st⟩ := solves_gap T w hp (z := z) (by simp [z]) hz
    (by simpa using lt) (T.horizontal P H).one_mem Strong.one
  have e : (p : ℝ) * -z = -Hub.pitch H := by unfold z; field_simp
  have pw := st.pow (p : ℕ)
  rw [e] at pw
  have s := pw.sub st.fil (neg_lt_neg lt)
  refine ⟨(x ^ (p : ℕ) - x)⁻¹ʳ,
    hx.flat_polynomial.inverse s.mul_inverse s.inverse_mul, ?_⟩
  simpa using s.inverse

lemma solves_strong (hp : P.Nonempty) :
    ∃ x : T.Fam P, T.Solves w x ∧ Strong (-(B * (Hub.pitch H / (p : ℝ)))) x := by
  obtain ⟨u, hu, st⟩ := parameter T hp H
  let z := B * (Hub.pitch H / (p : ℝ))
  have pos := Hub.pitch_pos H
  have hz : 0 ≤ z := by unfold z; positivity
  let n := ⌊z / Hub.pitch H⌋₊
  have le : n * Hub.pitch H ≤ z :=
    (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg hz pos.le))
  have lt : z < n * Hub.pitch H + Hub.pitch H := by
    rw [← add_one_mul]
    exact (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  exact solves_gap T w hp rfl le lt ((T.horizontal P H).pow_mem hu n) (st.pow n)

end Polished
end BSDSpec.Timepiece.Comb


namespace BSDSpec.Timepiece.Comb.Polished

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Timepiece Twist
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {X : C}
  {p : Nat.Primes} {G : Grid (End X)} (T : Polished p G)

section
variable [CharP (End X) p]

private def valve : Valve (enamel p) G where
  Fam := T.Fam
  char _ := T.toTwist.char
  res := res
  C := T.const
  φ _ := rotate
  hor := T.horizontal
  res_id _ := rfl
  res_res _ _ _ := rfl
  res_fil s _ _ := res_fil s
  res_C _ _ := rfl
  res_φ _ _ _ := rfl
  res_mem s _ _ h := Flat.res h s
  C_fil _ := T.const_fil
  C_detect := T.const_detect
  C_mem := T.const_flat
  C_central := T.const_central
  φ_one _ := rotate_one
  φ_mul _ g g' x := rotate_mul x g g'
  φ_fil _ g _ _ := rotate_fil g
  φ_C _ _ _ := rfl
  φ_mem h k e := Flat.transfer e _ h k
  hor_anti _ _ _ s _ h := Flat.mono h s
  inverse_mem := Flat.inverse
  invariant := Flat.invariant
  of_invariant _ := Flat.of_invariant
  gap := Flat.gap
  residue := Flat.residue
  parameter := T.parameter
  solve := by
    intro P hp H K ψ B w
    obtain ⟨x, hx, st⟩ := T.solves_strong w hp
    exact ⟨x, hx.horizontal, st, hx.translate⟩
  reflect := reflect_strong
  descend := descend

private def legs (f : (enamel p).T →+* T.Fam ∅) (i : G.Chart) :
    (enamel p).T →+* LM Unit (End X) :=
  (leg i (Finset.notMem_empty _)).comp f

private lemma legs_action {f : (enamel p).T →+* T.Fam ∅} (hf : T.valve.Anchor f) : T.Action (T.legs f) where
  support i a := (f a).sound.support i (by simp)
  preserve F m g a := (f a).sound.preserve F (fun _ => by simp) m g
  shift i a b h := hf.fil a b h i (by simp)
  chart i g a := congrArg (leg i (Finset.notMem_empty _)) (hf.equivariant g a)
  horizontal F H m a hm ha := by
    rw [Agrees, Slot.rep, ← T.prim_write H F m hm]
    have h : Flat H (f a) := hf.mem H a ha
    exact h (F := F) (fun _ => by simp)

private lemma from_action {g} (hg : T.Action g) :
    ∃ f, T.valve.Anchor f ∧ T.legs f = g := by
  let f : (enamel p).T →+* T.Fam ∅ :=
    { toFun := fun a => Fam.mk (fun i _ => g i a) {
        support := fun i _ => hg.support i a
        preserve := fun F _ m r => hg.preserve F m r a
        bounded := by
          obtain ⟨b, hb⟩ : ∃ b : ℝ, ↑b ≤ (enamel p).v a := by
            by_cases h : (enamel p).v a = ⊤
            · exact ⟨0, by rw [h]; exact le_top⟩
            · obtain ⟨b, e⟩ := WithTop.ne_top_iff_exists.mp h
              exact ⟨b, e.le⟩
          exact ⟨b, fun i _ => hg.shift i a b hb⟩
      }
      map_zero' := Fam.ext fun i _ => map_zero (g i)
      map_one' := Fam.ext fun i _ => map_one (g i)
      map_mul' := fun _ _ => Fam.ext fun i _ => map_mul (g i) ..
      map_add' := fun _ _ => Fam.ext fun i _ => map_add (g i) .. }
  refine ⟨f, ?_, rfl⟩
  constructor
  · exact fun a b h i _ => hg.shift i a b h
  · exact fun H a ha F _ => hg.horizontal F H _ a (Fur.coupon_prim H) ha
  · exact fun r a => Fam.ext fun i _ => hg.chart i r a

end

theorem of_anchors
    (h : [Nontrivial (End X)] → [CharP (End X) p] →
      ∀ V : Valve (enamel p) G, V.Anchors) : T.Recovers := by
  have : Nontrivial (End X) :=
    ⟨1, 0, fun e => T.pos.ne' ((Length.std C).zero' ((IsZero.iff_id_eq_zero X).mpr e))⟩
  have : CharP (End X) p := (CharP.charP_iff_prime_eq_zero p.prop).mpr T.killed
  have anchors := h T.valve
  constructor
  · obtain ⟨f, hf, unique⟩ := anchors.unique
    refine ⟨T.legs f, T.legs_action hf, fun g hg => ?_⟩
    obtain ⟨f', hf', rfl⟩ := T.from_action hg
    rw [unique f' hf']
  · intro g hg a k pos ha
    obtain ⟨f, hf, rfl⟩ := T.from_action hg
    obtain ⟨c, eq⟩ := anchors.constants f hf a k pos ha
    exact ⟨c, c.property, fun i => congrArg (leg i (Finset.notMem_empty _)) eq⟩
  · exact T.matching

end BSDSpec.Timepiece.Comb.Polished

end OAI.NumberTheory.BirchSwinnertonDyer
