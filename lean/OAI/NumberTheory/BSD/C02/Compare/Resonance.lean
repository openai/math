module

public import OAI.NumberTheory.BSD.C02.Compare.Header
public import OAI.NumberTheory.BSD.C02.Mark.Voucher
import OAI.NumberTheory.BSD.C02.Spray.Weather

/-!
# Resonance of vouchers and signals

The bridge to actual marked-price comparisons. A voucher presents
a signal (including cost subtraction). We compute its prices by
adding a rack response and possibly two marks. The sparse two-mark
tag is implemented by two records.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal
open Wisp Filter Topology
open scoped Classical SprayWeather

variable {I : Type*} {K : Type} [Field K] {D : Catalog Arena2} {C : Canvas I K}
variable {R S : Rack D}

@[implicit_reducible] def plaque (C : Canvas I K) (R : Rack D)
    (t : I → Silk Arena2 (R → K)) (r : I → ℝ) : Voucher C R where
  tile := ⟨fun i => (t i).fmt, fun i => (t i).val⟩
  cost := Cost.mk C.U r

def Emits (v : Voucher C R) (x : I → Signal K R) : Prop :=
  ∃ t r, v = plaque C R t r ∧ ∀ᶠ i in C.U, (mk (t i)).bonus (-r i) = x i

theorem Emits.congr {v : Voucher C R} {x y} (h : Emits v x) (k : x =ᶠ[C.U] y) :
    Emits v y := by
  obtain ⟨t,r,e,z⟩ := h
  exact ⟨t,r,e,(z.and k).mono fun _ p => p.1.trans p.2⟩

theorem Emits.prod {v : Voucher C R} {w : Voucher C S} {x y}
    (h : Emits v x) (k : Emits w y) :
    Emits (v.prod w) (fun i => (x i).pull Prod.fst * (y i).pull Prod.snd) := by
  obtain ⟨t,r,rfl,z⟩ := h
  obtain ⟨u,s,rfl,z'⟩ := k
  refine ⟨fun i => ((t i).map (· ∘ Prod.fst)).prod ((u i).map (· ∘ Prod.snd)), r + s, ?_, ?_⟩
  · exact congrArg (Voucher.mk _) (map_add (Cost.mk C.U) _ _).symm
  · filter_upwards [z,z'] with i h k
    rw [← h, ← k, pull_bonus, pull_bonus, mul_bonus, bonus_mul,
      bonus_bonus, Pi.add_apply, neg_add, pull, pull, map_mk, map_mk, mul_mk]

theorem Emits.pi {J : Type} [Fintype J] [DecidableEq J] {R : J → Rack D}
    {v : ∀ j, Voucher C (R j)} {x : ∀ j, I → Signal K (R j)} (h : ∀ j, Emits (v j) (x j)) :
    Emits (Voucher.pi v) (fun i => ∏ j, (x j i).pull (fun z => z j)) := by
  choose t r e z using h
  rw [funext e]
  refine ⟨fun i => Silk.pi (fun j => (t j i).map (fun c a => c (a j))), ∑ j, r j, ?_, ?_⟩
  · -- Values pointwise product vs product of functions.
    refine congrArg₂ Voucher.mk ?_ (map_sum (Cost.mk C.U) r _).symm
    refine congrArg (Tile.mk _) ?_
    funext i y a
    change (∏ j, (t j i).val (y j) (a j)) =
      (∏ j, fun a : Rack.pi R => (t j i).val (y j) (a j)) a
    rw [Finset.prod_apply]
  · filter_upwards [eventually_all.mpr z] with i h
    simp only [← h, pull_bonus, prod_bonus, Finset.sum_apply, Finset.sum_neg_distrib]
    simp only [pull, map_mk, prod_mk]
    rfl

@[implicit_reducible] def receiver (R : Rack D) (K : Type) [Field K] :
    Silk Arena2 (R → K) where
  slot := R.slot
  loc := R.layout
  w := 0
  isScore := .const _ _
  val r r' := if r = r' then 1 else 0

theorem mk_receiver (R : Rack D) : mk (receiver R K) = outs R K := by
  simp only [outs, record, atom, pull, map_mk, prod_mk]
  refine mk_eq R.decode (fun _ _ _ => .rfl)
    (fun _ => (Finset.sum_const_zero ..).symm) ?_
  intro r
  ext r'
  simp [receiver, Silk.pi, Silk.atom, Silk.map, Finset.prod_apply,
    Finset.prod_ite_zero, ← funext_iff]

private theorem dry_canvas (C : Canvas I K) (i : I) : Dry (C.tariff i) := ⟨C.na i⟩
attribute [local instance] dry_canvas

theorem cash_plaque (C : Canvas I K) (R : Rack D)
    (t : I → Silk Arena2 (R → K)) (r : I → ℝ) (i : I) :
    C.cashAt (plaque C R t r).tile i = (mk (t i) * outs R K).trace.cost (C.price i) := by
  rw [← mk_receiver, mul_mk, trace, map_mk, cost_mk]
  refine congrArg (( (t i).fmt * R.format).cost _) ?_
  funext y
  change (t i).val y.1 y.2 =
    ∑ᶠ a, (t i).val y.1 a * (if y.2 = a then 1 else 0)
  simp [finsum_eq_sum_of_fintype]

variable {ι : Type} {A : ι → Slot}

theorem cash_mark (h : Header A) (C : Canvas I K)
    (t : I → Silk Arena2 (h.rack → K)) (r : I → ℝ) (i : I) :
    C.cashAt ((plaque C h.rack t r).tile.mark h.a) i =
      (h.shell K * (mk (t i)).pull h.scramble).trace.cost (C.price i) := by
  rw [Header.shell, Header.display, ← mk_receiver]
  simp only [pull, record, atom, map_mk, mul_mk, trace, cost_mk]
  have ev (e f : h.tag) (y : h.rack) (x : (t i).slot) :
      (∑ᶠ u : h.tag × h.rack, (if e = u.1 then 1 else 0) *
        ((if f = u.1 then 1 else 0) * (if y = u.2 then 1 else 0)) *
        (t i).val x (h.scramble u)) =
      (if e = f then (t i).val x (h.scramble (e,y)) else 0) := by
    rw [finsum_eq_sum_of_fintype]
    rw [Fintype.sum_prod_type]
    by_cases p : e = f
    · subst e; simp
    · simp [p]
  change ((Tile.tag h.a h.tag * (t i).fmt) * h.rack.format).cost (C.price i)
    (fun z => (t i).val z.1.2 (h.scramble (z.1.1,z.2))) = _
  refine Format.Match.cost_eq (C.price i) ?_
  refine ⟨_, id, (fun z => ((z.1.1,(z.1.1,z.2)), z.1.2)), ?_, fun z _ => ⟨z,rfl⟩,
    ?_, ?_, ?_⟩
  · rintro s ⟨⟨e,x⟩,y⟩ ⟨⟨f,x'⟩,y'⟩
    change (((s ∈ ({0, wall h.a} : Finset _) → e=f) ∧ (t i).loc.rel s x x') ∧
        h.rack.format.rel s y y') ↔
      (((s=0 → e=f) ∧ ((s=wall h.a → e=f) ∧ h.rack.format.rel s y y')) ∧ (t i).loc.rel s x x')
    rw [Finset.mem_insert, Finset.mem_singleton, or_imp, and_assoc,
      @and_comm ((t i).loc.rel s x x'), and_assoc, and_assoc, and_assoc]
  · rintro ⟨⟨e,f,y⟩,x⟩ hn
    by_cases hef : e = f
    · subst f; exact ⟨((e,x),y),rfl⟩
    · exact False.elim (hn ((ev e f y x).trans (ite_eq_right hef)))
  · intro z
    change 0 + (t i).w z.1.2 + 0 = 0 + (0 + 0) + (t i).w z.1.2
    simp
  · rintro ⟨⟨e,x⟩,y⟩
    exact ((ev e e y x).trans (ite_eq_left rfl)).symm

/-- The normalized signal of a tone. -/
def Tone.air {S : Slot} (x : Tone K S) {c : HeckeWeil.T.Tariff K} (P : HeckeWeil.T.Price Arena2 c) : Signal K S :=
  x.line.bonus (-x.rent P)

theorem Emits.valid {v : Voucher C R} {x : I → Tone K R.slot}
    (h : Emits v (fun i => (x i).air (C.price i)))
    (near : v.tile.Near C.U) {b}
    (good : ∀ᶠ i in C.U, (x i).Good (C.price i) b) :
    v.Valid (b + |mass R|) := by
  obtain ⟨t,r,rfl,e⟩ := h
  let B := b + |mass R|
  have cmp : ∀ᶠ i in C.U, let cash := C.cashAt (plaque C R t r).tile i
      (↑(r i - B) : WithBot ℝ) ≤ cash ∧ cash ≤ ↑(r i + B) := by
    filter_upwards [e, good] with i ei gi
    obtain ⟨live,lo,hi⟩ := (bound_outs R gi).imp_right abs_le.mp
    have eq : mk (t i) = ((x i).air (C.price i)).bonus (r i) := by
      rw [← ei, bonus_bonus, neg_add_cancel, bonus_zero]
    dsimp only
    rw [cash_plaque, eq, Tone.air, bonus_bonus, bonus_mul, trace_bonus, cost_bonus,
      ← live.coe, ← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe]
    dsimp only [B]
    constructor <;> linarith only [lo,hi]
  refine ⟨near, ?_, ?_⟩
  · change (↑(Cost.mk C.U r - Cost.real C.U B) : WithBot (Cost C.U)) ≤ _
    rw [← Cost.mk_const, ← map_sub, ← Cost.mkB_coe]
    exact Cost.mkB_mono (cmp.mono fun _ h => h.1)
  · change _ ≤ (↑(Cost.mk C.U r + Cost.real C.U B) : WithBot (Cost C.U))
    rw [← Cost.mk_const, ← map_add, ← Cost.mkB_coe]
    exact Cost.mkB_mono (cmp.mono fun _ h => h.2)

variable [Fintype ι]

def bundle (h : Header A) {c : HeckeWeil.T.Tariff K}
    (P : HeckeWeil.T.Price Arena2 c) (x : ∀ j, Tone K (A j)) :
    Signal K h.rack :=
  ∏ j, ((x j).air P).pull (h.get j)

theorem cost_bundle (h : Header A) {c : HeckeWeil.T.Tariff K} [Dry c]
    {P : HeckeWeil.T.Price Arena2 c} {x : ∀ j, Tone K (A j)} {b : ι → ℝ}
    (good : ∀ j, (x j).Good P (b j)) :
    (h.shell K * (bundle h P x).pull h.scramble).trace.cost P =
      ↑(h.prize P x) := by
  simp only [bundle, Tone.air, pull_prod, pull_pull, pull_bonus, prod_bonus,
    mul_bonus, trace_bonus, cost_bonus, Finset.sum_neg_distrib]
  change (h.total x).cost P + _ = _
  rw [← (h.bound good).1.coe, ← WithBot.coe_add, Header.prize, sub_eq_add_neg]

theorem Emits.phi (h : Header A) {v : Voucher C h.rack}
    {x : I → ∀ j, Tone K (A j)}
    (hv : Emits v (fun i => bundle h (C.price i) (x i)))
    {b : ι → ℝ} (good : ∀ᶠ i in C.U, ∀ j, (x i j).Good (C.price i) (b j))
    {z : ℝ} (hz : Tendsto (fun i => h.prize (C.price i) (x i)) C.U (𝓝 z)) :
    v.phi h.a = z - h.tagFee := by
  obtain ⟨t,r,rfl,e⟩ := hv
  let p (i : I) := h.prize (C.price i) (x i)
  let v := plaque C h.rack t r
  have value : (C.orig h.book).val (v.tile.mark h.a) = ↑(Cost.real C.U z + v.cost) := by
    change _ = (↑(Cost.real C.U z + Cost.mk C.U r) : WithBot (Cost C.U))
    rw [← (Cost.mk_eq_real (f := p)).mpr hz, ← map_add, ← Cost.mkB_coe]
    refine Cost.mkB_congr (f := C.cashAt (v.tile.mark h.a)) ?_
    filter_upwards [e, good] with i ei gi
    have eq : mk (t i) = (bundle h (C.price i) (x i)).bonus (r i) := by
      rw [← ei, bonus_bonus, neg_add_cancel, bonus_zero]
    show C.cashAt _ i = ↑(p i + r i)
    rw [cash_mark, eq, pull_bonus, mul_bonus, trace_bonus, cost_bonus, cost_bundle h gi,
      ← WithBot.coe_add]
  change v.phi h.a = _
  rw [Voucher.phi, Ink.d, value, ← WithBot.coe_add, ← WithBot.coe_add, Cost.stB_coe,
    add_right_comm _ _ (-v.cost), add_neg_cancel_right, ← map_add, Cost.st_real,
    EReal.toReal_coe, Header.tagFee, sub_eq_add_neg]

end OAI.NumberTheory.BSD.C02.Rehearsal
