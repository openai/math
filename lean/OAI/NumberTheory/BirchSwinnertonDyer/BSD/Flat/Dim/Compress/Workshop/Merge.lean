module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Workshop

/-!
# Contraction identity for merging

The generic merge (`Workshop`) respects integer contraction,
with a sum over choices of local digits and corresponding power-of-two
weights. We prove this by putting column assignments bijectively in
arc + cell-local bank form and matching up factors.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

namespace Workshop

variable {q : ℕ} {S : Shape q} {A C J R Z P : Type} {a : ISA J Z}
variable (W : Workshop S A C R a)

/-! ## Rearrangement -/

def regs (u : Pack W.width) (k : S.Bank) : Pack (W.profile k) where
  get s := raster W.addr blank u.get (k,s)
  len s := by
    unfold profile raster
    cases find? W.addr (k,s)
    · rfl
    · exact u.len _

lemma regs_slot (u : Pack W.width) (c : C) :
    (W.regs u (W.bank c)).get (W.slot c) = u.get c :=
  raster_apply W.addr_inj blank u.get c

variable [Fintype R] [Fintype J]

/-- Coordinates in merged-device evaluation: arc messages, then
local bank messages. -/
abbrev Coords :=
  Pack W.arc × ((v : S.Cell) → Pack ((W.recipe v).foot none))

def rearrange (u : Pack W.width) : W.Coords :=
  (⟨fun e => (W.regs u (.inr e)).joined, fun _ => rfl⟩,
   fun v => ⟨(W.regs u (.inl v)).get, fun _ => by rw [W.foot_recipe]; exact Pack.len ..⟩)

def edges (x : Pack W.arc) (v : S.Cell) (s : S.Slot) : Msg :=
  x.get (W.g.inc s v).2

def decode (c : W.Coords) (v : S.Cell) :=
  (W.recipe v).reg (W.edges c.1 v) (c.2 v)

theorem decode_rearrange (u : Pack W.width) (v : S.Cell) (d : Dir S) :
    W.decode (W.rearrange u) v d = (W.regs u (here W.g v d)).get := by
  cases d with
  | none => rfl
  | some s =>
    change Pack.unpack ((W.recipe v).foot _) (W.regs u (.inr (W.g.inc s v).2)).joined = _
    rw [W.foot_recipe]
    exact Pack.unpack_joined _

theorem decode_slot (u : Pack W.width) (c : C) (b : Bool) :
    W.decode (W.rearrange u) (W.g.endAt b (W.bank c)) (dir b (W.bank c)) (W.slot c) =
      u.get c := by
  rw [W.decode_rearrange, here_dir, regs_slot]

theorem rearrange_inj : Function.Injective W.rearrange := by
  intro x y h
  apply Pack.ext
  intro c
  rw [← W.decode_slot x c false, h, W.decode_slot]

section
variable [Fintype C]

theorem volume_sum :
    ∑ v, W.volume (.inl v) + ∑ e, W.volume (.inr e) = ∑ c, W.width c := by
  rw [← Fintype.sum_sum_type W.volume]
  simp_rw [W.volume_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_eq_single (W.bank c)]
  · rw [_root_.ite_eq_left rfl]
  · exact fun _ _ h => _root_.ite_eq_right (Ne.symm h)
  · simp

theorem card_coords : Fintype.card W.Coords = Fintype.card (Pack W.width) := by
  simp only [Coords, Fintype.card_prod, Fintype.card_pi, Pack.card,
    Finset.prod_pow_eq_pow_sum, ← pow_add, arc]
  rw [← W.volume_sum, add_comm]
  simp_rw [W.foot_recipe]
  rfl

theorem rearrange_bijective : Function.Bijective W.rearrange :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨W.rearrange_inj, W.card_coords.symm⟩

end

/-! ## Matching factors -/

def env (d : Dock S (R × Z) P) (pins : P × Binary q → Msg) (v : S.Cell) (rz : R × Z) : Msg :=
  raster d.map blank pins (rz,v)

variable (d : Dock S (R × Z) P) (pins : P × Binary q → Msg)

/-- Exterior messages for a part. -/
def load (x : A) (z : Z) : Msg :=
  env d pins (W.pos x).2 ((W.pos x).1,z)

/-- Internal message inputs for a part read directly off column values. -/
def ports (u : Pack W.width) (x : A) (j : J) : Msg :=
  (W.read x j).elim blank fun p => u.get p.2

def factor (u : Pack W.width) (x : A) : ℚ :=
  a.gate (W.key x) (W.ports u x) (W.load d pins x)

theorem pick_decode (u : Pack W.width) (x : A) (j : J) :
    pick (W.decode (W.rearrange u) (W.pos x).2) (W.panel x j) = W.ports u x j := by
  unfold panel ports
  cases h : W.read x j with
  | none => rfl
  | some bc =>
    obtain ⟨b,c⟩ := bc
    rw [← (W.coherent h).1]
    exact W.decode_slot u c b

theorem score_rearrange (u : Pack W.width) (x : A) :
    (W.recipe (W.pos x).2).score (W.pos x).1 (W.decode (W.rearrange u) (W.pos x).2)
      (env d pins (W.pos x).2) = W.factor d pins u x := by
  simp only [Recipe.score, recipe_pos, Option.elim_some, pick_decode]
  rfl

/-- Integrand before summing local messages. -/
def monomial (y : W.Coords) : ℚ :=
  ∏ v, (W.recipe v).weight (W.edges y.1 v) (env d pins v) (y.2 v)

def subtotal (x : Pack W.arc) (v : S.Cell) : ℚ :=
  (W.recipe v).eval (W.edges x v) (env d pins v)

section
variable [Fintype A]

theorem prod_factor (u : Pack W.width) :
    ∏ x, W.factor d pins u x = W.monomial d pins (W.rearrange u) := by
  let f (y : R × S.Cell) :=
    (W.recipe y.2).score y.1 (W.decode (W.rearrange u) y.2) (env d pins y.2)
  refine Eq.trans ?_ (Fintype.prod_prod_type_right f)
  apply Fintype.prod_of_injective _ W.inj
  · rintro ⟨r,v⟩ h
    simp only [f, Recipe.score, W.recipe_absent (show ∀ x, W.pos x ≠ (r,v) from
      fun x he => h ⟨_,he⟩), Option.elim_none]
  · exact fun x => (W.score_rearrange d pins u x).symm

variable [Fintype C]

/-- Integer contraction on arcs after grouping equals
integer contraction on columns before grouping. -/
theorem collect :
    ∑ u, ∏ x, W.factor d pins u x = ∑ y, ∏ v, W.subtotal d pins y v := by
  calc
    _ = ∑ y : W.Coords, W.monomial d pins y :=
      Fintype.sum_bijective _ W.rearrange_bijective _ _ (W.prod_factor d pins)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      unfold subtotal Recipe.eval
      rw [Fintype.prod_sum]
      rfl
end

/-! ## Insert digit weights -/

theorem weight_device (b) (i : S.Cell → Fin (b+1)) (y : Pack W.arc) :
    (W.device b d i).weight pins y = ∏ v, digit b (W.subtotal d pins y v) (i v) := rfl

theorem prod_subtotal (b : ℕ) (hb : ∀ v, W.volume (.inl v) ≤ b) (y : Pack W.arc) :
    ∏ v, W.subtotal d pins y v =
      ∑ i, 2 ^ (∑ v, (i v).val) * (W.device b d i).weight pins y := by
  calc
    _ = ∏ v, ∑ j, 2^j.1 * digit b (W.subtotal d pins y v) j := by
      refine Finset.prod_congr rfl (fun v _ => ?_)
      refine digitize b (Recipe.eval_int ..) ((Recipe.eval_pow ..).mono ?_)
      rw [span_recipe]
      exact_mod_cast hb v
    _ = _ := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, weight_device]


/-- Contraction is preserved if we aggregate and digitize the local tensors. -/
theorem merge [Fintype A] [Fintype C] (b : ℕ) (hb : ∀ v, W.volume (.inl v) ≤ b) :
    ∑ u, ∏ x, W.factor d pins u x =
      ∑ i, 2 ^ (∑ v, (i v).val) * (W.device b d i).eval pins := by
  rw [collect]
  simp_rw [W.prod_subtotal d pins b hb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.mul_sum]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Workshop
