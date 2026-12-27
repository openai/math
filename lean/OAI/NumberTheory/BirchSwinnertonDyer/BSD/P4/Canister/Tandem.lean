module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Gush

/-!
# Assembling the paired disk
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

open Local Filling P3.Paired Filter

/-- Intertwining with a move to later stage. -/
structure Square {X Y Z W : C} {U : Subobject X} {V : Subobject Y}
    (f : X ⟶ Y) (g : Z ⟶ W) (u : (U : C) ⟶ Z) (v : (V : C) ⟶ W) : Prop where
  moves : MapsTo f U V
  eqn : u ≫ g = moves.restrict ≫ v

namespace Square

section
variable {X Y Z W : C} {U : Subobject X} {V : Subobject Y}
  {u : (U : C) ⟶ Z} {v : (V : C) ⟶ W}

lemma zero (u : (U : C) ⟶ Z) (v : (V : C) ⟶ W) : Square 0 0 u v where
  moves := MapsTo.zero ..
  eqn := by
    have : (MapsTo.zero U V).restrict = 0 := by rw [← cancel_mono V.arrow]; simp
    rw [this, comp_zero, zero_comp]

lemma add {f f' g g'} (h : Square f g u v) (k : Square f' g' u v) :
    Square (f + f') (g + g') u v where
  moves := h.moves.add k.moves
  eqn := by
    rw [comp_add, h.eqn, k.eqn, ← add_comp]
    congr 1
    rw [← cancel_mono V.arrow]
    simp
end

variable {X Z : ℤ → C} {U V : ∀ i, Subobject (X i)}
  {u : ∀ i, (U i : C) ⟶ Z i} {v : ∀ i, (V i : C) ⟶ Z i} {f : Blocks X} {g : Blocks Z}
  (h : ∀ (t : Tag) i, Square (f.get t i) (g.get t i) (u i) (v (t.dst i)))
include h

lemma block' {i j j' k : ℤ} (h₁ : i + 1 = j) (h₂ : j = j') (h₃ : j + 1 = k)
    (s : BinSum (X i) (X j)) (s' : BinSum (Z i) (Z j))
    (t : BinSum (X j') (X k)) (t' : BinSum (Z j') (Z k)) :
    Square (U := s.subobj (U i) (U j)) (V := t.subobj (V j') (V k))
      (f.block' h₁ h₂ h₃ s t) (g.block' h₁ h₂ h₃ s' t')
      ((s.subSum ..).map s' (u i) (u j)) ((t.subSum ..).map t' (v j') (v k)) := by
  subst j' k j
  rw [Blocks.block'_rfl, Blocks.block'_rfl, Blocks.block, Blocks.block]
  have ha := h .a i
  have hb := h .p (i + 1)
  have hc := h .b i
  have hd := h .c (i + 1)
  simp only [Blocks.get, Tag.dst] at ha hb hc hd
  exact ⟨(s.mapsTo_mat t).mpr ⟨ha.moves, hb.moves, hc.moves, hd.moves⟩, by
    rw [s.restrict_mat t ha.moves hb.moves hc.moves hd.moves, BinSum.mat_map, BinSum.map_mat,
      ha.eqn, hb.eqn, hc.eqn, hd.eqn]⟩

lemma d (s : Sums X) (t : Sums Z) (i : ℤ) :
    Square (U := s.total U i) (V := s.total V (i + 1)) (f.d s i) (g.d t i)
      (((s i).subSum ..).map (t i) (u _) (u _))
      (((s (i + 1)).subSum ..).map (t (i + 1)) (v _) (v _)) :=
  block' h ..

end Square

namespace Streams

variable {X : ℤ → C} {f : Blocks X} {L : ∀ i, ℝ → Subobject (X i)}
  (h : ∀ (t : Tag) i, Streams (f.get t i) (L i) (L (t.dst i)))

include h in
lemma d (s : Sums X) (j : ℤ) :
    Streams (f.d s j)
      (fun D => s.total (fun i => L i D) j)
      (fun D => s.total (fun i => L i D) (j + 1)) := by
  intro D
  filter_upwards [h .a (j - 1) D, h .p j D, h .b (j - 1) D, h .c j D] with E ha hp hb hc
  exact (Pass.mapsTo_block'_iff (U := fun i => L i E) (V := fun i => L i D) ..).mpr ⟨ha, hp, hb, hc⟩
end Streams

section
variable {X Y : C} {p : ℕ} (s : BinSum X Y)

lemma iso_pair (hx : IsIso (p • 𝟙 X)) (hy : IsIso (p • 𝟙 Y)) :
    IsIso (p • 𝟙 s.pt) := by
  have h : p • 𝟙 s.pt = s.map s (p • 𝟙 _) (p • 𝟙 _) := by
    apply s.hom_ext <;> simp
  rw [h]
  infer_instance

lemma sep_pair [SubobjectComplete C] {α : Type*} {L : α → Subobject X}
    {M : α → Subobject Y} (hl : ⨅ a, L a = ⊥) (hm : ⨅ a, M a = ⊥) :
    ⨅ a, s.subobj (L a) (M a) = ⊥ := by
  rw [← le_bot_iff, ← s.subobj_bot, s.subobj_eq_pull]
  refine le_inf (push_le_iff_le_pull.mp ?_) (push_le_iff_le_pull.mp ?_)
  · rw [← hl]
    exact le_iInf fun a => (s.mapsTo_fst ..).mono_left (iInf_le _ a)
  · rw [← hm]
    exact le_iInf fun a => (s.mapsTo_snd ..).mono_left (iInf_le _ a)

end

namespace Plan

-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

variable {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair C ℤ} {A : PairedSlot p H} (P : Plan r j A)

def lane (i) : Stock r (A.lane i) where film := P.film i

abbrev Y (i) := (P.lane i).Y

/-- Transported perturbation on disks. -/
def rush : Blocks P.Y :=
  Blocks.of fun t i => (Stock.Gush.share (P.lane i) (P.lane (t.dst i)) j
    (fun n => P.gush n t i)).choose

def drain : Blocks P.Y := P.rush + Blocks.basic P.Y

lemma drain_sub : P.drain - Blocks.basic P.Y = P.rush := add_sub_cancel_right ..

def loss (r : Radius p) (j : ℕ) (e : ℝ) : ℝ := |e| + r.q * j

lemma rush_gain (t i) :
    (P.lane i).Shower (P.lane (t.dst i)) r.cut r.cut (P.e i) (loss r j (P.e i)) (P.rush.get t i) := by
  rw [rush, Blocks.of_apply]
  have h := (Stock.Gush.share (P.lane i) (P.lane (t.dst i)) j
    (fun n => P.gush n t i)).choose_spec.1
  exact ⟨h.tail, fun hu D k g => h.gain hu D k (g.trans (by unfold loss; gcongr; exact P.tall _))⟩

lemma drain_stream (t i) :
    Streams (P.drain.get t i) ((P.lane i).nozzle r.cut) ((P.lane (t.dst i)).nozzle r.cut) := by
  rw [drain, Blocks.add_get]
  apply (P.rush_gain t i).stream.add
  cases t
  · exact Streams.zero _ _
  · exact Streams.zero _ _
  · exact Streams.zero _ _
  · exact .id ((P.lane i).nozzle_anti _)

lemma rush_draw (t i n) :
    (P.lane i).draw n ≫ P.rush.get t i =
    (P.gush n t i).compact.restrict ≫ (P.lane (t.dst i)).draw (n + j) := by
  rw [rush, Blocks.of_apply]
  exact (Stock.Gush.share (P.lane i) (P.lane (t.dst i)) j
    (fun n => P.gush n t i)).choose_spec.2 n

lemma drain_draw (t i n) :
    Square (U := A.U (r.high n) 0 i) (V := A.U (r.high (n + j)) 0 (t.dst i))
      (H.blocks.get t i) (P.drain.get t i) ((P.lane i).draw n) ((P.lane (t.dst i)).draw (n + j)) := by
  rw [drain, ← sub_add_cancel H.blocks (Blocks.basic _), Blocks.add_get, Blocks.add_get]
  refine Square.add ⟨(P.gush n t i).compact, P.rush_draw t i n⟩ ?_
  cases t
  · exact Square.zero _ _
  · exact Square.zero _ _
  · exact Square.zero _ _
  simp only [Blocks.get, Tag.dst]
  change Square (𝟙 _) (𝟙 _) _ _
  have e : n ≤ n + j := by omega
  have mo := (A.lane i).mono (r.high_mono e) 0
  have eq : (MapsTo.of_le mo).restrict = Stock.inc (A.lane i) (r.high_mono e) := by
    rw [← cancel_mono ((A.lane i).U (r.high (n + j)) 0).arrow]
    simp
  exact ⟨.of_le mo, by rw [eq, (P.lane i).inc_draw e, comp_id]⟩

/-- The stage as a pair of stages. -/
abbrev duo (A : PairedSlot p H) (n i) :=
  { (std H.R i).subSum (A.U n 0 (i - 1)) (A.U n 0 i) with
    pt := Stock.Roll (A.term i) n }

/-- Stage to disk, on terms. -/
def J (n i) : Stock.stage r (A.term i) n ⟶ (std P.Y i).pt :=
  (duo A (r.high n) i).map _ ((P.lane (i - 1)).draw n) ((P.lane i).draw n)

lemma J_eq (n i) :
    P.J n i = (duo A (r.high n) i).map (std P.Y i) ((P.lane _).draw n) ((P.lane _).draw n) := rfl

instance (n i) : Mono (P.J n i) := by
  rw [J_eq]
  exact (BinSum.map_mono_iff ..).mpr ⟨by infer_instance, by infer_instance⟩

@[reassoc]
lemma inl_J (n i) : (duo A (r.high n) i).inl ≫ P.J n i =
    (P.lane (i - 1)).draw n ≫ (std P.Y i).inl :=
  BinSum.inl_map ..

@[reassoc]
lemma inr_J (n i) : (duo A (r.high n) i).inr ≫ P.J n i =
    (P.lane i).draw n ≫ (std P.Y i).inr :=
  BinSum.inr_map ..

lemma drain_J (n i) :
    P.J n i ≫ P.drain.d (std P.Y) i =
    (P.move n i).restrict ≫ P.J (n + j) (i + 1) := by
  have sq : Square (U := (A.term i).U (r.high n) 0)
      (V := (A.term (i + 1)).U (r.high (n + j)) 0)
      (H.complex.d i (i + 1)) (P.drain.d (std P.Y) i) (P.J n i) (P.J (n + j) (i + 1)) := by
    rw [H.complex_d]
    exact Square.d (U := A.U _ _) (V := A.U _ _)
      (u := fun i => (P.lane i).draw n) (v := fun i => (P.lane i).draw (n + j))
      (fun t i => P.drain_draw t i n) (std H.R) (std P.Y) i
  exact sq.eqn

abbrev volume (i : ℤ) (D : ℝ) :=
  (std P.Y i).subobj ((P.lane _).nozzle r.cut D) ((P.lane _).nozzle r.cut D)

lemma volume_sep (i) : ⨅ D, P.volume i D = ⊥ :=
  sep_pair _ ((P.lane _).nozzle_sep _) ((P.lane _).nozzle_sep _)

lemma stream_drain (i) :
    Streams (P.drain.d (std P.Y) i) (P.volume i) (P.volume (i + 1)) :=
  Streams.d (L := fun i => (P.lane i).nozzle r.cut) P.drain_stream _ _

lemma stream_inl (i) :
    Streams (std P.Y i).inl ((P.lane (i - 1)).nozzle r.cut) (P.volume i) :=
  .of_preserves ((P.lane _).nozzle_anti _) (fun _ => BinSum.mapsTo_inl ..)

lemma stream_inr (i) :
    Streams (std P.Y i).inr ((P.lane i).nozzle r.cut) (P.volume i) :=
  .of_preserves ((P.lane _).nozzle_anti _) (fun _ => BinSum.mapsTo_inr ..)

lemma volume_ext {X : C} {α : Type*} {M : α → Subobject X}
    (hx : IsIso ((p : ℕ) • 𝟙 X)) (sep : ⨅ b, M b = ⊥)
    {i} {f g : (std P.Y i).pt ⟶ X}
    (hf : Streams f (P.volume i) M) (hg : Streams g (P.volume i) M)
    (eq : P.J 0 i ≫ f = P.J 0 i ≫ g) : f = g := by
  apply (std P.Y i).hom_ext'
  · have e := P.stream_inl i
    apply (P.lane _).stream_ext hx sep (e.comp hf) (e.comp hg)
    rw [← Stock.draw_zero, ← P.inl_J_assoc, ← P.inl_J_assoc, eq]
  · have e := P.stream_inr i
    apply (P.lane _).stream_ext hx sep (e.comp hf) (e.comp hg)
    rw [← Stock.draw_zero, ← P.inr_J_assoc, ← P.inr_J_assoc, eq]

lemma rat_lane (i) : IsIso ((p : ℕ) • 𝟙 (P.Y i)) := ((P.lane i).box _).invp

lemma rat (i) : IsIso ((p : ℕ) • 𝟙 (std P.Y i).pt) :=
  iso_pair _ (P.rat_lane _) (P.rat_lane _)

lemma drain_diff : IsDiff P.drain := by
  refine (isDiff_iff _ (std P.Y)).mpr fun i =>
    P.volume_ext (P.rat _) (P.volume_sep _) ((P.stream_drain _).comp (P.stream_drain _))
      (Streams.zero _ _) ?_
  rw [← assoc, drain_J, assoc, drain_J, ← assoc, comp_zero]
  have e : (P.move 0 i).restrict ≫ (P.move (0 + j) (i + 1)).restrict = 0 := by
    rw [← cancel_mono ((A.term (i + 1 + 1)).U _ _).arrow]
    simp [-Pair.complex_d]
  rw [e, zero_comp]

@[instance_reducible]
def disk : Pair C ℤ := ⟨P.Y, P.drain, P.drain_diff⟩

@[reassoc]
lemma J_next (n i) :
    P.J n i ≫ P.disk.complex.d i (i + 1) =
    (P.move n i).restrict ≫ P.J (n + j) (i + 1) := by rw [Pair.complex_d]; exact P.drain_J n i

lemma stream_next (i) : Streams (P.disk.complex.d i (i + 1)) (P.volume i) (P.volume (i + 1)) := by
  rw [Pair.complex_d]; exact P.stream_drain i

end Plan

lemma scale_subobj
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X Y : C} (s : BinSum X Y)
    (p : ℕ) (k : ℤ) (U : Subobject X) (V : Subobject Y) :
    scale p k (s.subobj U V) = s.subobj (scale p k U) (scale p k V) := by
  apply le_antisymm
  · rw [← MapsTo.id_iff, s.mapsTo_subobj_right, id_comp, id_comp]
    exact ⟨(s.mapsTo_fst ..).scale .., (s.mapsTo_snd ..).scale ..⟩
  · exact sup_le ((s.mapsTo_inl ..).scale ..) ((s.mapsTo_inr ..).scale ..)

lemma split_dbl
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X Y X' Y' : C} (s : BinSum X Y) (t : BinSum X' Y')
    {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : IsSplitMono f) (hg : IsSplitMono g) :
    IsSplitMono (s.map t f g) :=
  ⟨⟨t.map s (retraction f) (retraction g), by rw [BinSum.map_map]; simp⟩⟩

namespace Plan

lemma duo_arrow
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {H : Pair C ℤ} (A : PairedSlot p H) (n i) :
    ((A.term i).U n 0).arrow =
      (duo A n i).map (std H.R i) (A.U _ _ _).arrow (A.U _ _ _).arrow :=
  BinSum.subSum_arrow ..

variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

variable {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair C ℤ} {A : PairedSlot p H} (P : Plan r j A)

lemma duo_inc (A : PairedSlot p H) {n m} (h : n ≤ m) (i) :
    Stock.inc (A.term i) h =
    (duo A n i).map (duo A m i)
      (Stock.inc (A.lane _) h) (Stock.inc (A.lane _) h) := by
  rw [← cancel_mono ((A.term i).U m 0).arrow, Stock.inc_arrow, duo_arrow,
    duo_arrow, BinSum.map_map, Stock.inc_arrow, Stock.inc_arrow]

lemma duo_x (A : PairedSlot p H) (n i k) :
    Stock.x (A.term i) n k =
    (duo A n i).map (duo A n i)
      (Stock.x (A.lane _) n k) (Stock.x (A.lane _) n k) := by
  rw [← cancel_mono ((A.term i).U n 0).arrow, Stock.x_arrow, duo_arrow]
  have e : (A.term i).x k =
      (std H.R i).map (std H.R i) ((A.lane _).x k) ((A.lane _).x k) := rfl
  rw [e, BinSum.map_map, BinSum.map_map, Stock.x_arrow, Stock.x_arrow]

@[reassoc]
lemma inc_J {n m} (h : n ≤ m) (i) :
    Stock.inc (A.term i) (r.high_mono h) ≫ P.J m i = P.J n i := by
  rw [J_eq, J_eq, duo_inc A (r.high_mono h) i, BinSum.map_map, Stock.inc_draw _ h, Stock.inc_draw _ h]

include P in
lemma split {n m} (h : n ≤ m) (i) :
    IsSplitMono (Stock.inc (A.term i) (r.high_mono h)) := by
  rw [duo_inc A (r.high_mono h)]
  exact split_dbl _ _ ((P.lane _).transit_high h).split ((P.lane _).transit_high h).split

abbrev shelf (i : ℤ) (w : Bin p → ℤ) := ((P.lane i).box r.cut).shelf w

lemma range_J_zero (i) :
    imageSubobject (P.J 0 i) = (std P.Y i).subobj (P.shelf _ 0) (P.shelf _ 0) := by
  rw [J_eq, BinSum.imageSubobject_map, Stock.draw_zero, Stock.draw_zero, Carton.range_lay,
    Carton.range_lay]

lemma J_cost {u} (hu : Pace r u) (n i) :
    imageSubobject (P.J n i) ≤
      scale p (-(r.q * n : ℕ)) ((std P.Y i).subobj (P.shelf _ (wt u)) (P.shelf _ (wt u))) := by
  have h (i) : imageSubobject ((P.lane i).draw n) ≤
      scale p (-(r.q * n : ℕ)) (P.shelf i (wt u)) := by
    apply ((P.lane i).draw_cost n hu).trans
    rw [Stock.barrel_zero]
    exact scale_anti _ (by gcongr; exact P.tall i) _
  rw [J_eq, BinSum.imageSubobject_map, scale_subobj]
  exact BinSum.subobj_mono _ (h _) (h _)

/-! ## Residue on the disk -/

variable {X : C}

lemma drips (hx : IsIso ((p : ℕ) • 𝟙 X)) {M : Subobject X}
    (cp : Adic.Complete (p : ℕ) (M : C)) (fees : ℕ → ℕ)
    (i : ℤ) (f : ∀ n, Stock.stage r (A.term i) n ⟶ X)
    (h : ∀ n, Stock.Drops r M (fees n) (f n))
    (com : ∀ n, f 0 = Stock.inc (A.term i) (r.high_mono (Nat.zero_le n)) ≫ f n) :
    ∃ F : P.disk.complex.X i ⟶ X, (∀ n, P.J n i ≫ F = f n) ∧
      ∀ D (k : ℤ), (k : ℝ) ≤ Stock.thin r * D - fees 0 - 1 →
        MapsTo F (P.volume i D) (scale p k M) := by
  have hl n : Stock.Drops r M (fees n) ((duo A (r.high n) i).inl ≫ f n) := by
    intro d k hk
    have eq : (duo A (r.high n) i).inl ≫ Stock.x (A.term i) (r.high n) d =
        Stock.x (A.lane (i - 1)) (r.high n) d ≫ (duo A (r.high n) i).inl := by rw [duo_x, BinSum.inl_map]
    rw [← all_iff, ← assoc, ← eq, assoc, all_iff]
    exact (imageSubobject_comp_le ..).trans (h n d k hk)
  obtain ⟨Fl, gl, el⟩ := Stock.Drops.share (P.lane (i - 1)) hx cp fees _ hl fun n => by
    rw [com n, duo_inc A (r.high_mono (Nat.zero_le n)), BinSum.inl_map_assoc]
  have hr n : Stock.Drops r M (fees n) ((duo A (r.high n) i).inr ≫ f n) := by
    intro d k hk
    have eq : (duo A (r.high n) i).inr ≫ Stock.x (A.term i) (r.high n) d =
        Stock.x (A.lane i) (r.high n) d ≫ (duo A (r.high n) i).inr := by rw [duo_x, BinSum.inr_map]
    rw [← all_iff, ← assoc, ← eq, assoc, all_iff]
    exact (imageSubobject_comp_le ..).trans (h n d k hk)
  obtain ⟨Fr, gr, er⟩ := Stock.Drops.share (P.lane i) hx cp fees _ hr fun n => by
    rw [com n, duo_inc A (r.high_mono (Nat.zero_le n)), BinSum.inr_map_assoc]
  refine ⟨(std P.Y i).desc Fl Fr, fun n => ?_, fun D k hk => ?_⟩
  · apply (duo A (r.high n) i).hom_ext'
    · rw [P.inl_J_assoc, BinSum.inl_desc, el]
    · rw [P.inr_J_assoc, BinSum.inr_desc, er]
  · exact (BinSum.mapsTo_desc ..).mpr ⟨gl D k hk, gr D k hk⟩

/-- The disk residue is again a chain map; it extends every stage
and satisfies the full rate estimate. -/
lemma tap (R : CochainComplex C ℤ)
    (M : ∀ i, Subobject (R.X i))
    (rat : ∀ i, IsIso ((p : ℕ) • 𝟙 (R.X i)))
    (cp : ∀ i, Adic.Complete (p : ℕ) (M i : C))
    (bound : ∀ i, ∃ k : ℤ, MapsTo (R.d i (i + 1)) (M i) (scale p k (M (i + 1))))
    (f : ∀ n i, Stock.stage r (A.term i) n ⟶ R.X i)
    (fees : ℕ → ℤ → ℕ)
    (h : ∀ n i, Stock.Drops r (M i) (fees n i) (f n i))
    (coh : ∀ n i, f 0 i = Stock.inc (A.term i) (r.high_mono (Nat.zero_le n)) ≫ f n i)
    (chain : ∀ i, f 0 i ≫ R.d i (i + 1) = (P.move 0 i).restrict ≫ f (0 + j) (i + 1)) :
    ∃ F : P.disk.complex ⟶ R, (∀ n i, P.J n i ≫ F.f i = f n i) ∧
      ∀ i D (k : ℤ), (k : ℝ) ≤ Stock.thin r * D - fees 0 i - 1 →
        MapsTo (F.f i) (P.volume i D) (scale p k (M i)) := by
  choose g eg bg using fun i =>
    P.drips (rat i) (cp i) (fun n => fees n i) i (fun n => f n i)
      (fun n => h n i) (fun n => coh n i)
  let scaleM (i : ℤ) (k : ℤ) := scale p k (M i)
  have sep i : ⨅ k, scaleM i k = ⊥ :=
    meet_bot (cp i).separated (fun _ => ⟨_, le_rfl⟩)
  have sg i : Streams (g i) (P.volume i) (scaleM i) := by
    intro k
    filter_upwards [eventually_ge_atTop (((k : ℝ) + fees 0 i + 1) / Stock.thin r)] with D hD
    exact bg i D k (by linarith [(div_le_iff₀' (Stock.thin_pos r)).mp hD])
  have sd i : Streams (R.d i (i + 1)) (scaleM i) (scaleM (i + 1)) := by
    obtain ⟨n, hn⟩ := bound i
    intro k
    filter_upwards [eventually_ge_atTop (k - n)] with D hD
    have hh := hn.scale p D
    rw [scale_scale (rat _)] at hh
    exact hh.mono_right (scale_anti _ (sub_le_iff_le_add.mp hD) _)
  refine ⟨CochainComplex.ofHom g ?_, fun n i => eg i n, bg⟩
  intro i
  refine P.volume_ext (rat _) (sep _) ((sg i).comp (sd i)) ((P.stream_next i).comp (sg _)) ?_
  rw [P.J_next_assoc, eg, ← assoc, eg, chain]

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
