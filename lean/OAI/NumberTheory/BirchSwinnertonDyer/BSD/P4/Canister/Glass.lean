module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Spring

/-!
# The recovered class
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Canister
open Landing

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

open Local Filling

variable {p : Nat.Primes} {r : Radius p}
section
variable {H H' X : C} {A : Slot p H} {A' : Slot p H'}

namespace Stock

variable (S : Stock r A) {c : ℝ}

/-- Sum supported increments. -/
lemma steep (y : ℕ → (X ⟶ (S.box c).Y)) (h0 : y 0 = 0)
    (h : ∀ m, MapsTo (y (m + 1) - y m) ⊤ (S.nozzle c m)) :
    ∃ x, ∀ m, MapsTo (x - y m) ⊤ (S.nozzle c m) := by
  have diff (m n : ℕ) (hm : m ≤ n) : MapsTo (y n - y m) ⊤ (S.nozzle c m) := by
    induction n, hm using Nat.le_induction with
    | base => rw [sub_self]; exact MapsTo.zero ..
    | succ n e ih =>
      rw [← sub_add_sub_cancel (y _) (y n) (y m)]
      exact ((h n).mono_right (S.nozzle_anti _ (by exact_mod_cast e))).add ih
  have bound m : imageSubobject (y m) ≤ (S.box c).shelf (S.box c).cap := by
    have z := diff 0 m (Nat.zero_le m)
    rwa [h0, sub_zero, MapsTo, push_top, Nat.cast_zero, nozzle, barrel_zero] at z
  choose n hn using fun i : Bin p => exists_nat_gt (dep i)
  obtain ⟨x, hx⟩ := (S.box c).realize (S.box c).fits_cap _
    (fun i => (S.box c).image_le_shelf.mp (bound (n i)) i)
  have maps (z : X ⟶ (S.box c).Y) : MapsTo z ⊤ ((S.box c).shelf (S.box c).cap) ↔
      imageSubobject z ≤ (S.box c).shelf (S.box c).cap := by
    rw [MapsTo, push_top]
  refine ⟨x, fun m => le_inf (((maps x).mpr ?_).sub ((maps _).mpr (bound m))) ?_⟩
  · refine (S.box c).image_le_shelf.mpr fun i => ?_
    rw [hx]
    exact (S.box c).image_le_shelf.mp (bound _) i
  · rw [push_top]
    refine (S.box c).image_le_span.mpr fun i hi => ?_
    rw [sub_comp, hx, sub_eq_zero]
    have eq (a b : ℕ) (e : a ≤ b) (d : i ∉ aft p a) :
        y b ≫ (S.box c).ρ i = y a ≫ (S.box c).ρ i := by
      have ha := diff a b e
      rw [MapsTo, push_top] at ha
      rw [← sub_eq_zero, ← sub_comp]
      exact (S.box c).image_le_span.mp (le_trans ha inf_le_right) i d
    rcases le_total m (n i) with h|h
    · exact eq _ _ h hi
    · exact (eq _ _ h (not_le.mpr (hn i))).symm

lemma reach (large : 1001 ≤ r.Q) (m : ℕ) (i : Bin p) (h : r.k * m ≤ i.2) :
    (m : ℝ) ≤ dep i ∧ (m : ℤ) ≤ wt (fast r) i := by
  have mult : 1 ≤ fast r * i.1.η * r.k := by
    calc
      _ = 1.001 * (1000 / 1001 : ℝ) := by norm_num
      _ ≤ (fast r * i.1.η * r.Q) * (1000 / 1001) := by gcongr; exact (pace_fast _).margin _
      _ = fast r * i.1.η * (r.Q * (1000 / 1001)) := by ring
      _ ≤ _ := by
        have := fast_pos r
        have := i.1.η_pos
        gcongr
        have : (1001 : ℝ) ≤ r.Q := by exact_mod_cast large
        have e : (r.k : ℝ) + 1 = r.Q := by exact_mod_cast r.k_add_one
        linarith
  have g : (m : ℝ) ≤ fast r * dep i :=
    calc
      _ ≤ fast r * i.1.η * r.k * m := le_mul_of_one_le_left (by positivity) mult
      _ ≤ _ := by
        have := i.1.η_pos
        have := fast_pos r
        rw [dep, mul_assoc, mul_assoc]
        gcongr; exact_mod_cast h
  exact ⟨g.trans (mul_le_of_le_one_left (dep_nonneg _) (fast_le _)),
    Int.le_floor.mpr (by simpa using g)⟩

lemma brew (large : 1001 ≤ r.Q)
    (w : ℕ → (X ⟶ Roll A c)) (h0 : w 0 = 0)
    (step : ∀ m, ∃ a, w (m + 1) = p.val • (w m + a ≫ x A c (r.k * m))) :
    ∃ z, ∀ m, MapsTo (p.val ^ m • z - w m ≫ (S.box c).lay) ⊤ (S.nozzle c m) := by
  let y m := w m ≫ (S.box c).lay ≫ pn (S.box c).invp (-m)
  have walk m : MapsTo (y (m + 1) - y m) ⊤ (S.nozzle c m) := by
    obtain ⟨a, ha⟩ := step m
    unfold y
    rw [ha, nsmul_comp, ← comp_nsmul, ← comp_nsmul]
    have e : p.val • pn (S.box c).invp (-(m + 1 : ℕ)) = pn (S.box c).invp (-m) := by
      rw [← id_comp (pn ..), ← nsmul_comp, ← pn_one (S.box c).invp, ← pn_add]
      congr 1
      omega
    rw [e, add_comp, add_sub_cancel_left, assoc, MapsTo, push_top]
    refine (imageSubobject_comp_le ..).trans ?_
    rw [← assoc, image_pn, image_comp, S.image_x, Carton.rest_lay, Carton.scale_piece]
    exact (S.box c).piece_mono (fun i h => (reach large m i h).1) (fun i h =>
      by simpa using (reach large m i h).2)
  obtain ⟨x, hx⟩ := S.steep y (by simp [y, h0]) walk
  refine ⟨x, fun m => ?_⟩
  have e : p.val ^ m • y m = w m ≫ (S.box c).lay := by
    rw [← comp_id (y m), ← comp_nsmul, ← pn_nat (S.box c).invp]
    simp [y]
  simpa only [smul_sub, e] using (hx m).nsmul (p.val ^ m)

lemma brew_cut (large : 1001 ≤ r.Q) (le : c ≤ r.cut)
    (w : ℕ → (X ⟶ Roll A c)) (h0 : w 0 = 0)
    (step : ∀ m, ∃ a, w (m + 1) = p.val • (w m + a ≫ x A c (r.k * m)))
    {Z : C} (rat : IsIso (p.val • 𝟙 Z)) (f : S.Y ⟶ Z)
    {L : ℤ → Subobject Z} (sep : ⨅ n, L n = ⊥)
    (hf : Streams f (S.nozzle r.cut) L) (zero : inc A le ≫ S.draw 0 ≫ f = 0) :
    ∃ z, z ≫ f = 0 ∧ ∀ m, MapsTo (p.val ^ m • z - w m ≫ inc A le ≫ S.draw 0) ⊤
      (S.nozzle r.cut m) := by
  rw [S.draw_zero] at *
  obtain ⟨z, hz⟩ := S.brew large w h0 step
  have zf : S.pour le ≫ f = 0 :=
    S.stream_ext rat sep ((S.pour_stream le).comp hf) (Streams.zero _ _)
      (by rw [lay_pour_assoc, zero, comp_zero])
  refine ⟨z ≫ S.pour le, by rw [assoc, zf, comp_zero], fun m => ?_⟩
  rw [← S.lay_pour, ← assoc, ← nsmul_comp, ← sub_comp]
  exact (hz m).comp (S.stamp_barrel (S.pour_stamp le) (fast_pos _).le _)

end Stock

end

open P3.Paired Filter

namespace Plan

variable {j : ℕ} {H : Pair C ℤ} {A : PairedSlot p H} (P : Plan r j A)
    {Z X : C} {i : ℤ}

lemma steep (large : 1001 ≤ r.Q) (le : 0 ≤ r.cut)
    (w : ℕ → (X ⟶ Stock.Roll (A.term i) 0)) (h0 : w 0 = 0)
    (step : ∀ m, ∃ a, w (m + 1) = p.val • (w m + a ≫ Stock.x (A.term i) 0 (r.k * m)))
    (rat : IsIso (p.val • 𝟙 Z)) (f : (std P.Y i).pt ⟶ Z)
    {L : ℤ → Subobject Z} (sep : ⨅ n, L n = ⊥)
    (hf : Streams f (P.volume i) L) (zero : Stock.inc _ le ≫ P.J 0 i ≫ f = 0) :
    ∃ z, z ≫ f = 0 ∧ ∀ m, MapsTo (p.val ^ m • z - w m ≫ Stock.inc _ le ≫ P.J 0 i) ⊤
      (P.volume i m) := by
  rw [duo_inc, J_eq, BinSum.map_map_assoc] at zero
  obtain ⟨x, hx, ex⟩ := (P.lane (i - 1)).brew_cut large le (fun m => w m ≫ (duo A 0 i).fst)
    (by simp only [h0, zero_comp]) (fun m => by
      obtain ⟨a, ha⟩ := step m
      rw [ha, nsmul_comp, add_comp, assoc, duo_x, BinSum.map_fst, ← assoc]
      exact ⟨_, rfl⟩)
    rat _ sep ((P.stream_inl i).comp hf) (by
      have e := (duo A 0 i).inl ≫= zero
      rwa [(duo A 0 i).inl_map_assoc, assoc, comp_zero] at e)
  obtain ⟨y, hy, ey⟩ := (P.lane i).brew_cut large le (fun m => w m ≫ (duo A 0 i).snd)
    (by simp only [h0, zero_comp]) (fun m => by
      obtain ⟨a, ha⟩ := step m
      rw [ha, nsmul_comp, add_comp, assoc, duo_x, BinSum.map_snd, ← assoc]
      exact ⟨_, rfl⟩)
    rat _ sep ((P.stream_inr i).comp hf) (by
      have e := (duo A 0 i).inr ≫= zero
      rwa [(duo A 0 i).inr_map_assoc, assoc, comp_zero] at e)
  refine ⟨(std P.Y i).lift x y, ?_, fun m => ?_⟩
  · rw [BinSum.lift, add_comp, assoc, assoc, hx, hy, add_zero]
  · rw [duo_inc, J_eq, BinSum.map_map]
    apply (BinSum.mapsTo_subobj_right ..).mpr
    simp only [sub_comp, nsmul_comp, BinSum.lift_fst, BinSum.lift_snd, assoc,
      BinSum.map_fst, BinSum.map_snd]
    exact ⟨by simpa only [assoc] using ex m, by simpa only [assoc] using ey m⟩

abbrev rim (i D) := (std P.Y i).subobj ((P.lane _).tail r.cut D) ((P.lane _).tail r.cut D)

lemma rim_sep (i) : ⨅ D, P.rim i D = ⊥ :=
  sep_pair _ ((P.lane _).meet_tail _) ((P.lane _).meet_tail _)

lemma volume_le_rim (i D) : P.volume i D ≤ P.rim i D :=
  BinSum.subobj_mono _ inf_le_right inf_le_right

lemma rim_cancel (n : ℕ) {u : X ⟶ (std P.Y i).pt} {D}
    (h : MapsTo (p.val ^ n • u) ⊤ (P.rim i D)) : MapsTo u ⊤ (P.rim i D) := by
  rw [← comp_id u, ← comp_nsmul, ← pn_nat (P.rat i), MapsTo, push_comp, push_pn] at h
  have hh := scale_mono p (-(n : ℤ)) h
  rwa [scale_scale (P.rat i), neg_add_cancel, scale_zero, rim, scale_subobj, Carton.scale_span,
    Carton.scale_span] at hh

lemma x_J (large : 1001 ≤ r.Q) (n : ℕ) (m : ℕ) :
    MapsTo (Stock.x (A.term i) (r.high n) (r.k * m) ≫ P.J n i) ⊤ (P.rim i m) := by
  rw [duo_x, J_eq, BinSum.map_map, MapsTo, push_top, BinSum.imageSubobject_map]
  suffices ∀ i, imageSubobject (Stock.x (A.lane i) (r.high n) (r.k * m) ≫ (P.lane i).draw n) ≤
      (P.lane i).tail r.cut m from
    BinSum.subobj_mono _ (this _) (this _)
  intro i
  rw [Stock.draw, image_comp, (P.lane i).image_x, push_comp, Carton.rest_lay]
  exact ((P.lane i).ferry_tail ..).mono_left ((Carton.piece_le_span ..).trans
    (Carton.span_mono _ (fun i h => (Stock.reach large m i h).1)))

lemma rim_J (large : 1001 ≤ r.Q) (m : ℕ) {n} {x : X ⟶ Stock.stage r (A.term i) n}
    (hx : MapsTo (x ≫ ((A.term i).U _ _).arrow) ⊤ ((A.term i).U (r.high n) (0 + (r.k * m : ℕ)))) :
    MapsTo (x ≫ P.J n i) ⊤ (P.rim i m) := by
  rw [MapsTo, push_comp]
  have h := P.x_J (i := i) large n m
  rw [MapsTo, push_comp, push_top] at h
  refine (push_mono _ ?_).trans h
  rw [← push_le_push_iff ((A.term i).U (r.high n) 0).arrow, ← image_comp, Stock.x_arrow,
    ← push_comp]
  exact hx.trans ((A.term i).le_push_x ..)

variable {u : X ⟶ Stock.stage r (A.term (i + 1)) 0}
  {v : X ⟶ Stock.stage r (A.term i) 0} {l : ℕ → (X ⟶ H.complex.X i)}
  (s : Shower (A.term (i + 1)) (A.term i) r (H.complex.d i (i + 1))
    (u ≫ ((A.term (i + 1)).U r.cut 0).arrow) (v ≫ ((A.term i).U r.cut 0).arrow) l)

include s in
lemma boil (large : 1001 ≤ r.Q) (le : 0 ≤ r.cut)
    (rat : IsIso (p.val • 𝟙 Z)) (f : (std P.Y i).pt ⟶ Z)
    {L : ℤ → Subobject Z} (sep : ⨅ n, L n = ⊥)
    (hf : Streams f (P.volume i) L) (zero : Stock.inc _ le ≫ P.J 0 i ≫ f = 0) :
    ∃ x, MapsTo x ⊤ (P.volume i 0) ∧ x ≫ f = v ≫ P.J 0 i ≫ f ∧
      x ≫ P.disk.complex.d i (i + 1) = u ≫ P.J 0 (i + 1) := by
  let u0 := (A.term i).U 0 0
  let w m : X ⟶ Stock.Roll (A.term i) 0 :=
    u0.factorThru _ (spray_factor.mp (s.stream.low m))
  have wa m : w m ≫ u0.arrow = l m := factorThru_arrow ..
  have w0 : w 0 = 0 := by rw [← cancel_mono u0.arrow, wa, s.stream.1, zero_comp]
  obtain ⟨z, zf, ws⟩ := P.steep large le w w0 (fun m => by
    obtain ⟨a, ha, e⟩ := s.stream.2 m
    refine ⟨u0.factorThru _ (spray_factor.mp ha), ?_⟩
    rw [← cancel_mono u0.arrow, wa, nsmul_comp, add_comp, wa, assoc, Stock.x_arrow,
      u0.factorThru_arrow_assoc, e]) rat f sep hf zero
  refine ⟨v ≫ P.J 0 i + z, ?_, by rw [add_comp, zf, add_zero, assoc], ?_⟩
  · refine MapsTo.add ?_ (by simpa [w0] using ws 0)
    rw [MapsTo, push_top]
    refine (imageSubobject_comp_le ..).trans ?_
    rw [P.range_J_zero, volume, Stock.nozzle, Stock.nozzle, Stock.barrel_zero, Stock.barrel_zero]
    exact BinSum.subobj_mono _ (Carton.shelf_mono _ (wt_nonneg (fast_pos _).le))
      (Carton.shelf_mono _ (wt_nonneg (fast_pos _).le))
  · rw [eq_comm, ← sub_eq_zero, ← image_eq_bot_iff, ← le_bot_iff, ← P.rim_sep]
    refine le_iInf fun D => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt D
    refine le_trans ?_ (show P.rim (i + 1) n ≤ _ from BinSum.subobj_mono _
      ((P.lane _).tail_anti _ hn.le) ((P.lane _).tail_anti _ hn.le))
    rw [← push_top]
    obtain ⟨m, mv, md⟩ :=
      ((tendsto_natCast_atTop_atTop.eventually (P.stream_next i n)).and
        (s.deeper (P.move 0 i) (0 + (r.k * n : ℕ)))).exists
    apply P.rim_cancel m
    let wm := p.val ^ m • v + w m ≫ Stock.inc _ le
    let dn := (p.val ^ m • u) ≫ Stock.inc _ (r.high_mono (Nat.zero_le (0 + j))) -
      wm ≫ (P.move 0 i).restrict
    have h := P.rim_J large n (x := dn) (by
      unfold dn wm
      rw [sub_comp, assoc, Stock.inc_arrow, nsmul_comp, assoc, MapsTo.restrict_arrow, ← assoc,
        add_comp, nsmul_comp, assoc, Stock.inc_arrow, wa]
      exact md)
    unfold dn at h
    rw [sub_comp, assoc, P.inc_J (Nat.zero_le _), nsmul_comp, assoc,
      ← P.J_next, ← assoc] at h
    have g := h.sub (((ws m).comp mv).mono_right (P.volume_le_rim ..))
    unfold wm at g
    rwa [add_comp, sub_sub, ← add_comp, nsmul_comp, assoc, add_assoc,
      add_sub_cancel, ← smul_add, nsmul_comp, ← smul_sub] at g

end Plan
end BSD.P4.Canister

namespace BSD.P4.Canister
open Landing

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

open Local Filling P3.Paired _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair C ℤ} {A : PairedSlot p H}

variable {R : CochainComplex C ℤ} {W : C}
  {δ : W ⟶ (down.obj H.complex).homology 1}
  {ζ : W ⟶ R.X 1}
  {test : ℕ → (W ⟶ H.complex.X 1) → Prop}

namespace Flower

open Filter

variable {P : Plan r j A} {s : Well r j A R} {L : ∀ i, Subobject (R.X i)}
  (f : Flower P s L) (large : 1001 ≤ r.Q)
  (cp : Adic.Complete p (s.M 1 : C))

include large cp in
lemma taste (pitch : Pitch H.complex A.term r test δ)
    {spy : R.X 1 ⟶ R.X 1} {b : ℤ}
    (bound : MapsTo spy (s.M 1) (scale p b (s.M 1)))
    (zero : s.boundary 0 1 ≫ spy = 0)
    (jMeth : ∀ n v, test n (v ≫ ((A.term 1).U r.cut 0).arrow) →
        (v ≫ s.boundary r.cut 1 + p.val ^ n • ζ) ≫ spy = 0) :
    ∃ (n : ℕ) (u : W ⟶ Stock.stage r (A.term 2) 0) (x : W ⟶ P.disk.complex.X 1),
      (down.obj H.complex).IsRep (𝟭 C) 1 (u ≫ ((A.term 2).U r.cut 0).arrow) (p.val ^ n • δ) ∧
      MapsTo x ⊤ (P.volume 1 0) ∧
      x ≫ P.disk.complex.d 1 2 = u ≫ P.J 0 2 ∧
      (x ≫ f.leak.f 1 + p.val ^ n • ζ) ≫ spy = 0 := by
  have str : Streams (f.leak.f 1 ≫ spy) (P.volume 1) (fun b => scale p b (s.M 1)) := by
    intro k
    filter_upwards [eventually_ge_atTop (((k - b : ℤ) + (f.m.g 1 : ℝ)) / Stock.thin r)] with D hd
    exact (f.drips 1 D (k - b) (by linarith [(div_le_iff₀' (Stock.thin_pos r)).mp hd])).comp
      (stepped (s.rat _) bound (by omega))
  have zo : Stock.inc _ (r.high_nonneg 0) ≫ P.J 0 1 ≫ f.leak.f 1 ≫ spy = 0 := by
    rw [← assoc (P.J ..), f.measure, Seal.boundary, assoc, Stock.inc, Buoy.set,
      ofLE_comp_ofLE_assoc, ← zero]
    simp [Seal.boundary, Buoy.set]
  obtain ⟨n, u', v', l, rep, tv, h⟩ := pitch
  let u := ((A.term 2).U r.cut 0).factorThru u' (spray_factor.mp (h.lands (P.move 0 1)))
  let v := ((A.term 1).U r.cut 0).factorThru v' (spray_factor.mp h.compact)
  rw [← show u ≫ _ = u' from factorThru_arrow ..] at rep h
  rw [← show v ≫ _ = v' from factorThru_arrow ..] at tv h
  obtain ⟨x, maps, eq, d⟩ := P.boil (i := 1) (u := u) (v := v) h large (r.high_nonneg 0)
    (s.rat 1) (f.leak.f 1 ≫ spy)
    (meet_bot (g := fun b : ℤ => b) cp.separated (fun _ => ⟨_, le_rfl⟩)) str zo
  refine ⟨n, u, x, rep, maps, d, ?_⟩
  rw [add_comp, assoc, eq, ← assoc (P.J ..), f.measure, ← assoc, ← add_comp]
  exact jMeth _ _ tv

include large cp in
lemma scale_data (g : Glance s δ ζ) :
    ∃ (e : ℕ) (u : W ⟶ Stock.stage r (A.term 2) 0) (x : W ⟶ P.disk.complex.X 1)
        (z : W ⟶ (s.M 1 : C)),
      (down.obj H.complex).IsRep (𝟭 C) 1 (u ≫ ((A.term 2).U r.cut 0).arrow) (p.val ^ e • δ) ∧
      x ≫ P.disk.complex.d 1 2 = u ≫ P.J 0 2 ∧
      z ≫ (s.M 1).arrow = x ≫ f.leak.f 1 + p.val ^ e • ζ ∧
      imageSubobject (z ≫ s.incl 1 ≫ s.MC.d 1 2) ≤ s.patch 2 ∧
      MapsTo x ⊤ (P.Saucer f.m 1) ∧
      MapsTo (p.val ^ e • ζ) ⊤ (f.bark 1) := by
  obtain ⟨-, ⟨a, ha⟩, test, hp, spy, ⟨b, hb⟩, h0, t, h⟩ := g
  obtain ⟨n, u, x, rep, disk, d, hx⟩ := f.taste large cp hp hb h0 t
  obtain ⟨m, hg, hs, hm⟩ : ∃ m : ℕ, f.m.g 1 ≤ m ∧ 10004 * f.m.g 0 ≤ m ∧ a ≤ m :=
    ⟨(f.m.g 1).toNat + (10004 * f.m.g 0).toNat + a, by omega⟩
  have hw : MapsTo (p.val ^ (m + n) • ζ) ⊤ (s.M 1) := by
    obtain ⟨i, eq⟩ := Nat.exists_eq_add_of_le (show a ≤ m + n by omega)
    rw [eq, add_comm, pow_add, mul_smul]
    exact ha.nsmul _
  have dx : MapsTo (p.val ^ m • x) ⊤ (scale p m (P.volume 1 0)) := by
    rw [← comp_id x, ← comp_nsmul, MapsTo, push_comp, ← scale_nat]
    exact scale_mono _ _ disk
  have z := (dx.comp ((stepped (s.rat _) (f.drips 1 0 (-f.m.g 1) (by simp))
    (show 0 ≤ (m : ℤ) + -f.m.g 1 by omega)).mono_right (by rw [scale_zero]))).add hw
  refine ⟨m + n, p.val ^ m • u, p.val ^ m • x,
    (s.M 1).factorThru _ (spray_factor.mp z), ?_, ?_, factorThru_arrow ..,
    h _ ?_, ?_, hw.mono_right (f.reaches _).2⟩
  · rw [nsmul_comp, pow_add, mul_smul]
    exact rep.smul _
  · rw [nsmul_comp, d, nsmul_comp]
  · rw [factorThru_arrow_assoc, nsmul_comp, pow_add, mul_smul, ← smul_add, nsmul_comp, hx, smul_zero]
  · rw [P.volume_zero] at dx
    exact dx.mono_right ((scale_anti _ hs _).trans ((P.Mist_Pot f.m 0).trans (f.more 1)))

section
variable {u : W ⟶ Stock.stage r (A.term 2) 0} {x : W ⟶ P.disk.complex.X 1}
  {z : W ⟶ (s.M 1 : C)} {b : W ⟶ R.X 1}
  (d : x ≫ P.disk.complex.d 1 2 = u ≫ P.J 0 2)
  (zv : z ≫ (s.M 1).arrow = x ≫ f.leak.f 1 + b)

include d zv

lemma certify
    (bd : b ≫ R.d 1 2 = 0)
    (low : imageSubobject (z ≫ s.incl 1 ≫ s.MC.d 1 2) ≤ s.patch 2) :
    (flask.split s.cross 1).lift (u ≫ s.slip 0 2) (z ≫ s.incl 1) ≫ (flask s.cross).d 1 2 = 0 := by
  have he : z ≫ s.incl 1 ≫ s.MC.d 1 2 = u ≫ s.slip 0 2 ≫ s.cross.f 2 := by
    have hp : imageSubobject (u ≫ s.slip 0 2 ≫ s.cross.f 2) ≤ s.patch 2 := by
      rw [← assoc, image_comp, push_le_iff_le_pull, Well.patch, s.stitch]
      exact imageSubobject_comp_le ..
    obtain ⟨t, ht⟩ := from_image hp
    obtain ⟨v, hv⟩ := from_image low
    rw [← ht, ← hv, cancel_mono, ← cancel_mono (s.M 2).arrow, ← s.incl_pr,
      ← assoc v, ← assoc t, ht, hv, assoc, assoc, ← s.pr.comm, ← assoc (s.incl 1), s.incl_pr,
      ← assoc z, zv, add_comp, bd, add_zero, assoc, f.leak.comm, ← assoc x, d, assoc,
      f.measure, assoc, assoc, Seal.boundary]
  refine (flask.split s.cross 2).hom_ext ?_ ?_
  · erw [assoc, zero_comp, flask.next_fst s.cross 1, BinSum.lift_fst_assoc,
      ← cancel_mono ((s.feed P).f 3), assoc, ← (s.feed P).comm, ← assoc, assoc u, s.slips,
      ← d, assoc, d_comp_d, comp_zero, zero_comp]
  · erw [assoc, zero_comp, flask.next_snd s.cross 1, comp_sub, BinSum.lift_fst_assoc, BinSum.lift_snd_assoc,
      assoc, assoc, he, sub_self]

lemma relation {y : W ⟶ f.EU.X 1}
    (e : y ≫ f.anchor.f 1 = (flask.split s.cross 1).lift (u ≫ s.slip 0 2) (z ≫ s.incl 1))
    {w : W ⟶ f.S.X 1} (hw : w ≫ (f.bark 1).arrow = b)
    {t : W ⟶ f.YD.X 1} (ht : t ≫ (P.Saucer f.m 1).arrow = x) :
    y ≫ (f.grow ≫ f.burst).f 1 =
      (t ≫ (f.cord 0).inl) ≫ f.G.d 0 1 + w ≫ (f.cord 1).inr := by
  have tput : (t ≫ (f.cord 0).inl) ≫ f.put.f 0 = x ≫ (f.s 0).inl := by
    rw [assoc, f.put_f]
    erw [BinSum.inl_map, ← assoc, ht]
  have wput : (w ≫ (f.cord 1).inr) ≫ f.put.f 1 = b ≫ (f.s 1).inr := by
    rw [assoc, f.put_f, BinSum.inr_map, ← assoc, hw]
  rw [← cancel_mono (f.put.f 1), assoc, ← comp_f, assoc, ← f.commute, add_comp, assoc, ← f.put.comm,
    ← assoc, tput, wput, comp_f, ← assoc y, e, compare, Well.float, flask.send_f]
  refine (f.s 1).hom_ext ?_ ?_
  · rw [assoc, BinSum.map_fst, BinSum.lift_fst_assoc, add_comp, assoc b,
      BinaryBicone.inr_fst, comp_zero, add_zero]
    erw [assoc u, s.slips, assoc, flask.next_fst f.leak 0, assoc x,
      BinaryBicone.inl_fst_assoc, d]
  · rw [assoc, BinSum.map_snd, BinSum.lift_snd_assoc, add_comp, assoc b,
      BinaryBicone.inr_snd, comp_id, assoc z, s.incl_pr, zv]
    erw [assoc, flask.next_snd f.leak 0, assoc x, comp_sub, BinaryBicone.inl_fst_assoc,
      ← assoc _ (flask.split _ _).snd, BinaryBicone.inl_snd, zero_comp, sub_zero]
    rfl
end

include large cp in
/-- Recovery, after a power of p. A cycle on EU lifting δ,
becoming cohomologous on G to the residue class ζ. -/
lemma recover (g : Glance s δ ζ) :
    ∃ (e : ℕ) (y : W ⟶ f.EU.X 1) (w : W ⟶ f.S.X 1) (t : W ⟶ f.G.X 0),
      y ≫ f.EU.d 1 2 = 0 ∧
      (down.obj H.complex).IsRep (𝟭 C) 1
        (y ≫ f.anchor.f 1 ≫ (flask.split s.cross 1).fst ≫ (s.net 2).arrow) (p.val ^ e • δ) ∧
      w ≫ (f.bark 1).arrow = p.val ^ e • ζ ∧
      y ≫ (f.grow ≫ f.burst).f 1 = t ≫ f.G.d 0 1 + w ≫ (f.cord 1).inr := by
  obtain ⟨e, u, x, z, rep, d, zv, low, xm, wm⟩ := f.scale_data large cp g
  obtain ⟨y, hy, y0⟩ := f.raise 1 _
    (f.certify d zv (by rw [nsmul_comp, g.1, smul_zero]) low)
    (by rw [BinSum.lift_snd]; exact imageSubobject_comp_le ..)
  let t : W ⟶ f.YD.X 1 := (P.Saucer f.m 1).factorThru _ (spray_factor.mp xm)
  refine ⟨e, y, (f.bark 1).factorThru _ (spray_factor.mp wm), t ≫ (f.cord 0).inl,
    y0, ?_, factorThru_arrow .., f.relation d zv hy (factorThru_arrow ..) (factorThru_arrow ..)⟩
  erw [← assoc, hy, BinSum.lift_fst_assoc, assoc, Well.slip, Buoy.set, ofLE_arrow]
  exact rep

end Flower
end BSD.P4.Canister

end OAI.NumberTheory.BirchSwinnertonDyer
