module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing.Course
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Trim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing.Life
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Concerto
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Thread


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat LegTwist QSlot
open scoped Cut

variable {C : Context} {W : WX C} {w : W.α → Wrd W.I}

open Log BSD.Bound

attribute [local instance] Abelian.hasFiniteBiproducts

variable {hw : W.Valid w} {e : Crossing W} {d : W.T}

section
variable {β : Type} (r : β → W.α) {b : Budget β} (le : (W.b.comp r).LinLe b)
local notation "V" => W.pull r b

def resail (d : W.T) : (V).T := d.reindex r le

def recross (e : Crossing W) : Crossing V where
  x := e.x
  y := e.y
  ne := e.ne
  p := Ctrl.reindex r le.lin e.p
  nonneg := fun _ => e.nonneg _
  short := e.short.reindex r le.lin

include le
lemma valid (hw : W.Valid w) : (V).Valid (w ∘ r) := hw.reindex r le

lemma Big.resail (h : Big hw d) :
    Big (valid r le hw) (resail r le d) :=
  Twist.BigOn.reindex h r le.lin

private lemma same_cut (e : Crossing W) :
    (recross r le e).cut.val = e.cut.val.reindex r le := by
  apply LegTwist.ext_eval
  intro j
  rw [cut_eq, cut_eq]
  change _ = (pair _ _ _).eval (r j)
  rw [eval_pair, eval_pair]; rfl

lemma Room.resail (h : Room hw e d) :
    Room (valid r le hw) (recross r le e) (resail r le d) := by
  refine ⟨h.big.resail r le, ?_⟩
  rw [same_cut]
  exact h.side.reindex r le.lin

local notation "S" => W.pullStep r b le

private lemma step_word : (S).word w = w ∘ r :=
  funext fun j => congrFun (WX.Step.refl_word w) (r j)
private lemma step_tm : (S).tm = TMap.ofHom (reindexHom r le) :=
  TMap.ext fun d => inflate_refl (V).ref (resail r le d)

private lemma step {X : W.Box} {Y : (V).Box} (hx : X.Blank) (hy : Y.Blank)
    (m : (S).MatchBox X Y)
    {z : W.vp} (a : RepBy ((Γ X.slot).obj X.d) z) :
    Bunk.map (reps _) (Bunk.of ((S).pull.obj z)) = berth Y.slot Y.d :=
  Bunk.iso ((a.change (S).pull).iso.symm ≪≫ ((S).secIso hx hy m))

lemma deck_step (hw : W.Valid w) (e : Crossing W) {z : W.vp}
    (a : RepBy ((Γ (deck e w)).obj d) z) :
    Bunk.map (reps _) (Bunk.of ((S).pull.obj z)) =
      berth (deck (recross r le e) (w ∘ r)) (resail r le d) := by
  refine step r le (X := (e.tray w).box d)
    (Y := ((recross r le e).tray _).box _) (e.blank hw) ((recross r le e).blank (valid r le hw))
    ⟨⟨step_word .., ?_⟩, ?_⟩ a <;> rw [step_tm]
  · simp [Crossing.tray]
    exact Subtype.ext (same_cut ..).symm
  · rfl

lemma ship_step (hw : W.Valid w) {z : W.vp}
    (a : RepBy ((Γ (ship W w)).obj d) z) :
    Bunk.map (reps _) (Bunk.of ((S).pull.obj z)) =
      berth (ship V (w ∘ r)) (resail r le d) := by
  refine step r le (X := ⟨⟨w, []⟩, d⟩) (Y := ⟨⟨_, []⟩, _⟩)
    ⟨hw, by simp⟩ ⟨valid r le hw, by simp⟩ ⟨⟨step_word .., .nil⟩, ?_⟩ a
  rw [step_tm]; rfl

end

def pier (W : WX C) (fee : Ctrl W.b.u ℝ) : W.P :=
  ⟨fun i => port (fee i), (Controlled.const _ _).pole_smul fee.expLin⟩

/-- Add the same fee at both ends. -/
def harbor (x y : W.I) (d : W.T) (fee : Ctrl W.b.u ℝ) :=
  d + (unary x (pier W fee) + unary y (pier W fee))

lemma Big.harbor {fee : Ctrl W.b.u ℝ} (h : Big hw d) (x y : W.I) (hf : 0 ≤ fee) :
    Big hw (harbor x y d fee) := by
  have hp : 0 ≤ pier W fee := fun i => smul_nonneg (hf i) Pole.H_nonneg
  simpa [Big, Packing.harbor, ← add_assoc] using
    (Twist.WideWith.add_unary h x hp).add_unary y hp

private lemma rdraft (hw : W.Valid w) {β : Type} (r : β → W.α) {b : Budget β}
    (le : (W.b.comp r).LinLe b) (d : W.T) (x : W.I) (j : β) :
    draft (valid r le hw) (resail r le d) x j = draft hw d x (r j) := by
  simp [draft, ← Twist.width_eval]
  rfl

/-! ### Uniformity over requests -/

/-- Repeat over all gap precisions and grids. -/
structure Request (W : WX C) where
  i : W.α
  g : Ticks
  r : ℝ

def scale (j : Request W) : ℝ := |W.b.u j.i| + ell j.g.loss + ell j.r

abbrev convoy (W : WX C) : WX C :=
  W.pull Request.i (Budget.basic scale)

lemma upgrade (W : WX C) :
    (W.b.comp Request.i).LinLe (Budget.basic scale) :=
  (Budget.light_basic _).linLe_iff.mpr
    ((Budget.basic scale).v_lin.of_le' (fun _ =>
      le_add_of_le_of_nonneg (le_add_of_nonneg_right (ell_nonneg _)) (ell_nonneg _)))

/-- A nonnegative unary fee charged at both ends, and the resulting twist. -/
abbrev Fees (W : WX C) := Cut (Ctrl (convoy W).b.u ℝ)

def portage (e : Crossing W) (d : W.T) (fee : Fees W) : (convoy W).T :=
  harbor e.x e.y (resail _ (upgrade W) d) fee.val

lemma high (hw : W.Valid w) : (convoy W).Valid (w ∘ Request.i) :=
  valid _ (upgrade W) hw

lemma portage_big (h : Big hw d) (e : Crossing W) (fee : Fees W) :
    Big (high hw) (portage e d fee) :=
  (h.resail _ (upgrade W)).harbor _ _ fee.2

abbrev Gapped (j : Request W) (p v : Seam) := IsGap j.g j.r p v

-- From `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P4/Time/Shoal.lean`.
lemma patch {ι P : Type} {u : ι → ℝ} [AddCommGroup P] [Controls P]
    [PartialOrder P] (a : Cut (Ctrl u P)) (i : ι) {p : P} (h : 0 ≤ p) :
    ∃ b : Cut (Ctrl u P), b.val i = p ∧ ∀ j, j ≠ i → b.val j = a.val j := by
  classical
  exact ⟨⟨⟨_, (Controlled.const u p).ite a.val.controlled (· = i)⟩,
    fun j => by simp; split; exact h; exact a.2 j⟩, by simp, fun _ h => ite_eq_right h⟩

/-- Find a family subedge agreeing with the gap at this point.
(We can take the whole seam elsewhere.) -/
lemma existence (e : Crossing W) (j : Request W) :
    ∃ v : Cut W.S, v ≤ e.line ∧ Gapped j (e.p j.i) (v.val j.i) ∧
      GapOK j.g j.r (e.p j.i) (v.val j.i) ∧ ∀ i ≠ j.i, v.val i = e.p i := by
  obtain ⟨R, h⟩ := e.short.compact j.i
  have hr : (e.p j.i).Radius R := fun _ ⟨_, pos⟩ => h _ pos.ne'
  have ok := strips_ok j.g j.r (e.nonneg _) hr
  obtain ⟨v, eq, off⟩ := patch e.line j.i ok.nonneg
  refine ⟨v, fun i => ?_, eq.symm ▸ strips_gap _ _ (e.nonneg _) hr, eq.symm ▸ ok, off⟩
  by_cases m : i = j.i
  · rw [m, eq]
    exact ok.le
  · exact (off i m).le

lemma gapped_unique {j : Request W} {p v v'} (h : Gapped j p v) (h' : Gapped j p v') :
    v = v' :=
  Seam.ext fun z => (h z).trans (h' z).symm

private lemma loss (W : WX C) :
    ExpLin (convoy W).b.u (fun j => j.g.loss) :=
  (convoy W).b.v_lin.of_le' fun j => by
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (abs_nonneg _)) (ell_nonneg _)

private lemma costr (W : WX C) : ExpLin (convoy W).b.u Request.r :=
  (convoy W).b.v_lin.of_le' fun j => by
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (ell_nonneg _))

/-- Class at one index w.r.t. the induced singleton window. -/
abbrev point (Z : W.vp) (i : W.α) : Bunk (W.spot i).vp :=
  Bunk.of ((W.spotStep i).pull.obj Z)

private lemma pack_at (room : Room hw e d) (j : Request W) {fee : Fees W}
    {M L}
    (r : Rudder (e.p j.i) (d.twist.seam e.x e.y j.i) M L)
    (s : Regatta (e.p j.i) L (fee.val j) (copies j.r))
    (hx : draft hw d e.x j.i ≤ M) (hy : draft hw d e.y j.i ≤ M)
    {Z : W.vp} (a : RepBy ((Γ (deck e w)).obj d) Z)
    {Y : (convoy W).vp}
    (b : RepBy ((Γ (ship (convoy W) (w ∘ Request.i))).obj (portage e d fee)) Y) :
    copies j.r • point Z j.i ≤ point Y j := by
  let t (_ : Unit) := j.i
  let t' (_ : Unit) := j
  let b₀ : Budget Unit := ⟨0, 0⟩
  have le := Budget.linLe_finite (W.b.comp t) b₀
  have le' := Budget.linLe_finite ((convoy W).b.comp t') b₀
  have : Finite (W.pull t b₀).α := inferInstanceAs (Finite Unit)
  have k := s.pack (fun _ => rfl) (room.resail t le)
    (r.pilot (valid t le hw) (fun _ => rfl) (fun _ => rfl) (fun _ => by rw [rdraft]; exact hx)
      (fun _ => by rw [rdraft]; exact hy))
  have same :
      (resail (W := convoy W) t' le' (portage e d fee) : (W.pull t b₀).T) =
        ride (recross t le e) (resail t le d) (port (fee.val j)) (port (fee.val j)) := by
    apply LegTwist.ext_eval
    intro i
    simp [resail, portage, harbor, ride, peg]
    erw [eval_unary, eval_unary, eval_unary, eval_unary]
    rfl
  apply Bunk.reflect (reps _)
  have h := ship_step t' le' (high hw) b
  erw [same] at h
  exact (map_nsmul (Bunk.addMap (reps _)) _ _).le.trans
    ((nsmul_le_nsmul_right (deck_step t le hw e a).le _).trans (k.trans h.ge))

private lemma tight (h : Big hw d) :
    ∃ A : W.vp, Nonempty (RepBy ((Γ (ship W w)).obj d) A) ∧ A.Trim := by
  obtain ⟨_, _, hy, ⟨e⟩, hc⟩ := W.view_of_old hw d
  obtain ⟨A, t, ⟨k⟩⟩ := C.model.trim_of_concentrated hy (hc.mp h.conc)
  exact ⟨A, ⟨⟨(sections W.I _).mapIso e ≪≫ k.symm⟩⟩, t⟩

/--
That many copies of sections on each gap (at the requested point)
fit inside a trim family: ambient sections on the repeated window
after raising pins on both ends by a controlled fee.
-/
theorem launch (room : Room hw e d) :
    ∃ (fee : Fees W) (A : (convoy W).vp), A.Trim ∧
      Nonempty (RepBy ((Γ (ship (convoy W) (w ∘ Request.i))).obj (portage e d fee)) A) ∧
      ∀ (j : Request W) {v : Cut W.S} (le : v ≤ e.line),
        Gapped j (e.p j.i) (v.val j.i) →
        ∃ Z : W.vp, Nonempty (RepBy ((Γ (deck (e.sub le) w)).obj d) Z) ∧
          copies j.r • point Z j.i ≤ point A j := by
  let d' := resail _ (upgrade W) d
  let e' := recross _ (upgrade W) e
  obtain ⟨R, hR, t⟩ := e'.short
  let f : Fleet (convoy W).b.u := ⟨_, _, _, _, e'.p.controlled, loss W, costr W, hR.abs, e'.nonneg,
    fun _ => abs_nonneg _, fun j _ ⟨_, pos⟩ => (t j _ pos.ne').trans (le_abs_self _)⟩
  obtain ⟨_, hh, save⟩ := f.light lifeline (d'.twist.seam e.x e.y).controlled
  obtain ⟨_, hl, r⟩ := f.rudder ((draft (high hw) d' e.x).expLin.max
    (draft (high hw) d' e.y).expLin) hh save
  obtain ⟨_, hf, s⟩ := f.regatta hl
  let fee : Fees W := ⟨⟨_, hf⟩, fun j => (s j).some.fee_nonneg⟩
  obtain ⟨A, ⟨b⟩, t⟩ := tight (portage_big room.big e fee)
  refine ⟨_, _, t, ⟨b⟩, fun j v le g => ?_⟩
  have sound : (((e.sub le).tray w).box d).Sound :=
    ⟨(e.sub le).blank hw, (room.sub le).conc⟩
  obtain ⟨Z, ⟨u⟩⟩ := sound.repr
  let a : RepBy _ Z := ⟨u.symm⟩
  refine ⟨Z, ⟨a⟩, ?_⟩
  have eq : f.gap j = (e.sub le).p j.i := gapped_unique (f.exact_gap j) g
  specialize r j; specialize s j
  rw [eq] at r s
  exact pack_at (room.sub le) j r.some s.some
    (by rw [← rdraft _ _ (upgrade W)]; exact le_max_left ..)
    (by rw [← rdraft _ _ (upgrade W)]; exact le_max_right ..) a b

/-! ### Rank -/

open P3.Vol

variable (C)
private lemma retract_le {X Y : Raw C.R.A} (e : Retract X Y) :
    C.R.rankA.raw (𝟙 X) ≤ C.R.rankA.raw (𝟙 Y) := by
  rw [← e.retract]
  exact (C.R.rankA.raw_comp_le_left ..).trans
    (by simpa using C.R.rankA.raw_comp_le_right e.i (𝟙 Y))

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
private lemma biprod_size (X Y : Raw C.R.A) :
    C.R.rankA.raw (𝟙 (X ⊞ Y)) = C.R.rankA.raw (𝟙 X) + C.R.rankA.raw (𝟙 Y) := by
  simp_rw [Realization.rankA_raw, CategoryTheory.Functor.map_id, Lat.rank_id]
  let F := C.R.evalLat ⋙ Lat.archFunctor _
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  exact (Ban.dim_iso
    ((isBinaryBilimitOfPreserves F (BinaryBiproduct.isBilimit X Y)).isLimit.conePointUniqueUpToIso
      (Ban.prodBilimit ..).isLimit)).trans
    (Ban.dim_prod (C.R.evalLat.obj X).finite (C.R.evalLat.obj Y).finite)

open scoped ZeroObject
private def weight : Bunk (Raw C.R.A) →+ ℝ where
  toFun := Quotient.lift (fun X => C.R.rankA.raw (𝟙 X))
    (fun _ _ ⟨e⟩ => le_antisymm (retract_le C (.ofIso e)) (retract_le C (.ofIso e.symm)))
  map_zero' := by
    change C.R.rankA.raw (𝟙 0) = _
    rw [(isZero_zero _).eq_of_src (𝟙 _) 0, Rank.raw_zero]
  map_add' := Bunk.ind fun X => Bunk.ind fun Y => biprod_size C X Y

private lemma weigh : Monotone (weight C) := by
  intro x y
  induction x; induction y
  exact fun h => retract_le C (Bunk.le_iff.mp h).some

private lemma weigh_many {X Y : Raw C.R.A} {r} (k : copies r • Bunk.of X ≤ Bunk.of Y) :
    Real.exp |r| * C.R.rankA.raw (𝟙 X) ≤ C.R.rankA.raw (𝟙 Y) := by
  have h := weigh C k
  rw [map_nsmul, nsmul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_right (le_copies r) (C.R.rankA.raw_nonneg _)).trans h

variable {C}

/-- Rank bound, in a form usable for arbitrary restrictions without
initial room. Anchor of the float is the gap space after widening. -/
theorem afloat (hw : W.Valid w) (e : Crossing W) (d : W.T) :
    ∃ B, ExpLin (scale (W := W)) B ∧
      ∀ (j : Request W) {v : Cut W.S}, v ≤ e.line →
        Gapped j (e.p j.i) (v.val j.i) →
        ∃ Z : W.vp, Nonempty (Float (deck e w) d (e.seamCut v) Z) ∧
          Real.exp |j.r| * C.R.rankA.raw (𝟙 (Z.raw j.i)) ≤ B j := by
  obtain ⟨p, pos, h₁, h₂⟩ := widen e hw d
  obtain ⟨_, A, ⟨q, _, _, cost⟩, _, k⟩ := launch (room_of_wide h₁ h₂)
  refine ⟨_, cost.mono ?_, fun j v le g => ?_⟩
  · exact ((Lin.const scale 1).add (Lin.refl scale).abs).congr
      (fun i => (Budget.basic_u _ i).symm)
  obtain ⟨Z, ⟨r⟩, m⟩ := k j le g
  let F : (W.spot j.i).vp ⥤ Raw C.R.A := VP.eval ()
  have m' : copies j.r • Bunk.of (Z.raw j.i) ≤ Bunk.of (A.raw j) :=
    (map_nsmul (Bunk.addMap F) _ _).ge.trans (Bunk.mono_map F m)
  refine ⟨Z, (floats (e.sub le) hw d pos r).float (e.seamCut_mono le), (weigh_many C m').trans ?_⟩
  rw [← C.R.rankA.mat_encode (q j) (q j)]
  exact C.R.rankA.le_row _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing
