module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Braid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Shuttle
import OAI.NumberTheory.Langlands.EN.CanvasBasic
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EN.Direction
import OAI.NumberTheory.Langlands.EN.Erase
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials

/-!
# Propagating spectators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

instance {K : LabelKit} (H : Geo K) : HeatLaws H where
  dist := dist_heat_le
  push p q f e h := push_heat _ _ _ (by simp [h, e.injective.eq_iff])
  tens := heat_prod

variable {K : LabelKit} {H : Geo K}

namespace Shuttle
variable {L L' : Loom K} (w : Shuttle L L')

private lemma head {A B C D F R : Lab K} (p : Piece R C)
    (q : Piece A D) (r : Piece B F)
    {x : State H R} {y : State H A} {z : State H B}
    (g : Gate R (A.prod B))
    (e : Gate C (D.prod F))
    (h : ∀ a, e (p a) = q.prod r (g a))
    (k : push g x = y ⊗ₑ z) (t : ℝ) :
    push g (heat p x t) = heat q y t ⊗ₑ heat r z t := by
  rw [HeatLaws.push _ _ g e (fun a => (h a).symm : ∀ a, q.prod r (g a) = _),
    k, HeatLaws.tens]

lemma tensor_step (s : Loom.Step)
    {x : State H L.reg} {y : State H L'.reg} {z : State H w.side.reg}
    (k : push w.reg.coord x = y ⊗ₑ z) (t : ℝ) :
    push w.reg.coord (L.step s t x) = L'.step s t y ⊗ₑ w.side.step s t z := by
  cases s with
  | cat => exact head L.a L'.a w.side.a _ w.a.coord (fun _ => rfl) k t
  | one => exact head L.u L'.u w.side.u _ w.u.coord (fun _ => rfl) k t
  | two => exact head L.v L'.v w.side.v _ w.v.coord (fun _ => rfl) k t
  | wash =>
    simp only [Loom.step]
    erw [push_warm, head L.n.compl L'.n.compl w.side.n.compl _
      (w.a.prod w.msg).coord (fun _ => rfl) k, warm_tens]

variable [Split H]

lemma tensor_finish
    {x : State H L.reg} {y : State H L'.reg} {z : State H w.side.reg}
    (k : push w.reg.coord x = y ⊗ₑ z) :
    push w.m.coord (L.finish x) = L'.finish y ⊗ₑ w.side.finish z := by
  let q : Piece L.m.rest L'.m.rest := w.extra.prod (w.a.prod w.n)
  have e : L.m.coord.trans (w.m.coord.prod q.coord) =
      w.reg.coord.trans ((L'.m.coord.prod w.side.m.coord).trans (.shuffle ..)) :=
    Gate.ext fun _ => rfl
  unfold Loom.finish
  erw [← erase_push _ q.coord, ← push_trans, e, push_trans, k, push_trans, push_prod, erase_shuffle]

lemma tensor_run
    {x : State H L.reg} {y : State H L'.reg} {z : State H w.side.reg}
    (k : push w.reg.coord x = y ⊗ₑ z) (ss : List Loom.Step) (t : ℝ) :
    push w.m.coord (L.run ss t x) = L'.run ss t y ⊗ₑ w.side.run ss t z := by
  induction ss generalizing x y z with
  | nil => exact w.tensor_finish k
  | cons s _ ih => exact ih (w.tensor_step s k t)

end Shuttle

namespace Loom

variable (L : Loom K) {t : ℝ} {x : State H L.reg} {y : State H L.M}

private lemma step_pos {B : Lab K} (p : Piece L.reg B) (q : Piece L.m.rest B)
    (a : ∀ r, p r = q (L.m.coord r).2)
    (h : Has L.m x y) :
    Has L.m (heat p x t) y := by
  obtain ⟨z,h⟩ := h
  exact ⟨_, by rw [push_heat _ p (q.comp (.snd ..)) (by simp [a]), h, heat_comp_snd]⟩

lemma step_has (s : Step) (ht : 0 ≤ t) (h : Has L.m x y) : Has L.m (L.step s t x) y := by
  let a : Piece L.m.rest L.A := (.comp (.fst ..) (.snd ..))
  cases s with
  | cat => exact L.step_pos _ a (fun _ => rfl) h
  | one => exact L.step_pos _ (.comp (.fst ..) (.fst ..)) (fun _ => rfl) h
  | two => exact L.step_pos _ (.comp (.snd ..) (.fst ..)) (fun _ => rfl) h
  | wash =>
    let q : Piece L.m.rest (L.A.prod L.extra) :=
      ((Piece.all _).prod (.fst ..)).relabel (.swap ..)
    have k := (h.heat L.n.compl (.all _) q (.swap12 L.A L.M L.extra) (fun _ => rfl) t).warm (-t)
    simpa [step, heat_all _ ht] using k

variable [Split H]

lemma run_has (ss : List Step) (ht : 0 ≤ t) (h : Has L.m x y) :
    L.run ss t x = y := by
  induction ss generalizing x with
  | nil =>
    obtain ⟨z,h⟩ := h
    rw [run, finish, h, erase_tens]
  | cons s _ ih => exact ih (L.step_has s ht h)

lemma run_zero (ss : List Step) (ht : 0 ≤ t) : L.run ss t (0 : State H _) = 0 :=
  L.run_has _ ht ⟨0,by rw [push_zero,zero_tens_zero]⟩

end Loom

open LatticeModifications Compression

namespace Braid
variable (b : Braid) {G : Geo finiteKit} {t : ℝ}

lemma steady (ht : 0 ≤ t)
    (A : Lab finiteKit) (N : ALab finiteKit) (f : A → b.Y → N)
    (x : State G (b.loom A N.lab).reg)
    (hx : LowAll x 0) (h : High (noiseShift A N b.Y) x t) :
    b.read G t (push (wind A N b.Y f) x) = b.read G t x := by
  let L := b.loom A N.lab
  let p := L.n.compl
  change L.run _ _ _ = L.run _ _ _
  simp only [Loom.run, Loom.step]
  let e := wind A N b.Y f
  rw [← push_heat e L.a L.a (fun _ _ => Iff.rfl), ← push_heat e L.u L.u (fun _ _ => Iff.rfl),
    ← push_heat e L.v L.v (fun _ _ => Iff.rfl), ← push_heat e p p (fun _ _ => Iff.rfl)]
  apply congrArg (fun z => L.finish (warm z (-t)))
  let z := heat L.v (heat L.u (heat L.a x t) t) t
  let k : Map L.reg N.lab := ⟨fun a => f a.1.1 a.2,True.intro⟩
  have lo : Low N k z 0 := (((hx _ _).heat_keep ..).heat_keep ..).heat_keep ..
  have hi : High _ (heat p z t) t :=
    (((h.heat_keep L.a (fun _ _ => rfl) t).heat_keep L.u (fun _ _ => rfl) t).heat_keep L.v
      (fun _ _ => rfl) t).heat_keep p (fun _ _ => rfl) t
  have lo := lo.heat_add p (fun _ _ e => congrArg (fun w => f w.1 w.2) e) ht
  rw [zero_add] at lo
  exact Low.shift lo hi (fun _ _ => rfl)

lemma probe (G : Geo finiteKit) [Split G] (ht : 0 ≤ t) :
    IsProbe G t b.Y (b.read G t) := by
  refine ⟨⟨b.read G t, fun {A N} => Loom.dist_read (b.loom A N) _, ?_, b.steady ht⟩,rfl⟩
  intro A N A' N' P Q ea en x y h
  let w : Shuttle (b.loom A' N') (b.loom A N) := ⟨⟨_,ea⟩,⟨_,en⟩,.all _,.all _,.all _⟩
  apply has_all.mp
  apply w.read
  let z : State G w.side.msg := 0 ⊗ₑ 0 ⊗ₑ 0
  apply has_tile ((0 ⊗ₑ anchor G Q t) ⊗ₑ z)
  erw [h,mul_assoc,tile_tens,tile_tens]
  have hz (f : (b.loom A' N').reg → w.side.msg) : tile f z = 1 := by
    change tile _ ((0 : State G finiteKit.unit) ⊗ₑ (0 : State G finiteKit.unit) ⊗ₑ
      (0 : State G finiteKit.unit)) = _
    erw [tile_tens, tile_tens, tile_unit, mul_one, mul_one]
  erw [hz,mul_one]
  rfl

lemma Part.step [Split G] {b b' : Braid} (p : Part b b') {A N : Lab finiteKit}
    (ht : 0 ≤ t) (x : State G (b.loom A N).reg) (y : State G (b'.loom A N).reg)
    (h : tile id x = tile (fun i => (i.1,p.y i.2)) y *
      tile (fun i => p.y.compl i.2) (0 : State G p.y.rest)) :
    push p.m.coord (b.read G t x) = b'.read G t y ⊗ₑ 0 := by
  let w : Shuttle (b.loom A N) (b'.loom A N) := ⟨.all _,.all _,p.m,p.u,p.v⟩
  have s : push w.reg.coord x = y ⊗ₑ (0 : State G w.side.reg) := by
    erw [← tile_iff_push,h,tile_tens]
    congr 1
    change _ = tile _ (0 : State G ((finiteKit.unit.prod finiteKit.unit).prod p.y.rest))
    symm
    erw [← zero_tens_zero, ← zero_tens_zero G finiteKit.unit _, tile_tens, tile_tens, tile_unit,
      one_mul, one_mul]
    rfl
  have k := w.tensor_run s Loom.all t
  erw [w.side.run_zero Loom.all ht] at k
  exact k

end Braid
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Extras and solo
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Langlands

open Langlands.EN Langlands.Lab Langlands.LatticeModifications Compression _root_.Filter Topology

variable {ι : Type} [Fintype ι] {H : Geo finiteKit} {d : Dial ι H} {w : ℝ}

variable {M Y : Lab finiteKit} {D : ALab finiteKit}
  {J : Mark ι Unit D} {s : Stage ι Unit} {m : Msg ι Unit M}

variable [FiniteAPI]

lemma sew_input {t} {x : State H D.lab} (ok : OK w m J t x)
    (hv : s.Valid m J) (p : Piece Y M) (f)
    (hf : ∀ j, f j ∈ grid (s.b.mesh m.σ) Unit) :
    tile id (s.input (sew p m f) J t x) =
      tile (fun i => ((i.1.1 + s.a.q (f (p.compl i.2)), i.1.2), p i.2)) (s.input m J t x) *
      tile (fun i => p.compl i.2) (0 : State H p.rest) := by
  have ok' : OK w (m.pad p.rest f) J t x := {ok with msg := pad_valid ok.msg f}
  rw [sew, (FiniteAPI.stages ok' (shift_stage hv f hf)).relabel, tile_push]
  exact congrArg (Canvas.pre ((Gate.refl _).prod p.coord))
    ((FiniteAPI.stages ok hv).pad p.rest f hf)

lemma input_pull {t} {x : State H D.lab} (ok : OK w m J t x)
    (hv : s.Valid m J) (p : Piece Y M) :
    tile id (s.input (m.pull p) J t x) =
      tile (fun i => (i.1,p i.2)) (s.input m J t x) *
      tile (fun i => p.compl i.2) (0 : State H p.rest) := by
  simpa [sew_zero, hv.covers.toValid.zero] using sew_input ok hv p 0 (fun _ => zero_mem _)

variable [RealAPI]

omit [FiniteAPI] in
lemma Dial.Good.weave (g : d.Good w) {b : Braid} {m : Msg ι Unit b.Y} (hm : m.Valid) :
    RealLaws realC w m d.J d.t d.x (b.read H d.t) := by
  have := g.geo.split
  exact RealAPI.laws.2 (g.ok hm) (b.probe H g.nt)

omit [FiniteAPI] in
lemma Dial.Good.follow (g : d.Good w) {m : Msg ι Unit M} (hm : m.Valid)
    {b : Braid} (p : Piece b.Y M) :
    Tendsto (fun a => b.read H d.t
      (a.stage.input ((a.msg m).pull p) (a.mark d.J) d.t d.x))
      (trials m d.J) (𝓝 (d.YA b (m.pull p))) := by
  let f (a : Trial ι Unit M) : Trial ι Unit b.Y := ⟨a.change,a.coord ∘ p,a.stage⟩
  have k : Tendsto f (trials m d.J) (trials (m.pull p) d.J) := by
    refine trials_basis.tendsto_right_iff.mpr fun _ h => ?_
    filter_upwards [eventually_good h] with _ h
    exact ⟨h.change, fun _ => h.coord _, fun _ => h.tag _, pull_stage h.valid p, h.box⟩
  apply ((g.weave (pull_valid hm p)).converges.comp k).congr
  intro a
  rw [show ((a.msg m).pull p) = (f a).msg (m.pull p) from rfl,
    show a.mark d.J = (f a).mark d.J from rfl]
  rfl

omit [FiniteAPI] [RealAPI] in
lemma Dial.Good.ok_trial (g : d.Good w) {m : Msg ι Unit M} (hm : m.Valid) (a : Trial ι Unit M) :
    OK w (a.msg m) (a.mark d.J) d.t d.x :=
  ⟨g.geo,a.msg_valid hm,a.mark_valid g.valid,g.caps⟩

lemma Dial.Good.stretch (g : d.Good w) {b b' : Braid} (p : Braid.Part b b')
    {m : Msg ι Unit b'.Y} (hm : m.Valid) :
    push p.m.coord (d.YA b (m.pull p.y)) = d.YA b' m ⊗ₑ 0 := by
  have := trials_neBot hm g.valid
  have := g.geo.split
  apply tendsto_nhds_unique_of_eventuallyEq ((g.follow hm p.y).pushState p.m.coord)
    ((g.weave hm).converges.tens tendsto_const_nhds)
  filter_upwards [eventually_good zero_lt_one] with a k
  exact p.step g.nt _ _ (input_pull (g.ok_trial hm a) k.valid p.y)

private def thin (M : Lab finiteKit) : Gate (Braid.solo M).Y M :=
  ((Gate.refl M).prod (Gate.prodUnit _)).trans (.prodUnit M)

section solo
omit [FiniteAPI] [RealAPI]
variable {A N : Lab finiteKit} {t : ℝ} [Split H]

omit [Split H] in
private lemma cancel {B : Lab finiteKit} (p : Piece B finiteKit.unit)
    (x : State H B) : heat p x t = x := by
  rw [heat_eq p (.empty _) (fun _ _ => Iff.rfl), heat_empty]

private lemma read_solo (ht : 0 ≤ t) (x : State H (Compression.Scene A N M))
    (z : State H M) (u : State H (A.prod N)) :
    dist ((Braid.solo M).read H t (push ((Gate.refl _).prod (thin M).symm) x)) z
      ≤ dist (cool (noisePiece A N M) (heat (catPiece A N M) x t) t) (u ⊗ₑ z) := by
  let L := (Braid.solo M).loom A N
  let e := (Gate.refl (A.prod N)).prod (thin M).symm
  change dist (L.run _ _ (push e _)) _ ≤ _
  have k : L.finish (push e (u ⊗ₑ z)) = z := by
    refine L.run_has [] ht ?_
    refine has_tile ((0 ⊗ₑ 0) ⊗ₑ u) ?_
    erw [tile_push, tile_tens, tile_tens, tile_tens, tile_unit, one_mul, one_mul, mul_comm]
    rfl
  simp only [Loom.run,Loom.step]
  rw [cancel L.v, cancel L.u, ← push_heat e (catPiece ..) L.a (fun _ _ => Iff.rfl),
    ← push_heat e (noisePiece ..).compl L.n.compl (fun _ _ => ?_), ← push_warm,
    ← cool_eq _ _ ht]
  conv_lhs => rhs; rw [← k]
  apply (L.dist_run [] t _ _).trans
  exact (dist_push ..).le
  exact ((Gate.refl A).prod (thin M).symm).injective.eq_iff.symm

end solo

variable [ActAPI]

omit [RealAPI] in
private lemma stage_solo {t} {x : State H D.lab}
    (ok : OK w m J t x) (hv : s.Valid m J) (full : s.Full m.σ) :
    let u := s.input m J t x
    dist ((Braid.solo M).read H t (s.input (m.pull Prod.fst) J t x)) (extract t u)
      ≤ 20 * √(t * deficit t u + t * √(t * deficit t u * rate H M)) := by
  have := ok.good.split
  have h := FiniteAPI.stages ok hv
  dsimp only
  rw [show m.pull Prod.fst = m.pull (thin M) from rfl,h.relabel]
  exact (read_solo ok.nonneg _ _ _).trans (ActAPI.activation _ _ (h.ready full)).successive

variable [ReadAPI] [RayAPI]

lemma Dial.Good.base_solo (g : d.Good w) (hm : m.Valid) :
    dist (d.YA (.solo M) (m.pull Prod.fst)) (compress m d.J d.t d.x)
      ≤ 20 * √(d.t * cost m d.J d.t d.x +
        d.t * √(d.t * cost m d.J d.t d.x * rate H M)) := by
  have h := g.ok hm
  have y := h.y.converges
  rw [observe_extract] at y
  have c := h.calib.converges.const_mul d.t
  apply le_of_tendsto_of_tendsto_of_frequently
    ((g.follow (b := .solo M) hm (.fst ..)).dist y)
    ((c.add ((c.mul_const _).sqrt.const_mul d.t)).sqrt.const_mul 20)
  apply ((trials_full_frequently hm g.valid).and_eventually (eventually_good zero_lt_one)).mono
  intro a k
  exact stage_solo (g.ok_trial hm a) k.2.valid k.1

lemma Dial.Good.solo (g : d.Good w) (hm : m.Valid)
    {δ : ℝ} (_hd : 0 ≤ δ) (c : cost m d.J d.t d.x ≤ δ * d.t * w) :
    dist (d.YA (.solo M) (m.pull Prod.fst)) (compress m d.J d.t d.x)
      ≤ 20 * pairFactor M δ * d.scale w := by
  apply (g.base_solo hm).trans
  rw [mul_assoc 20, mul_comm (pairFactor ..), pairFactor, ← Real.sqrt_sq (g.scale),
    ← Real.sqrt_mul (sq_nonneg _), Dial.scale, mul_pow, Real.sq_sqrt g.pos.le]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left c g.nt).trans (by apply le_of_eq; ring)) ?_
  rw [sq,mul_assoc d.t d.t,mul_assoc d.t (d.t * w)]
  apply mul_le_mul_of_nonneg_left _ g.nt
  rw [← Real.sqrt_sq (mul_nonneg g.nt g.pos.le), ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c g.nt)
    (rate_nonneg H M)).trans
  rw [g.geo.rate _]
  apply le_of_eq
  ring

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
