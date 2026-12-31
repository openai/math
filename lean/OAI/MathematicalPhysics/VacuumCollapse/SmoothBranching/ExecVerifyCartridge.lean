module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker.ExecVerifyTemplate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationRouting

/-!
# Cartridge estimates and uniform verification

Further reduce the ordinary ticket-solving problem `Verified`.
Two tasks remain:

* `Broadcast`: a priori bounds on true solutions. We need proximity
  to the reference in the `archive` gauge on the base (not kick),
  regularity up to that gauge on the kick, and a value tail bound on
  the kick. The gauge includes extra spatial regularity of the proxy
  remainder.
* `Certified`: stability and guard estimates, comparing a trial
  with a true solution. The trial need only satisfy structural and
  regularity properties `Heard` and have a cropped kick. In particular
  we can restrict to canonical representatives. We don't have to
  mention the finite decoder (or any approximation of the center).
  Prove both sides: excellent renderings have tiny score, and score
  bounds low-norm error.

Both tasks phrased in *absolute* asymptotics, with fixed ordinary
`Press`. In particular:

* `Test`: near roll, infinite cutoff, infinitesimal width ρ (large
  enough to accommodate base drifts), small perturbation of tilt,
  priors on the true solution.
* `Pass`: estimates to show for any trial with priors.

Here `verified_of_certified` deduces the verification from these
tasks, tailoring `Catalog` parameters for the needed width. Use
`render_of_fits` to supply strong priors, and transfer to canonical
representatives. Skew order of limits to get cartridge fitting
with arbitrarily small positive widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Stab.Checker
open scoped Ultra.UPar

open Ultra EAlg Set Filter Gauge Ground Codec.Panel
open scoped FastInstances Weyl.Fast

variable {θ : Turf} {p : Press θ}

section
variable {i j : ℕ}

lemma distance_valid : (distance (p := p) i j).Valid :=
  (ofNorm_valid.prod Iso_valid).prod (strings_valid.prod strings_valid)

lemma distance_le {x : Trial p} {R : ℝ} {k m : ℕ} (h : distance i j x R)
    (hi : k ≤ i) (hj : m ≤ j) : distance k m x R :=
  ⟨⟨h.1.1, Iso_of_le h.1.2 hj⟩,
    strings_le h.2.1 hi Subset.rfl, strings_le h.2.2 hi Subset.rfl⟩

variable {x : Hy (Trial p)} {r : Hy ℝ} {R : Hy ℝ → Hy ℝ → Prop}

lemma distance_g {b : Budget} [GRel R b] :
    GBound R (distance i j) x r ↔
      GBound R ofNorm x.ctrl r ∧
      GBound R (Iso j univ) x.v r ∧
      GBound R (strings i univ) x.base r ∧
      GBound R (strings i univ) x.kick r :=
  ((ofNorm_valid.prod Iso_valid).evValid.prod_iff
    (strings_valid.prod strings_valid).evValid).trans
    (((ofNorm_valid.evValid.prod_iff Iso_valid.evValid).and
        (strings_valid.evValid.prod_iff strings_valid.evValid)).trans and_assoc)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.distance_of_le {k m : ℕ}
    (h : GBound R (distance i j) x r) (hi : k ≤ i) (hj : m ≤ j) :
    GBound R (distance k m) x r :=
  let ⟨_, h, e⟩ := h; ⟨_, h.mono (distance_le · hi hj), e⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.gauge_of_le
    (h : GBound R (gauge i) x r) (hi : j ≤ i) :
    GBound R (gauge j) x r :=
  h.distance_of_le hi hi
end

def extra (θ : Turf) : Gauge Field := Rg (boost θ 9) 0 univ

/-- Regularity needed from the targets. -/
def archive : Gauge (Trial p) :=
  (gauge (Cell.depth θ)).both
    (((extra θ).prod (extra θ)).pull (fun x => (x.base.y, x.kick.y)))

lemma archive_valid : (archive (p := p)).Valid :=
  distance_valid.both ((Rg_valid.prod Rg_valid).pull (fun _ _ => rfl) (fun _ _ => rfl))

lemma archive_g {x : Hy (Trial p)} {r : Hy ℝ} {R : Hy ℝ → Hy ℝ → Prop}
    {b : Budget} [GRel R b] :
    GBound R archive x r ↔
      GBound R (gauge (Cell.depth θ)) x r ∧
      GBound R (extra θ) x.base.y r ∧
      GBound R (extra θ) x.kick.y r :=
  (distance_valid.evValid.both_iff
    ((Rg_valid.prod Rg_valid).pull (fun _ _ => rfl) (fun _ _ => rfl)).evValid).trans
    (Iff.rfl.and (Rg_valid.evValid.prod_iff Rg_valid.evValid))

lemma per_sub {x y : Field} (hx : Per x univ) (hy : Per y univ) : Per (x-y) univ :=
  fun t ht => (hx t ht).sub (hy t ht)

lemma Strand.Tiled.sub {x y : Strand θ} (hx : x.Tiled) (hy : y.Tiled) : (x-y).Tiled :=
  ⟨per_sub hx.u hy.u, per_sub hx.y hy.y⟩

namespace Trial

structure Charts (x : Trial p) : Prop where
  tiled : x.Tiled
  looped : x.Looped

variable {x y : Trial p}

lemma Tiled.sub (hx : x.Tiled) (hy : y.Tiled) : (x-y).Tiled :=
  ⟨hx.base.sub hy.base, hx.kick.sub hy.kick, per_sub hx.v hy.v⟩

lemma Charts.sub (hx : x.Charts) (hy : y.Charts) : (x-y).Charts :=
  ⟨hx.tiled.sub hy.tiled,
    hx.looped.u.sub hy.looped.u, hx.looped.q.sub hy.looped.q,
    hx.looped.y.sub hy.looped.y, hx.looped.v.sub hy.looped.v⟩

lemma Charts.mute (hx : x.Charts) : x.mute.Charts :=
  ⟨⟨hx.tiled.base, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, hx.tiled.v⟩,
    hx.looped.u, hx.looped.q, hx.looped.y, hx.looped.v⟩

end Trial

def Strand.slots (x : Strand θ) : Ground (Slot θ) := fun t _ => x.q t

lemma slots_iso {x : Strand θ} {k : ℕ} {r : ℝ} (h : ofNorm.cube k univ x.q r) :
    Iso k univ x.slots r := by
  rw [← IsoOn_univ, IsoOn_iff]
  apply cube_comp (L := Prod.fst) h _ (fun _ _ => mem_univ _)
  intro _ _ hy
  simpa only [one_mul] using! hy.map (LinearMap.fst ℝ ℝ (V 3)) zero_le_one
    (fun z => by rw [one_mul]; exact norm_fst_le z)

lemma slice_cube {k : ℕ} {r : Hy ℝ} {f : Hy (Ground (Slot θ))}
    (h : f ≲g[Iso k univ] r) :
    (fun t => f t 0) ≲g[ofNorm.cube k univ] r :=
  let ⟨_, h, e⟩ := h
  ⟨_, h.mono (fun hf => by
    rw [← IsoOn_univ, IsoOn_iff] at hf
    exact cube_comp (L := fun t => (t, 0)) hf
      (fun b _ hy => hy.prod (b.aff_const zero_le_one 0)) (fun _ _ => ⟨mem_univ _, mem_univ _⟩)), e⟩

abbrev regular (θ : Turf) (M : Codec.Panel.Mode) : Cell θ := ⟨M, false⟩
abbrev high (θ : Turf) (M : Codec.Panel.Mode) : Cell θ := ⟨M, true⟩

structure Strand.Source (x : Strand θ) (M : Codec.Panel.Mode) (R : ℝ) : Prop where
  u : (regular θ M).Suitable x.u R
  q : (regular θ M).Suitable x.slots R
  y : (high θ M).Suitable x.y R

abbrev loop (p : Press θ) := Mode.loop p.base.P

structure Trial.Source (x : Trial p) (R : ℝ) : Prop where
  ctrl : ‖x.ctrl‖ ≤ R
  v : (regular θ (loop p)).Suitable x.v R
  base : x.base.Source (loop p) R
  kick : x.kick.Source .run R

lemma Trial.Charts.source {x : Trial p} {R : ℝ} (h : x.Charts) (w : archive x R) :
    x.Source R := by
  refine ⟨w.1.1.1, ⟨⟨fun t => h.tiled.v t (mem_univ _), ?_⟩, w.1.1.2, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨⟩; exact h.looped.v
  · refine ⟨⟨⟨fun t => h.tiled.base.u t (mem_univ _), ?_⟩, w.1.2.1.1.1, by simp⟩,
      ⟨⟨fun _ _ _ => rfl, ?_⟩, slots_iso w.1.2.1.1.2, by simp⟩,
      ⟨⟨fun t => h.tiled.base.y t (mem_univ _), ?_⟩, w.1.2.1.2, fun _ => w.2.1⟩⟩
    · rintro _ ⟨⟩; exact h.looped.u
    · rintro _ ⟨⟩ t; exact funext fun _ => h.looped.q t
    · rintro _ ⟨⟩; exact h.looped.y
  · exact ⟨⟨⟨fun t => h.tiled.kick.u t (mem_univ _), by simp⟩,
        w.1.2.2.1.1, by simp⟩,
      ⟨⟨fun _ _ _ => rfl, by simp⟩, slots_iso w.1.2.2.1.2, by simp⟩,
      ⟨⟨fun t => h.tiled.kick.y t (mem_univ _), by simp⟩,
        w.1.2.2.2, fun _ => w.2.2⟩⟩

/-! ## Choosing catalogs -/

structure Media.Fits (g : Media θ) (M : Codec.Panel.Mode) (x : Strand θ) : Prop where
  u : (regular θ M).fits x.u g.u
  q : (regular θ M).fits x.slots g.q
  y : (high θ M).fits x.y g.y

namespace Catalog

abbrev gain (g : Catalog θ) : ℝ := g.dial

structure Fits (g : Catalog θ) (x : Trial p) : Prop where
  pos : 0 < g.gain
  ctrl : ‖x.ctrl‖ ≤ g.gain
  v : (regular θ (loop p)).fits x.v g.v
  base : g.base.Fits (loop p) x.base
  kick : g.kick.Fits .run x.kick

structure Zones (g : Catalog θ) (ρ : ℝ) : Prop where
  gain : g.gain = ρ
  v : g.v.radius = ρ
  u : g.base.u.radius = ρ
  q : g.base.q.radius = ρ
  y : g.base.y.radius = ρ

lemma exists_zone [Cusp.Engine] (v : θ.Valid) (P : p.base.P ≠ 0)
    (charts : (center p).Charts) (ok : archive.mem (center p)) (K : ℝ) :
    ∃ m : Media θ, ∀ ρ : ℚ, 0 < (ρ : ℝ) → ∃ g : Catalog θ,
      g.kick = m ∧ g.Zones ρ ∧ ∃ δ > 0, ∀ x : Trial p, x.Charts → archive x K →
        archive (x.mute - center p) δ → g.Fits x := by
  obtain ⟨S, ok⟩ := ok
  have t := charts.source ok
  have wideU : (regular θ .run).valid := ⟨v, show (8:ℝ) ≠ 0 by norm_num⟩
  have wideY : (high θ .run).valid := wideU
  obtain ⟨bu, bu'⟩ := Cell.all_cartridge (E := Ten ℝ) wideU K
  obtain ⟨bq, bq'⟩ := Cell.all_cartridge (E := Slot θ) wideU K
  obtain ⟨by_, by'⟩ := Cell.all_cartridge (E := Ten ℝ) wideY K
  refine ⟨⟨bu, bq, by_⟩, fun ρ pos => ?_⟩
  have uv : (Cell.periodic θ p.base.P false).valid := ⟨v, P⟩
  have yv : (Cell.periodic θ p.base.P true).valid := ⟨v, P⟩
  obtain ⟨v, vr, ν, vp, hv⟩ := Cell.narrow_cartridge uv t.v ρ pos
  obtain ⟨u, ur, α, up, hu⟩ := Cell.narrow_cartridge uv t.base.u ρ pos
  obtain ⟨q, qr, β, qp, hq⟩ := Cell.narrow_cartridge uv t.base.q ρ pos
  obtain ⟨y, yr, γ, yp, hy⟩ := Cell.narrow_cartridge yv t.base.y ρ pos
  let δ := min (ρ:ℝ) (min (min ν α) (min β γ))
  have ld := le_refl δ
  simp only [δ, le_min_iff] at ld
  refine ⟨⟨⟨u, q, y⟩, _, v, ρ⟩, rfl, ⟨rfl, vr, ur, qr, yr⟩, δ,
    lt_min pos (lt_min (lt_min vp up) (lt_min qp yp)), fun x hx ax e => ?_⟩
  have s {r} (l : δ ≤ r) := (hx.mute.sub charts).source (archive_valid.mono e l)
  have w := (hx.source ax).kick
  refine ⟨pos, ?_, hv _ (s ld.2.1.1).v,
    ⟨hu _ (s ld.2.1.2).base.u, hq _ (s ld.2.2.1).base.q, hy _ (s ld.2.2.2).base.y⟩,
    ⟨bu' _ w.u, bq' _ w.q, by' _ w.y⟩⟩
  simpa only [sub_zero] using (show ‖x.ctrl-0‖ ≤ (ρ : ℝ) from (s ld.1).ctrl)

end Catalog

/-! ## Render estimates -/

variable {d : Hy (Dial θ)}

namespace holds
variable {I J : Type} {R : ℝ} {a : Keys (I ⊕ J)}

lemma left (h : holds a R) : holds a.left R := fun _ => h _
lemma right (h : holds a R) : holds a.right R := fun _ => h _

lemma join {x : Keys I} {y : Keys J} (hx : holds x R) (hy : holds y R) : holds (x.join y) R := by
  rintro (i|j)
  · exact hx i
  · exact hy j

lemma unroll (hR : 0 ≤ R) {b : Keys (Controls p)} (h : holds b R) :
    ‖unroll p b‖ ≤ R :=
  max_le ((pi_norm_le_iff_of_nonneg hR).mpr fun i => h (.inl i) 0 0)
    ((pi_norm_le_iff_of_nonneg hR).mpr fun i => h (.inr i) 0 0)

end holds

def ctrlKeys (z : Ctrl p) : Keys (Controls p)
  | .inl i, _, _ => z.1 i
  | .inr j, _, _ => z.2 j

lemma ctrl_keys {z : Ctrl p} (h : ‖z‖ ≤ 1) : holds (ctrlKeys z) 1 := by
  rintro (i|i) _ _
  · exact (norm_le_pi_norm z.1 i).trans ((norm_fst_le z).trans h)
  · exact (norm_le_pi_norm z.2 i).trans ((norm_snd_le z).trans h)

def Strand.Cropped (x : Strand θ) (d : Dial θ) : Prop :=
  ∀ t : ℝ, (d.n:ℝ)+1 < |t| → x.u t = 0 ∧ x.q t = 0 ∧ x.y t = 0

def Media.best (g : Media θ) (m : Codec.Panel.Mode) (x : Strand θ) : Keys (Channels θ) :=
  Keys.join ((regular θ m).best x.u g.u)
    (Keys.join ((regular θ m).best x.slots g.q) ((high θ m).best x.y g.y))

def Catalog.best (g : Catalog θ) (x : Trial p) : Keys (Labels p) :=
  Keys.join
    (Keys.join (ctrlKeys (g.gain⁻¹ • x.ctrl)) ((regular θ (loop p)).best x.v g.v))
    (Keys.join (g.base.best (loop p) x.base) (g.kick.best .run x.kick))

lemma Media.Fits.best {g : Media θ} {m} {x} (h : g.Fits m x) : holds (g.best m x) 1 :=
  holds.join (Cell.best_held h.u) (holds.join (Cell.best_held h.q) (Cell.best_held h.y))

lemma Catalog.Fits.best {g : Catalog θ} {x : Trial p} (h : g.Fits x) : holds (g.best x) 1 := by
  refine .join (.join (ctrl_keys ?_) (Cell.best_held h.v)) (.join h.base.best h.kick.best)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.pos.le), inv_mul_le_iff₀ h.pos, mul_one]
  exact h.ctrl

lemma Media.cropped (g : Media θ) (d : Dial θ) (a : Keys (Channels θ)) :
    (g.decode .run d a).Cropped d := by
  intro t ht
  simp only [Media.decode, Strand.u_mk, Strand.q_mk, Strand.y_mk, Cell.render]
  rw [Cell.project_cropped rfl d t ht, Cell.project_cropped rfl d t ht,
    Cell.project_cropped rfl d t ht]
  exact ⟨rfl, rfl, rfl⟩

lemma Catalog.raw_charts (hv : θ.Valid) (P : p.base.P ≠ 0)
    (g : Catalog θ) (d : Dial θ) (a : Keys (Labels p)) :
    (g.raw d a).Charts := by
  have vb : (regular θ (loop p)).valid := ⟨hv, P⟩
  have vk : (regular θ .run).valid := ⟨hv, show (8:ℝ) ≠ 0 by norm_num⟩
  let x := g.raw d a
  have v : Pattern (loop p) x.v := Cell.project_pattern vb d
  have u : Pattern (loop p) x.base.u := Cell.project_pattern vb d
  have y : Pattern (loop p) x.base.y :=
    Cell.project_pattern (c := high θ (loop p)) vb d
  have uk : Pattern .run x.kick.u := Cell.project_pattern vk d
  have yk : Pattern .run x.kick.y := Cell.project_pattern (c := high θ .run) vk d
  refine ⟨⟨⟨fun t _ => u.1 t, fun t _ => y.1 t⟩,
    ⟨fun t _ => uk.1 t, fun t _ => yk.1 t⟩, fun t _ => v.1 t⟩,
    u.2 _ rfl, fun t => ?_, y.2 _ rfl, v.2 _ rfl⟩
  exact congrFun ((Cell.project_pattern vb d).2 _ rfl t) 0

/-- Required tail bound on a kick. -/
def Tail (d : Hy (Dial θ)) (x : Hy (Strand θ)) : Prop :=
  ∃ z : Hy ℝ, z ≲ d.fee 40000 ∧
    Ev (∀ t : ℝ, (d.n:ℝ) ≤ |t| → ∀ y, ‖tap t y x‖ ≤ z)

abbrev wing (θ : Turf) : Gauge Field := WS (boost θ 8) 2 univ

structure Trial.Playout (x : Hy (Trial p)) (k : ℕ) : Prop where
  charts : Ev x.Charts
  bound : x ≲g[gauge k] 1
  base : x.base.y ≲g[wing θ] 1
  kick : x.kick.y ≲g[wing θ] 1

section
variable {x : Hy (Trial p)} {g : Hy (Catalog θ)} {ρ : Hy ℝ}

structure Render (d : Hy (Dial θ)) (g : Hy (Catalog θ)) (x : Hy (Trial p)) (ρ : Hy ℝ) :
    Prop where
  actual : Trial.Playout x (bar θ 810)
  best : Ev (holds (g.best x) 1)
  emits (a : Hy (Keys (Labels p))) : Ev (holds a 1) →
    Trial.Playout (g.raw d a) (bar θ 810)
  narrow (a : Hy (Keys (Labels p))) : Ev (holds a 1) →
    (g.raw d a).mute - x.mute ≲g[gauge (bar θ 810)] ρ
  ball (a : Hy (Keys (Labels p))) :
    Ev (holds (a - g.best x) (d.fee 400)) →
    g.raw d a - x ≲g[gauge (bar θ 810)] d.fee 400

structure Bundle3 (m : Codec.Panel.Mode) (d : Hy (Dial θ)) (g : Hy (Media θ))
    (x : Hy (Strand θ)) : Prop where
  u : Cell.Lit (regular θ m) d g.u x.u
  q : Cell.Lit (regular θ m) d g.q x.slots
  y : Cell.Lit (high θ m) d g.y x.y

section
variable {m : Codec.Panel.Mode} {s : Hy (Strand θ)} {b : Hy (Media θ)}
  (w : Bundle3 m d b s)
  {a : Hy (Keys (Channels θ))}
include w

private lemma Bundle3.plays [RegAPI] : s.y ≲g[wing θ] 1 :=
  (w.y.plays.space rfl).rg_ws (w.y.plays.pattern.mono (fun h t _ => h.1 t))

private lemma Bundle3.emits [RegAPI] (ha : Ev (holds a 1)) :
    (b.decode m d a ≲g[strings (Cell.active θ) univ] 1) ∧
    ((b.decode m d a).y ≲g[wing θ] 1) := by
  have y := w.y.emits (x := a.right.right) (ha.mono (·.right.right))
  have q := slice_cube (w.q.emits (x := a.right.left) (ha.mono (·.right.left))).iso
  exact ⟨strings_g.mpr ⟨(w.u.emits (x := a.left) (ha.mono (·.left))).iso,
    q, y.iso⟩,
    (y.space rfl).rg_ws (y.pattern.mono (fun h t _ => h.1 t))⟩

private lemma Bundle3.ball (ha : Ev (holds (a - b.best m s) (d.fee 400))) :
    b.decode m d a - s ≲g[strings (bar θ 810) univ] d.fee 400 := by
  have q := slice_cube (w.q.ball (x := a.right.left) (ha.mono (·.right.left)))
  exact strings_g.mpr
    ⟨w.u.ball (x := a.left) (ha.mono (·.left)),
      q, w.y.ball (x := a.right.right) (ha.mono (·.right.right))⟩

end

lemma Catalog.ctrl_le {g : Catalog θ} (pos : 0 < g.gain) {d : Dial θ} {a : Keys (Labels p)}
    (ha : holds a 1) :
    ‖(g.raw d a).ctrl‖ ≤ g.gain := by
  rw [Catalog.raw, Trial.ctrl_mk, norm_smul, Real.norm_of_nonneg pos.le]
  exact mul_le_of_le_one_right pos.le (ha.left.left.unroll zero_le_one)

lemma Catalog.ctrl_error {g : Catalog θ} (pos : 0 < g.gain) {x : Trial p} {d : Dial θ}
    {a : Keys (Labels p)}
    (ha : holds (a - g.best x) (d.fee 400)) :
    ‖(g.raw d a).ctrl - x.ctrl‖ ≤ g.gain * d.fee 400 := by
  have h := ha.left.left.unroll (d.pos _).le
  rw [map_sub, map_sub, map_sub] at h
  rw [Catalog.raw, Trial.ctrl_mk,
    ← smul_inv_smul₀ pos.ne' x.ctrl, ← smul_sub, norm_smul, Real.norm_of_nonneg pos.le]
  exact mul_le_mul_of_nonneg_left h pos.le

variable [RegAPI]

private lemma render_of_lit
    (a : x ≲g[archive] 1) (c : Ev x.Charts)
    (r : ρ ≲ 1) (fee : d.fee 400 ≲ ρ) (z : Ev (g.Zones ρ)) (f : Ev (g.Fits x))
    (v : Cell.Lit (regular θ (loop p)) d g.v x.v)
    (b : Bundle3 (loop p) d g.base x.base)
    (k : Bundle3 .run d g.kick x.kick) :
    Render d g x ρ := by
  have gain : g.gain ≲ ρ := (Bound.refl ρ).congr (z.mono (·.gain.symm)) (.of_forall rfl)
  have t := v.valid.1
  have ctrl (s : Hy (Keys (Labels p))) (h : Ev (holds s 1)) :
      (g.raw d s).ctrl ≲g[ofNorm] ρ :=
    (GBound.of_ball ((f.and h).mono fun a => Catalog.ctrl_le a.1.pos a.2)).trans_base gain
  refine ⟨⟨c, (archive_g.mp a).1.gauge_of_le (by unfold Cell.depth; upar at t.tower),
    b.plays, k.plays⟩, f.mono (·.best), fun s h => ?_, fun s h => ?_, fun s h => ?_⟩
  · have b' := b.emits (a := s.right.left) (h.mono (·.right.left))
    have k' := k.emits (a := s.right.right) (h.mono (·.right.right))
    have w : g.raw d s ≲g[gauge (Cell.active θ)] 1 :=
      distance_g.mpr ⟨(ctrl s h).trans_base r,
        (v.emits (x := s.left.right) (h.mono (·.left.right))).iso, b'.1, k'.1⟩
    exact ⟨.of_forall (Catalog.raw_charts t v.valid.2 g d s),
      w.gauge_of_le (by unfold Cell.active; upar at t.tower), b'.2, k'.2⟩
  · have close (y : Hy ℝ) (e : Ev (y = ρ)) : y + d.fee 400 ≲ ρ :=
      ((Bound.refl ρ).congr (e.mono Eq.symm) (.of_forall rfl)).add fee
    have cx : x.ctrl ≲g[ofNorm] ρ :=
      (GBound.of_ball (f.mono (·.ctrl))).trans_base gain
    have q := slice_cube (b.q.all_keys (x := s.right.left.right.left)
      (h.mono (·.right.left.right.left)))
    apply distance_g.mpr
    refine ⟨ofNorm_valid.evValid.sub (ctrl s h) cx,
      (v.all_keys (x := s.left.right) (h.mono (·.left.right))).trans_base
        (close _ (z.mono (·.v))),
      strings_g.mpr ⟨
        (b.u.all_keys (x := s.right.left.left) (h.mono (·.right.left.left))).trans_base
          (close _ (z.mono (·.u))),
        q.trans_base (close _ (z.mono (·.q))),
        (b.y.all_keys (x := s.right.left.right.right)
          (h.mono (·.right.left.right.right))).trans_base (close _ (z.mono (·.y)))⟩,
      ?_⟩
    change 0 - (0 : Strand θ) ≲g[_] ρ
    simp only [sub_zero]
    exact strings_valid.evValid.zero
  · have cost : g.gain * d.fee 400 ≲ d.fee 400 := by
      simpa only [one_mul] using (gain.trans r).mul (.refl (d.fee 400))
    apply distance_g.mpr
    exact ⟨(GBound.of_ball ((f.and h).mono fun a =>
        Catalog.ctrl_error (d := d) a.1.pos a.2)).trans_base cost,
      v.ball (x := s.left.right) (h.mono (·.left.right)),
      b.ball (a := s.right.left) (h.mono (·.right.left)),
      k.ball (a := s.right.right) (h.mono (·.right.right))⟩

lemma render_of_fits (t : θ.Valid) (P : p.base.P ≠ 0)
    (a : x ≲g[archive] 1) (c : Ev x.Charts) (tail : Tail d x.kick)
    (r : ρ ≲ 1) (fee : d.fee 400 ≲ ρ) (z : Ev (g.Zones ρ)) (f : Ev (g.Fits x))
    (m : Media θ) (e : Ev (g.kick = m)) :
    Render d g x ρ := by
  obtain ⟨R, -, b⟩ := archive_valid.evValid.bound_one.mp a
  have s : Ev (x.Source R) := (c.and b).mono fun h => h.1.source h.2
  obtain ⟨w, l, tw⟩ := tail
  have rad (y : Hy ℝ) (h : Ev (y = ρ)) : y ≲ 1 :=
    r.congr (h.mono Eq.symm) (.of_forall rfl)
  have fixed (F : Media θ → ℝ) : F g.kick ≲ 1 :=
    (Bound.const (F m)).congr (e.mono (fun h => congrArg F h.symm)) (.of_forall rfl)
  have K : (8:ℝ) ≠ 0 := by norm_num
  refine render_of_lit a c r fee z f
    ⟨⟨t, P⟩, ⟨R, s.mono (·.v)⟩, f.mono (·.v), rad _ (z.mono (·.v)),
      w, l, .of_forall (by rintro _ ⟨⟩)⟩
    ⟨
      ⟨⟨t, P⟩, ⟨R, s.mono (·.base.u)⟩, f.mono (·.base.u),
        rad _ (z.mono (·.u)), w, l, .of_forall (by rintro _ ⟨⟩)⟩,
      ⟨⟨t, P⟩, ⟨R, s.mono (·.base.q)⟩, f.mono (·.base.q),
        rad _ (z.mono (·.q)), w, l, .of_forall (by rintro _ ⟨⟩)⟩,
      ⟨⟨t, P⟩, ⟨R, s.mono (·.base.y)⟩, f.mono (·.base.y),
        rad _ (z.mono (·.y)), w, l, .of_forall (by rintro _ ⟨⟩)⟩⟩
    ⟨
      ⟨⟨t, K⟩, ⟨R, s.mono (·.kick.u)⟩, f.mono (·.kick.u),
        fixed (·.u.radius), w, l, tw.mono ?_⟩,
      ⟨⟨t, K⟩, ⟨R, s.mono (·.kick.q)⟩, f.mono (·.kick.q),
        fixed (·.q.radius), w, l, tw.mono ?_⟩,
      ⟨⟨t, K⟩, ⟨R, s.mono (·.kick.y)⟩, f.mono (·.kick.y),
        fixed (·.y.radius), w, l, tw.mono ?_⟩⟩
  all_goals
    intro _ h _ t ht y
    specialize h t ht y
    rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at h
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end

/-! ## Canonical projection -/

structure Strand.Clean (x : Strand θ) : Prop where
  u : Thread Ha.shopI x.u
  y : Thread Ha.shopI x.y

lemma Strand.Clean.fixed {x : Strand θ} (h : x.Clean) : x.canon = x :=
  ext (funext h.u.canon) rfl (funext h.y.canon)

lemma Strand.Cropped.canon {x : Strand θ} {d : Dial θ} (h : x.Cropped d) :
    x.canon.Cropped d := by
  intro t ht
  change Ha.canonI (x.u t) = _ ∧ _ ∧ Ha.canonI (x.y t) = _
  obtain ⟨u, q, y⟩ := h t ht
  rw [u, y, map_zero]
  exact ⟨rfl, q, rfl⟩

namespace Trial

structure Clean (x : Trial p) extends Charts x where
  base : x.base.Clean
  kick : x.kick.Clean
  v : ∀ t, Ha.canonE p.base.cap (x.v t) = x.v t

lemma Clean.fixed {x : Trial p} (h : x.Clean) : x.canon = x :=
  ext rfl (funext h.v) h.base.fixed h.kick.fixed

lemma Looped.canon {x : Trial p} (h : x.Looped) : x.canon.Looped :=
  ⟨fun t => congrArg Ha.canonI (h.u t), h.q, fun t => congrArg Ha.canonI (h.y t),
    fun t => congrArg (Ha.canonE _) (h.v t)⟩

lemma mute_canon (x : Trial p) : x.canon.mute = x.mute.canon :=
  ext rfl rfl rfl (map_zero Strand.canon).symm

structure Synced (x : Trial p) : Prop where
  clean : x.canon.Clean
  base : x.base.Synced
  kick : x.kick.Synced
  v : ∀ t, EqOn (x.canon.v t) (x.v t) (Ha.ke p.base.cap)

end Trial

section
variable [Ha.PanelAPI]

lemma Strand.Tiled.sync {x : Strand θ} (h : x.Tiled) {R : ℝ} (b : strings 6 univ x R) :
    x.canon.Clean ∧ x.Synced := by
  obtain ⟨-, u, a, f⟩ := Ha.PanelAPI.projectsI.iso (k := 0) ⟨_, b.1.1⟩ h.u
  obtain ⟨-, y, c, g⟩ := Ha.PanelAPI.projectsI.iso (k := 0) ⟨_, b.2⟩ h.y
  exact ⟨⟨⟨u, fun t => f t (mem_univ _)⟩, ⟨y, fun t => g t (mem_univ _)⟩⟩,
    fun t _ hk => Prod.ext (a t (mem_univ _) hk) (Prod.ext rfl (c t (mem_univ _) hk))⟩

lemma Trial.Charts.sync {x : Trial p} (h : x.Charts)
    (cap : p.base.cap ∈ Icc 0.18 0.25) (b : (gauge 6).mem x) :
    x.Synced := by
  obtain ⟨_, b⟩ := b
  obtain ⟨-, v, e, f⟩ := (Ha.PanelAPI.projectsE cap).iso (k := 0) ⟨_, b.1.2⟩ h.tiled.v
  obtain ⟨cb, b0⟩ := h.tiled.base.sync b.2.1
  obtain ⟨ck, k⟩ := h.tiled.kick.sync b.2.2
  exact ⟨⟨⟨⟨⟨cb.u.per, cb.y.per⟩, ⟨ck.u.per, ck.y.per⟩, v⟩, h.looped.canon⟩,
    cb, ck, fun t => f t (mem_univ _)⟩, b0, k, fun t => e t (mem_univ _)⟩

end

section
variable {x : Hy (Trial p)} {k : ℕ}

lemma Trial.Playout.lower (h : Playout x k) {i} (hi : i ≤ k) :
    Playout x i :=
  ⟨h.charts, h.bound.gauge_of_le hi, h.base, h.kick⟩

lemma Trial.Playout.sync [Ha.PanelAPI] (h : Playout x k)
    (cap : p.base.cap ∈ Icc 0.18 0.25) (hk : 6 ≤ k) :
    Ev x.Synced :=
  (h.charts.and (h.bound.gauge_of_le hk).mem).mono fun he => he.1.sync cap he.2

variable [RegAPI] [Micro.ParaPhysAPI]

lemma canon_bound {r : Hy ℝ} (c : Ev x.Charts)
    (h : x ≲g[gauge (k+6)] r) : x.canon ≲g[gauge k] r := by
  have strand (s : Hy (Strand θ)) (cs : Ev s.Tiled)
      (e : s ≲g[strings (k+6) univ] r) :
      s.canon ≲g[strings k univ] r := by
    obtain ⟨u, q, y⟩ := strings_g.mp e
    exact strings_g.mpr
      ⟨u.iso_extendPhys (cs.mono (·.u)) _ (.of_forall (Ha.tor_ball _).isOpen),
       (let ⟨_, q, e⟩ := q; ⟨_, q.mono (cube_of_le · (by omega)), e⟩),
       y.iso_extendPhys (cs.mono (·.y)) _ (.of_forall (Ha.tor_ball _).isOpen)⟩
  obtain ⟨a, v, b, w⟩ := distance_g.mp h
  exact distance_g.mpr
    ⟨a, v.iso_extendPhys (c.mono (·.tiled.v)) _ (.of_forall (Ha.tor_band _).isOpen),
      strand _ (c.mono (·.tiled.base)) b, strand _ (c.mono (·.tiled.kick)) w⟩

lemma Trial.Playout.canon [Ha.PanelAPI]
    (hv : θ.Valid) (h : Playout x (bar θ 810))
    (cap : p.base.cap ∈ Icc 0.18 0.25) :
    Playout x.canon (bar θ 790) := by
  have low : 5 ≤ (boost θ 8 : ℝ) := by upar at hv.tower
  exact ⟨(h.sync cap (by upar at hv.tower)).mono (·.clean.toCharts),
    canon_bound h.charts (h.bound.gauge_of_le (by upar at hv.tower)),
    h.base.ws_extendPhys _ low (.of_forall (Ha.tor_ball _).isOpen),
    h.kick.ws_extendPhys _ low (.of_forall (Ha.tor_ball _).isOpen)⟩

lemma close_canon {y : Hy (Trial p)} (hv : θ.Valid) (c : Ev x.Charts) (y0 : Ev y.Clean)
    {r : Hy ℝ} (h : x - y ≲g[gauge (bar θ 810)] r) :
    x.canon - y ≲g[gauge (bar θ 790)] r :=
  (canon_bound ((c.and y0).mono (fun w => w.1.sub w.2.toCharts))
    (k := bar θ 790) (h.gauge_of_le (by upar at hv.tower))).congr
      (y0.mono fun w => by rw [map_sub, w.fixed])

end

/-! ## Isolated proof obligations -/

variable [Cusp.Engine] [Tracks] {H : ℝ} {w : Hy Call} {l : Hy Pulse}
variable {η : Hy Tilt} {Δ ρ : Hy ℝ}

abbrev listenGauge : Gauge (Trial p) := gauge (bar θ 790)

/-- The priors on trials we will test. -/
structure Trial.Heard (x : Hy (Trial p)) (ρ : Hy ℝ) extends Playout x (bar θ 790) where
  clean : Ev x.Clean
  close : x.mute - center p ≲g[listenGauge] ρ

variable (p)

/-- Regularity/localization of true solutions. -/
structure Reception (w : Hy Call) (l : Hy Pulse) : Prop where
  clean : Ev (actual p w l).Clean
  bounded : actual p w l ≲g[archive] 1
  close : (actual p w l).mute - center p ≺₀g[archive] 1
  knobs : (actual p w l).knobs w - p.base.cmd.knobs ≺₀g[dialGauge] 1
  slip : w.2.slip ≺₀g[dialGauge] 1
  tail {d : Hy (Dial θ)} : Late d → Tail d (actual p w l).kick

structure Broadcast : Prop where
  valid : θ.Valid
  P : p.base.P ≠ 0
  cap : p.base.cap ∈ Icc 0.18 0.25
  clean : (center p).Clean
  archived : archive.mem (center p)
  reception {H : ℝ} {w : Hy Call} {l : Hy Pulse} :
    Near p.roll w → Ev (l.good θ H) → Reception p w l

structure Test (H : ℝ) (w : Hy Call) (l : Hy Pulse) (d : Hy (Dial θ)) (η : Hy Tilt)
    (Δ ρ : Hy ℝ) extends Late d where
  near : Near p.roll w
  good : Ev (l.good θ H)
  heard : Trial.Heard (actual p w l) ρ
  knobs : (actual p w l).knobs w - p.base.cmd.knobs ≲g[dialGauge] ρ
  slip : w.2.slip ≲g[dialGauge] ρ
  surrogate : Ev (Surrogate p w η Δ)
  small : Δ ≺ 1
  tight : ρ ≺ 1
  positive : Ev (0 < ρ)

variable {p}

structure Pass (w : Hy Call) (l : Hy Pulse) (d : Hy (Dial θ)) (η : Hy Tilt)
    (Δ ρ : Hy ℝ) (x : Hy (Trial p)) : Prop where
  guards {C r : Hy ℝ} : Near atTop C → Ev (0 < r) → ρ ≺ r →
    Ev (x.Safe w l d C r ∧ x.Smooth w l d C)
  robustness : x - actual p w l ≲g[listenGauge] d.fee 400 →
    x.score w l d η ≲ d.floorCost + Δ
  accuracy : x - actual p w l ≲g[readGauge] d.floorCost + Δ + x.score w l d η

/-- Stability and guards near the reference. -/
def Certified (p : Press θ) : Prop :=
  ∀ ⦃H : ℝ⦄ ⦃w : Hy Call⦄ ⦃l : Hy Pulse⦄ ⦃d : Hy (Dial θ)⦄ ⦃η : Hy Tilt⦄ ⦃Δ ρ : Hy ℝ⦄,
    Test p H w l d η Δ ρ →
    ∀ ⦃x : Hy (Trial p)⦄, Trial.Heard x ρ → Ev (x.kick.Cropped d) →
      Pass w l d η Δ ρ x

/-! ## Uniformization -/

section
omit [Cusp.Engine] [Tracks]

variable {C R : Hy ℝ}

lemma huge_factor (big : Near atTop C) (hr : Ev (0 ≤ R)) {z : Hy ℝ} (h : z ≲ R) :
    Ev (z ≤ C * R) := by
  obtain ⟨d, -, h⟩ := h
  filter_upwards [near_atTop.mp big d, hr, h] with i l p g
  rw [abs_of_nonneg p] at g
  exact (le_abs_self _).trans (g.trans (mul_le_mul_of_nonneg_right l p))

lemma huge (big : Near atTop C) {z : Hy ℝ} (h : z ≲ 1) : Ev (z ≤ C) := by
  simpa only [mul_one] using huge_factor big (.of_forall zero_le_one) h

variable {E : Type} [AddCommGroup E] [Module ℝ E] {g : Gauge E} {y : Hy E}

lemma huge_factor_g (hg : g.Valid) (big : Near atTop C)
    (hr : Ev (0 ≤ R)) (h : y ≲g[g] R) :
    Ev (g y (C * R)) :=
  let ⟨_, h, e⟩ := h
  (h.and (huge_factor big hr (Budget.bound_base.mp e))).mono
    (fun he => hg.mono he.1 he.2)

lemma huge_g (hg : g.Valid) (big : Near atTop C)
    (h : y ≲g[g] 1) :
    Ev (g y C) := by
  simpa only [mul_one] using huge_factor_g hg big (.of_forall zero_le_one) h

lemma narrower_g (hg : g.Valid) (hr : Ev (0 < R)) (wider : ρ ≺ R)
    (h : y ≲g[g] ρ) :
    Ev (g y R) := by
  obtain ⟨z, h, e⟩ := h
  have l := ((Budget.bound_base.mp e).trans_strict wider).lt
  filter_upwards [h, hr, l] with i h hr l
  exact hg.mono h ((le_abs_self _).trans (l.le.trans_eq (abs_of_pos hr)))

end

omit [Tracks] in
lemma Trial.Playout.priors {x : Hy (Trial p)} {C r : Hy ℝ}
    (h : Playout x (bar θ 790)) (close : x.mute - center p ≲g[listenGauge] ρ)
    (big : Near atTop C) (hr : Ev (0 < r)) (wider : ρ ≺ r) :
    Ev (x.Prior C r) := by
  filter_upwards [h.charts, huge_g distance_valid big h.bound,
    narrower_g distance_valid hr wider close]
    with i a b c using ⟨a.tiled, a.looped, b, c⟩

section
variable [RegAPI] [Micro.ParaPhysAPI] [Ha.PanelAPI]

lemma Test.specs (t : Test p H w l d η Δ ρ) (m : Broadcast p)
    (pass : Certified p) {g : Hy (Catalog θ)} (render : Render d g (actual p w l) ρ)
    (close : (actual p w l).mute - center p ≲g[archive] ρ)
    {C r : Hy ℝ} (big : Near atTop C) (hr : Ev (0 < r)) (wider : ρ ≺ r) :
    Ev (Specs p g C r w l d η (d.floorCost + Δ)) := by
  have err : Ev (0 ≤ d.floorCost + Δ) :=
    t.surrogate.mono fun h => add_nonneg (d.pos _).le h.1
  have drop : bar θ 790 ≤ bar θ 810 := by upar at t.valid.tower
  have low : 6 ≤ bar θ 810 := by upar at t.valid.tower
  have close' : (actual p w l).mute - center p ≲g[gauge (bar θ 810)] ρ :=
    (archive_g.mp close).1.gauge_of_le (by unfold Cell.depth; upar at t.valid.tower)
  suffices Ev (∀ a, holds a 1 →
      (g.raw d a : Trial p).Ready w l d C r ∧
      (holds (a - g.best (actual p w l)) (d.fee 400) →
        g.score w l d η a ≤ C * (d.floorCost + Δ)) ∧
      readGauge ((g.raw d a).canon - actual p w l)
        (C * (d.floorCost + Δ + g.score w l d η a))) from
    (this.and render.best).mono fun h =>
      ⟨fun _ ha => (h.1 _ ha).1,
        ⟨_, h.2, fun _ ha => (h.1 _ ha).2.1⟩, fun _ ha => (h.1 _ ha).2.2⟩

  refine ev_forall.mpr fun a => ev_imp.mpr fun ha => ?_
  let x : Hy (Trial p) := g.raw d a
  have raw : Trial.Playout x (bar θ 810) := render.emits a ha
  have can := raw.canon t.valid m.cap
  have sync := raw.sync m.cap low
  have xc : x.mute - center p ≲g[gauge (bar θ 810)] ρ := by
    simpa only [sub_add_sub_cancel] using
      distance_valid.evValid.add (render.narrow a ha) close'
  have yc : x.canon.mute - center p ≲g[listenGauge] ρ := by
    simp only [Trial.mute_canon]
    exact close_canon t.valid (raw.charts.mono (·.mute)) (.of_forall m.clean) xc
  have crop : Ev (x.kick.Cropped d) := .of_forall (g.kick.cropped _ _)
  have run := pass t ⟨can, sync.mono (·.clean), yc⟩ (crop.mono (·.canon))
  rw [ev_and, ev_and]
  refine ⟨?_, ev_imp.mpr (fun h => huge_factor big err <| run.robustness
    (close_canon t.valid raw.charts t.heard.clean (render.ball a h))),
    huge_factor_g distance_valid big
      (err.mono (fun h => add_nonneg h (Trial.score_nonneg ..))) run.accuracy⟩
  filter_upwards [sync, (raw.lower drop).priors (xc.gauge_of_le drop) big hr wider,
    can.priors yc big hr wider, run.guards big hr wider] with _ s p q g
  exact ⟨p, q, g.1, s.base, s.kick, s.v, g.2⟩

end

namespace Broadcast

variable (m : Broadcast p) (H : ℝ)
include m

lemma eventual_bound :
    ∃ K, ∀ᶠ w in p.roll, ∀ l : Pulse, l.good θ H → archive (actual p w l) K := by
  let q (n : ℕ) (w : Call) (l : Pulse) := l.good θ H → archive (actual p w l) n
  have mono {n k : ℕ} (e : n ≤ k) (w l) (h : q n w l) : q k w l :=
    fun he => archive_valid.mono (h he) (Nat.cast_le.mpr e)
  have one (w : Hy Call) (hw : Near p.roll w) : ∃ n : ℕ, Ev (∀ l, q n w l) := by
    refine uniformize (fun n => q n w)
      (.of_forall fun _ _ _ e => mono e w _) fun l => ?_
    by_cases h : Ev (l.good θ H)
    · obtain ⟨C, -, b⟩ := archive_valid.evValid.bound_one.mp (m.reception hw h).bounded
      obtain ⟨n, hn⟩ := exists_nat_gt C
      exact ⟨n, b.mono fun e _ => archive_valid.mono e hn.le⟩
    · exact ⟨0, ev_imp.mpr fun e => (h e).elim⟩
  obtain ⟨n, s, hs, g⟩ := uniformize_near (fun n w => ∀ l, q n w l)
    (.of_forall fun w _ _ e h l => mono e w l (h l)) one
  exact ⟨n, eventually_of_mem hs (ev_const.mp g)⟩

structure Close (p : Press θ) (w : Call) (l : Pulse) (r : ℝ) : Prop where
  charts : (actual p w l).Charts
  archive : archive ((actual p w l).mute - center p) r
  knobs : dialGauge ((actual p w l).knobs w - p.base.cmd.knobs) r
  slip : dialGauge w.2.slip r

lemma eventual_close {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in p.roll, ∀ l : Pulse, l.good θ H → Close p w l r := by
  refine eventually_iff_near.mpr fun w hw => ev_forall.mpr fun l => ev_imp.mpr fun h => ?_
  have e := m.reception hw h
  filter_upwards [e.clean, archive_valid.evValid.little_one.mp e.close r hr,
    dialGauge_valid.evValid.little_one.mp e.knobs r hr,
    dialGauge_valid.evValid.little_one.mp e.slip r hr]
    with i u v wx y using ⟨u.toCharts, v, wx, y⟩

lemma chosen :
    ∃ k : Media θ, ∀ q : ℚ, 0 < (q:ℝ) → ∃ g : Catalog θ,
      g.kick = k ∧ g.Zones q ∧
      ∀ᶠ w in p.roll, ∀ l : Pulse, l.good θ H → Close p w l q ∧ g.Fits (actual p w l) := by
  obtain ⟨K, h⟩ := m.eventual_bound H
  obtain ⟨k, f⟩ := Catalog.exists_zone m.valid m.P m.clean.toCharts m.archived K
  refine ⟨k, fun q hq => ?_⟩
  obtain ⟨g, e, z, δ, hδ, w⟩ := f q hq
  refine ⟨g, e, z, ?_⟩
  filter_upwards [h, m.eventual_close H hq, m.eventual_close H hδ] with x h c d l hl
  exact ⟨c l hl, w _ (d l hl).charts (h l hl) (d l hl).archive⟩

end Broadcast

/-!
Start a hypothetical failure at a large constant C and arbitrary radius
r vulnerable for that C. Choose the catalog still narrower, choose a
minimum Fourier cutoff, then select the witnessing failure arbitrarily
near. This order secures fitting uniformly, despite needing positive
widths for all cartridges.
-/

structure Fault (p : Press θ) where
  r : ℝ
  ρ : ℝ
  g : Catalog θ
  w : Call
  l : Pulse
  d : Dial θ
  η : Tilt
  Δ : ℝ

structure Fault.At {p : Press θ} (y : Fault p) (H : ℝ) (k : Media θ) (n : ℕ) : Prop where
  r : 0 < y.r
  pos : 0 < y.ρ
  width : y.ρ * (n+1:ℝ) ≤ min 1 y.r
  kick : y.g.kick = k
  zones : y.g.Zones y.ρ
  good : y.l.good θ H
  close : Broadcast.Close p y.w y.l y.ρ
  fits : y.g.Fits (actual p y.w y.l)
  cutoff : n ≤ y.d.n
  fee : y.d.fee 400 ≤ y.ρ
  tilt : Surrogate p y.w y.η y.Δ
  cost : y.Δ ≤ y.ρ
  fail : ¬ Specs p y.g (n+1:ℝ) y.r y.w y.l y.d y.η (y.d.floorCost + y.Δ)

lemma Broadcast.faults (m : Broadcast p) (failure : ¬ Verified p) :
    ∃ H k, ∀ n (s : Set Call), s ∈ p.roll → ∃ y : Fault p, y.At H k n ∧ y.w ∈ s := by
  unfold Verified at failure
  obtain ⟨H, h⟩ := not_forall.mp failure
  obtain ⟨k, g⟩ := m.chosen H
  refine ⟨H, k, fun n s hs => ?_⟩
  push Not at h
  obtain ⟨r, hr, e⟩ := h (n+1) (by positivity)
  obtain ⟨q, pos, small⟩ := exists_rat_btwn
    (show 0 < min 1 r / (n+1:ℝ) by positivity)
  obtain ⟨g, a, z, c⟩ := g q pos
  obtain ⟨i, hi⟩ := exists_nat_gt (q:ℝ)⁻¹
  let N := max n i
  have gain {j : ℕ} (hj : N ≤ j) : (j+1:ℝ)⁻¹ ≤ q :=
    (inv_le_comm₀ (by positivity) pos).mpr (hi.le.trans
      ((Nat.cast_le.mpr ((le_max_right ..).trans hj)).trans (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨w, f, c, g_s⟩ := ((e g N).and_eventually (c.and hs)).exists
  unfold Validated at f
  push Not at f
  obtain ⟨l, d, η, Δ, good, cut, tilt, cost, fail⟩ := f
  refine ⟨⟨r, q, g, w, l, d, η, Δ⟩,
    ⟨hr, pos, (le_div_iff₀ (by positivity)).mp small.le, a, z, good,
      (c l good).1, (c l good).2, (le_max_left ..).trans cut, ?_,
      tilt, cost.trans (gain le_rfl), fail⟩, g_s⟩
  refine (d.anti (show (1:ℝ) ≤ 400 by norm_num)).trans ?_
  rw [d.one, Dial.tick]
  refine le_trans ?_ (gain cut)
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (by simp) (digits_pos m.valid).ne')

lemma Broadcast.hyperfault (m : Broadcast p) (failure : ¬ Verified p) :
    ∃ (H : ℝ) (k : Media θ) (y : Hy (Fault p)) (n : Hy ℕ),
      Near atTop n ∧ Near p.roll y.w ∧ Ev (y.At H k n) := by
  obtain ⟨H, k, a⟩ := m.faults failure
  obtain ⟨s, d, b⟩ := p.roll.exists_antitone_seq
  choose f g using fun n => a n (s n) (b.mpr ⟨n, Subset.rfl⟩)
  let n : Hy ℕ := UIdx.index
  have hn : Near atTop n := near_atTop.mpr ev_index
  refine ⟨H, k, f n, n, hn, ?_, .of_forall (g n).1⟩
  intro t ht
  obtain ⟨j, hj⟩ := b.mp ht
  exact (ev_index j).mono fun he => hj (d he (g n).2)

omit [Cusp.Engine] [Tracks] in
private lemma relative {u C : Hy ℝ} (big : Near atTop C)
    (hu : Ev (0 < u)) (pos : Ev (0 < ρ)) (lt : Ev (ρ * C ≤ u)) : ρ ≺ u := by
  rintro ⟨d, -, w⟩
  obtain ⟨i, p, h, b, g, l⟩ := (hu.and (pos.and ((big.ev (eventually_gt_atTop d)).and
    (w.and lt)))).exists_point
  rw [abs_of_pos p, abs_of_pos h] at g
  exact (mul_lt_mul_of_pos_right b h).not_ge (by rw [mul_comm C]; exact l.trans g)

/-- Reduce verification to recording bounds on true solutions and a local
stability certificate for canonical trials. -/
theorem verified_of_certified [RegAPI] [Micro.ParaPhysAPI] [Ha.PanelAPI]
    (m : Broadcast p) (c : Certified p) : Verified p := by
  by_contra fail
  obtain ⟨H, k, y, n, hn, hw, f⟩ := m.hyperfault fail
  have big : Near (atTop : Filter ℝ) (n+1) :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hn.tendsto)
  have pos : Ev (0 < y.ρ) := f.mono (·.pos)
  have hr : Ev (0 < y.r) := f.mono (·.r)
  have tiny := relative big (.of_forall zero_lt_one) pos
    (f.mono fun h => h.width.trans (min_le_left ..))
  have wider := relative big hr pos
    (f.mono fun h => h.width.trans (min_le_right ..))
  have dl : Late y.d :=
    ⟨m.valid, near_atTop.mpr fun j => ((near_atTop.mp hn j).and f).mono
      (fun h => h.1.trans h.2.cutoff)⟩
  have good : Ev (y.l.good θ H) := f.mono (·.good)
  have a := m.reception hw good
  have rd : Render y.d y.g (actual p y.w y.l) y.ρ :=
    render_of_fits m.valid m.P a.bounded (a.clean.mono (·.toCharts))
      (a.tail dl) tiny.bound (.of_le (.of_forall (y.d.pos _).le) (f.mono (·.fee)))
      (f.mono (·.zones)) (f.mono (·.fits)) k (f.mono (·.kick))
  have close : (actual p y.w y.l).mute - center p ≲g[archive] y.ρ :=
    .of_ball (f.mono (·.close.archive))
  have t : Test p H y.w y.l y.d y.η y.Δ y.ρ :=
    ⟨dl, hw, good,
      ⟨rd.actual.lower (by upar at m.valid.tower), a.clean,
        (archive_g.mp close).1.gauge_of_le (by unfold Cell.depth; upar at m.valid.tower)⟩,
      .of_ball (f.mono (·.close.knobs)), .of_ball (f.mono (·.close.slip)), f.mono (·.tilt),
      (Bound.of_le (f.mono (·.tilt.1)) (f.mono (·.cost))).trans_strict tiny,
      tiny, pos⟩
  exact ev_not.mp (f.mono (·.fail)) (t.specs m c rd close big hr wider)

end Stab.Checker

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
