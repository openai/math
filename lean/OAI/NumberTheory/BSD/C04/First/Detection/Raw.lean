module
public import OAI.NumberTheory.BSD.C04.First.Detection.Recipe
public import OAI.NumberTheory.BSD.C04.First.Detection.Script
public import OAI.NumberTheory.BSD.C04.First.HighFields
public import OAI.NumberTheory.BSD.C04.E.Probes
import OAI.NumberTheory.BSD.C04.Down.Flag

/-!
# Running a script

At any scalar width in initial coordinates, we form the raw cut at
each level of a script. It is a finite join, using entire boxes and
down sets. This transports under identity or radix lowering the width,
when boxes are still usable.

We show how to compile it, for the initial tape at full width, into
a single probing recipe. The component plays no role in the recipe;
it only needs to contain a sufficiently high field. We can thus
apply the criterion for specifying a limit flag.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter

namespace OAI.NumberTheory.BSD.C04.First
open C02

variable {E : Geo} {z : Tint} {B : Box}
  {I : Type} {u : Ultrafilter I} {K : I → NF} {n : I → ℕ}

theorem eventually_allIn {ι : Type} [Finite ι] (hh : High u K n)
    {G : ℕ → ι → Finset Pt} (hg : ∀ j, AllIn (G j) (Algebraic E)) :
    ∀ᶠ i in u, AllIn (G (n i)) (Defined E (K i).field) := by
  refine hh.diagonal (P := fun j F => AllIn (G j) (Defined E F.field))
    (fun _ _ _ h ha i p hp => Defined.mono h (ha i p hp)) (fun j => ?_)
  exact eventually_all.mpr fun i => (G j i).eventually_all.mpr fun p hp =>
    hh.exhausts.defined (hg j i p hp)

namespace Script

section
variable {ι : Type} {s : Script ι B}

/-- Points algebraic. -/
def Alg (s : Script ι B) (E : Geo) : Prop :=
  ∀ x ∈ s.points, ∀ i, x i ∈ Algebraic E

/-- Availability of a script with a given tint in a component. -/
structure Over (s : Script ι B) (E : Geo) (z : Tint) (F : NF) : Prop where
  field : z.F ≤ F
  points : ∀ x ∈ s.points, ∀ i, x i ∈ Defined E F.field

theorem Over.mono {F F'} (h : s.Over E z F) (hf : F ≤ F') : s.Over E z F' :=
  ⟨h.field.trans hf, fun x hx i => Defined.mono hf (h.points x hx i)⟩

theorem Alg.eventually_over [Finite ι] (ha : s.Alg E) (he : Exhausts u K) (z : Tint) :
    ∀ᶠ i in u, s.Over E z (K i) :=
  ((he.nf z.F).and (s.points.eventually_all.mpr fun x hx =>
    he.defined_all (ha x hx))).mono fun _ h => ⟨h.1, h.2⟩

theorem eventually_over [Finite ι] (hh : High u K n)
    {s : ℕ → Script ι B} (ha : ∀ j, (s j).Alg E) (z : Tint) :
    ∀ᶠ i in u, (s (n i)).Over E z (K i) :=
  hh.diagonal (P := fun j => (s j).Over E z)
    (fun _ _ _ h ho => ho.mono h) (fun j => (ha j).eventually_over hh.exhausts z)

variable [Fintype ι]

private theorem Pos.shape (h : s.Pos) (x : ι → Pt)
    {a : ι → ℝ} {L : Type*} [RankLat L] (D : DownRep s.spread.H a L) :
    dil (s.d x) (D.flag (shapeScore s.spread.H (fun i => s.β i / s.d x))) =
      D.flag (s.score x) := by
  have hd := h.d x
  have he : (fun z => s.d x * shapeScore s.spread.H (fun i => s.β i / s.d x) z) =
      fun z => max (s.score x z) 0 := by
    funext z
    rw [shapeScore, mul_max_of_nonneg _ _ hd.le, mul_zero, mul_sub, Finset.mul_sum,
      score, wt]
    simp_rw [← mul_assoc, mul_div_cancel₀ _ hd.ne']
  have ha : Antitone (shapeScore s.spread.H (fun i => s.β i / s.d x)) := by
    intro y y' hy
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [congrFun he y, congrFun he y']
    exact max_le_max (h.score_anti x hy) le_rfl
  rw [D.dil_flag ha hd.le, he, D.flag_posPart (h.score_anti x)]

end

variable {C : ℝ} {b : GRW}

section
variable {F : NF}

/-- Raw cut on one band of the spread. -/
def rawOn (s : Script (Fin b.g) B) (E : Geo) (H : Hub C (b.scale F) F)
    (w : ℝ) (z : Tint) (J : Band) (e : ℝ) : (H.T (b.coord F) w).Cut :=
  ⨆ x ∈ s.points, (H.vdown E (b.layout F) w (s.spread.box J) z x).cut (s.test x e)

/-- Raw cut at level e. -/
def raw (s : Script (Fin b.g) B) (E : Geo) (H : Hub C (b.scale F) F)
    (w : ℝ) (z : Tint) (e : ℝ) : (H.T (b.coord F) w).Cut :=
  ⨆ J ∈ s.spread.bands, s.rawOn E H w z J e

variable {s : Script (Fin b.g) B} {w : ℝ}

theorem raw_bot (E : Geo) (H : Hub C (b.scale F) F)
    (w : ℝ) (z : Tint) (hs : s.Pos)
    {A : ℝ} (hb : ∀ x ∈ s.points, s.d x ≤ A) :
    s.raw E H w z A = ⊥ := by
  refine bot_unique <| iSup₂_le fun J _ => iSup₂_le fun x hx => ?_
  let D := H.vdown E (b.layout F) w (s.spread.box J) z x
  refine le_trans (D.cut_le ?_) D.cut_bot.le
  intro y hy h
  exact (hs.notMem (hb x hx) (ageBox_nonneg hy).1 (ageBox_nonneg hy).2 h).elim

variable [Hub.RepAPI] [Hub.VDownAPI] (H : Hub C (b.scale F) F)

/-- Representation of one band's raw cut: passing every point test. -/
theorem represents_rawOn (ho : s.Over E z F)
    {J : Band} (hw : (s.spread.box J).m ≤ w) (e : ℝ) :
    H.Represents (s.spread.box J) z (s.rawOn E H w z J e)
      (fun u n X => ∀ x ∈ s.points,
        (b.layout F).ann ((b.layout F).jet E F x) (s.test x e) u n X) :=
  H.represents_biSup ho.field hw s.points fun x hx =>
    H.vdown_repr _ hw ho.field (ho.points x hx) _

theorem raw_ident (ho : s.Over E z F) (hf : s.spread.Fits w)
    {w' : ℝ} (hw : w ≤ w') (e : ℝ) :
    (H.act w' w (Tbl.ident (b.coord F) ℂ)).map (s.raw E H w' z e) = s.raw E H w z e := by
  simp_rw [raw, (H.act ..).gc.l_iSup]
  refine iSup_congr fun J => iSup_congr fun hj => ?_
  exact ((represents_rawOn H ho ((hf J hj).trans hw) e).ident (hf J hj) hw).eq
    (represents_rawOn H ho (hf J hj) e)

theorem raw_rad (ho : s.Over E z F) (hf : s.spread.Fits w)
    {w' : ℝ} (hw : w ≤ w') (p : Nat.Primes) (e : ℝ) :
    (H.rad (b.coord F) w' w p).map (s.raw E H w' z e) = s.raw E H w z e := by
  simp_rw [raw, (H.rad ..).gc.l_iSup]
  refine iSup_congr fun J => iSup_congr fun hj => ?_
  exact ((represents_rawOn H ho ((hf J hj).trans hw) e).rad p (hf J hj) hw).eq
    (represents_rawOn H ho (hf J hj) e)

end
end Script

private theorem Recipe.biSup {γ : Type*} {L : I → Type*} [∀ i, RankLat (L i)]
    {eval : ∀ i, γ → F (L i)} {P : I → Prop}
    {α : Type*} {s : Finset α} {d : ∀ i, ℝ → α → L i}
    (h : ∀ a ∈ s, Recipe eval P fun i t => d i t a) :
    Recipe eval P fun i t => ⨆ a ∈ s, d i t a := by
  simpa only [Finset.sup_eq_iSup] using Recipe.finset_sup h

variable {C : ℝ} {b : GRW}

abbrev generator (E : Geo) (H : ∀ i, Hub C (b.scale (K i)) (K i)) (i : I) :
    ProbeGen E b → F (H i).firstTape.L :=
  ((H i).probes E).eval

namespace Script

variable [Hub.ProbeAPI] (H : ∀ i, Hub C (b.scale (K i)) (K i))
variable {s : Script (Fin b.g) B}

/-- Having refined the tint to a field defining the labels, the point test
has a recipe of length one. -/
private theorem recipe_point (hs : s.Pos)
    {J : Band} (hw : (s.spread.box J).m ≤ b.W)
    {x} (hx : ∀ j, x j ∈ Defined E z.F.field) :
    Recipe (generator E H) (fun i => z.F ≤ K i)
      (fun i e => ((H i).vdown E (b.layout (K i)) b.W (s.spread.box J) z x).cut (s.test x e)) := by
  let P := fun j => (z.vert E).symm (x j)
  have hP : ∀ j, P j ∈ Defined E z.F.field :=
    fun j => z.vert_symm_defined (hx j)
  refine Recipe.of_dil (s.d x) (ProbeGen.shape (s.spread.box J) z P
    (fun j => s.β j / s.d x) hw hP (fun j => div_nonneg (hs.beta j).le (hs.d x).le)) ?_
  intro i hi e he
  rw [generator, Probes.eval, Probes.shape, (H i).probes_tint hw hi hP,
    show (fun j => z.vert E (P j)) = x from funext fun _ => AddEquiv.apply_symm_apply ..]
  let D := (H i).vdown E (b.layout (K i)) b.W (s.spread.box J) z x
  exact ((congrArg (fun a => scut a e) (hs.shape x D)).trans
    (D.scut_flag (hs.score_anti x) he)).symm

variable [Hub.RepAPI] [Hub.VDownAPI]

theorem recipe {F : NF} (ho : s.Over E z F) (hs : s.Pos)
    (hf : s.spread.Fits b.W) :
    Recipe (generator E H) (fun i => F ≤ K i)
      (fun i e => s.raw E (H i) b.W z e) := by
  unfold raw rawOn
  refine Recipe.biSup fun J hj => Recipe.biSup fun x hx => ?_
  have r (g : F.Gal) := recipe_point H (z := ⟨F, g⟩) hs (hf J hj) (ho.points x hx)
  refine (Recipe.biSup (s := z.colors ho.field) fun g _ => r g).congr fun i hi e _ => ?_
  exact ((H i).vdown_split _ (hf J hj) ho.field hi ((ho.mono hi).points x hx) (s.test x e)).symm

variable {H}

/-- Given a sequence of scripts, obtain a specified limit flag sliced
according to the limits of raw cuts. -/
theorem slices (hh : High u K n)
    {L : Type*} [RankLat L] [FTh L] {k : I → ℝ}
    {r : RLim u k (fun i => (H i).firstTape.L) L} {S : F L → Prop}
    (crit : FirstCriterion r n (generator E H) S)
    {s : ℕ → Script (Fin b.g) B} (ha : ∀ j, (s j).Alg E)
    (hs : ∀ j, (s j).Pos) (hf : ∀ j, (s j).spread.Fits b.W)
    {A : ℝ} (hA : 0 ≤ A) (hb : ∀ j, ∀ x ∈ (s j).points, (s j).d x ≤ A)
    (z : Tint) :
    ∃ y, S y ∧ Slices y (fun e => r.lim fun i => (s (n i)).raw E (H i) b.W z e) := by
  choose i hi using fun j => ((ha j).eventually_over hh.exhausts z).exists
  exact detection crit (fun j => recipe H (hi j) (hs j) (hf j))
    (hh.nf fun j => K (i j)) hA (.of_forall fun k => raw_bot E (H k) b.W z (hs _) (hb _))

end Script
end OAI.NumberTheory.BSD.C04.First
