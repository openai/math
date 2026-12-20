module
public import OAI.NumberTheory.BSD.C02.Boreal.Weather
public import OAI.NumberTheory.BSD.C02.Boreal.Stable
public import OAI.NumberTheory.HeckeWeil.G.Install
public import OAI.NumberTheory.HeckeWeil.G.Whiten
import OAI.NumberTheory.BSD.C02.Boreal.ClimateUltra
import OAI.NumberTheory.BSD.C02.Boreal.Playback

@[expose] public section
noncomputable section

/-!
# Layouts: scenes marked with temperatures
-/

namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G Ent Scene

variable {s : Ent.Scale} {P : Type} {ν : P → ℝ} {F : Frame}

/-- Objects of the evolution we use in the Pareto and tower arguments. -/
structure Layout (p : Stage ν → Prop) (r : Recode (frame s) F) where
  scene : Scene ν F
  ok : p scene.st
  line : Temps (r.trans scene.r) scene.st.X
  weather : Weather scene.st (r.trans scene.r) line

variable {p : Stage ν → Prop} {r : Recode (frame s) F}
variable {S T V : Layout p r}

/-- Arrow preserving the markings. -/
def Keeps (S T : Layout p r) (a : Arrow S.scene T.scene) : Prop :=
  ∀ (A : Reg s) (t : ℝ), a.gen.pt (A := r A) (S.line A t) = T.line A t

lemma Keeps.refl (S : Layout p r) : Keeps S S (.refl _) := fun _ _ => rfl

lemma Keeps.trans {a : Arrow S.scene T.scene} {b : Arrow T.scene V.scene}
    (h : Keeps S T a) (k : Keeps T V b) : Keeps S V (a.trans b) :=
  fun A t => (congrArg b.gen.pt (h A t)).trans (k A t)

lemma Layout.center (S : Layout p r) (A t) : Center (S.line A t) :=
  S.weather.gen.center A trivial

/-- Advance the layout by a step (given preservation facts). -/
abbrev Layout.advance (S : Layout p r) {R : Stage ν} (a : Step S.scene.st R)
    (f : Flips (S.scene.r.trans a.r)) (ok : p R)
    (hw : Weather R ((r.trans S.scene.r).trans a.r) (fun A t => a.gen.pt (S.line A t))) :
    Layout p r where
  scene := S.scene.liftWith a f
  ok := ok
  line A t := a.gen.pt (S.line A t)
  weather := hw.along (r.trans_assoc ..) HEq.rfl

end OAI.NumberTheory.BSD.C02.Boreal

/-!
# Creating layout at ultralimit

To form a limiting layout we need tight representatives for
the generic temperatures. In each use case we have a limiting arrow
from an earlier layout, which supplies them.
-/

namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G Scene

lemma trans_into {E F : Frame} {ι : Type 1} {G : ι → Frame} (U : Ultrafilter ι)
    (r : Recode E F) (k : ∀ i, Recode F (G i)) :
    Ultra.into U (fun i => r.trans (k i)) = r.trans (Ultra.into U k) := by
  refine Recode.ext rfl (fun _ => HEq.rfl) ?_ ?_
  · intro A B
    exact heq_of_eq (Ultra.seq_total _ _).symm
  · exact heq_of_eq (Ultra.seq_total _ _).symm

open Ent Filter
open Transcendence.Schanuel.CAT UL

variable {s : Ent.Scale} {P : Type} {ν : P → ℝ} {F : Frame}
variable {p : Stage ν → Prop} {r : Recode (frame s) F} [ResetAPI]
variable {ι : Type 1} {U : Ultrafilter ι} [Free U]
variable {S : Layout p r} {T : ι → Layout p r}
variable {q : G.Patch U} {a : ∀ i, q i → Arrow S.scene (T i).scene}
variable {b : Arrow S.scene (Ultra.scene U (fun i => (T i).scene))}

variable (lim : Ultra.ALim q a b) (keep : ∀ i hi, Keeps S (T i) (a i hi))

include lim keep in
lemma temp_limit (A t) : Lim (fun i => (T i).line A t)
    (b.gen.pt (A := r A) (S.line A t)).val := by
  refine (lim.gen (A := r A) (S.center A t)).congr ?_
  filter_upwards [q.often] with i hi
  rw [Ultra.aGen, dite_eq_left hi]
  exact keep i hi A t

/-- Use a limiting arrow to make a limiting layout. -/
abbrev limitLayout (stable : BorealStable p) : Layout p r where
  scene := Ultra.scene U (fun i => (T i).scene)
  ok := stable.ultra U (fun i => (T i).ok)
  line A t := b.gen.pt (A := r A) (S.line A t)
  weather := by
    have h := Weather.of_climate (Climate.ultra U (fun i => (T i).weather.climate)
      (fun A t => b.gen.pt (A := r A) (S.line A t)) (temp_limit lim keep))
    exact h.along (trans_into U r (fun i => (T i).scene.r)) HEq.rfl

/-- The resulting layout works for every other limiting arrow. -/
lemma keeps_limit (stable : BorealStable p) {S' : Layout p r}
    {q' : G.Patch U} {a' : ∀ i, q' i → Arrow S'.scene (T i).scene}
    {b' : Arrow S'.scene (Ultra.scene U (fun i => (T i).scene))}
    (lim' : Ultra.ALim q' a' b') (keep' : ∀ i hi, Keeps S' (T i) (a' i hi)) :
    Keeps S' (limitLayout lim keep stable) b' :=
  fun A t => AR.Region.ext ((temp_limit lim' keep' A t).unique (temp_limit lim keep A t))

end OAI.NumberTheory.BSD.C02.Boreal

/-!
# Whitening over layouts

Retains a rich frame (for spectator extension) and witnessed height.
-/

namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G AR Scene
open Filter
open scoped Real

variable {P : Type} {ν : P → ℝ} {F : Frame}

variable [RescaleAPI.{1}] [ResetAPI]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

-- Proof copied from White.exists_white in HeckeWeil.G.Whiten,
-- retaining the limit fact.
open White in
private lemma white_limit (S : Scene ν F) :
    ∃ b : Arrow S (world S), Ultra.ALim (U := U) ⊤ (fun i _ => jump S i) b ∧ b.White := by
  obtain ⟨b, hb⟩ := Ultra.exists_arrow (U := U) ⊤ (fun i _ => jump S i) (by
    intro A x hx
    obtain ⟨_, l, -⟩ := target S x hx
    exact ⟨_, l⟩)
  refine ⟨b, hb, fun n => hb.sync (.of_forall fun _ _ => S.lift_sync _ n),
    Ultra.robust U (fun i => (node S i).st), ?_, ?_⟩
  · intro A x hx
    obtain ⟨y, ly, ny⟩ := target S x hx
    have e : b.gen.pt x = y := Region.ext ((hb.gen hx).unique ly)
    exact e.symm ▸ ny
  intro A k hk
  let m := fun i => N i / k
  have hm : ∀ᶠ i in U, m i * k = N i :=
    (dvd k hk).mono fun _ => Nat.div_mul_cancel
  let p : G.Patch U := ⟨_, hm⟩
  choose f hf using fun (i : I) (hi : p i) =>
    mul_powReg (S.st.X.scaled (√(N i))⁻¹) (S.r A) (n := m i) (k := k) (m := N i) hi
  obtain ⟨g, hg⟩ := Ultra.pow_assembly ((world S).r A) (reg S A m) k p f
  refine ⟨reg S A m, g, fun x hx => ?_⟩
  obtain ⟨y, ly, cy, ny⟩ := whiten S x hx k hk hm (tends_div k hk)
  have l := hb.gen hx
  rw [Ultra.aGen_top] at l
  refine ⟨y, cy, ny, hg l ly ?_⟩
  intro i hi
  change f i hi ▷ᵍ powPt (scalePt (√(N i))⁻¹ (powPt x (m i))) k =
    scalePt (√(N i))⁻¹ (powPt x (N i))
  rw [scalePt_pow, scalePt_pow, hf]

variable {s : Ent.Scale} {r : Recode (Ent.frame s) F} {p : Stage ν → Prop}

lemma bleach (stable : BorealStable p) (S : Layout p r) :
    ∃ (T : Layout p r) (a : Arrow S.scene T.scene),
      Keeps S T a ∧ a.White ∧ Dup.Rich T.scene.st.F ∧
      Witnessed T.scene.st.tests T.scene.st.h := by
  obtain ⟨a, lim, white⟩ := white_limit S.scene
  have ok (i) : p (White.node S.scene i).st := by
    have := White.pos i
    exact stable.scale S.ok (show 0 < (√(White.N i))⁻¹ by positivity)
  let W := fun i => S.advance (S.scene.st.replication (White.pos i))
    (S.scene.f.push _) (ok i) (S.weather.replication _)
  have k (i) : Keeps S (W i) (White.jump S.scene i) := fun _ _ => rfl
  exact ⟨limitLayout (S := S) (T := W) lim (fun i _ => k i) stable,
    a, fun _ _ => rfl, white,
    inferInstanceAs (Dup.Rich (Ultra.frame White.U (fun i => (White.node S.scene i).st.F))),
    Ultra.witnessed White.U (fun i => (White.node S.scene i).st)⟩

end OAI.NumberTheory.BSD.C02.Boreal

/-!
# Installing flips

We whiten first for richness, then use spectator extension and finally
replicate as in `OAI.NumberTheory.HeckeWeil.G.Install`.
-/

namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G AR Scene

variable {P : Type} {ν : P → ℝ} {F : Frame}
variable {s : Ent.Scale} {r : Recode (Ent.frame s) F} {p : Stage ν → Prop}

open Double in
private lemma install_of_factor [RescaleAPI.{1}] (stable : BorealStable p)
    (S : Layout p r) (n : ℕ)
    (hx : Factor S.scene.st.X) (hy : ∀ v, Factor (S.scene.st.Y v)) :
    ∃ (T : Layout p r) (a : Arrow S.scene T.scene),
      Keeps S T a ∧ a.Pres n ∧ a.Installs n := by
  -- As in Double.exists_installs_of_factor.
  let f := flips S.scene n
  refine ⟨S.advance (step _) f (stable.scale S.ok (by positivity)) S.weather.double,
    S.scene.liftArrowWith (step _) f, fun _ _ => rfl, ?_,
    installs S.scene n hx, fun v => installs S.scene n (hy v)⟩
  intro m hm
  apply S.scene.lift_sync_with
  funext A
  exact ite_eq_right hm.ne

variable [RescaleAPI.{1}] [ResetAPI]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

lemma install (stable : BorealStable p) (S : Layout p r) (n : ℕ) :
    ∃ (T : Layout p r) (a : Arrow S.scene T.scene),
      Keeps S T a ∧ a.Pres n ∧ a.Installs n := by
  obtain ⟨T, a, ha, white, rich, -⟩ := bleach stable S
  let w := spectator T.scene.st
  let V := T.advance w (T.scene.f.push _) (stable.dup T.ok) T.weather.spectator_step
  let b : Arrow T.scene V.scene := T.scene.liftArrow w
  have hb : Keeps T V b := fun _ _ => rfl
  obtain ⟨R, c, hc, pres, installs⟩ := install_of_factor stable V n
    (show Factor (Dup.web T.scene.st.X) from Dup.factor)
    (fun v => show Factor (Dup.web (T.scene.st.Y v)) from Dup.factor)
  have e : (a.trans b).Pres n :=
    fun m _ => (white.sync m).trans (T.scene.lift_sync w m)
  exact ⟨R, _, (ha.trans hb).trans hc, e.trans pres, installs.pre _⟩

end OAI.NumberTheory.BSD.C02.Boreal
