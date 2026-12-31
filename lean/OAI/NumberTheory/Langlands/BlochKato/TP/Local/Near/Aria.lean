module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Hom.Double
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Forum
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Duet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.GleamCap
import OAI.NumberTheory.Langlands.BlochKato.TP.PackingRank

/-!
# Aria and duet quotients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open Function Tower
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]
variable {S : Stage K} {T : Finset ℕ} {x y z : ℕ}
variable {c d : Paint K} {C : Set (Paint K)} {t : ℝ}
local notation:max "τ" x:arg => timer p (tack K x)
variable {L : List (ℝ →+o Paint K)}
local notation:max "X" => S.spools.warp p
local notation:max "F" m:arg => Warp.F (S.spools.warp p) m
local notation:max "Σ₀" M:arg => LiftChain.cycles M 0
variable (g : Gleam p (S.spools.warp p) (tack K)) {r s : Light p}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0

def aria (x C d) := LiftChain.sectionsAct _ (g.capOne x C d)

lemma aria_f (x C d r m) : (aria g x C d r).f m = solo (g.clock m) x C d r := rfl

def pitch (plan : Plan (τ x) (τ y) L) (d : Paint K) :=
  LiftChain.sectionsAct _ (g.capAct x (K := ∅) (S := L) (d := d) (fun _ => plan.seen))

variable (plan : Plan (timer p (tack K x)) (timer p (tack K y)) L)

lemma pitch_f (d r m) : (pitch g plan d r).f m =
    (score (g.clock m) plan d).x r := rfl

lemma beat (d r s) : Commute (pitch g plan d r) (pitch g plan.flip d s) :=
  (g.commute_capAct ..).map (LiftChain.cyclesRing _ 0)

def rest (d r s) :=
  (pitch g plan d r).pairQuot (pitch g plan.flip d s)

lemma rest_zero (d r s m v) : (rest g plan d r s).f m v = 0 ↔
    v ∈ (score (g.clock m) plan d).hole r s :=
  Hom.pairQuot_zero ..

namespace Forum
variable (w : Forum S)
include w


lemma aria_mono (hc : Stem x T C) (rn : ∀ v, Light.red r v ≠ 0) (m) :
    Injective ((aria g x C d r).f m) :=
  (hc.front (w.weave _)).mono ((g.clock m).speed x) (w.dust _) rn

lemma song (hc : Stem x T C) (f : Float S T d) (rn : ∀ v, Light.red r v ≠ 0) :
    Lucid p (aria g x C d r).coker :=
  let h := w.unary (p := p) hc f
  ⟨Hom.coker_flat _ h.flat h.flat (w.aria_mono g hc rn),h.stone.coker h.stone _⟩

lemma pitch_mono (ne : x ≠ y) (rn : ∀ v, Light.red r v ≠ 0) (m) :
    Injective ((pitch g plan d r).f m) :=
  (((w.weave m).twin ne).front plan).mono ((g.clock m).speed x) (w.dust _) rn

lemma score_reg (ne : x ≠ y) (rf : Light.Fast r t) (sn : ∀ v, Light.red s v ≠ 0) (m) :
    let A := score (g.clock m) plan d
    ∀ v, A.y s v ∈ LinearMap.range (A.x r) → v ∈ LinearMap.range (A.x r) :=
  ((w.weave m).twin ne).regular _ plan (w.dust _) rf sn


lemma couple (ne : x ≠ y) (f : Float S {x,y} d)
    (rf : Light.Fast r t) (sn : ∀ v, Light.red s v ≠ 0) :
    Lucid p ((pitch g plan d r).double (pitch g plan.flip d s)) :=
  let h := w.mix ne plan f
  ⟨Hom.double_flat _ _ (beat ..) h.flat (w.pitch_mono g plan ne rf.ne)
      (w.score_reg g plan ne rf sn),
    (h.stone.prod h.stone).coker h.stone _⟩

lemma song_fin (hc : Stem x T C) (rf : Light.Fast r t) (m) :
    S.E.length ((aria g x C d r).coker.X m) ≠ ⊤ := by
  have ha : 0 ≤ m*t := mul_nonneg (Nat.cast_nonneg _) rf.nonneg
  refine ne_top_of_le_ne_top (w.fin (hc.full_timer ha) d m)
    (S.E.length_le_target (Γ ((F m).capEval [τ x] C d _ ha)) _
      ?_ ((aria g x C d r).quot_surjective m))
  intro v hv
  rw [Hom.quot_exact]
  exact (hc.front (w.weave m)).fast ((g.clock m).speed x) (w.dust _) rf (head_zero ha hv)


omit w in
private lemma clears (rf : Light.Fast r t) (m I) : Clears m (m*t) r I :=
  ⟨rf.ne, fun x _ => mul_le_mul_of_nonneg_left (rf.le x) (Nat.cast_nonneg m)⟩

lemma couple_fin (ne : x ≠ y) (f : Float S {x,y} d)
    (rf : Light.Fast r t) {u} (sf : Light.Fast s u) (m : ℕ) :
    S.E.length (((pitch g plan d r).double (pitch g plan.flip d s)).X m) ≠ ⊤ := by
  have ha : 0 ≤ m*t := mul_nonneg (Nat.cast_nonneg _) rf.nonneg
  have hb : 0 ≤ m*u := mul_nonneg (Nat.cast_nonneg _) sf.nonneg
  have leaf := Leaf.second (K := K) (p := p) ne hb
  have W := w.weave (p := p) m
  have twn := W.twin (p := p) ne
  refine ne_top_of_le_ne_top (w.fin ((Stem.leaf_one leaf).full_timer ha) d m)
    (S.E.length_le_target
      (Γ ((F m).capEval [τ x] _ d _ ha) ∘ₗ Γ ((twn.pay hb).edge plan).map)
      ((rest g plan d r s).f m) ?_ (Hom.pairQuot_surjective _ _ _))
  intro v hv
  rw [rest_zero]
  let lp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have vx := twn.upper (g.clock m) plan (w.dust _) ha hb
    (W.van ne plan (f.sub leaf.inside))
    (clears rf m (Cell.full lp)) (clears sf m (Cell.full lp)) v hv
  rw [Duo.mask_full] at vx
  exact vx

end Forum

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
