module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Tremolo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Anchorage


@[expose] public section
noncomputable section
set_option maxHeartbeats 90000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
namespace BSD.P4.Basin

open Landing Soundings Rec Local
open P2 P3.Paired Sound Shore Depth Log Keel _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {B : Basin} (g : B.Gravel) (Y : Primary) (p : Nat.Primes)
    (d : ℤ → ℝ)

local notation "X" => B.pair Y
local notation "μ" => g.lane Y p
local notation "τ" => g.raft Y p d
local notation "K" => keel B.R p
local notation "L" => B.refrain Y
local notation "σ" => B.song Y
local notation "M" => Song.motif (B.song Y)
local notation "R" => ridge (B.refrain Y)

variable (B) in
/-- Hypotheses on which we condition the price estimates.
Poly bounds on the baselines; a sounding for the rays. -/
def Maestro : Prop := Poly bill d ∧
  ∃ s : Soundings, ∀ j b i, s.Stream (B.aim Y j b i) (b.idx i) (j.dst i)

namespace Gravel

local notation "α" => B.Maestro Y d

lemma lane_concert : Concert (L).pilot μ d Y.height α :=
  ⟨(B.chorus Y).fair, fun _ => resonant_lane .., And.left⟩

variable (j : Ray) (b : Rest)

def chair (i : ℤ) : (B.dest Y j i).Mobile p :=
  match j with
  | .spot => g.pier Y p (tier Y) i
  | .fresh => μ i
  | .echo => μ (i-1)

lemma chair_resonant (i : ℤ) :
    Resonant (B.destPilot Y j i) (g.chair Y p j i) Y.height := by
  cases j
  · exact resonant_pier g Y p (tier Y) i
  · exact resonant_lane g Y p i
  · exact resonant_lane ..

private lemma row_poly {f} (h : Poly bill f) : Poly bill (fun i => f (b.idx i)) := by
  cases b
  · exact (h.comp (·-1)).mono (poly_minus 1)
  · exact h

lemma chair_call :
    ∃ z, Call p z α (B.aim Y j b) (fun i => d (b.idx i)) ∧
      Concert (B.destPilot Y j) (g.chair Y p j) z Y.height α := by
  obtain ⟨z,c,poly⟩ := can_call (B.aim Y j b) (fun i => d (b.idx i)) (fill:=α)
    ((B.chorus Y).aim j b) p (by
      rintro ⟨h,s,v⟩
      refine ⟨row_poly b h,_,_, row_poly b (s.poly p),
        show Poly bill (fun i => s.β p (j.dst i)) from ?_, fun i => v j b i p⟩
      cases j
      · exact s.poly p
      · exact s.poly p
      · exact ((s.poly p).comp (·-1)).mono (poly_minus 1))
  exact ⟨_,c,⟨(B.chorus Y).dest j, g.chair_resonant Y p j, poly⟩⟩

local notation "D" => Slots.term (Stack.slot R r₀.a)

lemma lo : r₀.ν - T₀ ≤ r₀.ell := by radii₀

variable (B) in
def pipe (i : ℤ) : crystals (B.dest Y j) (r₀.ν - T₀) r₀.ell i ⟶ (D) i :=
  ((σ).chord.post j i).raiseStrong (((σ).chord.cost j).potent i)

def alcove : (K).Tune (fun i => (τ).slot.lane (b.idx i)) D :=
  fun i => ((g.chair_call Y p d j b).choose_spec.1.shout (B.destPilot Y j)
    (g.chair Y p j) (fun i => μ (b.idx i)) lo i).post ((K).rev.map (pipe B Y j i))

def antiphon : (K).Tune (fun i => (τ).slot.lane (b.idx i)) D :=
  fun i => ∑ j, g.alcove Y p d j b i

def low : (K).Tune (τ).slot.term D :=
  Keel.chorus _ (g.antiphon Y p d)

variable {q : ℕ} {s : ℝ}

def pomp (h : r₀.a ≤ s) : (K).Tune (τ).slot.term ((R).slot s).term :=
  fun i => ((g.low Y p d i).post ((K).rev.map ((R).slide r₀.a s i))) + valt τ L h i

lemma melodic_low (hi : r₀.ell ≤ grid p q) :
    (K).Melodic (q+1) Y.height α (g.low Y p d) := by
  refine melodic_chorus _ _ (fun b => Melodic.sum (fun j => ?_))
  let a := (g.chair_call Y p d j b).choose_spec
  exact (a.1.melodic _ (fun i => μ (b.idx i)) a.2 lo (by radii₀) hi).post
    (f:=pipe B Y j) ((obeys B.R p).safe_charge ((σ).chord.cost j))

variable (B) in
lemma weighs : (K).Weighs ((M).reactor.raiseStrong (M).potent) :=
  (obeys B.R p).weighs (M).annotated (M).potent

lemma melodic_valt {w : ℝ} (hw : r₀.a ≤ w) (h : w ≤ s) (hi : s ≤ grid p q) :
    (K).Melodic q Y.height α (valt τ L h) :=
  (melodic_alpine L (g.lane_concert Y p d) h (by radii₀) hi).duet _ _ ((weighs B Y p).sober s)

lemma melodic_pomp (h : r₀.a ≤ s) (lo : r₀.ell ≤ grid p q) (hi : s ≤ grid p (q+1)) :
    (K).Melodic (q+1) Y.height α (g.pomp Y p d h) :=
  ((g.melodic_low Y p d lo).post ((weighs B Y p).slide ..)).add
    (g.melodic_valt Y p d le_rfl h hi)

private lemma lash_sum {p : Nat.Primes} {G : P2.Realization} {H : G.sat.RAb}
    {A : Slot p H} {z y : Knots G p}
    {w : ℝ} {c : z.A ⟶ (A.U w 0 : G.sat.RAb)}
    {f : Ray → (z.weak ⟶ y.weak)}
    {x : Ray → Ripple A y.A}
    (hc : ∀ j, z.Lash y (f j) (c ≫ (x j).app w))
    {a : z.weak ⟶ y.weak} (ha : a = ∑ j, f j) :
    z.Lash y a (c ≫ (∑ j, x j).app w) := by
  rw [ha, Ripple.sum_app, Preadditive.comp_sum]
  exact Knot.Lash.sum _ hc

variable {v : Rec.Profile} (ok : ∀ i, v i (.finite p) ≤ -d i)
    (u : ℝ) (i : ℤ)

lemma lash_alcove :
    ((pages p X u v).lane (b.idx i)).Lash ((K).top ((D) i))
      (shot (B.aim Y j b i) (B.destPilot Y j i) sounder u (v _) ≫ (σ).chord.post j i)
      (character τ ok u (b.idx i) ≫ (g.alcove Y p d j b i).app u) :=
  (((g.chair_call Y p d j b).choose_spec.1.lash (B.destPilot Y j)
    (g.chair Y p j) (fun i => μ (b.idx i)) lo i u (v _) (ok (b.idx i))).comp
    ((K).top_map (pipe B Y j i))).congr rfl (assoc ..)

lemma lash_antiphon :
    ((pages p X u v).lane (b.idx i)).Lash ((K).top ((D) i))
      ((Rec.waves _ _ _).feed b i ≫ (M).F u v r₀.a i)
      (character τ ok u (b.idx i) ≫ (g.antiphon Y p d b i).app u) :=
  lash_sum (fun j => g.lash_alcove Y p d j b ok u i) ((σ).feed_low u v i b)

lemma lash_low :
    ((pages p X u v).term i).Lash ((K).top ((D) i))
      ((M).F u v r₀.a i)
      ((τ).cord ok u i ≫ (g.low Y p d i).app u) :=
  lash_chorus (pages p X u v) (character τ ok u) i (fun b => g.lash_antiphon Y p d b ok u i)

/-- Arithmetic compact residue map. -/
def chant (s : ℝ) (h : r₀.a ≤ s) : Tremolo τ M s where
  tune := g.pomp Y p d h
  wash i := by
    obtain ⟨q,hq⟩ := grid_cofinal p (max r₀.ell s)
    exact (g.melodic_pomp Y p d h ((le_max_left ..).trans hq)
      ((le_max_right ..).trans (hq.trans ((grid_strictMono p).monotone (Nat.le_succ q))))).wash i
  lash {v} ok u i := by
    erw [(M).F_expand u v le_rfl h i, ← forget_slide, pomp,
      Ripple.add_app, Ripple.post_app, Preadditive.comp_add _ _ _ ((τ).cord ok u i),
      ← assoc ((τ).cord ok u i)]
    exact ((g.lash_low ..).comp ((K).top_map _)).add (lash_valt ..)

lemma chant_melodic (h : r₀.a ≤ s) (lo : r₀.ell ≤ grid p q) (hi : s ≤ grid p (q+1)) :
    (K).Melodic (q+1) Y.height α (g.chant Y p d s h).tune :=
  g.melodic_pomp Y p d h lo hi

lemma chant_crest {w : ℝ} (hw : r₀.a ≤ w) (h : w ≤ s) (i : ℤ) :
    ((g.chant Y p d s (hw.trans h)).tune i).post ((K).rev.map (crest R w s i)) =
      valt τ L h i := by
  obtain ⟨q,hq⟩ := grid_cofinal p s
  exact Tremolo.crest_eq _ hw h i ((g.melodic_valt Y p d hw h hq).wash i)

end Gravel
end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
