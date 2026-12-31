module

public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.FlagScore
public import OAI.NumberTheory.Langlands.BlochKato.HS.Chamber.Dither
import OAI.NumberTheory.Langlands.FlagSlice

/-!
# Chamber application

Finite-step `Box` image is covered by finitely many bounded pieces of
strict-chain chambers. Therefore the single-chain coordinate secant
estimate implies the general finite-step box estimate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Gallery

open Set

variable {L : Type} [CompleteLattice L]

-- Sup closure followed by inf closure (not conversely).
private def sandwich (s : Set L) := sInf '' powerset (sSup '' powerset s)

private lemma sandwich_fin {s : Set L} (hs : s.Finite) : (sandwich s).Finite :=
  (hs.powerset.image _).powerset.image _

private lemma sandwich_mem {s : Set L} {F : Score L} {I : Type} (g : I → L)
    (hg : ∀ i, g i ∈ s) (p : ℝ → I → Prop)
    (h : ∀ u, F.gt u = ⨆ i, ⨆ (_ : p u i), g i)
    (t) : F.ge t ∈ sandwich s := by
  refine ⟨F.gt '' Iio t, image_subset_iff.mpr (fun u _ => ?_), ?_⟩
  · refine ⟨g '' {i | p u i}, image_subset_iff.mpr (fun i _ => hg i), ?_⟩
    rw [sSup_image, h]
    rfl
  · rw [sInf_image, F.ge_eq_iInf_gt]
    rfl

variable [Ranked L] [CutOK L]

private lemma scale_mem {s : Set L} {x : Score2 L} (h : ∀ u, x.ge u ∈ s)
    (a t) : (x.scale a).ge t ∈ sandwich s :=
  sandwich_mem _ h _ (x.gt_map _ (fun _ _ h => mul_le_mul_of_nonneg_left h (le_max_right ..))) t

lemma boxFiniteCuts {n} (v : Box n (Score2 L)) (hv : ∀ a, (v a).FiniteStep) :
    ∃ s : Set L, s.Finite ∧ ∀ p, InCube p → ∀ t, (v.eval p).ge t ∈ s := by
  induction n with
  | zero =>
    exact ⟨_, hv Fin.elim0, fun _ _ t => by rw [Box.eval]; exact mem_range_self t⟩
  | succ n ih =>
    obtain ⟨u,fu,hu⟩ := ih (v.face false) (fun _ => hv _)
    obtain ⟨w,fw,hw⟩ := ih (v.face true) (fun _ => hv _)
    refine ⟨sandwich (image2 (· ⊓ ·) (sandwich u) (sandwich w)),
      sandwich_fin ((sandwich_fin fu).image2 _ (sandwich_fin fw)), ?_⟩
    intro p hp
    rw [Box.eval_succ, Score2.interp_eq _ _ (hp 0).1 (hp 0).2]
    let q (i : Fin n) := p i.succ
    let x := ((v.face false).eval q).scale (1 - p 0)
    let y := ((v.face true).eval q).scale (p 0)
    apply sandwich_mem _ _ _ (x.gt_add y)
    intro z
    have hq : InCube q := fun i => hp i.succ
    exact mem_image2_of_mem (scale_mem (hu q hq) _ _) (scale_mem (hw q hq) _ _)

open Classical in
def rnd (δ t : ℝ) (x : Score2 L) : Score2 L :=
  if hδ : 0 < δ then
    let F := x.map _ (Tri.rnd_mono hδ t)
    if h : F.L2 then ⟨F,h⟩ else x
  else x

variable {m : ℕ}

lemma metric (C : FlagChain L m) {x y} (hx : Antitone x) (hy : Antitone y) :
    dist (C.point x) (C.point y) ^ 2 = ∑ i, C.mass i * (x i - y i) ^ 2 := by
  exact C.dist_sq_point hx hy

abbrev StageChamber (L : Type) [CompleteLattice L] [Ranked L] [CutOK L] :=
  Chamber (rk (⊤ : L)) (rnd (L := L))

def chamber (C : FlagChain L m) : StageChamber L where
  m := m
  mass := C.mass
  mass_nonneg := C.mass_nonneg
  total := C.sum_mass
  point s := C.point s
  metric := metric C
  rnd {x δ} _ hδ t := by
    unfold rnd
    rw [dite_eq_left hδ]
    have he := C.map_point x _ (Tri.rnd_mono hδ t)
    dsimp only
    rw [dite_eq_left (show ((C.point x).map _ (Tri.rnd_mono hδ t)).L2 by
      rw [he]; exact Score2.l2 _)]
    exact Score2.toScore_injective he

private def atlas : Set (StageChamber L) :=
  {c | ∃ n, ∃ C : FlagChain L n, StrictMono C.cut ∧ chamber C = c}

private lemma ball_cover (C : FlagChain L m) (hc : StrictMono C.cut) (B : ℝ) :
    ∃ M, ∀ x : Score2 L, dist x 0 ^ 2 ≤ B → range x.ge ⊆ range C.cut →
      x ∈ (chamber C).ball M := by
  obtain ⟨M,hM⟩ := (finite_range (fun i => √(B / C.mass i))).bddAbove
  refine ⟨M, ?_⟩
  intro x hx hr
  obtain ⟨s,hs,e,_⟩ := C.exists_point hc hr
  have es := Score2.toScore_injective e
  refine ⟨s, ⟨hs,?_⟩, es⟩
  intro i
  refine le_trans (Real.le_sqrt_of_sq_le ?_) (hM (mem_range_self i))
  have hp : 0 < C.mass i := C.mass_pos.mpr (hc Fin.castSucc_lt_succ)
  have e0 : C.point (fun _ => 0) = 0 := Score2.toScore_injective (C.point_const 0)
  rw [← es, ← e0, metric C hs antitone_const] at hx
  simp only [sub_zero] at hx
  rw [sq_abs, le_div_iff₀ hp, mul_comm]
  refine le_trans ?_ hx
  exact Finset.single_le_sum (fun j _ => mul_nonneg (C.mass_nonneg j) (sq_nonneg _))
    (Finset.mem_univ i)

private lemma covered {k : Set (Score2 L)} (hk : IsCompact k)
    {s : Set L} (hs : s.Finite) (h : ∀ x ∈ k, range x.ge ⊆ s) :
    Chamber.Covered atlas k := by
  obtain ⟨B,hB⟩ := (hk.image ((continuous_id.dist continuous_const).pow
    2 : Continuous (fun x : Score2 L => dist x 0 ^ 2))).bddAbove
  let T := (fun x : Score2 L => range x.ge) '' k
  have hT : T.Finite := hs.powerset.subset (image_subset_iff.mpr h)
  let := hT.fintype
  have aux (t : T) : ∃ a : StageChamber L × ℝ, a.1 ∈ atlas ∧
      ∀ x ∈ k, range x.ge = t.1 → x ∈ a.1.ball a.2 := by
    obtain ⟨x,hx,ex⟩ := t.property
    have fx : x.FiniteStep := hs.subset (h x hx)
    obtain ⟨n,C,_,hc,_,_,e⟩ := fx.exists_point
    obtain ⟨M,hM⟩ := ball_cover C hc B
    refine ⟨(chamber C,M), ⟨n,C,hc,rfl⟩, fun y hy ey => ?_⟩
    exact hM y (hB ⟨_,hy,rfl⟩) ((e.trans ex).trans ey.symm).ge
  choose a ha ca using aux
  refine ⟨range a, finite_range _, ?_, ?_⟩
  · rintro _ ⟨t,rfl⟩; exact ha t
  intro x hx
  let t : T := ⟨range x.ge, x,hx,rfl⟩
  exact ⟨a t, mem_range_self t, ca t x hx rfl⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Bound (W : Score2 L → H) (B : ℝ → Score2 L → ℝ) : Prop :=
  ∀ m, ∀ C : FlagChain L m, StrictMono C.cut → (chamber C).Secant W B

/-- Single-chain coordinate secants suffice. -/
lemma energy {W : Score2 L → H} (hW : Continuous W)
    {B : ℝ → Score2 L → ℝ} (hB : Continuous (Function.uncurry B))
    (h : Bound W B)
    {S : Score2 L → ℝ → Prop} (hS : ∀ x e, S x e → B 0 x ≤ 2*e) :
    BoxEnergy {x | x.FiniteStep} W S := by
  intro n v A r e c hv hA hr hd hs hc hf
  obtain ⟨ε,he,ht⟩ := hs
  obtain ⟨s,fs,hs⟩ := boxFiniteCuts v hv
  apply Chamber.width_bound (A := atlas) hW hB _ _ v.continuous_eval _ _ hr _ A hA c hc hf
  · rintro _ ⟨m,C,hc,rfl⟩; exact h m C hc
  · apply covered ((compact_cube n).image v.continuous_eval) fs
    rintro _ ⟨p,hp,rfl⟩
    exact range_subset_iff.mpr (hs p hp)
  · intro p hp
    exact hS _ e (ht p hp _ (by simpa))
  · intro i p t t' _ _
    rw [Real.dist_eq, mul_comm]
    exact hd.dist_update_le p i t t'

end OAI.NumberTheory.Langlands.BlochKato.HS.Gallery
