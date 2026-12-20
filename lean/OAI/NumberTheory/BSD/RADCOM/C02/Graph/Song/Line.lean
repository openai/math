module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Song.Page
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Song.Format
public import OAI.NumberTheory.HeckeWeil.AR.Solar

/-! # Readout in common apartments -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Graph.Song

open Print Printer Stamp OAI.NumberTheory.HeckeWeil AR G T Filter
open scoped Classical Topology BigOperators

variable {K L τ : Type} [Field K] [Field L] [CharZero L]

section

variable {ι : Type 1} [Nonempty ι] {S : Setup L ι} {D : Decor τ}
  {F : Printer S D} [F.Works] {σ : K →+* L} {C : ι → Cost K}
  {A : Rows ι} [∀ i, DecidableEq (A i)]
  {x y : Strip K A} {t : ℝ}
  [DisplAPI.{1}]

lemma ToneAt.length (p : ToneAt C t x) (h : Studio F σ C) :
    Tendsto (fun i => 𝔼 j, (x i).wt j) S.u (𝓝 (len (x.pt F σ))) := by
  have a := (p.laws h).displ bdd_zero (p.bdd S) _ continuous_id'
  rw [p.pt_zero h,displ_mean] at a
  simpa using! a

lemma ToneAt.join (p : ToneAt C t x) (q : ToneAt C t y) (h : Studio F σ C) :
    Tendsto (fun i => (C i).joinVol (x i) (y i) / Fintype.card (A i)) S.u
      (𝓝 (len (x.pt F σ ⊔ y.pt F σ))) := by
  let chart i := (C i).chart (x i) (y i)
  let z : Strip K A := ⟨fun i => (chart i).z⟩
  let b : Rot.Levels A := fun i => (chart i).b
  have laws := h.lattice z t (fun i => (chart i).mat_bound (p i))
    (fun i => (chart i).inv_bound (p i))
  have bb : Rot.Bdd S b :=
    ⟨_,.of_forall fun i => (chart i).b_bound (p i) (q i)⟩
  have we : z.page.wt = x.page.wt := funext fun i => (chart i).wt
  have e : x.pt F σ = (z.rot σ).pt F x.page.wt := by
    rw [← we]
    exact h.eq_pt (y := z) (.of_forall fun i => (chart i).first)
  have f : y.pt F σ = (z.rot σ).pt F b :=
    h.eq_pt (y := z.set b) (.of_forall fun i => (chart i).second)
  have a := laws.displ (p.bdd S) bb (fun r => max (r - 0) 0) (by fun_prop)
  rw [← e,← f, ← strike,displ_call,call_zero] at a
  have j := (p.length h).add a
  rw [gap_eq_sup,add_sub_cancel,sup_comm] at j
  apply j.congr
  intro i
  rw [Cost.joinVol,(chart i).sup_vol (p i),← Finset.expect_add_distrib,
    Finset.expect_eq_sum_div_card,Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ + max (b i k - (x i).wt k - 0) 0 = max _ (b i k)
  rw [sub_zero,add_max,add_zero,add_sub_cancel,max_comm]

end

open CT

variable {S : Setup L Coord} {D : Decor τ} {I : Slots} {n : ℕ}

namespace Format

variable (P : Format)

def strip (c : Code K I n) (t : ℝ) : Strip K (input (P.page I n)) :=
  ⟨fun i => P.leaf c i.toY t⟩

abbrev pt (F : Printer S D) (σ : K →+* L) (c : Code K I n) (t : ℝ) :=
  (P.strip c t).pt F σ

lemma page_wt (c : Code K I n) (t : ℝ) (i j) :
    (P.strip c t).page.wt i j = if c.src j.1 then -t else 0 := rfl

lemma swap_time (F : Printer S D) (σ : K →+* L) (c : Code K I n) (t u : ℝ) :
    ((P.strip c t).rot σ).pt F (P.strip c u).page.wt = P.pt F σ c u := by
  rfl

lemma based (c : Code K I n) (C : Coord → Cost K) {t : ℝ} (ht : 0 ≤ t) :
    ToneAt C t (P.strip c t) :=
  fun _ => pull_based _ _ _ _ ht

lemma partner (F : Printer S D) [F.Works] (σ : K →+* L) (c : Code K I n) (t : ℝ) :
    F.deck _ ((P.spin c).act σ t) = (P.strip c t).partner F σ := by
  let x := P.strip c t
  let q : Page K (input (P.page I n)) := ⟨fun i => (x i).inv.transpose, -x.page.wt⟩
  symm
  refine F.deck_iso (q.near σ S.u) (.of_forall fun i =>
    ⟨.refl _, ⟨fun _ _ _ => Iff.rfl, fun j => ?_, fun j k => ?_⟩⟩)
  · change -(if c.src j.1 then -t else 0) = t * (if c.src j.1 then 1 else 0)
    split <;> simp
  · change σ ((P.leaf c i.toY t).inv.transpose j k) = σ ((P.spin c).mat _ j k)
    rw [P.spin_mat c _ t]

lemma mean (c : Code K I n) (s t : ℝ) (i : Coord) (f : ℝ → ℝ) :
    (𝔼 j, f ((P.strip c t).page.wt i j - (P.strip c s).page.wt i j)) =
      c.mass * (f (s - t) - f 0) + f 0 := by
  have e (j) :
      f ((P.strip c t).page.wt i j - (P.strip c s).page.wt i j) =
      (if P.src c i.toY j then 1 else 0) * (f (s-t) - f 0) + f 0 := by
    rw [page_wt,page_wt]
    unfold src
    split <;> simp [add_comm _ s, sub_eq_add_neg]
  simp_rw [e]
  rw [Finset.expect_eq_sum_div_card,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_boole,
    ← Fintype.card_subtype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,P.src_count]
  field_simp

end Format

open OAI.NumberTheory.RankCircuits MeasureTheory

/-- Studio aligned with physical scales. -/
structure Ready (P : Format) (F : Printer S D) (σ : K →+* L)
    (v : FinPlace K) {ρ : ℝ} (hρ : 0 < ρ) : Prop where
  u : S.u = ui
  studio : Studio F σ (P.cost v hρ)

namespace Ready

variable {P : Format} {F : Printer S D} [F.Works] {σ : K →+* L}
  {v : FinPlace K} {ρ : ℝ} {hρ : 0 < ρ}

lemma shows (h : Ready P F σ v hρ) (c : Code K I n) {t} (ht : 0 ≤ t) :
    (P.strip c t).page.Shows F σ (P.pt F σ c t) :=
  ⟨(P.based c _ ht).lit h.studio,rfl⟩

lemma range (h : Ready P F σ v hρ) (c : Code K I n) {t} (ht : 0 ≤ t) :
    anchor (-t) ≤ P.pt F σ c t ∧ P.pt F σ c t ≤ 0 :=
  (P.based c _ ht).range h.studio

lemma zero (h : Ready P F σ v hρ) (c : Code K I n) : P.pt F σ c 0 = 0 := by
  obtain ⟨l,r⟩ := h.range c le_rfl
  exact le_antisymm r (by simpa using l)

omit [F.Works] in
lemma distribution (h : Ready P F σ v hρ) (c : Code K I n)
    {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ r, f r ∂(displ (P.pt F σ c s) (P.pt F σ c t)) =
      c.mass * (f (s - t) - f 0) + f 0 := by
  have p := P.based c (P.cost v hρ) hs
  have q := P.based c (P.cost v hρ) ht
  have a := (p.laws h.studio).displ (p.bdd S) (q.bdd S) f hf
  simp only [P.swap_time,P.mean] at a
  exact tendsto_nhds_unique a tendsto_const_nhds

lemma spec (h : Ready P F σ v hρ) {c c' : Code K I n} {d t}
    (g : Code.Close (fun x => ‖v.2 x‖) d c c') (ht : 0 < t) (hd : P.r * t < d) :
    P.pt F σ c (ρ*t) = P.pt F σ c' (ρ*t) := by
  apply h.studio.eq_pt
  rw [h.u]
  exact P.leaf_same v hρ g ht hd

variable [DisplAPI.{1}]

omit [F.Works] in
lemma dist_sq (h : Ready P F σ v hρ) (c : Code K I n)
    {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (P.pt F σ c s) (P.pt F σ c t)^2 = c.mass * (s-t)^2 := by
  rw [← displ_second (AllTight.tight _) (AllTight.tight _),
    h.distribution c hs ht (fun r => r^2) (by fun_prop)]
  simp

omit [F.Works] in
lemma ray (h : Ready P F σ v hρ) (c : Code K I n) : IsRay (P.pt F σ c) := by
  intro s t hs ht
  rw [← sq_eq_sq₀ dist_nonneg (by positivity),h.dist_sq c hs ht,mul_pow,sq_abs,
    h.dist_sq c le_rfl zero_le_one]
  ring

lemma shape (h : Ready P F σ v hρ) (c : Code K I n) {t} (ht : 0 ≤ t) :
    size (P.pt F σ c t)^2 = -t * len (P.pt F σ c t) := by
  have l := h.distribution c le_rfl ht (fun r => r) continuous_id'
  rw [displ_mean,h.zero,len_zero,sub_zero] at l
  rw [l,← dist_origin_left, ← h.zero c, h.dist_sq c le_rfl ht]
  ring

omit [DisplAPI.{1}] in
lemma strike (h : Ready P F σ v hρ) (c : Code K I n) (r : ℝ) :
    strike (displ (P.pt F σ c 1) 0) r =
      c.mass * (max (1-r) 0 - max (-r) 0) + max (-r) 0 := by
  simpa [AR.strike,h.zero] using
    h.distribution c zero_le_one le_rfl (fun s => max (s-r) 0) (by fun_prop)

lemma rank [NumberField K] (h : Ready P F σ v hρ) (c c' : Code K I n)
    {x t : ℝ} (hx : Tendsto (c.overlap c') P.filter (𝓝 x)) (ht : 0 < t) :
    |ρ⁻¹ * len (P.pt F σ c (ρ*t) ⊔ P.pt F σ c' (ρ*t)) + t * x| ≤ P.allowance c c' := by
  apply P.rank c v hρ c' ht hx
  have g := (mul_pos hρ ht).le
  have a := (P.based c _ g).join (P.based c' _ g) h.studio
  rwa [h.u] at a

end Ready
end OAI.NumberTheory.BSD.RADCOM.Graph.Song
