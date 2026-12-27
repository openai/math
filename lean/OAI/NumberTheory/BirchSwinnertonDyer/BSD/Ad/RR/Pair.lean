module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Seed

/-! # Paired test

Use common frames on a much larger disk enclosing both holes.
The seed model has unit transmission in local coordinates.
Seam errors are exponentially small.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open Laurent Note
open Real (exp)
variable {p : Gauge X} {x y : X} {f g : X → ℂ} {z w : ℂ}
variable {ι : Type} {H : Config X ι}


variable {R S r : ℝ} {a b : ℂ}

structure Zoom (q : Vessel p R) (a : ℂ) (r : ℝ) (u : Vessel p S) : Prop where
  frame : u.r = q.r
  chart : (u.c : ℂ → X) =ᶠ[𝓝 0] q.c ∘ zoom a r

namespace Zoom
variable {q : Vessel p R} {u : Vessel p S}

lemma read (h : Zoom q a r u) (f : X → ℂ) :
    u.read f =ᶠ[𝓝 0] q.read f ∘ zoom a r := by
  filter_upwards [h.chart] with z hz
  change f (u.c z) / u.r (u.c z) = _
  rw [h.frame,hz]
  rfl

lemma center (h : Zoom q a r u) : u.c 0 = q.c a := by simpa using h.chart.eq_of_nhds

end Zoom

namespace Seed

variable (s : Seed a b) {N : ℕ}

def sendSection (q : Vessel p R) (m : ℕ) :=
  p.stamp (q.c a) (q.model (s.model m))

lemma fits (q : Vessel p R) (ha : ‖a‖ ≤ R) (m : ℕ) :
    q.Fits (s.sendSection q m) (s.model m) :=
  q.fits_one ha ((q.fits_local ha).mp (p.stamp_here (q.model_mer ha (s.depth m).mer)))
    (fun _ => p.stamp_away (q.model_mer ha (s.depth m).mer))
    (fun _ _ hw => (holAt_complex.mpr (s.hol m hw)).depth)

lemma expand {q : Vessel p R} {u : Vessel p S}
    (hr : 0 < r) (ha : ‖a‖ ≤ R) (h0 : ‖(0:ℂ)‖ ≤ S) (h : Zoom q a r u) (m : Fin N) :
    s.sendSection q m = ∑ k : Fin (2*N), s.send r m k • u.mode 0 (minus k) := by
  let f := q.model (s.model m)
  have he := ét_zoom a hr 0
  have ht : Tendsto (zoom a r) (𝓝[≠] 0) (𝓝[≠] a) := by simpa using he.tendstoNE
  have e : u.look 0 f =ᶠ[𝓝[≠] 0] s.model m ∘ zoom a r := by
    rw [u.look_zero]
    exact ((h.read f).filter_mono nhdsWithin_le_nhds).trans ((q.read_model _ ha).comp_tendsto ht)
  have hf : Starts (-((2*N:ℕ):ℤ)) (u.look 0 f) := by
    refine Starts.congr (he.starts.mp ?_) e.symm
    rw [zoom_zero]
    exact (s.depth m).weaken (by omega)
  change p.stamp (q.c a) f = _
  rw [← h.center, u.stamp_neg h0 hf]
  simp only [Vessel.tap_coeff, coeff_congr _ e, send]

lemma through_eq (g : Rig p H) {q q' : Vessel p R} {i j : ι} (hne : i ≠ j)
    (hr : 0 < r) (ha : ‖a‖ ≤ R)
    (h : Zoom q a r (g.v j)) (h' : Zoom q' b r (g.v i))
    (n m : Fin N) :
    through (L:=2*N) (M:=2*N) (fun k => s.hear r n k) g.graph i j (fun k => s.send r m k) =
      coeff n (s.rx (q'.read (s.sendSection q m))) := by
  have hx : (g.v i).c 0 ≠ q.c a := by rw [← h.center]; exact g.center_injective.ne hne
  have hf : Starts 0 ((g.v i).read (s.sendSection q m)) :=
    depth_complex.mp (((g.v i).regular g.zero).mpr
      (p.stamp_away (q.model_mer ha (s.depth m).mer) hx))
  rw [← s.relay hr (h'.read _) n, s.hear_sum hr hf (by omega : n.val < 2*N),
    s.expand hr ha g.zero h m]
  simp [through, Rig.graph, Rig.col, Vessel.tap_coeff,mul_comm]

lemma pairs [CompactSpace X] {κ : Type} [Finite κ]
    (g : Rig p H) (v : κ → Vessel p R)
    (hd : Pairwise fun i j => Disjoint (v i).disk (v j).disk)
    (hR : 2 ≤ R) (hs : s.seam < R) (hr : 0 < r) (hr' : r ≤ 1) {C : ℝ} (hc : s.cost ≤ C)
    {src tgt : κ → ι}
    (hsrc : ∀ j, Zoom (v j) a r (g.v (src j)))
    (htgt : ∀ i, Zoom (v i) b r (g.v (tgt i)))
    (hne : ∀ i j, tgt i ≠ src j) :
    Pairs g.graph src tgt (C * (1-Real.log r)) := by
  obtain ⟨B,hB⟩ := (jump_all v hd hs).exists
  obtain ⟨K,hK,hK',hK''⟩ := ((eventually_ge_atTop (3:ℝ)).and ((eventually_ge_atTop r⁻¹).and
    (eventually_ge_atTop (3*B)))).exists
  refine ⟨K,fun N => ⟨fun _ n k => s.hear r n k, fun _ m k => s.send r m k,
    fun _ n k => (s.hear_bound hr hr' hc n k).trans (by gcongr),
    fun _ m k => (s.send_bound hr hr' hc m k).trans (by gcongr),
    fun i n j m => ?_⟩⟩
  have ha := s.ha.trans (show 1 ≤ R by linarith)
  have h := s.rx_bound hR (hB j i _ _ _ (s.fits _ ha m) (s.collar R m)) n
  rw [s.through_eq g (hne i j) hr ha (hsrc j) (htgt i)]
  refine le_trans (b:=3*(B*exp (-m.val))) ?_ (by rw [← mul_assoc]; gcongr)
  by_cases e : i=j <;> simpa [e,s.rx_direct,Fin.val_inj] using h

end Seed

section

variable [CompactSpace X] [ConnectedSpace X] [GoodMetric X]
  {κ : Type} [Fintype κ] [Nonempty κ]

lemma twins_pairs (s : Seed 0 1) (t : Seed 1 0)
    (hR : 4 ≤ R) (hs : s.seam < R) (ht : t.seam < R)
    {C : ℝ} (hcs : s.cost ≤ C) (hct : t.cost ≤ C)
    {H : Config X (κ ⊕ κ)} (he : Twins R r H) :
    ∃ g, Portable H g ∧ Pairs g Sum.inl Sum.inr (C*(1-Real.log r)) ∧
      Pairs g Sum.inr Sum.inl (C*(1-Real.log r)) := by
  obtain ⟨hr,hr',c,hc,hd,h₀,h₁⟩ := he
  obtain ⟨p,hp⟩ := coast_gauge H
  choose f hf using fun i => p.chart_frame (c i)
  have cd i {z} (hz : ‖z‖ ≤ R) := hc i (mem_closedBall_zero_iff.mpr hz)
  let v i : Vessel p R := ⟨c i,f i,cd i,fun hz => hf i _ ((c i).map_source (cd i hz))⟩
  let i : κ ⊕ κ → κ := Sum.elim id id
  let a : κ ⊕ κ → ℂ := Sum.elim 0 1
  have e j z (hz : ‖z‖ ≤ 1) : (H.hole j).map z = c (i j) (zoom (a j) r z) := by
    cases j with
    | inl j => simpa [zoom,i,a] using h₀ j z hz
    | inr j => exact h₁ j z hz
  have hf' j x (hx : x ∈ (H.hole j).disk) : Sharp x (p.d x) (f (i j)) := by
    obtain ⟨z,hz,rfl⟩ := hx
    have hz := mem_closedBall_zero_iff.mp hz
    rw [e j z hz]
    refine (v (i j)).frame ?_
    have : ‖a j‖ ≤ 1 := by cases j <;> simp [a]
    refine (norm_le_norm_sub_add _ (a j)).trans ?_
    rw [norm_zoom_sub _ hr]; nlinarith
  obtain ⟨g,hg⟩ := Rig.of_unit hp _ hf'
  have hz j : Zoom (v (i j)) (a j) r (g.v j) := by
    refine ⟨congrFun hg j,?_⟩
    filter_upwards [closedBall_mem_nhds (0:ℂ) zero_lt_one] with z hz
      using e j z (mem_closedBall_zero_iff.mp hz)
  exact ⟨_,g.portable,
    s.pairs g v hd (by linarith) hs hr (by linarith) hcs
      (fun j => hz (.inl j)) (fun j => hz (.inr j)) (by simp),
    t.pairs g v hd (by linarith) ht hr (by linarith) hct
      (fun j => hz (.inr j)) (fun j => hz (.inl j)) (by simp)⟩

end

lemma score_pairs : ∃ R : ℝ, 4 ≤ R ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {S : Type} [Fintype S] [Nonempty S] (H : Config X (S ⊕ S)) (r : ℝ), Twins R r H →
    (∃ g, Portable H g ∧ Pairs g Sum.inl Sum.inr (C * (1 - Real.log r))) ∧
    (∃ g, Portable H g ∧ Pairs g Sum.inr Sum.inl (C * (1 - Real.log r))) := by
  obtain ⟨s⟩ := seed_exists (a:=0) (b:=1) (by simp) (by simp) (by simp)
  obtain ⟨t⟩ := seed_exists (a:=1) (b:=0) (by simp) (by simp) (by simp)
  obtain ⟨R,hR,hs,ht⟩ := ((eventually_ge_atTop 4).and
    ((eventually_gt_atTop s.seam).and (eventually_gt_atTop t.seam))).exists
  refine ⟨R,hR,max s.cost t.cost,lt_max_of_lt_left (by linarith [s.cost_ge]),?_⟩
  intro X _ _ _ _ _ S _ _ H r he
  obtain ⟨g,h,hl,hr⟩ := twins_pairs s t hR hs ht (le_max_left ..) (le_max_right ..) he
  exact ⟨⟨_,h,hl⟩,_,h,hr⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
