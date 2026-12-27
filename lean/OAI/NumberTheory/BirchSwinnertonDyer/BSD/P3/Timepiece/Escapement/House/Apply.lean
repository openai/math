module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.House.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Urn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Plateau.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Landing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.House.Tint

/-! # Calibration on boards and triangle containment -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits Filter
open scoped Topology ENNReal

namespace BSD.P3.Timepiece.Escapement.House
open P2 Plateau Ramp SharedCat
open scoped Cut

variable {p : Nat.Primes}

def banks (X : Fob p) (m : ℕ) : Buckets p where
  ix := Bin X m
  bin := bin
  curtain := ⟨measurable_bin,disjoint_bin ..,cover_bin ..⟩

/-- Paint from the ordinary plateaus. -/
public def paint (X Y : Fob p) (m : ℕ) : Paint p where
  grid := ⟨banks X m,banks Y m⟩
  stain k := ⟨(plate k.1 k.2).toAddMonoidHom,plate_mono ..⟩
  compact k := plate_compact k.1 k.2

public lemma washes (X Y : Fob p) : Washes X Y (paint X Y) :=
  fun _ hf _ hr => (incident X Y hf hr).mono fun _ h k => h k.1 k.2

lemma around {k a b : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Around k (ENNReal.ofReal a) (ENNReal.ofReal b)) :
    a ≤ b ∧ b ≤ k * a :=
  ⟨(ENNReal.ofReal_le_ofReal_iff hb).mp h.1,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk ha)).mp
      (h.2.trans_eq (ENNReal.ofReal_mul hk).symm)⟩

lemma tendsto_around {a : ℕ → ℝ} {x : ℝ}
    (h : ∀ k, 1 < k → ∀ᶠ m in atTop, x ≤ a m ∧ a m ≤ k * x) :
    Tendsto a atTop (𝓝 x) := by
  refine tendsto_order.2 ⟨fun y hy => (h 2 one_lt_two).mono fun _ ha => hy.trans_le ha.1,?_⟩
  intro y hy
  have t : Tendsto (fun k => k * x) (𝓝[>] (1:ℝ)) (𝓝 x) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 1)
      ((continuous_id'.tendsto (1:ℝ)).mul_const x)
  obtain ⟨k,hk,he⟩ := (eventually_mem_nhdsWithin.and (t.eventually (gt_mem_nhds hy))).exists
  exact (h k hk).mono fun _ ha => ha.2.trans_lt he

lemma priced_nonneg {f g : Prof p} {a b t : ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : PricedAt f g a b t) : 0 ≤ t := by
  rcases h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,u,_,rfl⟩
  · exact mul_nonneg ha (wd_nonneg hf)
  · exact mul_nonneg hb (wd_nonneg hf)
  · exact u.tip_nonneg hf hg

variable {I : Type} [Fintype I] [LinearOrder I]
variable {R : Realization} {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable {f g : Prof p}

namespace Gate
variable (G : Gate p I)

lemma share_nonneg (g : Grid p) (R : Realization) (c : Nat.Primes) (n : ℕ) (k : g.Cell) :
    0 ≤ G.share g R c n k :=
  mul_nonneg (G.spectators_nonneg ..) (mul_nonneg
    (map_nonneg _ (map_nonneg _ G.X.rate_nonneg))
    (map_nonneg _ (map_nonneg _ G.Y.rate_nonneg)))

lemma share_quote (g : Grid p) (k : g.Cell) (E Q t) :
    ENNReal.ofReal (G.share g R c n k * t) =
      quoteFor G.X G.Y (G.U ∩ g.west.bin k.1) (G.V ∩ g.east.bin k.2)
        (G.cabin g k E Q).box G.i G.j (price R c n I) t := by
  rw [quoteFor, share, mul_assoc, ENNReal.ofReal_mul (G.spectators_nonneg ..)]
  congr 1
  rw [G.spectators_eq g R c n k E Q,Toll.factor]
  refine congrArg _ (congrArg (_ * ·) (Finset.prod_congr rfl fun r _ => ?_))
  exact Rim.wd_live _ ((G.cabin_scene g k E Q).live r)

variable [R.World] (A : Drama R z c p n) (B : Block z I)
attribute [local instance_reducible] Drama.obj

abbrev series (m : ℕ) := paint G.X G.Y m

lemma cell_cost (hf : 0 ≤ f) (hg : 0 ≤ g) (Q : Quad) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    {m : ℕ} (hq : OnQuote (A.X B) G.i G.j G.X G.Y hf hg Q.x.w Q.y.w (price R c n I) t r m)
    (d : Prof p) (k : (G.series m).grid.Cell) :
    Ramp.cost ((G.series m).unit G A B d hf Q k ⊔ (G.series m).unit G A B d hg Q k) ∈
      Icc (G.share (G.series m).grid R c n k * t) (r * (G.share (G.series m).grid R c n k * t)) := by
  apply around hr (mul_nonneg (G.share_nonneg ..) ht) (Ramp.cost_nonneg _)
  let g := (G.series m).grid
  let E := (G.series m).paint d k
  have hl := (G.cabin_scene g k E Q).live
  rw [G.share_quote g k E Q, Ramp.cost, LengthInf.ofReal_dirDist, Subobject.ambient_top,
    Subobject.ambient_sup, Paint.unit, Paint.unit, A.spec_ambient B _ (hl _) (hl _),
    A.spec_ambient B _ (hl _) (hl _)]
  exact hq k.1 k.2 _ _ inter_subset_right inter_subset_right
    (G.lu.inter (measurable_bin k.1)) (G.lv.inter (measurable_bin k.2))
    (G.cabin g k E Q).box (eq_univ_of_forall hl) (G.cabin_left ..) (G.cabin_right ..) _

lemma price_limit (hf : 0 ≤ f) (hg : 0 ≤ g) (d : Prof p) (Q : Quad) {t : ℝ}
    (hp : PricedAt f g Q.x.w Q.y.w t) :
    Tendsto (fun m => Ramp.cost (((G.series m).room G A B).ink d f Q ⊔
                                 ((G.series m).room G A B).ink d g Q))
      atTop (𝓝 (G.density R c n * t)) := by
  have ht := priced_nonneg hf hg Q.x.w_nonneg Q.y.w_nonneg hp
  refine tendsto_around fun r hr => ?_
  filter_upwards [price_cells (A.eco B) G.board.ne G.X G.Y hf hg
    Q.x.w_nonneg Q.y.w_nonneg hp hr] with m hm
  rw [Paint.double_cost _ _ _ _ _ hf hg,
    ← G.sum_share (G.series m).grid, Finset.sum_mul, Finset.mul_sum]
  have h := G.cell_cost A B hf hg Q ht (zero_le_one.trans hr.le) hm d
  exact ⟨Finset.sum_le_sum fun k _ => (h k).1, Finset.sum_le_sum fun k _ => (h k).2⟩

def flight : Flight (A.windows B G.s G.board.antitone) (G.density R c n) (urn p)
    (fun f Q => A.sync B G.i G.j G.X G.Y f (G.s Q)) where
  U m := (G.series m).room G A B
  mount m := (G.series m).mount G A B
  iso m Q := inferInstanceAs (IsIso ((G.series m).mount G A B Q))
  natural m := (G.series m).mount_natural G A B
  identify hf Q := Paint.tendsto_mount A B G (washes G.X G.Y) hf Q
  exact m := (G.series m).exact_room G A B
  mass_nonneg := wd_nonneg
  mass_smul := map_smul wd
  tall hf d Q h := by
    simpa only [sup_idem, mul_assoc, urn] using G.price_limit A B hf hf d Q (.inl ⟨rfl,h,rfl⟩)
  tall_swap hf d Q h := by
    simpa only [sup_idem, mul_assoc, urn] using G.price_limit A B hf hf d Q (.inr (.inl ⟨rfl,h,rfl⟩))
  wide {f g M E} hf hg hM he a ha d Q h := G.price_limit A B (smul_nonneg ha hf) hg d Q
    (.inr (.inr ⟨M,hM,he.1.smul_left ha,lt_min h.1 h.2,
      by rw [← he.2, map_smul, LinearMap.smul_apply, smul_eq_mul]⟩))

end Gate

variable [R.World] (A : Drama R z c p n) (B : Block z I)
variable {i j k : I}

public theorem license (X Y : Fob p) {U V : Set (Phase p)}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    {s : Quad → State p I}
    (hs : Board s i j (Duration.cut U X.rate) (Duration.cut V Y.rate))
    (hl : ∀ Q, (s Q).AllLive) :
    (A.windows B s hs.antitone).License (hs.factor R c n) (urn p)
      (fun f Q => A.sync B i j X Y f (s Q)) :=
  (Gate.flight ⟨i,j,X,Y,U,V,hU,hV,s,hs,hl⟩ A B).license

/-! ## Triangle -/

variable {s : State p I}

def inside (i j k : I) (X Y Z : Fob p) (f g e : Prof p) (s : State p I) : Prop :=
  A.sync B i k X Z e s ≤ A.sync B i j X Y f s ⊔ A.sync B j k Y Z g s

lemma reassemble {X Y Z} {e}
    (l : I) (X' : Fob p) (m : ℕ) (hl : s.AllLive)
    (h : ∀ a : Bin X' m, (s.shade l (bin a)).AllLive →
      inside A B i j k X Y Z f g e (s.shade l (bin a))) :
    inside A B i j k X Y Z f g e s := by
  refine A.shade_sync B (hl l) (banks X' m).curtain fun a => ?_
  have ht : (s.shade l (bin a)).AllLive := by simpa
  refine (Subobject.push_mono _ (h a ht)).trans ?_
  rw [Subobject.push_sup]
  exact sup_le_sup (A.sync_push B _ (ht i) (ht j) ..) (A.sync_push B _ (ht j) (ht k) ..)

lemma triangle_scaled (X Y Z : Fob p) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hl : s.AllLive) {e} (hf : 0 ≤ f) (hg : 0 ≤ g) (he : 0 ≤ e)
    (h : ∀ σ τ, 0 < f σ → 0 < g τ → f σ + g τ ≤ e (σ*τ))
    {r : ℝ} (hr : 1 < r) :
    inside A B i j k X Y Z f g (r • e) s := by
  obtain ⟨m,h₁,h₂,h₃⟩ := ((incident X Y hf hr).and
    ((incident Y Z hg hr).and (triple X Y Z hf hg he h hr))).exists
  refine reassemble A B j Y m hl fun b hb =>
    reassemble A B i X m hb fun a ha =>
    reassemble A B k Z m ha fun d _ => ?_
  let t := (s.shade j (bin b)).pane i k (bin a) (bin d)
  have ad : Scene t i k (bin a) (bin d) :=
    State.scene _ hik hb (measurable_bin a) (measurable_bin d)
  have y : (t.rim j).depth.Supported (bin b) := by
    unfold t
    rw [State.rim_pane _ _ _ _ _ hij.symm hjk, State.rim_shade_self,
      Rim.depth_shade _ _ (hl j)]
    exact Duration.supported_cut ..
  have ab : Scene t i j (bin a) (bin b) :=
    ⟨hij,ad.live,ad.mx,measurable_bin b,ad.left,y⟩
  have bd : Scene t j k (bin b) (bin d) :=
    ⟨hjk,ad.live,measurable_bin b,ad.my,y,ad.right⟩
  obtain ⟨G,hG,cG,tri,high⟩ := h₃ a b d
  let E : Cut Seam := ⟨plate a b f,plate_nonneg a b hf⟩
  let F : Cut Seam := ⟨plate b d g,plate_nonneg b d hg⟩
  calc
    A.sync B i k X Z (r • e) t ≤ A.spec B i k ⟨G,hG⟩ t :=
      A.sync_of_low B ad cG fun _ x _ z w => by rw [outProf_smul]; exact high _ x _ z w
    _ ≤ A.spec B i j E t ⊔ A.spec B j k F t :=
      A.spec_triangle B ad.live hij hik hjk (plate_compact ..) (plate_compact ..) cG tri
    _ ≤ A.sync B i j X Y f t ⊔ A.sync B j k Y Z g t := sup_le_sup
      (A.sync_of_high B ab (plate_compact ..) fun _ x _ y w => (h₁ a b _ x _ y w).1)
      (A.sync_of_high B bd (plate_compact ..) fun _ y _ z w => (h₂ b d _ y _ z w).1)

public lemma scale_bound (X Y : Fob p) (hij : i ≠ j) (hl : s.AllLive)
    {f : Prof p} (hf : 0 ≤ f) :
    ∃ err : ℝ → ℝ, Tendsto err (𝓝 1) (𝓝 0) ∧
      ∀ᶠ r in 𝓝 1, ∀ A : Drama R z c p n,
        dist (A.sync B i j X Y (r • f) s) (A.sync B i j X Y f s) ≤ err r :=
  scale_uniform B (washes X Y) hij hl hf

public theorem triangle (X Y Z : Fob p) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hl : s.AllLive)
    {e} (hf : 0 ≤ f) (hg : 0 ≤ g) (he : 0 ≤ e)
    (h : ∀ σ τ, 0 < f σ → 0 < g τ → f σ + g τ ≤ e (σ*τ)) :
    A.sync B i k X Z e s ≤ A.sync B i j X Y f s ⊔ A.sync B j k Y Z g s := by
  have t : Tendsto (fun r : ℝ => A.sync B i k X Z (r • e) s) (𝓝 1) (𝓝 (A.sync B i k X Z e s)) := by
    obtain ⟨_,lim,h⟩ := scale_bound (R := R) (c := c) (n := n) B X Z hik hl he
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (h.mono fun _ h => h A) lim
  exact le_of_tendsto (t.mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
    (eventually_mem_nhdsWithin.mono fun _ =>
      triangle_scaled A B X Y Z hij hik hjk hl hf hg he h)

end BSD.P3.Timepiece.Escapement.House

end OAI.NumberTheory.BirchSwinnertonDyer
