module

public import OAI.Geometry.PlaneColoring.Carrier.Frontier.Exterior
import OAI.Geometry.PlaneColoring.PolarArc

/-!
# Circles forced by tracing from late observers

Over a patch, the comparison of the late token and its limit must flip against
a token at a trace witness. The projected limit of the trace witness must be unit
distance from every point of the limiting continuum. All such circles coincide;
the clean arc rule now contradicts liveness.
-/

public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Carrier.Frontier

open Set Filter _root_.Topology Metric

variable {P : Post} {C : Carrier P} {F : C.Frontier}
variable {b : Bool} {x y : ℂ} {W : Set ℂ} {i j : Color}

private lemma near_bound {τ} {B : P.Comparison τ} {r a t : P.Token}
    (h : B.b r a ≠ B.b r t) {x y z : ℂ}
    (hr : P.Pos r x) (ha : P.Pos a y) (ht : P.Pos t z) :
    min (dist x y) (dist x z) ≤ 1+τ := by
  have : B.b r a = true ∨ B.b r t = true := by
    cases h₁ : B.b r a <;> cases h₂ : B.b r t <;> simp_all
  exact min_le_iff.mpr (this.imp (fun b => B.pos_bound b hr ha) (fun b => B.pos_bound b hr ht))

private lemma far_bound {τ} {B : P.Comparison τ} {r a t : P.Token}
    (h : B.b r a ≠ B.b r t) (ca : P.color r = P.color a) (ct : P.color r = P.color t) {x y z : ℂ}
    (hr : P.Occ r x) (ha : P.Occ a y) (ht : P.Occ t z) :
    1-τ ≤ max (dist x y) (dist x z) := by
  have : B.b r a = false ∨ B.b r t = false := by
    cases h₁ : B.b r a <;> cases h₂ : B.b r t <;> simp_all
  exact le_max_iff.mpr (this.imp (fun b => B.occ_bound ca b hr ha) (fun b => B.occ_bound ct b hr ht))

variable {f g : ℕ → ℂ} {a r : ℕ → P.Token} {t s : P.Token}

private lemma unit (S : F.Slice b x W)
    (e : F.Entry b f x a t) (along : ∀ᶠ n in tail, ∀ z ∈ S.L n, P.Occ (a n) (C.proj z))
    (d : F.Entry b g y r s)
    (flip : ∀ᶠ n in tail, P.color (r n) = P.color (a n) ∧
      (F.cmp b n).b (r n) (a n) ≠ (F.cmp b n).b (r n) t) :
    S.piece ⊆ sphere (C.proj y) 1 := by
  rintro _ ⟨z,⟨u,lim,hu⟩,rfl⟩
  have q := (C.proper.continuous.tendsto z).comp lim
  have occ := (along.and hu).mono fun _ h => h.1 _ h.2
  have ht := P.isClosed_occ.mem_of_tendsto (e.tok.prodMk_nhds q) occ
  have τ := (F.tendsto b).mono_left tail_le
  have D := d.proj.dist q
  have D' := d.proj.dist (tendsto_const_nhds (x := C.proj z))
  rw [mem_sphere, dist_comm]
  apply le_antisymm
  · rw [← min_self (dist _ _), ← add_zero (1 : ℝ)]
    refine le_of_tendsto_of_tendsto (D.min D') (τ.const_add 1) ?_
    filter_upwards [d.exterior,occ,flip] with n hr ha h
    exact near_bound h.2 (P.occ_pos hr) (P.occ_pos ha) (P.occ_pos ht)
  · rw [← max_self (dist _ _), ← sub_zero (1 : ℝ)]
    refine le_of_tendsto_of_tendsto (τ.const_sub 1) (D.max D') ?_
    filter_upwards [d.exterior,occ,flip,e.color] with n hr ha h c
    exact far_bound h.2 h.1 (h.1.trans c) hr ha ht

private lemma center (S : F.Slice b x W) (p : F.Patch b W i)
    (hj : j ∈ F.U b) (ne : j ≠ i) :
    ∃ y ∈ F.K, F.Shows b y i ∧ F.Shows b y j ∧ S.piece ⊆ sphere (C.proj y) 1 := by
  obtain ⟨f,a,t,e,ci,along⟩ := S.along p
  have hit : ∀ᶠ n in tail, ∃ y r u, y ∈ F.Γ b n ∧
      (C.ActEntry (F.U b) y r ∧ P.color r = i) ∧
      (C.ActEntry (F.U b) y u ∧ P.color u = j) ∧
      (F.cmp b n).b r (a n) ≠ (F.cmp b n).b r t := by
    filter_upwards [e.trace,e.act,e.color,e.agree] with n tr act c ag
    obtain ⟨_,hy,_,_,er,eu,h,k,d⟩ := tr _ _ act e.active c ag j hj (by rwa [c, ci])
    exact ⟨_,_,_,hy,⟨er, h.trans (c.trans ci)⟩,⟨eu,k⟩,d⟩
  obtain ⟨g,h⟩ := select hit
  obtain ⟨r,h⟩ := select h
  obtain ⟨u,h⟩ := select h
  have bd : ∀ᶠ n in tail, g n ∈ C.proj ⁻¹' closedBall (C.proj x) 3 := by
    have τ := (F.tendsto b).mono_left tail_le
    filter_upwards [e.proj (ball_mem_nhds _ zero_lt_one),
      τ.eventually (gt_mem_nhds zero_lt_one), e.act,h] with n hn τ act h
    change dist (C.proj (f n)) (C.proj x) < 1 at hn
    have near := near_bound h.2.2.2 (C.position h.2.1.1.1)
      (C.position act.1) (C.position e.active.1)
    rw [mem_preimage, mem_closedBall]
    rcases min_le_iff.mp near with bnd|bnd <;>
      linarith only [bnd, hn, τ, dist_triangle (C.proj (g n)) (C.proj (f n)) (C.proj x)]
  obtain ⟨y,-,lim⟩ := converge (C.proper.isCompact_preimage (isCompact_closedBall ..)) bd
  have sp : F.Spot b g y := ⟨lim,h.mono fun _ h => h.1⟩
  obtain ⟨_,dr⟩ := sp.entry_of (h.mono fun _ h => h.2.1.1)
  obtain ⟨_,du⟩ := sp.entry_of (h.mono fun _ h => h.2.2.1.1)
  refine ⟨y,sp.mem,dr.shows_of (h.mono fun _ h => h.2.1.2),
    du.shows_of (h.mono fun _ h => h.2.2.1.2), unit S e along dr ?_⟩
  filter_upwards [h,e.color] with n h c
  exact ⟨h.2.1.2.trans (c.trans ci).symm, h.2.2.2⟩

theorem impossible (F : C.Frontier) : False := by
  obtain ⟨b,W,i,p,x,⟨S⟩⟩ := F.patch
  obtain ⟨_,hj,d⟩ := F.other b i
  obtain ⟨y,hy,hi,-,sphere⟩ := center S p hj d
  have all : F.U b ⊆ P.exPal (C.proj y) := by
    intro j jm
    by_cases h : j = i
    · rw [h]; exact hi.ex
    obtain ⟨_,_,_,hj',sphere'⟩ := center S p jm h
    rw [circle_center_unique S.preconnected S.size sphere sphere']
    exact hj'.ex
  obtain ⟨k,hk⟩ := F.shows (!b) hy
  have sub : insert k (F.U b) ⊆ P.exPal (C.proj y) := Finset.insert_subset hk.ex all
  have card : (insert k (F.U b)).card = 4 := by
    have n := hk.side
    rw [F.compl, Finset.mem_compl] at n
    rw [Finset.card_insert_of_notMem n, F.card]
  have raw : insert k (F.U b) = P.raw (C.proj y) :=
    Finset.eq_of_subset_of_card_le (sub.trans (P.exPal_subset _))
      ((P.raw_card _).trans_eq card.symm)
  have size : (P.exPal (C.proj y)).card = 4 :=
    le_antisymm ((Finset.card_le_card (P.exPal_subset _)).trans (P.raw_card _))
      (card ▸ Finset.card_le_card sub)
  have two : ∀ z ∈ S.piece, 2 ≤ (P.raw z).card := by
    rintro _ ⟨_,hz,rfl⟩
    exact F.two_raw (S.in_K hz)
  obtain ⟨z,hz,h⟩ := P.raw_clean S.preconnected S.size sphere two
  rw [← raw] at h
  obtain ⟨_,ei,_,ci⟩ := hi
  obtain ⟨_,ek,_,ck⟩ := hk
  apply C.co_live size ei.1 ek.1 z (sphere hz)
  intro c cm
  rw [ci,ck, Finset.mem_insert, Finset.mem_singleton]
  exact (Finset.mem_insert.mp (h cm)).symm.imp_left
    (fun m => p.mono z (S.piece_sub hz) c cm m)

end OAI.Geometry.PlaneColoring.Carrier.Frontier
