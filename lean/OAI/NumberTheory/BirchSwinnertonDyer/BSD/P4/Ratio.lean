module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Width
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Residual.Token
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BandRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.AddLat

/-! # Band rank of endpoint lanes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound

open Wide Depth RankCat Rope


section
variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]

private lemma rk_image {X Y : C} (p : X ⟶ Y) (i : Y ⟶ X) (e : i ≫ p = 𝟙 _) :
    rk (p ≫ i) = rk (𝟙 Y) := by
  apply le_antisymm
  · simpa only [Category.comp_id] using
      (rk_comp_le_left (p ≫ 𝟙 Y) i).trans (rk_comp_le_right p (𝟙 Y))
  · have t : i ≫ (p ≫ i) ≫ p = 𝟙 _ := by simp [e]
    rw [← t]
    exact (rk_comp_le_right ..).trans (rk_comp_le_left ..)

end

namespace Calm
variable {R : P2.Realization}
variable {X Y Z : Calm R} {v : Place ℚ} {q k l : ℝ}

/-- Strict with given reading at a place. -/
def Read (v : Place ℚ) (q k l : ℝ) (f : X ⟶ Y)
    (g : X.atBand v q k l ⟶ Y.atBand v q k l) : Prop :=
  ∃ h : Shade v f, h.map q k l = g

namespace Read

lemma id (X : Calm R) : Read v q k l (𝟙 X) (𝟙 _) :=
  ⟨_, Shade.map_id ..⟩

lemma comp {f : X ⟶ Y} {g : Y ⟶ Z} {a b}
    (h : Read v q k l f a) (h' : Read v q k l g b) :
    Read v q k l (f ≫ g) (a ≫ b) := by
  obtain ⟨x,rfl⟩ := h; obtain ⟨y,rfl⟩ := h'
  exact ⟨_, x.map_comp y ..⟩

lemma sub {f g : X ⟶ Y} {a b}
    (h : Read v q k l f a) (h' : Read v q k l g b) :
    Read v q k l (f - g) (a - b) := by
  obtain ⟨x,rfl⟩ := h; obtain ⟨y,rfl⟩ := h'
  exact ⟨_, x.map_sub y ..⟩

lemma det {f g : X ⟶ Y} {a b}
    (h : Read v q k l f a) (h' : Read v q k l g b) (e : f = g) : a = b := by
  subst e; exact h.choose_spec.symm.trans h'.choose_spec

private lemma zero : Read v q k l (0 : X ⟶ Y) 0 :=
  ⟨_, Shade.map_zero ..⟩

private lemma total {I : Type} {f : I → (X ⟶ Y)} {g : I → (X.atBand v q k l ⟶ Y.atBand v q k l)}
    (h : ∀ i, Read v q k l (f i) (g i)) (s : Finset I) :
    Read v q k l (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simpa using (h i).sub (zero.sub ih)

end Read
end Calm


namespace Context
variable (C : Context)

theorem buoy_band_rank (Y : Primary) (a : C.Coast) (v : Place ℚ) (q k l : ℝ) :
    rk (𝟙 ((C.buoy Y a).atBand v q k l)) =
      Fintype.card Y.obj.ι / C.R.b *
      (∏ j ∈ a.face.erase a.center, (a.wind j).mass / C.R.b) *
      max (l-k) 0 := by
  let X := (C.rock a).prim Y q
  have hx : X.Valid C := (C.rock_valid a).tag _
  rw [← C.R.W.logRankA_mat_eq_rk C.R.W_dim]
  refine (hx.band_rank (Ribbon.Ranked.prim Y q) v k l).trans ?_
  rw [X.density_nominal C (fun _ _ => rfl)]
  refine congrArg (fun s => (Fintype.card Y.obj.ι / C.R.b * s : ℝ) * max (l-k) 0)
    (Finset.prod_congr rfl (fun j _ => congrArg (· / C.R.b) (C.nominal_mass a j)))

end Context

namespace Basin
variable (B : Basin) (D : Design) (Y : Primary) (v : Place ℚ) (q k l : ℝ)

/-- Unary density. -/
abbrev seedMass (Y : Primary) : ℝ := Fintype.card Y.obj.ι / b₀

lemma seedMass_nonneg (Y : Primary) : 0 ≤ seedMass Y :=
  div_nonneg (Nat.cast_nonneg _) b₀_pos.le

lemma skiff_rank (a : Petal) :
    rk (𝟙 ((B.skiff D Y a).atBand v q k l)) =
      seedMass Y * max (l-k) 0 * ((D.P.window 0).mass / b₀) ^ a.leaves.card := by
  rw [skiff,B.buoy_band_rank Y (B.dot D a),B.width,dot,land,Slice.Test.face_rename,
    Slice.Test.center_rename,← Finset.map_erase,Finset.prod_map]
  simp only [Slice.Test.wind_rename]
  change seedMass Y * (∏ _ ∈ a.leaves, (D.P.window 0).mass / b₀) * _ = _
  rw [Finset.prod_const,mul_right_comm]


end Basin

open Category Preadditive Limits

/-! ## Row Euler rank -/

namespace Wide.Residual.Roll.Aug

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]

/-- The part p of a contraction away from the marked homology:
its rank is the sum of incoming and outgoing ranks. -/
private lemma corner [RankAdd C] {Y : C} {d h p : Y ⟶ Y}
    (pp : p ≫ p = p) (dd : d ≫ p ≫ d = 0)
    (e : p ≫ (d ≫ h + h ≫ d) ≫ p = p) :
    rk p = rk (p ≫ d) + rk (d ≫ p) := by
  let f := p ≫ d ≫ h ≫ p
  let g := p ≫ h ≫ d ≫ p
  have s : f + g = p := by simpa [comp_add, add_comp] using e
  have fp : f ≫ p = f := by simp [f,pp]
  have pf : p ≫ f = f := (reassoc_of% pp) _
  have gp : g ≫ p = g := by simp [g,pp]
  have gd : g ≫ d = 0 := by simp [g,dd]
  have df : d ≫ f = 0 := by simp [f,reassoc_of% dd]
  have gf : g ≫ f = 0 := by
    change g ≫ p ≫ d ≫ h ≫ p = _
    rw [← assoc,gp,← assoc,gd,zero_comp]
  have ff : f ≫ f = f := by rw [← add_zero (f ≫ f), ← gf, ← add_comp,s,pf]
  have gg : g ≫ g = g := by rw [← zero_add (g ≫ g), ← gf, ← comp_add,s,gp]
  have fg : f ≫ g = 0 := by
    rw [← s,comp_add,ff] at fp
    exact add_eq_left.mp fp
  have rf : rk f = rk (p ≫ d) := by
    apply le_antisymm
    · simpa only [f, assoc] using rk_comp_le_left (p ≫ d) (h ≫ p)
    · rw [← s,add_comp,gd,add_zero]
      exact rk_comp_le_left ..
  have rg : rk g = rk (d ≫ p) := by
    apply le_antisymm
    · exact (rk_comp_le_right ..).trans (rk_comp_le_right ..)
    · rw [← s,comp_add,df,zero_add]
      exact rk_comp_le_right ..
  rw [← rf, ← rg, ← s]
  exact RankAdd.orthogonal f g ff gg fg gf

/-- Even/odd Euler formula for any augmentation completing a parity-changing roll.
No need for the homotopy to respect parity. -/
theorem euler [RankAdd C] {X Y Z : C} {D : Roll X Y} {p : X ⟶ Z}
    (A : D.Aug p) (e : Y ⟶ Y)
    (ee : e ≫ e = e) (switch : e ≫ D.d = D.d ≫ (𝟙 _ - e))
    (xe : D.x ≫ e = D.x) (ey : e ≫ D.y = D.y) :
    rk (𝟙 Z) = rk e - rk (𝟙 _ - e) := by
  let q := D.y ≫ p ≫ A.s ≫ D.x
  have rq : rk q = rk (𝟙 Z) := by
    simpa only [assoc,q] using rk_image (D.y ≫ p) (A.s ≫ D.x) (by simp [xy_assoc, sp])
  have qq : q ≫ q = q := by simp [q,xy_assoc,sp_assoc]
  have eq : e ≫ q = q := (reassoc_of% ey) _
  have qe : q ≫ e = q := by simp [q,xe]
  have dq : D.d ≫ q = 0 := by simp [q,A.zero_assoc]
  have qd : q ≫ D.d = 0 := by simp [q,xd]
  have ht : D.d ≫ A.h + A.h ≫ D.d = 𝟙 _ - q := eq_sub_of_add_eq A.resolve
  let a := e - q
  let b := 𝟙 _ - e
  have ad : a ≫ D.d = D.d ≫ b := by simp only [a,sub_comp,switch,qd,sub_zero,b]
  have db : D.d ≫ a = b ≫ D.d := by
    simp [a,b,dq,switch]
  have aa : a ≫ a = a := by simp [a,ee,eq,qe,qq]
  have bb : b ≫ b = b := by simp [b,ee]
  have ra : rk a = rk (a ≫ D.d) + rk (D.d ≫ a) :=
    corner (h := A.h) aa (by rw [ad,dd_assoc,zero_comp]) (by
      have : q ≫ a = 0 := by simp [a,qe,qq]
      rw [ht,sub_comp (𝟙 _) q,id_comp,this,sub_zero,aa])
  have rb : rk b = rk (b ≫ D.d) + rk (D.d ≫ b) :=
    corner (h := A.h) bb (by rw [← db,dd_assoc,zero_comp]) (by
      have : q ≫ b = 0 := by simp [b,qe]
      rw [ht,sub_comp (𝟙 _) q,id_comp,this,sub_zero,bb])
  rw [← rq, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← RankAdd.diff ee qq eq qe, ra, rb, ad, db, add_comm]

end Wide.Residual.Roll.Aug

namespace Calm

variable {R : P2.Realization} {I : Type} [Fintype I] (X : I → Calm R) (s : Finset I)

private def gate : fleet X ⟶ fleet X := ∑ i ∈ s, π X i ≫ ι X i

@[reassoc] private lemma enter {i} (h : i ∈ s) :
    ι X i ≫ gate X s = ι X i := by
  rw [gate,comp_sum,Finset.sum_eq_single_of_mem i h,ι_π_self_assoc]
  intro j _ ne
  simp [ne.symm]

@[reassoc] private lemma blank {i} (h : i ∉ s) :
    ι X i ≫ gate X s = 0 := by
  rw [gate,comp_sum]
  apply Finset.sum_eq_zero
  intro j hj
  simp [show i ≠ j from fun e => h (e ▸ hj)]

private lemma exitGate {i} (h : i ∈ s) :
    gate X s ≫ π X i = π X i := by
  rw [gate,sum_comp,Finset.sum_eq_single_of_mem i h,assoc,ι_π_self,comp_id]
  intro j _ ne
  simp [ne]

private lemma gate_sq : gate X s ≫ gate X s = gate X s := by
  conv => lhs; lhs; rw [gate]
  rw [sum_comp]
  exact (Finset.sum_congr rfl (fun i hi => (assoc ..).trans (congrArg (_ ≫ ·) (enter X s hi))))

private lemma gate_read (v : Place ℚ) (q k l) :
    ∃ e, Read v q k l (gate X s) e ∧ rk e = ∑ i ∈ s, rk (𝟙 ((X i).atBand v q k l)) := by
  let hs i := (fits_ι X i).shade (v := v) (by simp)
  let hp i := (fits_π X i).shade (v := v) (by simp)
  have a i : Read v q k l (ι X i) ((hs i).map q k l) := ⟨_,rfl⟩
  have b i : Read v q k l (π X i) ((hp i).map q k l) := ⟨_,rfl⟩
  refine ⟨_, Read.total (fun i => (b i).comp (a i)) s, ?_⟩
  have sp i := ((a i).comp (b i)).det (.id _) (ι_π_self X i)
  rw [RankAdd.sum]
  · exact Finset.sum_congr rfl fun i _ => rk_image _ _ (sp i)
  · intro i _
    rw [assoc, reassoc_of% sp]
  · intro i _ j _ ne
    have z := ((a i).comp (b j)).det .zero (ι_π_ne X ne)
    rw [assoc,reassoc_of% z,zero_comp,comp_zero]

theorem rk_fleet (v : Place ℚ) (q k l) :
    rk (𝟙 ((fleet X).atBand v q k l)) = ∑ i, rk (𝟙 ((X i).atBand v q k l)) := by
  obtain ⟨e,h,r⟩ := gate_read X Finset.univ v q k l
  rw [← r,h.det (.id _) (Calm.total X)]

end Calm

namespace Petal

private def evenBuds (a : Petal) :=
  Finset.univ.filter fun x : a.Bud => Even x.gaps.card

private lemma evenCrown (a : Petal) : a.crown ∈ a.evenBuds := by
  simp [evenBuds,Bud.crown_gaps]

private lemma flipEven {a : Petal} {x y : a.Bud} {i} (h : x.Step y i) :
    x ∈ a.evenBuds ↔ y ∉ a.evenBuds := by
  simp [evenBuds,h.card,Nat.even_add_one]

end Petal

namespace Basin
variable (B : Basin) (D : Design) (Y : Primary) (v : Place ℚ) (q k l : ℝ)

private lemma flip_gust (a : Petal) (i) :
    let e := Calm.gate (B.wool D Y a) a.evenBuds
    e ≫ B.gust D Y a i = B.gust D Y a i ≫ (𝟙 _ - e) := by
  refine Calm.ι_ext fun x => ?_
  by_cases h : i ∈ x.gaps
  · have s := Petal.Bud.up h
    by_cases hx : x ∈ a.evenBuds
    · rw [Calm.enter_assoc _ _ hx, ι_gust_assoc _ _ _ s, zsmul_comp, assoc,
        comp_sub (Calm.ι _ _), comp_id, Calm.blank _ _ ((Petal.flipEven s).mp hx),
        sub_zero, ι_gust _ _ _ s]
    · have hy := not_not.mp (mt (Petal.flipEven s).mpr hx)
      rw [Calm.blank_assoc _ _ hx, ι_gust_assoc _ _ _ s, zsmul_comp, assoc,
        comp_sub (Calm.ι _ _), comp_id, Calm.enter _ _ hy, sub_self]
      simp
  · rw [ι_gust_zero_assoc _ _ _ h]
    by_cases hx : x ∈ a.evenBuds
    · rw [Calm.enter_assoc _ _ hx, ι_gust_zero _ _ _ h, zero_comp]
    · rw [Calm.blank_assoc _ _ hx, zero_comp, zero_comp]

private lemma flip_wind (a : Petal) :
    let e := Calm.gate (B.wool D Y a) a.evenBuds
    e ≫ B.wind D Y a = B.wind D Y a ≫ (𝟙 _ - e) := by
  intro e
  rw [wind,comp_sum,sum_comp]
  exact Finset.sum_congr rfl fun _ _ => B.flip_gust ..

private lemma quay_euler {n} (i : Center n) :
    let a := Petal.cell n i
    rk (𝟙 ((B.quay D Y i).atBand v q k l)) =
      ∑ x : a.Bud, (-1 : ℝ)^x.gaps.card * rk (𝟙 ((B.wool D Y a x).atBand v q k l)) := by
  intro a
  let r := B.reef D Y i
  let W := (r.row q).B v k l
  have x : Calm.Read v q k l (Calm.ι (B.wool D Y a) a.crown) W.x :=
    ⟨(r.fits_x.shade (by simp)), rfl⟩
  have y : Calm.Read v q k l (Calm.π (B.wool D Y a) a.crown) W.y :=
    ⟨(r.fits_y.shade (by simp)), rfl⟩
  have d : Calm.Read v q k l (B.wind D Y a) W.d :=
    ⟨(r.fits_d.shade (by simp)), rfl⟩
  obtain ⟨e,he,t⟩ := Calm.gate_read (B.wool D Y a) a.evenBuds v q k l
  have ee := (he.comp he).det he (Calm.gate_sq ..)
  have flip := (he.comp d).det (d.comp ((Calm.Read.id _).sub he)) (B.flip_wind D Y a)
  have xe := (x.comp he).det x (Calm.enter _ _ a.evenCrown)
  have ey := (he.comp y).det y (Calm.exitGate _ _ a.evenCrown)
  refine (((r.ship q).band v k l).euler e ee flip xe ey).trans ?_
  change rk e - rk (𝟙 ((Calm.fleet (B.wool D Y a)).atBand v q k l) - e) = _
  rw [RankAdd.diff (id_comp _) ee (id_comp _) (comp_id _), t, Calm.rk_fleet,
    Petal.evenBuds, Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  split
  next h => rw [h.neg_one_pow,one_mul,sub_self,sub_zero]
  next h => rw [(Nat.not_even_iff_odd.mp h).neg_one_pow, neg_one_mul, sub_zero, zero_sub]

theorem quay_rank {n} (i : Center n) :
    rk (𝟙 ((B.quay D Y i).atBand v q k l)) =
      seedMass Y * max (l-k) 0 * D.ratio ^ (n.toNat - 1) := by
  let a := Petal.cell n i
  let m := (D.P.window 0).mass / b₀
  have e := Finset.prod_add (fun _ => m) (fun _ => -1) a.leaves
  simp only [Finset.prod_const] at e
  rw [quay_euler, ← Petal.leaves_cell_card n i, Design.ratio, sub_eq_add_neg m, e, Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_attach _ _)
  refine Fintype.sum_equiv (Petal.Bud.power a) _ _ fun x => ?_
  rw [B.skiff_rank D Y v q k l x.a]
  exact (mul_comm _ _).trans (mul_assoc _ _ _)

/-- Hub density. -/
def hubMass (D : Design) (Y : Primary) (n : ℤ) : ℝ :=
  seedMass Y * n.toNat * D.ratio ^ (n.toNat - 1)

lemma hubMass_nonneg (D : Design) (Y : Primary) (n : ℤ) :
    0 ≤ hubMass D Y n :=
  mul_nonneg (mul_nonneg (seedMass_nonneg Y) (Nat.cast_nonneg _))
    (pow_nonneg D.ratio_pos.le _)

theorem hub_rank (n) :
    rk (𝟙 ((((B.hub D Y n).X q).band v).B k l)) =
      hubMass D Y n * max (l-k) 0 := by
  refine (Calm.rk_fleet (fun i : Center n => B.quay D Y i) v q k l).trans ?_
  simp only [B.quay_rank,Finset.sum_const,Finset.card_univ,Center.card,nsmul_eq_mul,hubMass]
  ring

theorem hub_unit (n) :
    rk (𝟙 ((((B.hub D Y n).X q).band v).B k (k+1))) = hubMass D Y n := by
  simp [B.hub_rank]


theorem hub_port_rank (n) :
    rk (𝟙 ((B.hub D Y n).port.B.B k l)) =
      hubMass D Y n * max (l-k) 0 := by
  let P := (B.hub D Y n).port
  let f := (P.beta 0).app ((P.fits 0).refl k) ((P.fits 0).refl l)
  have : IsIso f := P.regular 0 k l
  exact (rk_image f (inv f) (IsIso.inv_hom_id f)).symm.trans
    ((congrArg rk (IsIso.hom_inv_id f)).trans (B.hub_rank D Y _ 0 k l n))

end Basin

theorem LaneRig.lithe {I : Type} {u v : I → ℝ} {D : I → Design} {n : I → ℤ}
    (h : LaneRig u v D n) (B : Basin) (Y : Primary) {q} (mq : Lin v q) :
    Lithe v (fun i => (n i : ℝ)) (fun i => (B.hub (D i) Y (n i)).X (q i)) :=
  let w := (h.hub_width B Y).here mq
  .of_geometric (ρ:=fun i => (D i).ratio) w.1 w.2 (h.toSounder.exp h.lane)
    (.const v (Basin.seedMass Y)) (fun i => (D i).ratio_pos.le) (fun i => (D i).ratio_le)
    (fun i p x => (B.hub_unit (D i) Y p (q i) x (n i)).le)

/-- In particular short lanes with logarithmic thickness parameter. -/
theorem Basin.lane_lithe (B : Basin) (Y : Primary)
    {q : ℤ → ℝ} (mq : Lin (fun n : ℤ => ell n) q) :
    Lithe (fun n : ℤ => ell n) (fun n => n) (fun n => (B.lane Y n).X (q n)) :=
  LaneRig.reference.lithe B Y mq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
