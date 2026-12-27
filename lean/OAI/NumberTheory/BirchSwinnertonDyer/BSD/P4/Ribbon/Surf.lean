module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spring
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank

/-!
# Rank approximation by a pulse
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory P2 P3.Raw P5 PF
open Depth RankCat

variable {C : Context} {H : Ribbon} {z : Zone} {w : Current C H z}

lemma spillway
    {A : Type*} [Category* A] [Preadditive A] [RankCat A] [RankAdd A]
    {L M T : A} (i : L ⟶ M) (r : M ⟶ L) (f : T ⟶ M)
    (g : M ⟶ T) {b : L ⟶ T} (ir : i ≫ r = 𝟙 _) (eq : i ≫ g = b) :
    rk (f ≫ g - f ≫ r ≫ b) ≤ rk (𝟙 M) - rk (𝟙 L) := by
  subst b
  rw [show f ≫ g - f ≫ r ≫ i ≫ g = f ≫ (𝟙 _ - r ≫ i) ≫ g by
    rw [Preadditive.sub_comp, Category.id_comp,Category.assoc,Preadditive.comp_sub]]
  refine (rk_comp_le_right ..).trans ((rk_comp_le_left ..).trans ?_)
  rw [RankAdd.diff (by simp) (by simp [reassoc_of% ir]) (by simp) (by simp)]
  have := (rk_comp_le_left (i ≫ r ≫ i) r).trans (rk_comp_le_right ..)
  simp only [Category.assoc,ir,Category.comp_id] at this
  exact sub_le_sub le_rfl this

lemma Board.rank (h : H.Board C) (z) :
    rk (𝟙 (H.bandObj C z)) = (H.plate C z).volume := by
  rw [h.eq z]
  apply (C.R.rankA_raw _).symm.trans
  exact (C.R.rankA_rectW _).trans (Box.volume_onAxes ..)

namespace Current
variable (w)

abbrev tip := w.X.adjust z.v.spare

lemma tip_width : w.tip.width w.j = w.spoke.mass :=
  (congrFun (width_reset ..) w.j).trans (w.X.target_leaf w.solo.mem)

lemma tip_solo : w.tip.Solo C w.j :=
  ⟨w.solo.valid.adjust _,w.solo.scalar,w.solo.one,
    w.tip_width.symm ▸ w.spoke.mass_nonneg⟩

def ceiling := ((H.plate C z).update w.j C.R.ref).volume / C.R.b

lemma ceiling_le : w.ceiling ≤ (H.plate C z).capacity / C.R.b := by
  refine div_le_div_of_nonneg_right ((Box.volume_le_capacity _).trans ?_) C.R.b_pos.le
  exact (le_mul_of_one_le_left (Box.capacity_nonneg _) (Box.ratio_sup_one _)).trans
    ((H.plate C z).capacity_axis w.j).ge

lemma capacity {Y : Ribbon} (y : Y.Solo C w.j) (e : Y.Reset w.X z.v.spare)
    (p : PaneInc Y.pane H) :
    rk (𝟙 (Y.pane.bandObj C z)) = Y.width w.j * w.ceiling := by
  have leaf := y.board.valid.frameRect_ne z.v z.k z.l y.ne
  have row : Y.pane.plate C z = (H.plate C z).update w.j (Y.base w.j) := by
    ext i : 1
    by_cases j : i = w.j
    · subst i; simpa using leaf
    rw [Box.update_of_ne _ j]
    by_cases r : i = Y.pane.star.root
    · subst i; exact p.root_plate ..
    rw [plate,plate,y.board.valid.frameRect_ne _ _ _ r,
      w.board.valid.frameRect_ne _ _ _ (p.root ▸ r),base_pane,e.fixed _ (by simp [y.one,j])]
    exact congrArg (·.base i) w.pane
  rw [y.board.rank,row,Box.volume_update,Box.ratio,C.R.mass_ref]
  change max (Y.width w.j) 0 / _ * _ = _
  rw [max_eq_left y.nn,ceiling]
  ring

lemma peak_rank : rk (𝟙 (w.X.bandObj C z)) = w.spoke.mass * w.ceiling := by
  rw [← w.tip_width, ← (w.solo.valid.mirror_coincide _).obj z]
  exact w.capacity w.tip_solo (Reset.adjust ..).symm w.openPane

def retrieve : w.X.bandObj C z ⟶ H.bandObj C z :=
  eqToHom ((w.solo.valid.mirror_coincide _).obj z).symm ≫
    bandRes C (w.X.mirror z.v) H z

lemma wave_rank : rk w.wave ≤ w.spoke.mass * w.ceiling := by
  rw [← w.peak_rank,wave, ← Category.comp_id w.inflow]
  exact (rk_comp_le_left ..).trans (rk_comp_le_right ..)
end Current

namespace Pulse
variable (p : Pulse w)

lemma rank :
    rk (w.wave - p.out) ≤ (w.spoke.mass - p.n) * w.ceiling := by
  have i := (Restrict.pane p.Y).tight p.solo.board.valid p.solo.valid z.v
  have k : StrictLink C p.Y.pane (w.X.mirror z.v) z.v :=
    (p.solo.rise_pane (p.lift.trans (Reset.adjust ..))
    (p.lt.le.trans_eq w.tip_width.symm)).restrict.tight p.solo.board.valid
      w.tip_solo.board.valid z.v
  have tip := w.solo.valid.mirror_coincide z.v
  change rk (w.inflow ≫ w.retrieve - p.inLow ≫ p.spill ≫ bandRes C p.Y.pane H z) ≤ _
  rw [← p.restore_assoc,sub_mul,← w.capacity p.solo p.lift p.exit,
    ← w.peak_rank]
  conv_rhs => rw [← p.up.obj z]
  apply spillway (bandRes C p.Y.pane p.Y z)
  · rw [← i.run z,spill,Clear.run_comp,← Clear.run_id _ _ z]
    exact Clear.run_congr _ _ _ (p.applies.retract p.solo.valid p.solo.board.valid)
  rw [i.comm_assoc z p.up.tight k tip.tight,tip.eq z,
    Current.retrieve,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
  exact k.comp z (w.openPane.restrict.tight w.tip_solo.board.valid w.board.valid z.v)

end Pulse

lemma nprod_error
    {A : Type*} [Category* A] [Preadditive A] [RankCat A] {M : A}
    {J : Type} [Fintype J] (f g : J → End M) {B : ℝ} (h : ∀ j, rk (f j - g j) ≤ B) :
    rk (nprod Finset.univ f - nprod Finset.univ g) ≤ Fintype.card J * B := by
  suffices ∀ l : List J, rk ((l.map f).prod - (l.map g).prod) ≤ l.length * B by
    simpa [nprod] using this Finset.univ.toList
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [show _ - _ = (f j * ((l.map f).prod - (l.map g).prod)) +
      (f j - g j) * (l.map g).prod by rw [mul_sub,sub_mul,sub_add_sub_cancel]]
    refine (rk_add_le ..).trans (add_le_add
      ((rk_comp_le_left ..).trans ih) ((rk_comp_le_right ..).trans (h j)))

def Current.tap (w : Current C H z) (x : ℝ) : End (H.bandObj C z) :=
  if k : 0 < x ∧ x ≤ w.spoke.mass then
    (w.pulse_at _ (sub_nonneg.mpr k.2) (sub_lt_self _ k.1)).choose.out
  else 0

lemma Current.get_tap (w : Current C H z) {x : ℝ} (pos : 0 < x) (le : x ≤ w.spoke.mass) :
    ∃ p : Pulse w, w.tap x = p.out ∧ w.spoke.mass - p.n = x := by
  rw [tap,dite_eq_left ⟨pos,le⟩]
  have e := (w.pulse_at _ (sub_nonneg.mpr le) (sub_lt_self _ pos)).choose_spec
  exact ⟨_,rfl,(congrArg _ e).trans (sub_sub_cancel ..)⟩

lemma Current.rank_tap (w : Current C H z) {x : ℝ} (pos : 0 < x) :
    rk (w.wave - w.tap x) ≤ x * ((H.plate C z).capacity / C.R.b) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w.ceiling_le pos.le)
  by_cases le : x ≤ w.spoke.mass
  · obtain ⟨p,a,b⟩ := w.get_tap pos le
    rw [a,← b]; exact p.rank
  rw [tap,dite_eq_right (fun h => le h.2),sub_zero]
  exact w.wave_rank.trans (mul_le_mul_of_nonneg_right (le_of_not_ge le)
    (div_nonneg (Box.volume_nonneg _) C.R.b_pos.le))

namespace Eddy

open BSD.Bound
variable {I : Type} {u : I → ℝ} {H : I → Ribbon} {z : I → Zone}
variable {J : I → Type} [∀ i, Fintype (J i)]
variable {w : ∀ i, J i → Current C (H i) (z i)}

variable (e : Eddy u w)

include e

lemma comp {K : Type} (f : K → I) :
    Eddy (u ∘ f) (fun i => w (f i)) :=
  ⟨e.zone.comp f,fun _ => e.board _,e.skinny.comp f,e.card.comp f,fun _ => e.inj _,
    e.geo.comp (fun a : Sigma (J ∘ f) => ⟨f a.1,a.2⟩),
    e.guard.comp (fun a : Sigma (J ∘ f) => ⟨f a.1,a.2⟩)⟩

lemma mono {v} (l : Lin v u) : Eddy v w :=
  ⟨e.zone.mono l,e.board,e.skinny.mono l,e.card.mono l,e.inj,
    e.geo.mono (l.comp _),e.guard.mono (l.comp _)⟩

lemma tap {x : I → ℝ} (pos : ∀ i, 0 < x i) (inv : ExpLin u (fun i => (x i)⁻¹)) :
    SubQ u (fun i => nprod Finset.univ (fun j => (w i j).tap (x i))) := by
  let P i := ∀ j, x i ≤ (w i j).spoke.mass
  apply Affordable.cases P
  · choose p val gap using fun (i : Subtype P) j => (w i j).get_tap (pos i) (i.property j)
    exact ((e.comp _).pulse p ((inv.comp _).congr (fun _ => congrArg Inv.inv (gap ..).symm))).congr
      fun i => nprod_congr (M:=End _) fun j _ => (val i j).symm
  · apply Affordable.zero.congr
    intro i
    obtain ⟨j,h⟩ := not_forall.mp i.property
    unfold nprod
    symm
    refine List.prod_eq_zero (l:=List.map (fun j => (w i j).tap (x i)) Finset.univ.toList) ?_
    refine List.mem_map.mpr ⟨j,by simp,?_⟩
    rw [Current.tap,dite_eq_right (fun a => h a.2)]

lemma err :
    ∃ f, SubQ u f ∧ ∀ i, rk (nprod Finset.univ (fun j => (w i j).wave) - f i) ≤
      Real.exp (-8 * pace (u i)) := by
  let d i := Fintype.card (J i) * ((H i).plate C (z i)).capacity / C.R.b
  have nn i : 0 ≤ d i :=
    div_nonneg (mul_nonneg (by positivity) (Box.capacity_nonneg _)) C.R.b_pos.le
  let x i := Real.exp (-8 * pace (u i)) / (1 + d i)
  have pos i : 0 < x i := by have := nn i; unfold x; positivity
  refine ⟨_,e.tap pos ?_,fun i => (nprod_error _ _ (fun _ =>
    Current.rank_tap _ (pos i))).trans ?_⟩
  · have m : ExpLin u d :=
      (e.card.expLin.mul (e.skinny.slim_plate e.zone).capacity).div_const _
    refine (((ExpLin.const u 1).add m).mul ((Lin.refl u).pace.const_mul 8).exp).congr fun i => ?_
    simp [x,neg_mul,Real.exp_neg]
  · calc
      _ = x i * d i := by unfold d; ring
      _ ≤ x i * (1+d i) := by gcongr; exacts [(pos i).le, by linarith]
      _ = _ := div_mul_cancel₀ _ (by linarith [nn i])

theorem wave : SubQ u (fun i => nprod Finset.univ (fun j => (w i j).wave)) := by
  apply Affordable.bootstrapA
  obtain ⟨f,p,r⟩ := ((e.comp Prod.fst).mono (lin_boostedScale u)).err
  exact ⟨f,p,Filter.Eventually.of_forall r⟩

end Eddy

variable {X : Ribbon} {j : ℝ}

/-- Swap out the single spoke. -/
def oar (X : Ribbon) (s : Spoke) : Ribbon :=
  { X with star := { X.star with wind := fun _ => s } }

namespace Solo
variable (x : X.Solo C j)
include x
variable {s : Spoke}

lemma oar_shrink (le : s ≤ X.star.spoke j) : X.Shrink (X.oar s) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,fun i h => ?_⟩
  rw [x.one,Finset.mem_singleton] at h
  subst i; exact le

lemma oar_valid (le : s ≤ X.star.spoke j) (v : s.Valid) : (X.oar s).Valid C :=
  (x.oar_shrink le).good x.valid (fun _ _ => v)

lemma dry (e : (X.star.spoke j).mass = 0) (z) : Limits.IsZero (X.bandObj C z) := by
  let Y := X.adjust z.v.spare
  have d : Y.width j = 0 :=
    (congrFun (width_reset ..) j).trans ((X.target_leaf x.mem).trans e)
  have y : Y.Solo C j := ⟨x.valid.adjust _,x.scalar,x.one,d.ge⟩
  rw [Limits.IsZero.iff_id_eq_zero,← rk_eq_zero,
    ← (x.valid.mirror_coincide _).obj z]
  rw [show X.mirror z.v = Y.pane from rfl, y.board.rank]
  apply Box.volume_zero _ j
  rw [plate,y.board.valid.frameRect_ne _ _ _ x.ne]
  exact d.le


/-- Take the whole current. -/
def flow (le : (X.star.spoke j).mass ≤ X.width j) (pane : X.pane = H)
    (z) : Current C H z where
  X := X
  j := j
  solo := x
  pane := pane
  le := le
  inflow := bandRes C H X z
  A := X
  B := X.oar 0
  a := .refl _
  b := x.oar_shrink (fun g => (X.star.spoke j g).nonneg)
  va := x.valid
  vb := x.oar_valid (fun g => (X.star.spoke j g).nonneg) Spoke.valid_zero
  yes := by rw [bandRes_self x.valid, Category.comp_id]
  no := by
    have r : (0 : Spoke) ≤ X.star.spoke j := fun g => (X.star.spoke j g).nonneg
    exact ((x.shrink (x.oar_shrink r) (x.oar_valid r Spoke.valid_zero)).dry
      Spoke.mass_zero z).eq_of_tgt _ _
  gain := 0
  ok := Eligible.whole _ _

end Solo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
