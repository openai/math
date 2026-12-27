module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameGrid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PinSupply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Script.Feather

/-! ## Leaf -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

section
variable {w ps d qs e rs f}
variable {x : h.Token u w ps d} {y : h.Token u w qs e} {t' : h.Token u w rs f}

structure Bridge (x : h.Token u w ps d) (y : h.Token u w qs e) : Prop where
  iso : Nonempty (x.obj ≅ y.obj)
  done (M : Memo h) : M.Done x ↔ M.Done y

lemma Bridge.symm (a : Bridge x y) : Bridge y x :=
  ⟨⟨a.iso.some.symm⟩, fun M => (a.done M).symm⟩
lemma Bridge.trans (a : Bridge x y) (b : Bridge y t') : Bridge x t' :=
  ⟨⟨a.iso.some ≪≫ b.iso.some⟩, fun M => (a.done M).trans (b.done M)⟩
lemma Bridge.of_split {f} (g : Arc x y f) (p : IsSplitMono f) (q : IsSplitEpi f) :
    Bridge x y := by
  have : IsIso f := isIso_of_mono_of_isSplitEpi f
  exact ⟨⟨asIso f⟩, fun M => M.done_iff g⟩

end
namespace Script

open QSlot LegTwist

abbrev Pins (u : I → ℝ) (s : Finset ℝ) := List (Cut (NT u s))

variable (x : h.Script u)

abbrev leaf (ps : Pins u s) := QSlot x.page ps

structure Fits (ps : Pins u s) (d : NT u s) : Prop where
  gates : ∃ a, Gates Twist.rectangleHom a ps ∧ a.Nodup
  conc : Concentrated (x.leaf ps) d

variable {x} {ps : Pins u s} {d e : NT u s}

lemma map_pin (i : ↥s) (p : Cut (Ctrl u Pole)) :
    (h.tm u).cut (unaryCut i p) =
      pinCut i ⟨(Scale.cab u k).sc p.val,map_nonneg _ p.property⟩ :=
  Subtype.ext (by
    change (h.tm u).lin (.unary i p.val) = _
    rw [tm_lin,Scale.lin_unary]
    rfl)

namespace Fits

variable (a : x.Fits ps d)

include a in
lemma regular : Regular x.page ps :=
  let ⟨_,g,n⟩ := a.gates
  x.frame.gates_regular x.pm.toIsSheaf g n

include a in
lemma token : h.Token u x.moving (ps.map (h.tm u).cut) d := by
  refine ⟨x.valid,x.still,h.cutsOK _,?_,a.conc.of_iso (QSlot.reindex ..)⟩
  obtain ⟨l,g,n⟩ := a.gates
  apply Rooted.forest (vs := l)
  rw [← List.append_nil (_root_.List.map _ ps), ← List.append_nil l]
  refine Rooted.nil.prepend (List.forall₂_map_right_iff.mpr ?_) (by simpa)
  refine List.Forall₂.imp (fun i q e => ?_) g
  obtain ⟨p,rfl⟩ := e
  change Mark false i ((h.tm u).cut (unaryCut i p))
  rw [map_pin]
  exact .pin _

variable (b : h.Token u x.moving [] d)

private lemma π_cmp :
    (Γmap (π x.page ps)).app d ≫
      (Γmap (QSlot.reindex _ ps (h.tm u)).hom).app d =
    (Γmap (π ((h.wx u).station.X x.moving) _)).app ((h.tm u) d) := by
  erw [← NatTrans.comp_app,← Γmap_comp,π_reindex_hom]
  rfl

lemma proj_mono (p : Mono ((Γmap (π x.page ps)).app d)) :
    IsSplitMono (b.proj a.token) := by
  refine ((b.rep.rel_send a.token.rep _).mono.mp ?_)
  exact (congrArg Mono (π_cmp (ps := ps) (x := x) (d := d))).mp
    (mono_comp _ _)

lemma proj_epi (p : Epi ((Γmap (π x.page ps)).app d)) :
    IsSplitEpi (b.proj a.token) := by
  refine ((b.rep.rel_send a.token.rep _).epi.mp ?_)
  exact (congrArg Epi (π_cmp (ps := ps) (x := x) (d := d))).mp
    (epi_comp _ _)

private lemma both {A : Type*} [Category* A] {x y : A} {f : x ⟶ y} (i : IsIso f) :
    Mono f ∧ Epi f := ⟨inferInstance,inferInstance⟩

lemma over (p : Mono ((Γmap (π x.page ps)).app d)) (q : Epi ((Γmap (π x.page ps)).app d)) :
    Bridge b a.token :=
  .of_split (.proj b a.token) (a.proj_mono b p) (a.proj_epi b q)

open scoped SharedCat.Cut in
lemma bridge (c : x.Fits ps e) (q : Cut (NT u s)) (l : e - q.val = d)
    (ac : SlotAcyclic (RΓ x.page) (q :: ps)) :
    Bridge a.token c.token := by
  subst d
  let j := homOfLE (sub_le_self e q.property)
  have i : IsIso ((x.leaf ps).map j) :=
    (x.pm.toIsSheaf.iso_qslot_iff a.regular).mpr ac e
  let Y := (h.wx u).station.slot x.moving (ps.map (h.tm u).cut)
  have ii : IsIso (Y.map ((h.tm u).functor.map j)) :=
    (NatIso.isIso_map_iff (QSlot.reindex _ ps (h.tm u)) j).mp i
  have z := (sections ..).map_isIso (Y.map ((h.tm u).functor.map j))
  have r := a.token.rep.rel_send c.token.rep ((sections ..).map
    (Y.map ((h.tm u).functor.map j)))
  have f := Arc.inc a.token c.token (leOfHom j)
  have h := both z
  exact .of_split f (r.mono.mp h.1) (r.epi.mp h.2)

end Fits
end Script

end BSD.P4.Context.Covers
end

/-! ## Grid -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Script

open RefinesPole QSlot

variable {A : Type} [Finite A]
open scoped SharedCat.Cut

private lemma fresh_bound (p : Ctrl u Pole) :
    ∃ b : Ctrl u ℝ, ∀ v hv, (∀ i, b i < (v i : Place ℚ).size) →
      ∀ w, P2.apart p (pinCutCtrl Pole v hv w).val := by
  obtain ⟨b,hb,h⟩ := p.controlled.pole_bound
  refine ⟨⟨b,hb⟩,fun v _ l w i => ?_⟩
  rintro (x|z)
  · refine or_iff_not_imp_left.mpr fun hx => ?_
    change (_ * (Pole.atBase (v i)) (.inl x)) = 0
    have le : (x.base.size : ℝ) ≤ b i := (h i).size hx
    rw [Pole.atBase_inl,ite_eq_right,mul_zero]
    exact fun e => (l i).not_ge (e ▸ le)
  · right
    change (_ * (Pole.atBase (v i)) (.inr z)) = 0
    simp

lemma fresh_grid (cuts : A → Cut (NT u s)) (w : Cut (Ctrl u ℝ)) :
    ∃ p : ↥s → Cut (Ctrl u Pole), (∀ i, mass (p i).val = w.val) ∧
      (∀ i j, i ≠ j → Isolated (S := Ctrl u Seam) FrameRule i j (p i) (p j)) ∧
      ∀ a i, P2.apart ((cuts a).val.pole i) (p i).val := by
  choose b hb using fun r : A × ↥s => fresh_bound ((cuts r.1).val.pole r.2)
  obtain ⟨B,hB⟩ := Finite.exists_le b
  obtain ⟨P,n,fresh⟩ := PinBatch.exists_fresh (n := fun _ => Fintype.card ↥s)
    (.const ..) B.expLin
  let e (j : I) := Fintype.equivFinOfCardEq (α := ↥s) (congrFun n j).symm
  let v i j := P.place j (e j i)
  have hv i : ExpLin u (fun j => (v i j).size) :=
    P.exp_upper.of_le' (fun j => (abs_of_nonneg (Nat.cast_nonneg _)).le.trans
      (P.place_size _ _))
  refine ⟨fun i => pinCutCtrl Pole _ (hv i) w, fun _ => mass_pinCutCtrl ..,
    fun i j ij => Isolated.places_ctrl ij (fun t eq => ij
      ((e t).injective (P.place_injective _ eq))) ..,
    fun a i => hb (a,i) (v i) (hv i) (fun j => (hB (a,i) j).trans_lt (fresh j (e j i))) w⟩

abbrev gridList (p : ↥s → Cut (Ctrl u Pole)) (xs : List ↥s) : Pins u s :=
  xs.map (fun i => unaryCut i (p i))

variable (x : h.Script u) (p : ↥s → Cut (Ctrl u Pole))
variable {d : NT u s} {xs : List ↥s}

lemma null_fits (p : d.Null) : d.seam.Fits Set.univ 0 :=
  .of_null (fun _ _ _ _ => p _ _) (fun _ _ => le_rfl)

lemma grid_gates :
    Gates Twist.rectangleHom xs (gridList p xs) :=
  List.forall₂_map_right_iff.mpr (@List.forall₂_refl _ _ ⟨fun i => ⟨p i,rfl⟩⟩ _)

lemma grid_mono (n : xs.Nodup)
    (null : d.Null) (b : ∀ i, x.fee i + d.width i ≤ mass (p i).val) :
    Mono ((Γmap (π x.page (gridList p xs))).app d) := by
  rw [← gridRes_nil,← List.append_nil (gridList p xs)]
  refine x.frame.gates_detect (ws := xs) x.pm.toIsSheaf List.Forall₂.nil (null_fits null)
    (List.forall₂_map_right_iff.mpr ?_) (by simpa)
  rw [zero_add]
  exact @List.forall₂_refl _ _ ⟨fun i => ⟨Set.mem_univ _,p i,rfl,b i⟩⟩ _

lemma Roomy.conc_grid {x : h.Script u} (r : x.Roomy d) {ps : Pins u s}
    (g : Gates Twist.rectangleHom xs ps) (n : xs.Nodup) :
    Concentrated (QSlot x.page ps) d :=
  x.frame.gates_concentrated x.pm.toIsSheaf g n (null_fits r.null)
    (fun i _ => by simpa using r.pays i)

lemma Roomy.cut {x : h.Script u} (r : x.Roomy d) (i : ↥s) (p : Cut (Ctrl u Pole))
    (b : x.fee i + mass p.val ≤ d.width i) :
    x.Roomy (d - (unaryCut i p).val) := by
  refine ⟨r.null.sub (by simp),fun j => ?_⟩
  simp [Twist.width_unary]; split
  · next e => subst j; exact le_sub_iff_add_le.mpr b
  · simpa using r.pays j

lemma grid_epi (n : xs.Nodup) (r : x.Roomy d)
    (b : ∀ i, x.fee i + mass (p i).val ≤ d.width i) :
    Epi ((Γmap (π x.page (gridList p xs))).app d) := by
  induction xs with
  | nil =>
    change Epi ((Γmap (𝟙 x.page)).app d)
    infer_instance
  | cons i xs ih =>
    have reg := x.frame.gates_regular x.pm.toIsSheaf (grid_gates p) n
    have n' := (List.nodup_cons.mp n).2
    have := (reg.head.ses_sections ((r.cut i (p i) (b i)).conc_grid (grid_gates p) n')).epi
    rw [← gridRes_nil]
    erw [← gridRes_trans _ _ (qs := gridList p xs) (List.nil_subset _)
      (List.subset_cons_of_subset _ (.refl _)),gridRes_cons,gridRes_nil]
    exact @epi_comp _ _ _ _ _ _ (ih n') _ this

variable {x}

lemma grid_transfer {e : NT u s} (r : x.Roomy d) (a : x.Roomy e)
    (w : Cut (Ctrl u ℝ))
    (free : ∀ i, x.fee i = 0)
    (m₁ : ∀ i, d.width i = w.val)
    (m₂ : ∀ i, e.width i = w.val) :
    Bridge r.token a.token := by
  obtain ⟨y,h₁,h₂⟩ := exists_ge_ge d e
  obtain ⟨z,l,_⟩ := x.cofinal y
  have ld := h₁.trans l
  have le := h₂.trans l
  let q : Bool → Cut (NT u s)
    | false => ⟨_,sub_nonneg.mpr ld⟩
    | true => ⟨_,sub_nonneg.mpr le⟩
  obtain ⟨p,m,j,b⟩ := fresh_grid q w
  let xs := (Finset.univ : Finset ↥s).toList
  have n : xs.Nodup := Finset.nodup_toList _
  have all (i) : i ∈ xs := by simp [xs]
  have fits (d) : x.Fits (gridList p xs) d :=
    ⟨⟨xs,grid_gates p,n⟩,
     x.frame.gates_full x.pm.toIsSheaf (grid_gates p) n all d⟩
  have ac (k) : SlotAcyclic (RΓ x.page) (q k :: gridList p xs) :=
    x.frame.invariant_grid _ p (fun i => List.mem_map.mpr ⟨i,all i,rfl⟩) j (b k)
  have edge o (u : x.Roomy o) (h : ∀ i, o.width i = w.val) k (qk : z - (q k).val = o) :
      Bridge u.token (fits z).token := by
    refine ((fits o).over _
      (x.grid_mono p n u.null fun i => by rw [m,free,h,zero_add])
      (x.grid_epi p n u fun i => by rw [m,free,h,zero_add])).trans ?_
    exact (fits o).bridge (fits z) (q k) qk (ac k)
  exact (edge d r m₁ false (sub_sub_cancel ..)).trans
    (edge e a m₂ true (sub_sub_cancel ..)).symm

end Script

end BSD.P4.Context.Covers
end

/-! ## Scalar -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Script

def unit (h : C.Covers G s) (u : I → ℝ) : h.Script u where
  w _ := 1
  ctrl := .const _ _

lemma fee_unit (i) : (unit h u).fee i = 0 := by
  ext
  simp [fee,unit]

lemma width_ref (i : ↥s) :
    (reference C.R u s).width i = Ctrl.const u C.R.b := by
  ext
  rw [← baseline_full,width_baseline_apply]
  simp

lemma roomy_unit :
    (unit h u).Roomy (reference C.R u s) :=
  ⟨by simp [reference,Twist.base],fun i => by
    rw [fee_unit,width_ref]; exact fun _ => C.R.b_pos.le⟩

lemma carrier (h : C.Covers G s) (u : I → ℝ) :
    h.Token u (fun _ => 1) [] (reference C.R u s) := roomy_unit.token

variable {d : NT u s} {M : Memo h}

lemma pad (r : (unit h u).Roomy d) (w : Ctrl u ℝ) (l : ∀ i, d.width i ≤ w) :
    ∃ e, d ≤ e ∧ (unit h u).Roomy e ∧ ∀ i, e.width i = w := by
  let p i := (atlas (Ctrl u Pole)).ray false (w - d.width i)
  let e := d + Twist.rectangle p
  have h : d ≤ e := le_add_of_nonneg_right ⟨fun i => map_nonneg _ (sub_nonneg.mpr (l i)),le_rfl⟩
  refine ⟨e,h,⟨r.null.add (by simp),r.pays.trans (Twist.width_mono h)⟩, fun i => ?_⟩
  simp [e,p]

lemma scalar_small (r : (unit h u).Roomy d)
    (narrow : ∀ i j, (unit h u).excess d i j ≤ C.R.b) (seed : M.Seed) :
    M.Done r.token := by
  let w := Ctrl.const u C.R.b
  obtain ⟨e,l,a,p⟩ := pad r w (fun i j => by simpa [w,fee_unit,excess] using narrow i j)
  exact shrink M r.token a.token l (((grid_transfer a roomy_unit ⟨w,fun _ => C.R.b_pos.le⟩
    fee_unit p width_ref).done M).mpr (seed u _))

lemma scalar (seed : M.Seed) : M.Hit u (unit h u).moving [] d := by
  refine fun a => via_room M a (fun _ r =>
    r.narrows M Finset.univ (fun _ => C.R.b_pos) (.const ..) ?_)
  exact fun _ _ e _ b => scalar_small e (fun i => b i (Finset.mem_univ _)) seed

end Script

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
