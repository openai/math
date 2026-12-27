module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Ensemble
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Level

/-!
# Stream dropping a delay

`Stream.Lift.taper` says that if a stream lands, and its entries
are delayed, then its trim also lands with the reduced pole budget,
given sufficient width.

The idea: wide landing is a congruence between the output stream
and the wire read after acting by the gauge matrix. On the delayed
prefix where the output vanishes, invertibility of the matrices
implies the read itself vanishes mod the modulus. So we can lift
to the tighter pole.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open _root_.CategoryTheory CategoryTheory Limits
open scoped _root_.Matrix



lemma Here.eq {x : PlaceOver arch} {γ : ArchSector} (h : Here x γ) : γ = sector x :=
  ArchSector.ext_of_places fun _ =>
    NumberField.InfinitePlace.ext _ _ (fun _ => (h _).trans (here_sector x _).symm)

variable {A : Type*} [AddCommGroup A] {m : ℕ} {x y z : A}

namespace Congruent

lemma symm (h : Congruent m x y) : Congruent m y x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨-a,by rw [smul_neg, ← ha]; abel⟩

lemma trans (h : Congruent m x y) (g : Congruent m y z) : Congruent m x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b,by rw [smul_add, ← ha, ← hb]; abel⟩

lemma smul_mod (x : A) (a b : ℤ) (h : (a : ZMod m) = b) : Congruent m (a • x) (b • x) := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h.symm
  exact ⟨c • x,by rw [← sub_smul, hc, mul_smul, natCast_zsmul]⟩

lemma matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hu : IsUnit (M.castInt (ZMod m)))
    (f : ι → A) (h : ∀ a, Congruent m (∑ b, M a b • f b) 0)
    (c : ι) : Congruent m (f c) 0 := by
  obtain ⟨N,hN⟩ : ∃ N : Matrix ι ι ℤ, (N*M).castInt (ZMod m) = 1 := by
    refine ⟨hu.unit.inv.map (Function.surjInv ZMod.intCast_surjective), ?_⟩
    rw [Matrix.castInt_mul]
    exact (congrArg (· * _) (Matrix.ext fun i j => Function.surjInv_eq ZMod.intCast_surjective _)).trans
      hu.unit.inv_val
  have g := Congruent.sum (fun a => (h a).zsmul (N c a))
  simp only [smul_zero, Finset.sum_const_zero, Finset.smul_sum, ← mul_smul] at g
  rw [Finset.sum_comm] at g
  simp only [← Finset.sum_smul, ← Matrix.mul_apply] at g
  rw [show f c = ∑ b, (1 : Matrix ι ι ℤ) c b • f b by simp [Matrix.one_apply,ite_smul]]
  refine (Congruent.sum fun b => smul_mod (f b) _ _ ?_).trans g
  rw [← Matrix.castInt_one] at hN
  exact congrFun (congrFun hN.symm c) b

end Congruent

namespace Stream

variable {D : Type*} [Category* D] [Preadditive D] {W : Pole ⥤ D} (hW : Rect.Binary 0 W)
  {X : D} {C : SectorRep} {r s : ℝ} {f : Stream C W X r} {Z Y : Pole}
  {p : Nat.Primes} {n : ℕ} {wire : C.ι → (X ⟶ W.obj Y)}

lemma Lift.congr_wire (h : f.Lift Y p n wire) {w : C.ι → (X ⟶ W.obj Y)}
    (hw : ∀ b, Congruent (p.val ^ n) (wire b) (w b)) : f.Lift Y p n w :=
  fun z U M hM a => (h z U M hM a).trans <| Congruent.sum fun b => ((hw b).comp _).zsmul _

include hW

lemma Lift.vanish (h : f.Lift Y p n wire) (hd : f.Delayed s) (a) :
    Congruent (p.val ^ n) (wire a ≫ (archBand r s).read W Y) 0 := by
  let g (x : PlaceOver arch) := (C.G p n (sector x)).transpose
  have gl : IsLocallyConstant g := ((C.lc p n).comp_continuous sector.continuous).comp Matrix.transpose
  obtain ⟨I,U,y,part,hu⟩ := exists_partition (fun y x => g x = g y)
    (fun x => ⟨⟨g ⁻¹' {g x}, ⟨isOpen_compl_iff.mp (gl ({g x}ᶜ)), gl _⟩⟩, rfl,x,fun _ hx => hx⟩)
  let v b := wire b ≫ (archBand r s).read W Y
  have van i : Congruent (p.val ^ n) (v a ≫ (archBand r s).mask W (U i)) 0 := by
    let M := (g (y i)).map (Function.surjInv ZMod.intCast_surjective)
    have hm : M.castInt (ZMod (p.val ^ n)) = g (y i) :=
      Matrix.ext fun _ _ => Function.surjInv_eq ZMod.intCast_surjective _
    refine Congruent.matrix M (by rw [hm]; exact (Matrix.isUnit_transpose _).mpr (C.unit ..))
      (fun b => v b ≫ (archBand r s).mask W (U i)) (fun j => ?_) a
    have k := h s (U i) M (fun x hx γ hγ => by rw [hγ.eq, hm]; exact (hu i x hx).symm) j
    rw [hd j,zero_comp] at k
    simp only [v,Category.assoc]
    exact k.symm
  have k := Congruent.sum van
  simp only [← emit_flag hW, ← Preadditive.comp_sum, ← map_sum, part.sum, emit_one,
    Category.comp_id, Finset.sum_const_zero] at k
  exact k

/-- Lower a lift when trimming the stream. -/
lemma Lift.taper (h : f.Lift Y p n wire) (hd : f.Delayed s) (hrs : r ≤ s)
    (hz : High arch s Z) (hy : High arch r Y)
    (he : Y = Z + (s-r) • Pole.atBase arch) (hw : 0 ≤ Z.width) :
    ∃ narrow, (f.trim hW s).Lift Z p n narrow := by
  have le : Z ≤ Y :=
    he.ge.trans' (le_add_of_nonneg_right <| smul_nonneg (by linarith) (Pole.atBase_nonneg _))
  have depth : Y - (archBand r s).depth = Z := by
    rw [Pane.band_depth, posPart_eq_self.mpr (sub_nonneg.mpr hrs), he, add_sub_cancel_right]
  have split : Rect.Ses (W.go le) ((archBand r s).read W Y) := by
    have w : (archBand r s).depth.width ≤ Y.width := by
      rwa [← sub_nonneg, ← Pole.width_sub, depth]
    clear he; subst Z
    exact Lens.read_ses hW (hy.matches s).lens w
  obtain ⟨i,proj,hp⟩ := split
  refine ⟨fun b => wire b ≫ proj, f.lift_trim hW hrs hd le hy hz (fun _ => rfl)
    (h.congr_wire fun b => ?_)⟩
  have e := congrArg (wire b ≫ ·) hp.total
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc (wire b) (Pane.read ..),
    Category.comp_id] at e
  have k := (h.vanish hW hd b).comp i
  rw [zero_comp] at k
  exact (e ▸ (Congruent.refl.add k)) |>.trans (by rw [add_zero]; exact Congruent.refl)

end Stream
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
