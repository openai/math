module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Rail

/-!
# Reading both ends of a sequence from a cone
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom

open Common Plate

open Cord Function

/-- Transport ends of a short exact sequence; identify its class. -/
theorem ends {X Y Z A C : Cord meshQ} {i p}
    (h : X.SeqQ Y Z i p)
    {f e} (hf : X.HomQ A f) (he : C.HomQ Z e)
    (bf : Bijective f) (be : Bijective e)
    (g : A.space →ₗ[ℚ] X.space) (fg : ∀ x, f (g x) = x) :
    ∃ q, ∃ h' : A.SeqQ Y C (i ∘ₗ g) q,
      h'.cls = hf.push (he.pull h.cls) ∧ ∀ y, e (q y) = p y := by
  let l := LinearEquiv.ofBijective f bf
  let r := LinearEquiv.ofBijective e be
  have lo : X.OverQ A l := hf
  have ro : C.OverQ Z r := he
  obtain rfl : g = l.symm.toLinearMap :=
    LinearMap.ext fun x => l.injective ((fg x).trans (l.apply_symm_apply x).symm)
  have h' : A.SeqQ Y C (i ∘ₗ l.symm.toLinearMap) (r.symm.toLinearMap ∘ₗ p) :=
    ⟨h.left.comp lo.symm, ro.symm.comp h.right,
      fun _ => (h.inj ()).comp l.symm.injective,
      fun _ y => r.symm.map_eq_zero_iff.trans
        ((h.ex () y).trans l.symm.surjective.exists),
      fun _ => r.symm.surjective.comp (h.surj ())⟩
  refine ⟨_,h', ?_, fun y => r.apply_symm_apply _⟩
  have t := h'.naturality h lo.symm (hom_id Y) he (fun _ _ => rfl)
    (fun _ y => (r.apply_symm_apply _).symm)
  rw [← t,hf.push_push_id lo.symm (fun _ => LinearMap.ext fun x => l.apply_symm_apply x)]

open M

private lemma view_seq {Y T K : Obj} {u : Y ⟶ᵈ T}
    (c : Dia.ConeView u K) (hu : u.BQ = 0) (i j) (e : i+1=j) :
    (Y.cordNQ i).SeqQ (K.cordNQ j) (T.cordNQ j)
      (c.π.BQPiece i j e) (c.ι.BQPiece j j (add_zero _)) := by
  have s := c.lesBQ
  rw [hu] at s
  refine ⟨c.π.cordBQPiece ..,c.ι.cordBQPiece ..,fun _ => ?_,
    fun _ => DG.exact_sliceMap s.right i j j e (add_zero _),
    fun _ x => (DG.exact_sliceMap s.left j j j (add_zero _) (add_zero _) x).mp rfl⟩
  refine (injective_iff_map_eq_zero _).mpr fun x z => ?_
  obtain ⟨y,rfl⟩ := (DG.exact_sliceMap s.middle i i j (add_zero _) e x).mp z
  rfl

private lemma view_cls {Y T K : Obj} {u : Y ⟶ᵈ T}
    (c : Dia.ConeView u K) (hu : u.BQ = 0) (i j) (e : i+1=j) (r) :
    ((view_seq c hu i j e).twist r).cls =
      ((u.coneSeqN_full hu i j e).twist r).cls := by
  rw [Seq.cls_eq_cls_iff]
  refine ⟨_,((u.view.iso c).hom.cordBQPiece j j (add_zero _)).twist r,
    fun _ x => Subtype.ext ?_,fun _ y => Subtype.ext ?_⟩
  · have t := congrArg Dia.Hom.BQ (u.view.iso_π c)
    rw [Dia.Hom.BQ_pre] at t
    exact congrArg (fun f => f x.val) t
  · have t := congrArg Dia.Hom.BQ (u.view.ι_iso c)
    rw [Dia.Hom.BQ_post] at t
    exact congrArg (fun f => f y.val) t

/-- Cone sequence transported by a bottom line on the target and an
even integration arrow into the source. -/
theorem trip {X Y T K : Obj} {i j a b r m : ℤ} (ij : i+1=j) (ia : i+a=1) (br : b+r=m)
    (ev : Even a)
    {u : Y ⟶ᵈ T} (c : Dia.ConeView u K) (hu : u.BQ = 0)
    {y : M T point} (hy : y.Pure j r)
    (line : Bijective (LinearMap.toSpanSingleton ℚ _ (y.evalPiece j)))
    {g : M X Y} (hg : g.Pure a b) (seat : X.BQ.slice 1 →ₗ[ℚ] Y.BQ.slice i)
    (bs : Bijective seat)
    (gs : ∀ v, g.pull (seat v) = v.val) :
    ∃ p : K.BQ.slice j →ₗ[ℚ] ℚ, ∃ h : ((X.cordNQ 1).twist m).SeqQ ((K.cordNQ j).twist r)
        (unit meshQ) (c.π.BQPiece i j ij ∘ₗ seat) p,
      h.cls = (g ≫ᵐ u.m ≫ᵐ y).spark 1 m ∧
      ∀ v, c.ι.BQ v.val = (p v) • y.eval := by
  have inv (v) : g.pullPiece i 1 (seat v) = v :=
    Subtype.ext ((hg.pullPiece_apply i 1 ia _).trans (gs v))
  have bg := (bs.of_comp_iff _).mp (show Bijective (g.pullPiece i 1 ∘ seat) from
    (funext inv : g.pullPiece i 1 ∘ seat = _root_.id) ▸ bijective_id)
  obtain ⟨p,h,k,ep⟩ := ends (C := unit meshQ) (e := LinearMap.toSpanSingleton ℚ _ (y.evalPiece j))
    ((view_seq c hu i j ij).twist r)
    ((hg.cordPiece i 1).raise r m br) (hy.evalPiece_fixed j).hom bg line seat inv
  refine ⟨p,h,?_,fun v => ?_⟩
  · have z : (u.m ≫ᵐ y).Pure j r := (u.pure_m.comp hy).rez (by simp)
    have gh : (u.m ≫ᵐ y).Ghost := by
      ext x
      simp [hu]
    rw [hg.spark_right z gh i (by omega) 1 m br, tw_even _ ev,hy.spark_after_cone u hu i j ij,
      k,view_cls c hu]
  · rw [← hy.evalPiece_val]
    exact congrArg Subtype.val (ep v).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
