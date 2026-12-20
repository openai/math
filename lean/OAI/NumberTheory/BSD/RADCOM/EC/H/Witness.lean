module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.BoundaryLES

/-!
# Boundary witnesses under base change and pullback

Čech witnesses make sense even when the sequence isn't exact.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


namespace Bundle

open Cech
variable {V : Bundle X m} {P : Bundle X p} {a : Matrix p m X.Fn}
variable {W : ι → Space A} {Q : ∀ i, Bundle (W i) q} {b : ∀ i, Matrix q p (W i).Fn}
variable {ha : a ∈ V.hom P} {u : ∀ i, W i ⟶ X}
  {hb : ∀ i, b i ∈ (P.pull (u i)).hom (Q i)}
variable {T : κ → X.Sub} {n : ℕ}

variable {x : ∀ i, (Q i).H n} {y : V.H (n+1)}

section

lemma cxPre_base {D : Bundle Y q} {b : Matrix q p Y.Fn} (φ : A →+* B)
    (u : Y ⟶ X) (hb : b ∈ (P.pull u).hom D) (d : (complex P T).obj n) :
    (cxPre (P := P.base φ) (u.base φ) (extend_mem φ hb : _) (Cech.base T φ)).f n ((cxBase P T φ).f n d) =
      (cxBase _ _ φ).f n ((cxPre u hb T).f n d) := by
  apply cochain_ext
  intro w R x hx
  rw [read_pre,read_base]
  exact (read_pre u hb d w (R:=R.restrict φ) x hx).symm

lemma cxMap_base (φ : A →+* B) (ha : a ∈ V.hom P) (d : (complex V T).obj n) :
    (cxMap (Cech.base T φ) (extend_mem φ ha)).f n ((cxBase V T φ).f n d) =
      (cxBase _ _ φ).f n ((cxMap T ha).f n d) :=
  cochain_ext fun _ _ _ _ => by rw [read_map,read_base,read_base,read_map]; rfl

lemma BoundaryFamily.base [X.Admissible] [∀ i, (W i).Admissible]
    (h : BoundaryFamily ha u hb x y) (φ : A →+* B) :
    BoundaryFamily (extend_mem φ ha) (fun i => (u i).base φ)
      (fun i => (extend_mem φ (hb i) : _))
      (fun i => (Q i).Hbase φ n (x i)) (V.Hbase φ (n+1) y) := by
  obtain ⟨_,T,hT,c,d,z,hd,hc,hx,hy⟩ := h
  refine ⟨_,_,basic_base hT φ,
    (cxBase V T φ).z _ c,(cxBase P T φ).f _ d,
    fun i => (cxBase (Q i) (Cech.pull T (u i)) φ).z _ (z i), ?_,?_,?_,?_⟩
  · intro i
    exact (cxPre_base φ _ (hb i) d).trans (congrArg _ (hd i))
  · rw [Cx.Map.z_val,cxMap_base φ ha,Cx.Map.commute,hc]
  · intro i
    exact (cls_base (basic_pull hT (u i)) φ (z i)).trans (congrArg _ (hx i))
  · exact (cls_base hT φ c).trans (congrArg _ hy)

end

variable {m' p' q' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p']
  [Fintype q'] [DecidableEq q']
variable {V' : Bundle Y m'} {P' : Bundle Y p'}
variable {c : Matrix m' m Y.Fn} {d : Matrix p' p Y.Fn}

lemma cls_pre [X.Admissible] [Y.Admissible] (hT : BasicCover T)
    (v : Y ⟶ X) (hc : c ∈ (V.pull v).hom V') (z : (complex V T).Z n) :
    cls _ _ _ ((cxPre v hc T).z n z) = Hmap hc n (V.Hpull v n (cls _ _ _ z)) :=
  (cls_map (basic_pull hT v) hc ((cxPull _ _ _).z n z)).trans
    (congrArg _ (cls_pull hT v z))

private lemma read_eq (f : (complex P T).obj n) (w : Word κ (n+1)) {R} {s t : X R}
    (hs : meet T w s) (ht : meet T w t) (eq : s = t) :
    read f w s hs = read f w t ht := by subst t; rfl

section

variable [∀ i, (W i).Admissible]

private lemma lift_right [Z.Admissible] {D : Bundle Z q'} {e : Matrix q' p' Z.Fn}
    (hT : BasicCover T) (hb : ∀ i, b i ∈ (P.pull (u i)).hom (Q i))
    (f : (complex P T).obj n)
    (z : ∀ i, (complex (Q i) (Cech.pull T (u i))).Z n)
    (hz : ∀ i, (cxPre (u i) (hb i) T).f n f = (z i).val)
    (hx : ∀ i, cls _ _ _ (z i) = x i)
    (v : Y ⟶ X) (hd : d ∈ (P.pull v).hom P')
    (w : Z ⟶ Y) (he : e ∈ (P'.pull w).hom D)
    (x' : D.H n)
    (h : (e * d.map w.comap = 0 ∧ x' = 0) ∨
      ∃ (i : ι) (r : Z ⟶ W i) (a : Matrix q' q Z.Fn) (ha : a ∈ ((Q i).pull r).hom D),
        r ≫ u i = w ≫ v ∧
        e * d.map w.comap = a * (b i).map r.comap ∧
        Hmap ha n ((Q i).Hpull r n (x i)) = x') :
    ∃ z' : (complex D (Cech.pull (Cech.pull T v) w)).Z n,
      (cxPre w he _).f n ((cxPre v hd T).f n f) = z'.val ∧ cls _ _ _ z' = x' := by
  rcases h with ⟨he0,rfl⟩ | ⟨i,r,a,ha,eq,k,rfl⟩
  · refine ⟨0,cochain_ext ?_,map_zero _⟩
    intro Wd R s hs
    rw [read_pre,read_pre,←Matrix.mul_assoc]
    have k := congrArg (fun m => m.map (Fn.eval s)) he0
    rw [Matrix.map_mul,Mat.map_zero] at k
    exact (congrArg (· * _) k).trans (Matrix.zero_mul _)
  · have ref : Refines (Cech.pull (Cech.pull T v) w) (Cech.pull (Cech.pull T (u i)) r) id := by
      change Refines (Cech.pull T (w ≫ v)) (Cech.pull T (r ≫ u i)) id
      rw [eq]; exact .refl _
    refine ⟨(cxRef _ ref).z n ((cxPre r ha _).z n (z i)),?_,?_⟩
    · rw [Cx.Map.z_val,Cx.Map.z_val,←hz]
      refine cochain_ext fun Wd _ s hs => ?_
      rw [read_pre,read_pre,read_ref,read_pre,read_pre,←Matrix.mul_assoc,
        ←Matrix.mul_assoc (a.map _)]
      apply congrArg₂ (· * ·)
      · have k' := congrArg (fun m => m.map (Fn.eval s)) k
        rw [Matrix.map_mul,Matrix.map_mul] at k'
        exact k'
      · exact read_eq f Wd _ _ (congrArg (fun g : Z ⟶ X => g s) eq.symm)
    · rw [cls_ref (basic_pull (basic_pull hT _) _) (basic_pull (basic_pull hT _) _),
        cls_pre (basic_pull hT _),hx]

end

variable {ρ : Type} {W' : ρ → Space A} {Q' : ∀ j, Bundle (W' j) q'}
variable {u' : ∀ j, W' j ⟶ Y} {b' : ∀ j, Matrix q' p' (W' j).Fn}
variable {a' : Matrix p' m' Y.Fn}

lemma BoundaryFamily.map [X.Admissible] [Y.Admissible]
    [∀ i, (W i).Admissible] [∀ j, (W' j).Admissible]
    (h : BoundaryFamily ha u hb x y)
    (ha' : a' ∈ V'.hom P') (hb' : ∀ j, b' j ∈ (P'.pull (u' j)).hom (Q' j))
    (v : Y ⟶ X) (hc : c ∈ (V.pull v).hom V') (hd : d ∈ (P.pull v).hom P')
    {x' : ∀ j, (Q' j).H n}
    (left : a' * c = d * a.map v.comap)
    (right : ∀ j, (b' j * d.map (u' j).comap = 0 ∧ x' j = 0) ∨
      ∃ (i : ι) (r : W' j ⟶ W i) (s : Matrix q' q (W' j).Fn)
          (hs : s ∈ ((Q i).pull r).hom (Q' j)),
        r ≫ u i = u' j ≫ v ∧
        b' j * d.map (u' j).comap = s * (b i).map r.comap ∧
        Hmap hs n ((Q i).Hpull r n (x i)) = x' j) :
    BoundaryFamily ha' u' hb' x' (Hmap hc _ (V.Hpull v _ y)) := by
  obtain ⟨κ,T,hT,r,f,z,hz,hr,hx,hy⟩ := h
  choose z' hz' hx' using fun j =>
    lift_right hT hb f z hz hx v hd (u' j) (hb' j) (x' j) (right j)
  refine ⟨κ,_,basic_pull hT v,
    (cxPre v hc T).z _ r,(cxPre v hd T).f _ f,z',hz',?_,hx',
    (cls_pre hT v hc r).trans (congrArg (fun t => Hmap hc _ (V.Hpull v _ t)) hy)⟩
  rw [Cx.Map.commute,←hr,Cx.Map.z_val]
  refine cochain_ext fun w _ t ht => ?_
  rw [read_map,read_pre,read_pre,read_map,←Matrix.mul_assoc,
    ←Matrix.mul_assoc (d.map _)]
  have k := congrArg (fun m => m.map (Fn.eval t)) left
  rw [Matrix.map_mul,Matrix.map_mul] at k
  exact congrArg (· * _) k

end Bundle
end OAI.NumberTheory.BSD.RADCOM.AG
