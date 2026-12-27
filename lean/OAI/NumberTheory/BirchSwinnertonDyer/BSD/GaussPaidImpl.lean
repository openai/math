module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Green
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cross

/-!
# Gaussian matrix-entry change of center
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P5
open P4 P4.Wide Band.Hom Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Type*} [Ring R] [Price (Raw R)]

omit [Price (Raw R)] in
private lemma fangs {X Y A B : Band (Raw R)}
    {f : X ⟶ Y} {a : Y ⟶ A} {b : Y ⟶ B} (ah : a.Fits 1) (bh : b.Fits 1)
    (jaw : ∀ l r, ∃ s t,
      a.app (ah.refl l) (ah.refl r) ≫ s + b.app (bh.refl l) (bh.refl r) ≫ t = 𝟙 _)
    {x y} (ha : Allows (f ≫ a) x y) (hb : Allows (f ≫ b) x y) :
    f.Allows x y := by
  obtain ⟨l,p⟩ := f.low x
  obtain ⟨_,q⟩ := f.high y
  obtain ⟨s,t,e⟩ := jaw l y
  rw [← f.app_eq_zero p q, ← Category.comp_id (f.app p q), ← e, Preadditive.comp_add,
    app_app_assoc, app_app_assoc, app_zero_of _ _ _ ha, app_zero_of _ _ _ hb,
    Limits.zero_comp, Limits.zero_comp, add_zero]

variable {I : Type} {u : I → ℝ} {X Y A B : I → Band (Raw R)}
variable {r : Rate}

lemma PaidBand.jaw {f : ∀ i, X i ⟶ Y i} (y : QuickBand u Y)
    {a : ∀ i, Y i ⟶ A i} {b : ∀ i, Y i ⟶ B i}
    (ah : ∀ i, (a i).Fits 1) (bh : ∀ i, (b i).Fits 1)
    (jaw : ∀ {l r}, ExpLin u l → ExpLin u r →
      Jaw u (fun i => (a i).app ((ah i).refl (l i)) ((ah i).refl (r i)))
            (fun i => (b i).app ((bh i).refl (l i)) ((bh i).refl (r i))))
    (fa : PaidBand r u (fun i => f i ≫ a i)) (fb : PaidBand r u (fun i => f i ≫ b i)) :
    PaidBand r u f := by
  have allows i {x y} := fangs (f:=f i) (ah i) (bh i)
    (fun l r =>
      let ⟨_,_,_,_,e⟩ := jaw (ExpLin.const _ l) (ExpLin.const _ r)
      ⟨_,_,e i⟩) (x:=x) (y:=y)
  refine ⟨fa.src,y,fun hl => ?_,fun hr => ?_,fun hl hr hm hn p q => ?_⟩
  · obtain ⟨_,h,k⟩ := fa.low hl
    obtain ⟨_,h',k'⟩ := fb.low hl
    exact ⟨_,h.min h',fun i => allows i
      ((k i).mono le_rfl inf_le_left) ((k' i).mono le_rfl inf_le_right)⟩
  · obtain ⟨_,h,k⟩ := fa.high hr
    obtain ⟨_,h',k'⟩ := fb.high hr
    exact ⟨_,h.max h',fun i => allows i
      ((k i).mono le_sup_left le_rfl) ((k' i).mono le_sup_right le_rfl)⟩
  · obtain ⟨s,t,hs,ht,e⟩ := jaw hm hn
    have h := fa.app hl hr hm hn
      (fun i => (p i).comp ((ah i).refl _)) (fun i => (q i).comp ((ah i).refl _))
    have k := fb.app hl hr hm hn
      (fun i => (p i).comp ((bh i).refl _)) (fun i => (q i).comp ((bh i).refl _))
    refine ((h.comp hs.of_lin).add (k.comp ht.of_lin)).congr fun i => ?_
    symm
    rw [← Category.comp_id ((f i).app _ _), ← e i, Preadditive.comp_add, app_app_assoc, app_app_assoc]

end BSD.P5
namespace BSD.P4.Ribbon
open P5 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Common Wide

section
variable {C : Context} {X Y Z : Ribbon}
variable {f g : X.wide C ⟶ Y.wide C} {φ ψ : Signal X Y}

private lemma inkSmul (h : Writes f φ) (n : ℤ) : Writes (n • f) (n • φ) := by
  induction n using Int.induction_on with
  | zero => simpa using Writes.zero h.src h.tgt h.le
  | succ n ih => simpa [add_smul] using ih.add h
  | pred n ih => simpa [sub_smul] using ih.sub h

private lemma bandSmul (v) (n : ℤ) :
    (n • f).localMap v = n • f.localMap v :=
  map_zsmul (⟨⟨fun f => f.localMap v, rfl⟩, fun _ _ => rfl⟩ :
    (X.wide C ⟶ Y.wide C) →+ ((X.wide C).band v ⟶ (Y.wide C).band v)) n f

private lemma inkRes (hf : Writes f φ) (hg : Writes g ψ)
    (r : Link C Y Z) (e : ∀ ℓ t g, Z.star.Positive t g → φ ℓ g = ψ ℓ g)
    (v) :
    f.localMap v ≫ (res C Y Z).localMap v =
      g.localMap v ≫ (res C Y Z).localMap v := by
  rw [← Wide.Hom.localMap_comp,← Wide.Hom.localMap_comp]
  congr 1
  exact ((hf.comp r.writes).congr (fun ℓ _ g p => congrArg _ (e ℓ _ g p))).unique
    (hg.comp r.writes)
end

namespace Skinny
variable {I : Type} {C : Context} {u : I → ℝ} {X Y : I → Ribbon}
variable {f : ∀ i, (X i).wide C ⟶ (Y i).wide C}

private lemma paidGaussNe (hx : Skinny C u X) (hy : Skinny C u Y)
    (ne : ∀ i, (X i).star.root ≠ (Y i).star.root)
    (p : I → Nat.Primes) (hp : ExpLin u (fun i => (p i).val))
    (odd : ∀ i, (p i).val ≠ 2)
    (short : ∀ i, (Y i).ShortAt (p i))
    (base : ∀ i, (X i).base = (Y i).base)
    (n : I → ℤˣ → ℤ) (hn : ∀ s, ExpLin u (fun i => n i s))
    (writes : ∀ i, Writes (f i) (fun ℓ g =>
      n i (gaussChar (g (X i).star.root / g (Y i).star.root)) •
        signal (X i) (Y i) (identity _ _) ℓ g)) :
    PaidBand .subq u (fun i => (f i).localMap (.finite (ratPlace (p i)))) := by
  let j i := (X i).star.root
  let v i : Place ℚ := .finite (ratPlace (p i))
  have hv : ExpLin u (fun i => (v i).size) := hp
  have a i : j i ∈ (Y i).leaves :=
    (Y i).mem_leaves.mpr ⟨(writes i).le.1 (X i).star.root_mem, ne i⟩
  let m s i := (res C (Y i) (teeth Y j s i)).localMap (v i)
  have fit s i : (m s i).Fits 1 := (hy.tight_green j s i _).strict
  have wing s : PaidBand .subq u (fun i => (f i).localMap (v i) ≫ m s i) := by
    have paid := hx.paidRes hy hv (fun i => (writes i).le) base
    have r := hy.paidRes (hy.green j s) hv (fun i => (green_shrink ..).le) (fun _ => rfl)
    refine ((paid.zsmul (hn s)).comp r).congr fun i => ?_
    rw [← bandSmul]
    have l := (hx.switch_mono hy (writes i).le (base i).le).link (hx.valid i) (hy.valid i)
    exact inkRes (inkSmul l.writes _) (writes i)
      (hy.tight_green j s i (v i)).toLink (fun ℓ _ g h => by
        have e : gaussChar (g (X i).star.root / g (Y i).star.root) = s :=
          (Y i).green_arg (j i) s (a i) h
        simp [e]) _
  refine PaidBand.jaw (hy.quickBand hv) (fit 1) (fit (-1)) ?_ (wing _) (wing _)
  intro l r hl hr
  let z i : Zone := ⟨v i,l i,r i⟩
  have e s : (fun i => (m s i).app ((fit s i).refl (l i)) ((fit s i).refl (r i))) =
      bite C Y z j s := funext fun i => ((hy.tight_green j s i _).bandRes_eq (z i)).symm
  rw [e,e]
  exact hy.jaw ⟨hv,hl,hr⟩ a p (fun _ => rfl) odd short

lemma paid_gauss_aux (hx : Skinny C u X) (hy : Skinny C u Y)
    (p : I → Nat.Primes) (hp : ExpLin u (fun i => (p i).val))
    (odd : ∀ i, (p i).val ≠ 2)
    (short : ∀ i, (Y i).ShortAt (p i))
    (base : ∀ i, (X i).base = (Y i).base)
    (n : I → ℤˣ → ℤ) (hn : ∀ s, ExpLin u (fun i => n i s))
    (writes : ∀ i, Writes (f i) (fun ℓ g =>
      n i (gaussChar (g (X i).star.root / g (Y i).star.root)) •
        signal (X i) (Y i) (identity _ _) ℓ g)) :
    PaidBand .subq u (fun i => (f i).localMap (.finite (ratPlace (p i)))) := by
  have hv : ExpLin u (fun i => (Place.finite (ratPlace (p i))).size) := hp
  have paid := (hx.paidRes hy hv (fun i => (writes i).le) base).zsmul (hn 1)
  refine PaidBand.cases paid.src paid.tgt (fun i => (X i).star.root = (Y i).star.root) ?_ ?_
  · refine (paid.reindex _).congr fun ⟨i,h⟩ => ?_
    dsimp only
    rw [← bandSmul]
    congr 1
    have l := (hx.switch_mono hy (writes i).le (base i).le).link (hx.valid i) (hy.valid i)
    exact (inkSmul l.writes _).unique ((writes i).congr (fun _ _ _ _ => by simp [h]))
  · exact (hx.comp _).paidGaussNe (hy.comp _) (fun i => i.2) _ (hp.comp _)
      (fun _ => odd _) (fun _ => short _) (fun _ => base _) _
      (fun s => (hn s).comp _) (fun _ => writes _)

end Skinny
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
