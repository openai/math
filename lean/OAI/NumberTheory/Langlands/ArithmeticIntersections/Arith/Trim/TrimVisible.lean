module

public import OAI.NumberTheory.Langlands.WireSys.MetricClosure
public import OAI.NumberTheory.Langlands.Sized
import Mathlib.SetTheory.Cardinal.Arithmetic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim.TrimRecast
import OAI.NumberTheory.Langlands.AFExact

/-!
# Visible cuts as a wire subsystem
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim

open CategoryTheory.Langlands

open scoped Ac

variable {R T L : Arith}

lemma cyl (Y) {X : L.C} (p : Sb X) :
    L.ηT.wireSys.ten.cyl Y (L.η.sub p) = L.η.sub ((p.incl ▷ₐ Y).range) := by
  change (L.ηT.mul X Y).hom.push ((tRight (L.η Y)).sub (L.η.sub p)) = _
  rw [L.exact.sub_range]
  change (L.ηT.mul X Y).hom.push ((tRight (L.η Y)).sub (L.η.map p.incl).range) = _
  rw [(tRight_exact _).sub_range, ← Mor.range_seq]
  change (L.ηT.map p.incl ▷ₐ L.ηT Y ≫ₐ (L.ηT.mul X Y).hom).range = _
  rw [L.ηT.mul_nat_right,
    (IsoA.hom_epic _).range_seq]

noncomputable def rationalCuts (L : Arith) : L.ηT.wireSys.Sub where
  mem {X} p := p ∈ Set.range (L.η.sub (X := X))
  top := ⟨⊤, L.η.sub_top⟩
  bot := ⟨⊥, L.η.sub_bot⟩
  inf := by rintro _ _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨_, L.exact.sub_inf p q⟩
  sup := by rintro _ _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨_, L.exact.sub_sup p q⟩
  map f := by rintro _ ⟨p,rfl⟩; exact ⟨_, L.exact.sub_push f p⟩
  pre f := by rintro _ ⟨p,rfl⟩; exact ⟨_, L.exact.sub_pull f p⟩
  cyl Y := by rintro _ _ ⟨p,rfl⟩; exact ⟨_, (cyl Y p).symm⟩

open Cardinal

theorem pred_size (S : L.ηT.wireSys.Sub) (κ : Cardinal) (hi : ℵ₀ ≤ κ)
    (h : L.SizeLE κ) (X) : #(S.sys.pred X) ≤ κ := by
  apply (mk_le_of_injective S.incl.injective).trans
  change #(Sb (L.η X)) ≤ _
  let f (i : Σ Y, Mor Y (L.η X)) := i.2.range
  have surj : Function.Surjective f := fun p => ⟨⟨_,p.incl⟩,p.range_incl⟩
  refine (mk_le_of_surjective surj).trans ?_
  rw [mk_sigma]
  exact (sum_le_mk_mul_iSup _).trans (mul_le_of_le hi h.g.obj (ciSup_le' (h.g.mor · _)))

public theorem realize_visible [HasWireExtensions.{0}] [TensorRealization.{0}]
    (L : Arith) [L.ηT.wireSys.Independent] [L.ηT.wireSys.Complete]
    (rev : ∀ {A B : WireSys L.C} (e : A.Emb B), e.Surjective → B.Emb A) :
    HasTrim L := by
  let S := (rationalCuts L).metricClosure
  obtain ⟨D,_,_,_,_,_,F,e,d,he,size⟩ := S.sys.exists_sized
  let r := rev e he
  obtain ⟨g,i,h,cuts⟩ := d.exists_wire_extension (S.incl.comp r)
  refine recast F g (fun κ hi h => size κ hi h.c.obj (pred_size S κ hi h)) d h.exact h.len_eq i ?_
  intro X p
  rw [cuts]
  exact S.incl_mem (r p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim
