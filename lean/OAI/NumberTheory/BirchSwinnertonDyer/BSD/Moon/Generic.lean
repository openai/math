module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Generator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Locus

/-!
Spreading over étale neighborhoods. Local constancy on strata.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

set_option autoImplicit false

@[expose] public noncomputable section

namespace BSD.Moon

open Land Plate

variable {X Y : Land} {f : Y ⟶ X}

namespace Box

variable {A B : Box X} {x : X.Pt}

/-- Realize a finite list of germs simultaneously. -/
theorem realize_fin {n : ℕ} (s : Fin n → A.stalk x) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt) (e : f y = x), Et f ∧
      ∀ i, ∃ t : (pull f A).sec, A.castStalk e (t y) = s i := by
  induction n with
  | zero => exact ⟨_,𝟙 _,x,rfl,.id _,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨Y,f,y,rfl,hf,l⟩ := ih (fun i => s i.succ)
    obtain ⟨Z,g,z,rfl,hg,t,e⟩ := (pull f A).realizeSec
      (fun y a => ∃ (Z : Land) (g : Z ⟶ Y) (z : Z.Pt) (e : g z = y), Et g ∧
        ∃ t : (pull (g ≫ f) A).sec, ((pull f A).castStalk e) (t z) = a)
      (fun _ g hg t z => ⟨_,_,z,rfl,hg,t,rfl⟩)
      y (s 0)
    refine ⟨_,_,z,rfl,hg.comp hf, Fin.cases ⟨t,e⟩ fun i => ?_⟩
    obtain ⟨t,e⟩ := l i
    exact ⟨(pull f A).res g t,e⟩

section

variable {T : Type} [AddCommGroup T] [Module.Finite ℤ T]

theorem zero_near (u : T →+ A.sec) (h : ∀ t, u t x = 0) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt),
      Op f ∧ f y = x ∧ ∀ t z, u t (f z) = 0 := by
  obtain ⟨n,s,k⟩ := Module.Finite.exists_fin (R := ℤ) (M := T)
  let U (i : Fin n) := openLocus fun z => u (s i) z = 0
  let V : X.scm.Opens :=
    ⟨⋂ i, (U i : Set X.scm), isOpen_iInter_of_finite fun i => (U i).isOpen⟩
  obtain ⟨y,e⟩ : x ∈ Set.range (X.ι V) := by
    rw [range_ι]
    exact Set.mem_iInter.mpr fun i => ((u _).gl.locus x).mpr (h (s i))
  refine ⟨_,_,y,X.op_ι _,e,fun t z => ?_⟩
  let K := AddSubgroup.toIntSubmodule (((A.eval (X.ι V z)).toAddMonoidHom.comp u).ker)
  suffices (⊤ : Submodule ℤ T) ≤ K from @this t trivial
  rw [← k,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have m : (X.ι V z).top ∈ V := by simpa using Set.mem_range_self (f := (X.ι V)) z
  exact ((u _).gl.locus _).mp (Set.mem_iInter.mp m i)

private theorem spread_free {n : ℕ} (u : (Fin n → ℤ) →+ A.stalk x) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt) (e : f y = x), Et f ∧
      ∃ t : (Fin n → ℤ) →+ (pull f A).sec, ∀ a, A.castStalk e (t a y) = u a := by
  let b := Pi.basisFun ℤ (Fin n)
  obtain ⟨Y,f,y,rfl,hf,r⟩ := realize_fin (fun i => u (b i))
  choose s h using r
  refine ⟨_,_,y,rfl,hf,(b.constr ℤ s).toAddMonoidHom,?_⟩
  have : (((pull f A).eval y).toAddMonoidHom.toIntLinearMap.comp (b.constr ℤ s)) = u.toIntLinearMap :=
    b.ext fun i => by rw [LinearMap.comp_apply,b.constr_basis]; exact h i
  exact DFunLike.congr_fun this

/-- Spread additive maps out of a finitely generated group. -/
theorem spread_add (u : T →+ A.stalk x) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt) (e : f y = x), Et f ∧
      ∃ t : T →+ (pull f A).sec, ∀ a, A.castStalk e (t a y) = u a := by
  obtain ⟨n,p,d⟩ := Module.Finite.exists_fin' ℤ T
  obtain ⟨Y,f,y,rfl,hf,s,h⟩ := spread_free (u.comp p.toAddMonoidHom)
  obtain ⟨Z,g,z,hg,rfl,m⟩ := zero_near (x := y)
    (s.comp (LinearMap.ker p).subtype.toAddMonoidHom)
    (fun a => (h a).trans (show u (p a) = 0 by rw [show p a = 0 from a.2,map_zero]))
  let w := ((pull f A).res g).toAddMonoidHom.comp s
  have e : p.toAddMonoidHom.ker ≤ w.ker :=
    fun a ha => show w a = 0 from sec.ext (m ⟨a,ha⟩)
  obtain ⟨t,ht⟩ := (p.toAddMonoidHom.liftOfSurjective d).symm.surjective ⟨w,e⟩
  have k (a) : t (p a) = w a := DFunLike.congr_fun (congrArg Subtype.val ht) a
  refine ⟨_,_,z,rfl,hg.et.comp hf,t,fun a => ?_⟩
  obtain ⟨a,rfl⟩ := d a
  erw [k a]; exact h a

end

variable {M : DG} [Module.Finite ℤ M] {b : M.BddBelow} {k : ℤ}

theorem zero_near_const (u : (const X M b).raw A) (h : u x = 0) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt),
      Op f ∧ f y = x ∧ rp f u = 0 := by
  obtain ⟨_,f,y,hf,rfl,m⟩ :=
    zero_near (x := x) (const.restrict u).val (DFunLike.congr_fun h)
  exact ⟨_,_,y,hf,rfl,DFunLike.ext _ _ fun z => DFunLike.ext _ _ fun t => m t z⟩

/-- **Spread** a map of complexes with finitely generated source. -/
theorem spread (b : M.BddBelow) (u : M.Hom (A.stalk x) k) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt) (e : f y = x), Et f ∧
      ∃ v : (const Y M b).raw (pull f A),
        v.Closed k ∧ ∀ t, A.castStalk e (v y t) = u t := by
  obtain ⟨Y,f,y,rfl,hf,s,h⟩ := spread_add u.toAddMonoidHom
  let v := const.lift b (DG.iHom.cut k s)
  have e : v y = DG.iHom.ofHom u :=
    DG.iHom.ext_deg fun i t d => by
      erw [const.lift_apply, DG.iHom.cut_apply k s d, sec.part_apply,
        DG.iHom.ofHom_apply]
      erw [show s t y = u t from h t]
      exact (u.map_deg d).eq
  obtain ⟨_,g,z,hg,rfl,m⟩ := zero_near_const (x := y)
    (((const Y M b).raw _).d v) (by rw [raw.d_apply,e]; exact DG.iHom.d_ofHom _)
  exact ⟨_,_,z,rfl,hg.et.comp hf,rp g v,
    ⟨(rp g).deg₀ ((const.lift b).deg₀ (DG.iHom.deg_cut k s)), ((rp g).d_apply₀ v).trans m⟩,
    DFunLike.congr_fun e⟩

namespace Noeth

variable {u : A.raw B}

theorem injective_locus (a : Noeth A) (c : u.Closed k) :
    Patch {x | Function.Injective (u x)} := by
  convert (a.sub c.ker).zero_locus using 1
  ext x
  constructor
  · intro h
    exact ⟨fun s t => Subtype.ext (h ((c.mem_ker.mp s.2).trans (c.mem_ker.mp t.2).symm))⟩
  · intro h
    refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
    exact congrArg Subtype.val ((show Subsingleton _ from h).elim ⟨t,ht⟩ 0)

theorem surjective_locus (a : Noeth B) (c : u.Closed k) :
    Patch {x | Function.Surjective (u x)} := by
  convert (a.quot c.range).zero_locus using 1
  ext x
  constructor
  · intro h
    have z : ∀ t : c.range.quot.stalk x, t = 0 :=
      (c.range.epic_π x).forall.mpr (fun v => (c.range.π_eq_zero x _).mpr (h v))
    exact ⟨fun s t => (z s).trans (z t).symm⟩
  · intro h t
    exact (c.range.π_eq_zero x t).mp ((show Subsingleton _ from h).elim _ _)

theorem bijective_locus (a : Noeth A) (b : Noeth B) (c : u.Closed k) :
    Patch {x | Function.Bijective (u x)} :=
  (a.injective_locus c).inter (b.surjective_locus c)

end Noeth
end Box

/-- A constructible property at a point over the generic point
persists in an open neighborhood (quasi-finite version). -/
theorem Patch.cut_over {s : Set Y.Pt} (h : Patch s) {y : Y.Pt}
    (hf : Ft f) (q : LQF f) (g : Generic (f y)) (m : y ∈ s) :
    ∃ (Z : Land) (j : Z ⟶ Y) (z : Z.Pt), Op j ∧ j z = y ∧ Set.range j ⊆ s := by
  obtain ⟨U,o,e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
    (f.scm.isDiscrete_preimage_singleton (f y).top) y.top (apply_top ..).symm
  let V : Y.scm.Opens := ⟨U,o⟩
  obtain ⟨W,n,l⟩ := ((h.compl.inter (Patch.opens V)).image hf).compl.spread g (by
    rintro ⟨y',⟨a,b⟩,p⟩
    have : y'.top = y.top := Set.ext_iff.mp e _ |>.mp ⟨b,by rw [Set.mem_preimage, ← apply_top,p]; rfl⟩
    obtain ⟨_,_,rfl⟩ := h
    exact a (show _ ∈ Pt.top ⁻¹' _ from (Set.mem_preimage ..).mpr (this.symm ▸ m)))
  let D := V ⊓ ⟨_,W.isOpen.preimage f.scm.continuous⟩
  have d (z : Y.Pt) : z.top ∈ D ↔ z.top ∈ V ∧ (f z).top ∈ W := by rw [apply_top]; rfl
  have yy := (d y).mpr ⟨((Set.ext_iff.mp e _).mpr rfl).1,n⟩
  obtain ⟨z,rfl⟩ : y ∈ Set.range (Y.ι D) := by simpa
  refine ⟨_,_,z,Y.op_ι _,rfl,?_⟩
  rw [range_ι]
  intro t dt
  obtain ⟨a,b⟩ := (d t).mp dt
  exact by_contra fun c => l b ⟨_,⟨c,a⟩,rfl⟩

namespace Box

theorem bdd_stalk (A : Box X) (x : X.Pt) : (A.stalk x).BddBelow :=
  A.exists_rawGE.imp fun _ h => h x

/-- **Generically constant** on irreducible schemes, after passing
to an étale neighborhood of the generic point. -/
theorem Noeth.generic {A : Box X} (a : Noeth A) {x : X.Pt} (g : Generic x) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt) (e : f y = x), Et f ∧
      ∃ u : (const Y (A.stalk x) (A.bdd_stalk x)).raw (pull f A),
        u.Closed 0 ∧ u.Bij ∧ ∀ t, A.castStalk e (u y t) = t := by
  have := a.fg x
  obtain ⟨Y,f,y,rfl,hf,u,c,h⟩ := spread (A.bdd_stalk x) (A.stalk x).id
  have b : Function.Bijective (u y) :=
    ⟨fun s t e => (h s).symm.trans (e.trans (h t)), fun t => ⟨t,h t⟩⟩
  obtain ⟨_,j,z,hj,rfl,l⟩ :=
    ((Noeth.const _ _ _).bijective_locus (a.pull f) c).cut_over hf.ft hf.lqf g b
  exact ⟨_,_,z,rfl,hj.et.comp hf,_,c.rp j,fun _ => l ⟨_,rfl⟩,h⟩

end Box
end BSD.Moon

end
end OAI.NumberTheory.BirchSwinnertonDyer
