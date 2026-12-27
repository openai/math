module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RulerCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Support
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.OnFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TInjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorExact

/-!
Cohomological dimension of ruler and its opens.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory Limits Land

section

variable {X : Land} {p : Nat.Primes} {A : Box X} {n : ℤ}

/-- Dimension-shift: to bound cohomological dimension by d-1,
sufficient to test the d-th cohomology of sheaves. -/
theorem cd_by_shift {d : ℤ} (hd : 0 ≤ d)
    (h : ∀ I : Box X, RawPrimary p I → RawSingle I 0 →
      ∀ u : constant X ℤ ⟶ I, Deg d u → u = 0)
    (pA : Primary p A) (b : A.LE n) : ((constant X ℤ).D A).LE (n+d-1) := by
  intro i hi u
  change Deg i u → u = 0
  intro du
  obtain ⟨I,r,ji,pi,dr,iso⟩ := pA.inj_rep
  rw [← cancel_mono r, zero_comp]
  replace du := du.compR dr
  let j := i-d
  -- Cut so the tail has just one cohomology sheaf.
  let T := I.tail j
  have s : T.sub.Single j :=
    single_iff.mpr ⟨(I.rawGE_tail j).derived, T.ses.triangle.le_left
      ((dr.le_iff₀ _).mp (b.mono (by omega))) (I.rawLE_tail_quot j).derived⟩
  -- The cocycle already lives in this tail.
  obtain ⟨t,dt,e⟩ := T.ses.triangle.middle.lift_deg T.closed_ι.deg_dcl du (by
    obtain ⟨m,c,f⟩ := ji.exists_closed du
    rw [← f, ← T.closed_π.dcl_comp c]
    have z := (constant_rawSingle X ℤ).ge.raw (I.rawLE_tail_quot j)
    rw [z (show _ < 0+i by omega) (T.closed_π.comp c).deg, dcl_zero])
  have := s.iso_toHi
  have ht : t = 0 := by
    rw [← cancel_mono s.le.toHi, zero_comp]
    apply h _ ((pi.sub T).primary.Hi j) (rawSingle_Hi _ _)
    exact (dt.comp s.le.deg_toHi).cast (by omega)
  rw [← e, ht, zero_comp]

theorem R_le_ac_iff {k : Type} [Field k] [Countable k] [IsAlgClosed k]
    (f : X ⟶ spec k) :
    (R f A).LE n ↔ ((constant X ℤ).D A).LE n := by
  constructor
  · intro h i hi u
    change Deg i u → u = 0
    intro du
    let a := adj (A := constant _ ℤ) (B := A) f
    obtain ⟨x,-⟩ := (spec k).top_surjective (IsLocalRing.closedPoint k)
    apply a.injective
    apply ((R f A).ac_globalAt x).1
    rw [map_zero, map_zero]
    exact h x hi ((deg_adj.mpr du).globalAt x)
  · intro h x i hi z dz
    obtain ⟨u,rfl⟩ := ((R f A).ac_globalAt x).2 z
    rw [← dz.eq, part_globalAt]
    have v := deg_part i u
    have z : pb f (part i u) ≫ rev f A = 0 :=
      h hi ((v.pb f).compR (deg_rev _ _))
    rw [← adj_pb_rev (part i u), z, map_zero, map_zero]

end

section

variable {X Y V W : Land} {a : W ⟶ Y} {b : V ⟶ X} {f : Y ⟶ X} {g : W ⟶ V}
  {A B : Box X} {n : ℤ}

/-- A morphism vanishing on both of two covering opens is
zero provided the preceding Hom on the intersection vanishes. -/
theorem mv_zero (sq : PB a g f b) (hf : Op f) (hb : Op b)
    (cover : ∀ x, x ∈ Set.range f ∨ x ∈ Set.range b)
    (h : ∀ t : pull (a ≫ f) A ⟶ pull (a ≫ f) B, Deg (n-1) t → t = 0)
    {u : A ⟶ B} (du : Deg n u) (zf : pb f u = 0) (zb : pb b u = 0) : u = 0 := by
  obtain ⟨C,j,k,T⟩ := (deg_lev hf.et A).triangle
  -- Factor through cone of the first extension-by-zero.
  obtain ⟨s,ds,rfl⟩ := T.middle.desc_deg T.dg du
    (by rw [← lev_nat,zf,map_zero,zero_comp])
  rw [sub_zero] at ds
  -- On second open, lift further to an obstruction on overlap.
  rw [pb_comp] at zb
  obtain ⟨t,dt,et⟩ := (T.pb b).right.desc_deg (T.pb b).dh (ds.pb b) zb
  have ht : t = 0 := by
    have c := (cocartLeft hf.et (pull f A)).bc sq hf.et
    apply c.ext
    rw [map_zero,comp_zero]
    rw [← cancel_mono (reindex sq.w.symm B), zero_comp]
    exact h _ ((c.deg.compL (dt.pb g)).compR (deg_reindex sq.w.symm B))
  rw [ht,comp_zero] at et
  -- Cone supported on second open.
  have supp : C.Supported (Set.range f)ᶜ :=
    supported_compl_range.mpr ((T.pb f).les.isIso_iff.mp (isIso_pb_lev hf A))
  have := (supp.mono (T := Set.range b) (fun x => (cover x).resolve_left)).isIso_lev hb
  have hs : s = 0 := by
    rw [← cancel_epi (lev hb.et C), comp_zero, ← lev_nat, ← et,
      map_zero, zero_comp]
  rw [hs,comp_zero]

end

variable {X Y : Land} {p : Nat.Primes} {k : Type} [Field k] [Countable k] [IsAlgClosed k]
  {f : Y ⟶ spec k} {n : ℤ}

theorem cd_open_ruler (v : (spec k).Inv p) (hf : IsP f) {j : X ⟶ Y}
    (hj : Op j) (miss : ¬ Function.Surjective j)
    {A : Box X} (hp : Primary p A) (ha : A.LE n) :
    ((constant X ℤ).D A).LE (n + 1) := by
  rw [show n+1 = n+2-1 by omega]
  apply cd_by_shift (by decide) _ hp ha
  intro I pi si u du
  obtain ⟨S,nS,t,dt,rfl⟩ := (DNoeth.constant X ℤ).factor_id du
  rw [open_ruler v hf hj miss nS (pi.sub S) (si.sub S) t dt, zero_comp]

theorem cd_axis (v : (spec k).Inv p)
    {A : Box (affine Unit (spec k))} (hp : Primary p A) (ha : A.LE n) :
    ((constant _ ℤ).D A).LE (n + 1) := by
  obtain ⟨x,-⟩ := (spec k).top_surjective (IsLocalRing.closedPoint k)
  obtain ⟨_,_,_,r⟩ := exists_ruler (spec k)
  exact cd_open_ruler v r.isP (r.window_op true) (r.window_not_surj true x) hp ha

theorem cd_ruler (v : (spec k).Inv p) (hf : IsP f)
    {A : Box Y} (hp : Primary p A) (ha : A.LE n) :
    ((constant _ ℤ).D A).LE (n + 2) := by
  obtain ⟨x,-⟩ := (spec k).top_surjective (IsLocalRing.closedPoint k)
  obtain ⟨_,r⟩ := hf
  obtain ⟨_,a,_,sq⟩ := (r.window_op false).et.ft.pb (r.window true)
  intro i hi u
  change Deg i u → u = 0
  intro du
  have c (b) : pb (r.window b) u = 0 :=
    cd_axis v (hp.pull _) (ha.pull _) (by omega) (du.pb _)
  refine mv_zero sq (r.window_op _) (r.window_op _) ?_ ?_ du (c false) (c true)
  · intro y
    obtain ⟨_|_,h⟩ := r.window_cover y
    · exact .inl h
    · exact .inr h
  · have o := ((r.window_op true).bc sq.flip).comp (r.window_op false)
    exact fun _ dt => cd_open_ruler v r.isP o
      (fun h => r.window_not_surj false x (.of_comp (g := a) h))
      (hp.pull (a ≫ _)) (ha.pull _) (by omega) dt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
