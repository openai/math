module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt.Ray

/-!
# Incidence geometry

`pencil` constructs a diagram of lands for the WLT.
`Slice` records the sliced family on a framed space.
`Pad` records the good local model near incidence, relative to
projective space.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt
open CategoryTheory AlgebraicGeometry

variable {B X S Y : Land} {I : Type} [Fintype I]

/-- A hyperplane slice with its frame. -/
public structure Slice (f : X ⟶ B) (s : I → X.Sec) (i : I)
    (r : S ⟶ B) (g : Y ⟶ S) (j : Y ⟶ X) (a : I → S.Sec) (b : S.Sec) : Prop where
  one : a i = 1
  w : j ≫ f = g ≫ r
  aff : IsAffineHom g.scm
  frame : Frame g (fun k : {k // k ≠ i} => j.res (s k))
  bij (T : Land) (t : T ⟶ S) : Set.BijOn (· ≫ j)
    {y | y ≫ g = t}
    {x | x ≫ f = t ≫ r ∧ t.res b + ∑ k, t.res (a k) * x.res (s k) = 0}

variable {f : X ⟶ B} {s : I → X.Sec} {i : I} {r : S ⟶ B}
  {g : Y ⟶ S} {j : Y ⟶ X} {a : I → S.Sec} {b : S.Sec}

private lemma affine_bc {Z : Land} {u : Z ⟶ X} {v : Z ⟶ S}
    (h : IsAffineHom f.scm) (pb : PB u v f r) : IsAffineHom v.scm :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) pb.scm h

public lemma Slice.bc (h : Slice f s i r g j a b) {T Z : Land} {l : T ⟶ S}
    {k : Z ⟶ Y} {g' : Z ⟶ T} (pb : PB k g' g l) :
    Slice f s i (l ≫ r) g' (k ≫ j) (fun i => l.res (a i)) (l.res b) where
  one := by rw [h.one,map_one]
  w := by rw [Category.assoc,h.w,← Category.assoc,pb.w,Category.assoc]
  aff := affine_bc h.aff pb
  frame := by simpa using h.frame.bc pb
  bij U t := by
    have p : Set.BijOn (· ≫ k) {z | z ≫ g' = t} {y | y ≫ g = t ≫ l} := by
      simp only [Set.BijOn, Set.MapsTo, Set.InjOn, _root_.Set.mem_ofPred]
      refine ⟨fun z hz => ?_,fun _ h _ k e => pb.hom_ext e (h.trans k.symm),fun y hy => ?_⟩
      · rw [Category.assoc,pb.w,← Category.assoc,hz]
      · obtain ⟨z,w,d⟩ := pb.exists_lift y t hy
        exact ⟨z,d,w⟩
    simpa [Function.comp_def,Category.assoc] using (h.bij U (t ≫ l)).comp p

private lemma slice_of {W : Land} {l : W ⟶ X} {m : W ⟶ S}
    (hf : Frame f s) (aff : IsAffineHom f.scm) (pb : PB l m f r) (hi : a i = 1)
    {k : Y ⟶ W} (hz : ZeroSpot k (m.res b + ∑ t, m.res (a t) * l.res (s t))) :
    Slice f s i r (k ≫ m) (k ≫ l) a b where
  one := hi
  w := by simp [Category.assoc,pb.w]
  aff := by
    have := affine_bc aff pb
    have := hz.cl
    rw [Land.comp_scm]
    infer_instance
  frame := by simpa using (hf.bc pb).zeroSpot i hi hz
  bij T t := by
    have := hz.cl.mono
    simp only [Set.BijOn, Set.MapsTo, Set.InjOn, _root_.Set.mem_ofPred, ← Category.assoc]
    refine ⟨?_, fun _ h _ j e => (cancel_mono _).mp (pb.hom_ext e (h.trans j.symm)), ?_⟩
    · rintro y rfl
      exact ⟨by simp [Category.assoc,pb.w], by simpa using congrArg y.res hz.zero⟩
    · rintro x ⟨w,h⟩
      obtain ⟨u,rfl,rfl⟩ := pb.exists_lift x t w
      obtain ⟨y,rfl⟩ := hz.lift u (by simpa using h)
      exact ⟨y,rfl,rfl⟩

variable {Q P V U H : Land}

public structure Pad (p : P ⟶ Q) (j : V ⟶ P) (o : U ⟶ P) (c : H ⟶ U) : Prop where
  op : Op o
  cl : Cl c
  chart : ∃ d, Chart (d+1) (o ≫ p) ∧ Chart d (c ≫ o ≫ p)
  range (x : U.Pt) : x ∈ Set.range c ↔ o x ∉ Set.range j

@[expose] public def Pads (p : P ⟶ Q) (j : V ⟶ P) : Prop :=
  ∀ x : P.Pt, x ∉ Set.range j →
    ∃ (U H : Land) (o : U ⟶ P) (c : H ⟶ U), Pad p j o c ∧ x ∈ Set.range o

/-! Local incidence model. -/

section

variable {N : Type} [Fintype N] {q : Q ⟶ B} {p : P ⟶ Q}
  {π : P ⟶ S} {α : N → S.Sec} {k : N} {v : V ⟶ P}

/-- The geometry of the incidence complement `v`. -/
private structure Beam (ρ : Ray N q) (r : S ⟶ B) (α : N → S.Sec) (k : N)
    (p : P ⟶ Q) (π : P ⟶ S) (v : V ⟶ P) : Prop where
  aff : IsAffine B.scm
  one : α k = 1
  frame : Frame r (fun t : {t // t ≠ k} => α t)
  pb : PB p π q r
  range (x : P.Pt) (d) : ρ.good (p x).asArrow d →
    (x ∈ Set.range v ↔ ∑ t, (π x).eval (α t) * d t ≠ 0)

private lemma pred_card (k : N) :
    Nat.card {t // t ≠ k} + 1 = Nat.card N := by
  classical
  simp only [Nat.card_eq_fintype_card]
  have : Nonempty N := ⟨k⟩
  rw [Fintype.card_subtype_compl (· = k)]
  simpa using Nat.sub_add_cancel (show 1 ≤ Fintype.card N from Fintype.card_pos)

namespace Beam

variable {ρ : Ray N q} (h : Beam ρ r α k p π v)
include h

/-- Any nonpivot chart yields a pad. -/
private lemma pad {M : Type} [Finite M] {l : N} (lk : l ≠ k)
    {w : affine M B ⟶ Q} {d : N → (affine M B).Sec} (hw : ρ.Standard l w d)
    {o : U ⟶ P} {t : U ⟶ affine M B} (pb : PB o t p w)
    {c : H ⟶ U}
    (hz : ZeroSpot c (∑ n, (o ≫ π).res (α n) * t.res (d n))) : Pad p v o c := by
  refine ⟨hw.op.bc pb.flip,hz.cl,?_,?_⟩
  · classical
    rw [pb.w]
    let l' : {n // n ≠ k} := ⟨l,lk⟩
    have hu := h.frame.bc (pb.paste_horiz h.pb.flip)
    have hh := hu.zeroSpot l' (a := fun n => d n) hw.one (b := d k) (j := c) (by
      rw [split_sum k,h.one,map_one,one_mul] at hz
      simp_rw [mul_comm (t.res _)]
      exact hz)
    refine ⟨Nat.card {n // n ≠ l'},?_, ?_⟩
    · rw [pred_card l']
      exact hu.chart.post_op hw.op
    · rw [← Category.assoc]
      exact hh.chart.post_op hw.op
  · intro x
    have hc : ρ.good (p (o x)).asArrow (fun n => (t x).eval (d n)) := by
      -- avoid rw dependent; asArrow rw via arrows
      change ρ.good (x.asArrow ≫ o ≫ p) _
      rw [pb.w]
      exact hw.pts (t x)
    rw [hz.range,h.range _ _ hc,not_not]
    simp
    refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl (fun n _ => ?_)))
    exact congrArg₂ (· * ·)
      ((Land.eval_apply π (o x) (α n)).trans (Land.eval_apply o x _)).symm
      (Land.eval_apply t x (d n)).symm

private lemma pads : Pads p v := by
  classical
  intro x nx
  obtain ⟨c,hc,m,hm⟩ := ρ.coords (p x).asArrow
  rw [h.range x c hc,not_not] at nx
  obtain ⟨l,lk,ne⟩ : ∃ l, l ≠ k ∧ c l ≠ 0 := by
    by_contra! bad
    rw [Finset.sum_eq_single k (fun n _ nk => by rw [bad n nk,mul_zero])
      (by simp),h.one,map_one,one_mul] at nx
    have : c m = 0 := if e : m = k then by rw [e,nx] else bad m e
    exact zero_ne_one (this.symm.trans hm)
  obtain ⟨w,d,hw,-⟩ := ρ.standard h.aff l (.refl _)
  obtain ⟨U,t,o,pb⟩ := hw.op.ft.pb p
  obtain ⟨H,z,hz⟩ := exists_zeroSpot (∑ n, (o ≫ π).res (α n) * t.res (d n))
  exact ⟨U,H,o,z,h.pad lk hw pb.flip hz, by rwa [pb.mem_range,hw.range _ _ hc]⟩

end Beam
end

/-- Diagram for transport via an incidence triangle along the pencil `r`.

```
 Y -u-> H --c--> U
 |               |
 |               o
 |               v
 j       V --v-> P --π--> S
 |               |        |
 |               p        r
 v               v        v
 X -----e------> Q --q--> B
```
Here `Y` is the universal slice; `e` is our frame followed by
the affine inclusion into projective space.
-/
public structure Rotor
    (q : Q ⟶ B) (e : X ⟶ Q) (p : P ⟶ Q) (π : P ⟶ S) (r : S ⟶ B)
    (v : V ⟶ P) (o : U ⟶ P) (c : H ⟶ U) (j : Y ⟶ X) (u : Y ⟶ H) : Prop where
  proper : Proper q
  et : Et e
  sep : SepMap e
  pb : PB p π q r
  op : Op v
  pads : Pads p v
  pad : Pad p v o c
  cover (x : P.Pt) : p x ∈ Set.range e → x ∈ Set.range o
  square : PB j u e (c ≫ o ≫ p)

variable {q : Q ⟶ B} {p : P ⟶ Q} {π : P ⟶ S}
  {ρ : Ray (Option I) q} {α : Option I → S.Sec} {v : V ⟶ P}

private lemma Beam.rotate (h : Beam ρ r α (some i) p π v) (hv : Op v)
    (hf : Frame f s) (aff : IsAffineHom f.scm) :
    ∃ (U H Y : Land) (e : X ⟶ Q) (o : U ⟶ P) (c : H ⟶ U) (j : Y ⟶ X) (u : Y ⟶ H),
      Rotor q e p π r v o c j u ∧ e ≫ q = f ∧
      Slice f s i r (u ≫ c ≫ o ≫ π) j (fun n => α (some n)) (α none) := by
  let δ : I ≃ {n : Option I // n ≠ none} := {
    toFun n := ⟨some n, by simp⟩
    invFun n := n.1.get (Option.isSome_iff_ne_none.mpr n.prop)
    left_inv _ := rfl
    right_inv := by rintro ⟨_ | _,h⟩; simp at h; rfl }
  obtain ⟨w,d,hw,hd⟩ := ρ.standard h.aff none δ
  change ∀ n, d (some n) = _ at hd
  obtain ⟨U,t,o,pt⟩ := hw.op.ft.pb p
  obtain ⟨H,c,hz⟩ := exists_zeroSpot (∑ n, (o ≫ π).res (α n) * t.res (d n))
  obtain ⟨W,l,n,pn⟩ := hf.et_coord.ft.pb t
  obtain ⟨Y,u,k,pk⟩ := hz.cl.ft.pb n
  have he := hf.et_coord.comp hw.op.et
  refine ⟨U,H,Y,_,o,c,k ≫ l,u,
    ⟨ρ.proper,he,hf.sepMap_coord.comp hw.op.sepMap,h.pb,hv,h.pads,
      h.pad (by simp) hw pt.flip hz, ?_, ?_⟩,
    by rw [Category.assoc,hw.w,coord_axis], ?_⟩
  · rintro x ⟨y,hy⟩
    exact (pt.mem_range x).mpr ⟨coord f s y,hy⟩
  · have pb := pk.flip.paste_horiz pn
    rw [← pt.w, ← Category.assoc]
    have := hw.op.mono
    refine PB.of_lift he.ft ?_ ?_ (fun _ _ _ => pb.hom_ext)
    · rw [← Category.assoc,pb.w,Category.assoc]
    · intro T a b w
      rw [← Category.assoc,← Category.assoc,cancel_mono] at w
      exact pb.exists_lift a b w
  · rw [← Category.assoc,pk.w, Category.assoc]
    refine slice_of hf aff ?_ h.one ?_
    · have pb := pn.paste_vert (pt.paste_vert h.pb)
      rwa [hw.w,coord_axis] at pb
    · have eq (j : I) : n.res (t.res (d (some j))) = l.res (s j) := by
        rw [← Land.comp_res_apply,← pn.w,hd,Land.comp_res_apply,coord_res]
      simpa [Fintype.sum_option,hw.one,eq] using hz.bc pk

private lemma parameters {k : Type} [Field k] [Countable k] (i : I) :
    ∃ (S : Land) (r : S ⟶ spec k) (α : Option I → S.Sec),
      AlgebraicGeometry.IsIntegral S.scm ∧ IsAffine S.scm ∧ α (some i) = 1 ∧
      Frame r (fun t : {t // t ≠ some i} => α t) := by
  classical
  let N := {t // t ≠ some i}
  refine ⟨affine N (spec k), axis N (spec k),
    fun t => if h : t ≠ some i then spot N _ ⟨t,h⟩ else 1, affine_integral _,
    by rw [affine_scm]; change IsAffine 𝔸(N; Spec (.of k)); infer_instance, by simp, ?_⟩
  simpa [show ∀ t : N, t.val ≠ some i from fun t => t.prop] using frame_axis N (spec k)

public lemma pencil {k : Type} [Field k] [Countable k]
    {f : X ⟶ spec k} (hf : Frame f s) (aff : IsAffine X.scm) (i : I) :
    ∃ (S Q P V U H Y : Land)
      (q : Q ⟶ spec k) (e : X ⟶ Q) (p : P ⟶ Q) (π : P ⟶ S) (r : S ⟶ spec k)
      (v : V ⟶ P) (o : U ⟶ P) (c : H ⟶ U) (j : Y ⟶ X) (u : Y ⟶ H)
      (a : I → S.Sec) (b : S.Sec),
      Rotor q e p π r v o c j u ∧ e ≫ q = f ∧ Slice f s i r (u ≫ c ≫ o ≫ π) j a b ∧
      AlgebraicGeometry.IsIntegral S.scm ∧ Ft r ∧ Chart (Nat.card I) (v ≫ π) ∧
      IsAffineHom (v ≫ π).scm := by
  have : IsAffine (spec k).scm := inferInstanceAs (IsAffine (Spec (.of k)))
  obtain ⟨S,r,α,int,affS,one,fr⟩ := parameters (k := k) i
  obtain ⟨Q,q,⟨ρ⟩⟩ := Ray.exists_ray (Option I) (spec k)
  obtain ⟨P,p,π,pb⟩ := ρ.proper.ft.pb r
  obtain ⟨v,hv,w,range⟩ := (ρ.bc pb).complement affS _ one
  have h : Beam ρ r α (some i) p π v := ⟨this,one,fr,pb,range⟩
  obtain ⟨U,H,Y,e,o,c,j,u,rot,we,sl⟩ := h.rotate hv hf (by infer_instance)
  refine ⟨S,Q,P,_,U,H,Y,q,e,p,π,r,v,o,c,j,u,_,_,rot,we,sl,int,fr.sm.ft,?_,?_⟩
  · have eq : Nat.card {t // t ≠ some i} = Nat.card I := by
      simpa [Nat.card_eq_fintype_card] using pred_card (some i)
    rw [w,← eq]
    exact (frame_axis ..).chart
  · rw [w]
    exact axis_affine ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt
